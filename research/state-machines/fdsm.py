"""Finite, deterministic, exact Future-Determined State Machine experiments.

A model describes worlds, current observations and public actions. All worlds
are admissible at installation. Only the compiler and the optional source
encoder see a world. Receiving a step needs an old state and a reply only.
Python 3.10+, standard library. No external services.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import permutations, product
from typing import Sequence
import argparse
import json
from pathlib import Path


def bits(count: int) -> int:
    if count < 1:
        raise ValueError("empty possibility set")
    return (count - 1).bit_length()


def number(keys) -> tuple[int, ...]:
    # IDs are canonical in order of first occurrence, independent of hash seed.
    index = {}
    return tuple(index.setdefault(k, len(index)) for k in keys)


def fibres(codes):
    groups = [[] for _ in range(max(codes) + 1)]
    for x, z in enumerate(codes):
        groups[z].append(x)
    return tuple(tuple(g) for g in groups)


@dataclass(frozen=True)
class World:
    names: tuple[str, ...]
    see: tuple[str, ...]
    move: dict[str, tuple[int, ...]]

    def __post_init__(self):
        n = len(self.names)
        if not n or len(set(self.names)) != n or len(self.see) != n:
            raise ValueError("need distinct names and one observation per world")
        if not all(isinstance(x, str) for x in self.names + self.see):
            raise ValueError("use strings for world names and observation labels")
        for name, column in self.move.items():
            if not name or len(column) != n or any(type(j) != int or not 0 <= j < n for j in column):
                raise ValueError(f"invalid or partial action {name!r}")

    @classmethod
    def load(cls, data):
        return cls(tuple(data["worlds"]), tuple(data["observe"]),
                   {k: tuple(v) for k, v in data["actions"].items()})

    def run(self, x: int, actions: Sequence[str]) -> int:
        for a in actions:
            x = self.move[a][x]
        return x

    def witness(self, x: int, y: int, actions: Sequence[str]):
        """A shortest separating suffix, () for now, or None for equivalence."""
        todo = deque([(x, y, ())])
        seen = {(x, y)}
        while todo:
            u, v, word = todo.popleft()
            if self.see[u] != self.see[v]:
                return word
            for a in actions:
                column = self.move[a]
                nxt = column[u], column[v]
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append((*nxt, word + (a,)))
        return None


@dataclass(frozen=True)
class Storage:
    # 'encode' and 'groups' are synthesis / source data, not client data.
    encode: tuple[int, ...]
    groups: tuple[tuple[int, ...], ...]
    output: tuple[str, ...]

    @classmethod
    def make(cls, m, keys):
        z = number(keys)
        if len(z) != len(m.names):
            raise ValueError("wrong number of worlds")
        groups = fibres(z)
        obs = tuple(m.see[g[0]] for g in groups)
        if any(obs[z[x]] != v for x, v in enumerate(m.see)):
            raise ValueError("this state cannot answer the current question")
        return cls(z, groups, obs)

    def __len__(self):
        return len(self.groups)

    @property
    def width(self):
        return bits(len(self))


def minimize(m: World, actions: Sequence[str]) -> tuple[Storage, list[int]]:
    """Moore refinement. Round d distinguishes all suffixes of length <= d."""
    columns = [m.move[a] for a in actions]
    z = number(m.see)
    sizes = [max(z) + 1]
    while True:
        nxt = number((s, *(z[c[x]] for c in columns)) for x, s in enumerate(z))
        if nxt == z:
            return Storage.make(m, z), sizes
        z = nxt
        sizes.append(max(z) + 1)


class NeedsSource(ValueError):
    pass


def receive(options: Sequence[int], reply: str = "") -> int:
    """The whole receiver transition. No world, trace or future actions."""
    width = bits(len(options))
    if not reply and width:
        raise NeedsSource(f"{len(options)} possible states, need {width} bits")
    if len(reply) != width or set(reply) - {"0", "1"}:
        raise ValueError("invalid reply width or alphabet")
    index = int(reply or "0", 2)
    if index >= len(options):
        raise ValueError("unused reply")
    return options[index]


@dataclass(frozen=True)
class Channel:
    # Client takes options[old_state] only. Same objects for update & migration.
    options: tuple[tuple[int, ...], ...]

    @property
    def worst(self):
        return bits(max(map(len, self.options)))

    def send(self, old_state, true_target):
        opts = self.options[old_state]
        idx = opts.index(true_target)
        return format(idx, f"0{bits(len(opts))}b") if len(opts) > 1 else ""

    def apply(self, old_state, reply=""):
        return receive(self.options[old_state], reply)


def channel(m: World, old: Storage, new: Storage, action: str | None = None) -> Channel:
    """Conditional image. None means migrate without changing the world."""
    step = range(len(m.names)) if action is None else m.move[action]
    return Channel(tuple(tuple(sorted({new.encode[step[x]] for x in g}))
                         for g in old.groups))


def max_bill(m, store, actions):
    return max((channel(m, store, store, a).worst for a in actions), default=0)


def lower(m, actions, b):
    """Necessary state count even for arbitrary encoders reporting see locally.

    For an observation y and a fixed action, one stored state can reach at most
    2**b next observations. Different y's require disjoint states. For b=0
    closure gives the stronger entire-suffix lower bound.
    """
    if b < 0:
        raise ValueError("negative budget")
    if b == 0:
        return len(minimize(m, actions)[0])
    b = min(b, bits(len(m.names)))
    total = 0
    for group in fibres(number(m.see)):
        r = max((len({m.see[m.move[a][x]] for x in group}) for a in actions), default=1)
        total += (r + (1 << b) - 1) >> b
    return total


def assisted(m: World, actions: Sequence[str], b: int, *, node_limit=1_000_000):
    """Minimize the exact *number* of canonical states for small finite inputs.

    Try all partitions refining the readout, with canonical first-use labels.
    Reject partial partitions that already exceed the successor budget. No
    merges of behaviorally equal worlds are imposed in the positive-b search.
    The explicit node limit never produces a spurious optimality certificate.
    """
    if b < 0 or node_limit < 1:
        raise ValueError("choose a nonnegative reply bound and a positive search limit")
    n = len(m.names)
    count_cap = 1 << min(b, bits(n))
    cols = [m.move[a] for a in actions]
    answer, _ = minimize(m, actions)
    bound = lower(m, actions, b)
    simple = Storage.make(m, m.see)
    if max_bill(m, simple, actions) <= b:
        return simple, 0, bound
    if len(answer) == bound:
        return answer, 0, bound

    z = [-1] * n
    labels_used = []  # output associated with each nonempty group
    visited = 0

    def partial(i):
        for column in cols:
            touched = {}
            for x in range(i):
                y = column[x]
                if y < i:
                    image = touched.setdefault(z[x],set())
                    image.add(z[y])
                    if len(image) > count_cap:
                        return False
        return True

    def branch(i):
        nonlocal answer, visited
        if len(answer) == bound or len(labels_used) >= len(answer):
            return
        if visited >= node_limit:
            raise RuntimeError("Search limit reached. No exact result. Increase --node-limit.")
        visited += 1
        if i == n:
            answer = Storage.make(m,z)
            return
        label = m.see[i]
        for j in range(len(labels_used) + 1):
            fresh = j == len(labels_used)
            if fresh:
                labels_used.append(label)
            elif labels_used[j] != label:
                continue
            z[i] = j
            if partial(i+1):
                branch(i+1)
            z[i] = -1
            if fresh:
                labels_used.pop()
            if len(answer) == bound:
                break

    branch(0)
    if max_bill(m, answer, actions) > b or len(answer) < bound:
        raise AssertionError("invalid solution")
    return answer, visited, bound


def paid_table(m: World, actions: Sequence[str], b, node_limit=1_000_000):
    z, visited, lb = assisted(m, actions, b, node_limit=node_limit)
    channels = {a:channel(m,z,z,a) for a in actions}
    sender = {a:[c.send(z.encode[i],z.encode[y]) for i,y in enumerate(m.move[a])]
              for a,c in channels.items()}
    return dict(states=len(z),bits=z.width,reply_limit=b,lower_states=lb,
                search_nodes=visited,minimum_states_certified=True,
                source=dict(install=z.encode,send=sender),
                receiver=dict(read=z.output,next_by_reply={a:c.options for a,c in channels.items()},
                              width={a:list(map(bits,map(len,c.options))) for a,c in channels.items()}))


def ranking(letters="ABCDE", k=2):
    """Top k is a set. An action moves a named item, preserving other ranks."""
    if not 1 <= k < len(letters) or len(set(letters)) != len(letters):
        raise ValueError("need distinct records and an interior cutoff")
    worlds = tuple(map("".join, permutations(letters)))
    idx = {w: i for i, w in enumerate(worlds)}
    ops = {}
    for op in "+-":
        for item in letters:
            def target(w):
                rest = w.replace(item, "")
                return idx[item + rest if op == "+" else rest + item]
            ops[op + item] = tuple(map(target, worlds))
    return World(worlds, tuple("".join(sorted(w[:k])) for w in worlds), ops)


def labels(m: World, cuts: Sequence[int]):
    return Storage.make(m, (tuple("".join(sorted(w[:t])) for t in cuts) for w in m.names))


def frontier(m, k):
    """Construct candidates from all sets of prefix cuts containing k.

    The lower bound applies to ALL encoders. Only mark an optimal width when
    lower and upper widths agree. The exact state count can still be open.
    """
    n = len(m.names[0])
    actions = list(m.move)
    candidates = []
    for flags in product([False, True], repeat=n - 1):
        cuts = [i + 1 for i, flag in enumerate(flags) if flag]
        if k not in cuts:
            continue
        z = labels(m, cuts)
        candidates.append((max_bill(m, z, actions), len(z), cuts, z))
    points = []
    for b in range(max_bill(m, labels(m, [k]), actions) + 1):
        _, r, cuts, z = min((v for v in candidates if v[0] <= b), key=lambda v: (v[1], v[2]))
        low = lower(m, actions, b)
        points.append(dict(reply=b, cuts=cuts, states=r, bits=z.width,
                           lower_states=low, lower_bits=bits(low), certified=z.width == bits(low)))
    return points


def contracts(m):
    names = list(m.move)
    return {"pair": [], "front": [a for a in names if a[0] == "+"],
            "back": [a for a in names if a[0] == "-"], "full": names}


def compile_table(m, actions):
    z, steps = minimize(m, actions)
    delta = {a: channel(m, z, z, a) for a in actions}
    if any(table.worst for table in delta.values()):
        raise AssertionError("non-closed machine")
    return dict(states=len(z), bits=z.width, refinement=steps, install=z.encode,
                read=z.output, step={a: [row[0] for row in t.options] for a, t in delta.items()})


def design():
    m = ranking()
    plans = contracts(m)
    stores, rounds = {}, {}
    for kind, ops in plans.items():
        stores[kind], rounds[kind] = minimize(m, ops)
    curve = frontier(m, 2)
    if not all(row["certified"] for row in curve):
        raise AssertionError("unclosed width gap")
    stores["hybrid"] = labels(m, curve[1]["cuts"])
    return m, plans, stores, rounds, curve


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("compile")
    p.add_argument("file", type=Path)
    p.add_argument("--allow", nargs="*", help="default all, empty for no actions")
    p.add_argument("--reply-bits", type=int, help="synthesize a client with this per-step reply bound")
    p.add_argument("--node-limit", type=int, default=1_000_000)
    p.add_argument("--distinguish", nargs=2, metavar=("X", "Y"))
    args = cli.parse_args()
    if args.cmd == "compile":
        m = World.load(json.loads(args.file.read_text(encoding="utf8")))
        actions = list(m.move) if args.allow is None else args.allow
        if len(set(actions))!=len(actions) or set(actions)-set(m.move):
            cli.error("select distinct actions from the input")
        try:
            table = (compile_table(m, actions) if args.reply_bits is None else
                     paid_table(m,actions,args.reply_bits,args.node_limit))
        except (ValueError,RuntimeError,RecursionError) as exc:
            cli.error(str(exc))
        if args.distinguish:
            x, y = map(m.names.index, args.distinguish)
            table["shortest_separator"] = m.witness(x, y, actions)
        print(json.dumps(table, indent=2, ensure_ascii=False))
        return


if __name__ == "__main__":
    main()
