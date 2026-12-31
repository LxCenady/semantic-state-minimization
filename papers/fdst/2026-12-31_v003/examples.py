"""Finite, standard-library illustrations of F1, F2 and F3. No proof claims."""
from collections import defaultdict
from itertools import combinations, product
from math import comb


def check(ok, message):
    if not ok:
        raise ValueError(message)


def seals():
    # A closed gate always returns None. An open gate reveals its count,
    # and additional seals distinguish how many remain before it closes.
    def state(t, x, y):
        return None if y >= t else (x, t - y)

    for n in range(2, 65):
        forward, reverse = defaultdict(set), defaultdict(set)
        for x in range(n + 1):
            for y in range(n - x + 1):
                old, new = state(1, x, y), state(2, x, y)
                forward[old].add(new)
                reverse[new].add(old)
        check(max(map(len, forward.values())) == n + 1, "F1 forward")
        check(max(map(len, reverse.values())) == 1, "F1 reverse")
    print("F1: at cutoff 64 the largest old fibre contains 65 targets, requiring 7 bits. Reverse: 0 bits.")


def priority():
    # Input letters are (level, sign). The online state holds only the
    # highest level encountered so far and its current signed counter.
    alphabet = tuple(product(range(3), (1, -1)))
    tested = 0
    for n in range(7):
        for word in product(alphabet, repeat=n):
            high, value = -1, 0
            for level, sign in word:
                if level > high:
                    high, value = level, sign
                elif level == high:
                    value += sign
            top = max((level for level, _ in word), default=-1)
            total = sum(sign for level, sign in word if level == top)
            check((high, value) == (top, total), "F2 state update")
            tested += 1
    # In the displayed two-row obstruction, rows both defined on the
    # first two columns have only one nonzero row there. Columns 0 and
    # 2 give a triangular minor of determinant 1 for every filling.
    matrix = [(1, -1, None, None), (0, 0, 1, -1)]
    for c, d in combinations(range(4), 2):
        a, b = matrix[0][c], matrix[0][d]
        if a is not None and b is not None:
            check(a * matrix[1][d] - b * matrix[1][c] == 0, "F2 rectangle")
    check(matrix[0][0] * matrix[1][2] == 1 and matrix[1][0] == 0, "F2 triangular minor")
    print(f"F2: {tested} three-level words agree with the histogram oracle. Two-row example: ranks 1 and 2.")


def access():
    def cover(d, ell):
        paths = list(combinations(range(d), ell))
        # Choose elements as plans. The page named by a subset can be
        # served by any of its members. Complementary halves differ.
        k = d - ell + 1
        check(any(not set(range(k - 1)).intersection(path) for path in paths), "F3 uncovered")
        check(all(set(range(k)).intersection(path) for path in paths), "F3 cover")
        sizes = [sum(i in path for path in paths) for i in range(d)]
        check(set(sizes) == {comb(d - 1, ell - 1)}, "F3 symmetry")
        return len(paths), k

    check(cover(4, 2) == (6, 3) and cover(16, 8) == (12870, 9), "F3 layouts")
    groups, d, w = 256, 6, 16384 * 8
    for reduction in (0, 128 * 8):
        b = w - reduction
        for planned in range(groups, 2 * groups + 1):
            singles, doubles = 2 * groups - planned, planned - groups
            bits = groups * (w - b) + singles * d + doubles * (d - 1)
            check(bits == groups * (w - b + d + 1) - planned, "F3 state")
            check(2 * groups * 2**d < 2**b, "F3 width")
            check(singles + 2 * doubles == planned, "F3 pages")
    print("F3: the 6- and 12,870-page covers use 3 and 9 plans. For full replies, 160/176/192 B select 512/384/256 pages.")


if __name__ == "__main__":
    seals()
    priority()
    access()
