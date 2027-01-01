"""Exhaustive finite checks and an independent truth reference."""
from fdsm import (Storage, World, design, minimize, channel, compile_table, lower,
                  ranking, receive, bits, max_bill, NeedsSource)
from itertools import combinations, product
from fdsm import assisted, paid_table
import ring
from pathlib import Path
from random import Random
import json
import unittest


def direct(w, a):
    # Rebuild by stable sorting on membership, not by table lookup.
    return ''.join(sorted(w, key=lambda c: (c == a[1]) == (a[0] == '-')))


def unroll(m, names, depth):
    signatures = [list() for _ in m.names]
    for d in range(depth + 1):
        for tape in product(names, repeat=d):
            for i, s in enumerate(m.names):
                for a in tape:
                    s = direct(s, a)
                signatures[i].append(''.join(sorted(s[:2])))
    return [tuple(row) for row in signatures]


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m, cls.plans, cls.stores, cls.rounds, cls.curve = design()

    def test_semantic_classes(self):
        m = self.m
        self.assertEqual(self.rounds, dict(pair=[10], front=[10,20],
                                          back=[10,30,60], full=[10,60,120]))
        for k, z in self.stores.items():
            def independent_key(w):
                head, tail = ''.join(sorted(w[:2])), ''.join(sorted(w[2:]))
                return {'pair': head, 'front': w[:2], 'back': tail + w[2:],
                        'full': w, 'hybrid': head + w[2]}[k]
            for x, y in combinations(range(len(m.names)), 2):
                self.assertEqual(z.encode[x] == z.encode[y],
                                 independent_key(m.names[x]) == independent_key(m.names[y]))

    def test_shortest_witnesses_and_indefinite_closure(self):
        # Compare compiled codes to all direct observations through depth 2.
        # Closure below handles unbounded lengths. Verify shortestness for
        # every pair, including immediate differences and no-separator cases.
        m = self.m
        for k, actions in self.plans.items():
            z = self.stores[k]
            table = compile_table(m, actions)
            sigs = [unroll(m, actions, i) for i in range(3)]
            for x, y in combinations(range(len(m.names)), 2):
                w = m.witness(x, y, actions)
                depth = next((i for i, s in enumerate(sigs) if s[x] != s[y]), None)
                self.assertEqual(None if w is None else len(w), depth)
                self.assertEqual(w is None, z.encode[x] == z.encode[y])
                if w is not None:
                    self.assertNotEqual(m.see[m.run(x, w)], m.see[m.run(y, w)])
            for x, u in enumerate(m.names):
                q = table['install'][x]
                self.assertEqual(table['read'][q], ''.join(sorted(u[:2])))
                for a in actions:
                    expected = m.names.index(direct(u, a))
                    self.assertEqual(table["step"][a][q], table['install'][expected])

    def test_all_joint_channels(self):
        # Including a simultaneous update and a change of client representation.
        m = self.m
        for old, new, a in product(self.stores.values(), self.stores.values(), [None, *m.move]):
            c = channel(m,old,new,a)
            for s, row in enumerate(c.options):
                if len(row)>1:
                    with self.assertRaises(NeedsSource):
                        c.apply(s)
                for i in range(len(row), 1<<bits(len(row))):
                    with self.assertRaises(ValueError):
                        c.apply(s, format(i, '0%db' % bits(len(row))))
            for x,u in enumerate(m.names):
                s = old.encode[x]
                v = u if a is None else direct(u,a)
                dest = new.encode[m.names.index(v)]
                reply = c.send(s,dest)
                self.assertEqual(c.apply(s,reply), dest)
                self.assertEqual(new.output[dest], ''.join(sorted(v[:2])))
                self.assertLessEqual(len(reply), c.worst)

    def test_curve_and_irreversibility(self):
        s = self.stores
        self.assertEqual([(v['reply'], v['states'], v['lower_states'], v['bits'])
                          for v in self.curve], [(0,120,120,7),(1,30,20,5),(2,10,10,4)])
        for z, b in [('pair',2),('hybrid',1),('full',0)]:
            self.assertEqual(max_bill(self.m, s[z], self.m.move), b)
        self.assertEqual(channel(self.m, s['pair'], s['full']).worst,4)
        self.assertEqual(channel(self.m, s['full'], s['pair']).worst,0)
        self.assertNotEqual(s['full'].width - s['pair'].width,4)
        for u,v,w in product(s.values(), repeat=3):
            self.assertLessEqual(channel(self.m,u,w).worst,
                                 channel(self.m,u,v).worst+channel(self.m,v,w).worst)

    def test_generic_machine(self):
        p = Path(__file__).parent / 'archive.json'
        m = World.load(json.loads(p.read_bytes()))
        self.assertEqual(len(minimize(m, ['封存'])[0]), 3)
        self.assertEqual(len(minimize(m, list(m.move))[0]), 4)
        self.assertEqual(m.witness(2,3,['封存']),None)
        self.assertEqual(m.witness(2,3,list(m.move)),('解封',))
        # No fixed two-step cutoff in the general compiler.
        seq = World(tuple('uvwxyz'),tuple('000001'),{'next':(1,2,3,4,5,5)})
        self.assertEqual(minimize(seq,['next'])[1], [2,3,4,5,6])
        self.assertEqual(seq.witness(0,1,['next']),('next',)*4)
        self.assertEqual(lower(seq,['next'],0),6)
        self.assertEqual(minimize(seq,[])[1], [2])

    def test_assisted_solver(self):
        m=World.load(json.loads((Path(__file__).parent/'flip.json').read_bytes()))
        for b,count in enumerate((16,8,4)):
            table=paid_table(m,['翻面'],b)
            self.assertEqual(table['states'],count)
            src,r=table['source'],table['receiver']
            for x,y in enumerate(m.move['翻面']):
                old=src['install'][x]
                jump=src['send']['翻面'][x]
                next_state=receive(r['next_by_reply']['翻面'][old],jump)
                self.assertLessEqual(len(jump),b)
                self.assertEqual(next_state,src['install'][y])
                self.assertEqual(r['read'][next_state],m.see[y])
        with self.assertRaises(RuntimeError):
            assisted(m,['翻面'],1,node_limit=1)

    def test_small_systems_independent_partitions(self):
        # Restricted growth sequences with no observation- or edge-based pruning.
        def partitions(n,z=(0,)):
            if len(z)==n:
                yield z
            else:
                for label in range(max(z)+2):
                    yield from partitions(n,z+(label,))
        def enough(m,z,b):
            for s in set(z):
                xs=[x for x,q in enumerate(z) if q==s]
                if len({m.see[x] for x in xs})>1:
                    return False
                if any(len({z[col[x]] for x in xs})>2**b for col in m.move.values()):
                    return False
            return True
        rng=Random(85)
        for n in range(1,8):
            candidates=list(partitions(n))
            for _ in range(12):
                m=World(tuple(map(str,range(n))),tuple(rng.choices('ABC',k=n)),
                        {k:tuple(rng.choices(range(n),k=n)) for k in ['a','b']})
                for b in range(3):
                    best=min(max(z)+1 for z in candidates if enough(m,z,b))
                    z,_,lb=assisted(m,list(m.move),b)
                    self.assertEqual(len(z),best)
                    self.assertLessEqual(lb,best)
                    self.assertTrue(enough(m,z.encode,b))

    def test_dial(self):
        report=ring.experiment()
        self.assertEqual(report['once']['states'],4)
        self.assertEqual(report['forever']['states'],5)
        self.assertEqual(report['disconnected'],9)
        rows=report['by_length']
        self.assertEqual(sum(d['checked'] for d in rows.values()),4414)
        self.assertEqual(rows[9]['strict_width_gaps'],54)
        self.assertEqual(sum(v['strict_width_gaps'] for v in rows.values()),54)

    def test_joint_migration_and_partial_view(self):
        from covers import compile_cover, check, migration, Impossible, exact
        m=World(tuple("abcd"),tuple("0011"),{"jump":(0,2,0,2)})
        c=((0,1),(2,3))
        for view in [None,lambda s,a,x:x%2]:
            self.assertEqual(check(m,compile_cover(m,c,1,view),1,view),4)
        with self.assertRaises(Impossible):
            compile_cover(m,c,99,lambda s,a,x:0)
        # A single transcript can still work when a successor is shared.
        w=World(tuple("abcd"),tuple("0011"),{"jump":(2,3,2,3)})
        cov=((0,1),(2,),(2,3))
        v=lambda s,a,x:0
        self.assertEqual(check(w,compile_cover(w,cov,0,v),0,v),5)
        self.assertEqual(migration(cov,w.see)[0],0)
        self.assertEqual(migration(cov,("a",)*4)[0],1)
        with self.assertRaises(RuntimeError):
            exact(ring.cycle("AABABACBB"),1,1)

    def test_independent_template_and_exhaustive_covers(self):
        # Enumerate receiver tables, not cells. Check all three-symbol
        # three-state requirements up to renaming the decoder.
        from covers import exact, check
        from template import greatest
        rng=Random(43)
        for n in range(4,8):
            for _ in range(12):
                w=World(tuple(map(str,range(n))),tuple("ABC"+''.join(rng.choices("ABC",k=n-3))),
                        {'a':tuple(rng.choices(range(n),k=n))})
                p,_=exact(w,1)
                check(w,p,1)
                # A row may have one choice. Padding it with an unused edge
                # cannot destroy a simulation.
                exists=any(all(greatest(w,'ABC',{(i,'a'):r for i,r in enumerate(rows)}))
                           for rows in product(list(combinations(range(3),2)), repeat=3))
                self.assertEqual(len(p["cells"])==3,exists)
                if len(p["cells"])==4:
                    self.assertFalse(exists)

    def test_negative_inputs(self):
        with self.assertRaises(ValueError):
            Storage.make(self.m, [0]*120)
        with self.assertRaises(ValueError):
            World(('abc',),('x',),{'bad':(1,)})
        with self.assertRaises(ValueError):
            ranking('ABCBD')
        for opts,text in [([1],'0'),([1,2,3],'11'),([4,6],'x'),([4,6],'01')]:
            with self.assertRaises(ValueError):
                receive(opts,text)


if __name__ == '__main__':
    unittest.main(verbosity=2)
