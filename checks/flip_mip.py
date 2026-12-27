"""Optional full-vocabulary audit for lower bounds on the statistics."""
from fractions import Fraction
import json

import highspy
from budget import symbols
from budget_mip import optimum
from factors import hard_pair, length_limit
from marginals import optimal_flip, width


def check():
    tests = []
    for B,d in ((2,1),(2,2),(3,1),(3,2),(4,1)):
        u,v,pair,M = optimal_flip(B,d)
        for rho in (Fraction(0),Fraction(1,7),Fraction(1)):
            for i,rows in enumerate(pair):
                gain,D = optimum(rows,B,"length",rho)
                assert D == symbols(rows) | {(u,v)[i]}
                assert gain == (M+1)*(B-1)
                tests.append(["joint",B,str(rho),d,width(B,d),i,gain])
    for B in (2,3,4):
        for rho in (Fraction(0),Fraction(1,7),Fraction(1,2),Fraction(5,6),Fraction(1)):
            T = length_limit(B,rho)
            for swap in ([False,True] if T==B else [False]):
                words,pair,M = hard_pair(B,rho,swap)
                for i,rows in enumerate(pair):
                    gain,D = optimum(rows,B,"length",rho)
                    w = words[i if swap else 0]
                    if T==B or not i:
                        expected = symbols(rows) | {w}
                        if T>B:
                            expected -= {(w[0],),(w[-1],)}
                        assert D == expected
                        assert gain == (M+int(swap or not i))*(T-1)
                    else:
                        assert w not in D and gain < (M+1)*(T-1)
                    tests.append(["factor_swap" if swap else "factor",B,str(rho),
                                  None,T,i,gain])
    return dict(highs=highspy.Highs().version(), total=len(tests),
                fields=["case","B","rho","d","threshold","side","gain"], tests=tests)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(check(),separators=(",",":")))
