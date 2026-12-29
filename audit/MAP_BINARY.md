# One output bit on the original alphabet

[Representation theorem](../advanced/MapBit.lean) · [Counter-map classes](MAP_CORE.md) · [Count-query model](SEMANTIC_RANK.md) · [Prior work](PRIOR_ART.md)

## Statement and limits

Take a family $H(S)$ of rational subspaces indexed by subalphabets $S$ of $n$ letters. Call it regular when the spaces increase under inclusion of faces and each space is supported inside its indexing face. **bit_representation** proves that regularity is necessary and sufficient for $H$ to be the hidden-space family of a Boolean function on the **same $n$ counts**.

Applied to an arbitrary total count query $f$, **binary_result** preserves all face spaces, every admissible fixed rational counter map, and the unrestricted growth exponent. **binary_interval** realizes every possible unrestricted exponent within a given fixed-map class by a Boolean read. In particular, **binary_full_interval** gives, for every $n>0$, Boolean queries with the same admissible maps (exactly the injective ones) realizing every exponent $1,\ldots,n$.

This preserves invariants. A single immediate bit need not recover the original answer. No extraction procedure for the spaces of an arbitrary program is assumed. Given an explicit table the bit is decidable by exact rational arithmetic. Powers of two can introduce behavior outside Presburger arithmetic. The [selector construction with additional letters](BOOLEAN.md) retains different properties.

## A short pair of tests

For $S=\operatorname{supp}x$ and its indicator $1_S$, define a hit by
$$
\exists t\in\mathbb N,\qquad x-2^t1_S\in H(S).
$$
The output is true exactly when the hit predicate has the same truth value as “$|S|$ is even.” The parity tag later separates different supports.

Fix a reference $x$ and a face $S$ containing its support. Take $M=2^{1+\lfloor\log_2\|x\|_1\rfloor}$ for positive mass and $M=2$ at zero. Use the two nonnegative suffixes
$$
z_0=M1_S-x,\qquad z_1=2M1_S-x.
$$
Each has mass at most $4n(1+\|x\|_1)$. Both depend only on $x,S$. For **every** $y$ supported in $S$, the two comparisons between $x+z_i$ and $y+z_i$ agree exactly when $y-x\in H(S)$. For the forward direction, two hits in the quotient require the same translation to carry consecutive powers to another pair of powers. If the indicator vanishes in the quotient this already gives zero translation. Otherwise the unique dyadic difference forces zero translation. [two_probes](../advanced/MapProbes.lean) includes the degenerate cases.

Two tests here are tight in a precise sense. For any unary Boolean query with zero hidden space, for any fixed $x$ and any **one** suffix $z$, there are arbitrarily large $y$ giving the same terminal bit after $z$. Otherwise one color eventually disappears and the query has a constant tail. [unary_no_single](../advanced/MapUnary.lean) handles this quantifier order. A suffix chosen after seeing **both** histories is a different test.

## Distinguishing supports

[MapSupport](../advanced/MapSupport.lean) first tests on the full alphabet. If both comparisons agree, the difference lies in the full-face space. Keep one differing letter absent on one side, so the two resulting supports differ by exactly one. In the case where all relevant unit directions disappear, alignment lets the two hit predicates agree. Otherwise use a direction that survives and test shifts indexed by 0 through 8. Along either relevant affine line the set of dyadic hits cannot contain a three-term arithmetic progression. A two-coloring of nine indices must have such a progression. Thus a shift avoids both hit sets, and the parity tag separates the outputs. See [the finite coloring check](../advanced/MapAvoid.lean) and [the two quotient lines](../advanced/MapAvoidDual.lean).

[bit_future_iff](../advanced/MapSupportFuture.lean) gives the exact criterion for the constructed bit. Two histories agree after every common suffix exactly when they have equal support $S$ and difference in $H(S)$. For a partial table, **table_support_bit** consequently gives equality of **support and table profile**. Supplying only the profile may forget support even at the empty row set.

A separating suffix, when one exists, can be taken with mass at most
$$
(4n+10)(1+\|x\|_1+\|y\|_1).
$$
**bit_finite_horizon_lower** uses this bound to prove the polynomial state lower bound even if the implementation can be redesigned separately for each horizon. The bound is for this constructed query. The general count-query theorem has separate horizon assumptions.

## Independent finite checks

[map_spectrum.py](../checks/map_spectrum.py) implements the bit using an exact table, the two probes, and a search for a short separating suffix. The [recorded test](../evidence/map_spectrum_check.json) covers 83,973 pairs, including 67,820 pairs of different supports, plus 113,453 face tests. It also constructs all degrees for the injective class through five letters. These diagnostics can catch implementation mistakes. The universal conclusions above use Lean proofs.
