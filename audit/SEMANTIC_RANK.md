# From future equivalence to two exact state exponents

[FDST F2 preprint](../papers/fdst/2026-12-31_v003/F2-Semantic-Rank.pdf) · [Statement-by-statement coverage](../papers/fdst/2026-12-31_v003/COVERAGE.md)

[Reproduce the Lean tree](RUN.md) · [v001 coverage](PAPER_COVERAGE.md) · [Declaration graph](generated/dependency_tree.json)

This extension starts with a query. The partial matrix from Theorem 12 becomes an intermediate representation. These results extend the scope of v001 and are separate from the manuscript audit. See the [constructive results](CONSTRUCTION.md) for subsequent synthesis algorithms, sharp controller parameters and limits.

## Model and result

Fix a finite alphabet of size $n$ and any total function $f:\mathbb N^n\to Y$. A word inserts one event at a time. The required answer is $f$ of its count vector, even if the implementation remembers order. Write $R_D(N)$ for the number of distinct full states a deterministic machine $D$ reaches across **all words of length at most** $N$. The readout has no free clock. State includes finite control. The main bounds require one implementation correct at all lengths.

| Machine | Optimal growth of $R_D(N)$ | Meaning of the exponent |
|---|---|---|
| Arbitrary deterministic online state | $\Theta_f((N+1)^q)$ | Largest size of a subalphabet on which every two distinct count vectors can be distinguished by a common extension |
| Fixed additive rational counters and finite control | $\Theta_f((N+1)^c)$ | Least rational completion rank of the compiled partial matrix, also the least valid fixed width |

For each row the lower bound holds for **every** valid implementation and the upper bound holds for **one** implementation at every $N$. Each exponent is a nonnegative integer. The subalphabet restricts prefixes only. The distinguishing suffix can use the entire alphabet. Two different pairs may need different suffixes.

For a fixed matrix $A$, a letter $i$ adds $Ae_i$ to the counters. Finite control may inspect the old counters during its transition. Both models allow arbitrary readout. The fixed model includes redundant counter rows. The adaptive upper bound uses exactly $q$ rational registers with affine updates chosen by finite control and the next letter. Its optimality concerns reachable states. Counting unbounded-precision registers alone would give a different problem.

The [Boolean converse](BOOLEAN.md) turns the table into a single bit on a larger alphabet. Both costs survive, including the feasible fixed matrices under restriction and extension. With one extra support selector the bit also preserves the entire future equivalence of the table on original prefixes. This last property applies to the table and may fail for the original query.

## What the compiler preserves

Let $x\sim_f y$ mean $f(x+z)=f(y+z)$ for every $z\in\mathbb N^n$. For each set $S$ of event types define

$$
H_S=\operatorname{span}_{\mathbb Q}\{x-y\mid
  \operatorname{supp}(x),\operatorname{supp}(y)\subseteq S,\ x\sim_f y\}.
$$

Write $\mathbb Q^S$ for vectors zero outside $S$. A fixed matrix $A$ works with some finite controller exactly when

$$
\forall S,\qquad \ker A\cap\mathbb Q^S\subseteq H_S.
$$

Choose a rational linear map into $\mathbb Q^n$ with kernel $H_S$ for each $S$. Put its $n$ rows in the table, specifying entries in $S$ and leaving other columns blank. The resulting table $P_f$ has $n2^n$ rows and $n$ columns. A row answers with its linear score when every event seen so far has a specified entry, and returns an absent value otherwise.

**Every rational map survives the translation.** For every width and every $A$, the original query has a correct fixed implementation with $A$ iff the table query has one with the very same $A$. Controllers and decoders can differ. Table scores alone need not reconstruct $f$. For example, parity has a full hidden space on its one-letter face and still needs a residue bit.

## Lean proof map

All names in this section are in `SSM.Semantic`. The common path begins with the future relation.

1. [Semantic](../advanced/Semantic.lean) and [Stability](../advanced/Stability.lean) prove `clear_move` and `uniform`. A positive multiple of a rational hidden vector is a genuine difference of equivalent histories. Minimal nonzero pairs in the product order form a finite set. Repeating and adding moves reuses the same buffer. This gives one threshold $B$ and one modulus $M>0$ for all faces.
2. [FiniteLabels](../advanced/FiniteLabels.lean) and [OnlineCriterion](../advanced/OnlineCriterion.lean) prove `policy_exists` and `uniform_criterion`. Keep $(\min(x_i,B), x_i\bmod M)$ for every coordinate. The resulting automaton works for every admissible $A$ with a suitable decoder. For necessity, interpolate between histories with equal counters. With $s$ control states, $s+1$ such words force a collision. A common future then witnesses the hidden direction.
3. [SemanticTable](../advanced/SemanticTable.lean) proves `compile_hidden`, `preserves_every_map` and `width_iff_completion`. Padding both histories on a face aligns exact supports without changing their difference. This recovers the whole family $H_S$ from the table.
4. [FixedTransfer](../advanced/FixedTransfer.lean) proves `rank_necessary`, `fixed_lower` and `fixed_attained`. Rank necessity uses the table controller. State growth is counted on the actual original machine. The uniform inequality is $(N+1)^c\le (n+1)^n R_D(N)$.
5. [AdaptiveTransfer](../advanced/AdaptiveTransfer.lean) proves `all_length_lower` and `adaptive_compiler`. The lower bound maps state together with support to a table profile. The upper bound keeps finite labels and a profile of the excess counts $(x_i-B)_+$. The lower inequality is $(N+1)^q\le (q+1)^q 2^n R_D(N)$.
6. [Distinguished](../advanced/Distinguished.lean) proves `intrinsic_degree`. The maximum fully specified rectangle rank of $P_f$ equals the subalphabet invariant in the first row. A basis of actual columns yields a witnessing subalphabet.
7. [AffineRegisters](../advanced/AffineRegisters.lean) proves `affine_realization`. The set of coordinates reaching $B$ only grows. When this set expands, the new projection factors through the old one on the old support. When the set is unchanged, the update is a translation.

## Bounded horizons

A machine chosen separately for each horizon may collapse prefixes whose only distinguishing suffix would arrive too late. [ShortSuffix](../advanced/ShortSuffix.lean) proves `short_suffix` and `finite_horizon_lower` under an explicit hypothesis. The triple relation $f(x+z)\ne f(y+z)$ must be a finite union of translates of finitely generated additive monoids. Discarding generators that change only the suffix gives a witness of length at most $K(1+\|x\|_1+\|y\|_1)$. The lower bound on unrestricted states then holds with a constant chosen before the horizon and the machine. The all-length fixed-width theorem keeps its original quantifiers.

## A one-bit query with an unbounded gap

At each of $m>0$ priorities, events have a positive or negative sign. Return true exactly when the highest occupied priority has strictly more positive events. Empty input and ties return false.

[Priority.separation](../advanced/Priority.lean) proves $q=1$ and $c=m$ for every such $m$. An intuitive implementation keeps the highest occupied priority and its signed margin, resetting on a higher event. The fixed lower bound restricts the map to positive events. The last nonzero level of any kernel vector on these events contradicts the margin test. Keeping every level's margin achieves the fixed width.

[PriorityBounds](../advanced/PriorityBounds.lean) proves `SSM.Priority.fixed_state_lower`, `cut_lower` and `horizon_lower` directly for this query. At a cut of length $t$, give the decoder the entire suffix of length $t$. A prefix with $a$ positives followed by a suffix with $t-b$ positives at one level wins exactly when $a>b$. This forces at least $t+1$ distinct codes even when length is public, and at least $\lfloor H/2\rfloor+1$ states for a machine correct through horizon $H$. This proof uses no semilinearity assumption.

## Scope

These are semantic existence and state-count theorems. The proofs use classical choice for bases, splittings, policies and decoders. They supply no algorithm for extracting those data from arbitrary program text, no complexity bound for such extraction, and no verified translation of Presburger syntax into semilinear sets. They address exact insertion counts with a finite alphabet. Randomization, deletions, approximate answers and order-dependent target functions require separate arguments.
