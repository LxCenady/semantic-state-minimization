# Exact row budgets for capped count queries

[Main theorem](../advanced/MapCapped.lean) · [Rigidity](../advanced/MapCappedRigid.lean) · [Map criterion](../advanced/MapCore.lean) · [Face budget](../advanced/FaceAntichain.lean)

## Result

The insertion stream has $n$ letters. The query $f_k$ returns the whole
count vector while its support has size at most $k$, then returns a
single absent answer. Consider partial rational tables on the same
alphabet. A row is active when its specified domain contains the current
support. Zeros count as specified entries. A blank deactivates a row
as soon as its letter occurs.

**SSM.MapCapped.separation** gives two exact minima for $1\le k<n$.

| Required preservation | Minimum number of rows |
|---|---:|
| Every admissible fixed rational counter map | $\binom{n}{k}$ |
| Every face kernel $H_S$ | $k\binom{n}{k}$ |

**Same** quantifies over every counter width and every rational linear
map of that width. The very same map must work online for the query
if and only if it works online for the table. Existence of finite control
and readout is tested separately on the two sides. This compares entire
families of admissible maps. It imposes neither equality of the two
readouts nor a common auxiliary controller. The cost here is **table
rows**. The statements concern fixed linear summaries of count queries
and make no claim about the optimal number of general streaming states.

**all_thresholds** and **all_faces** cover every $n,k\ge 0$. Both
budgets are zero at $k=0$ and equal to $n$ for $k\ge n$. This includes
the empty alphabet. **strict_gap** proves that for $1<k<n$ no table at
the smaller minimum can preserve every face kernel. The ratio of the
minima in the interior is exactly $k$.

## Why one row is necessary on each k-set

[MapCappedLower](../advanced/MapCappedLower.lean) uses the kernel-line
criterion of **MapCore**. The good directions of $f_k$ are exactly zero
and the rational vectors whose support size exceeds $k$. A table has
the same admissible maps exactly when it has those same good directions.

For any domain larger than $k$, its indicator vector is good. The support
pruning process fixes this domain, and its hidden space is the whole
coordinate subspace on that domain. Consequently every table row of
that domain must vanish there. For a $k$-set $S$, its indicator is a
nonzero forbidden direction. Some active row must reject it. A larger
row domain cannot do so, and the only remaining possibility is $S$
itself. These witnesses for distinct $S$ are distinct rows.

For $k\ge n$, stacking the zero-filled row functionals gives an injective
linear map, because any vector killed by every row is good. This yields
the lower bound $n$. The all-face construction supplies the boundary
upper bounds.

## A selector using one small cycle

[MapCappedCover](../advanced/MapCappedCover.lean) chooses a coordinate
$p(S)\in S$ for every $k$-set. The required condition **Hits** says
that each nonempty $T$ of size at most $k$ lies in some $S$ for which
$p(S)\in T$.

1. Fix $k+1$ letters $U$ in cyclic order. For each $S=U\setminus\{x\}$,
   select the successor of $x$ on this cycle.
2. For every other $S$, select any letter of $S\setminus U$.
3. If $T\subseteq U$ is nonempty and proper, the cycle has an edge from
   outside $T$ into $T$. Delete its source from $U$. If $T$ contains
   a letter outside $U$, extend $T$ to a $k$-set using only letters
   from $U$. Every outside letter of that extension already belongs to
   $T$.

[MapCappedDesign](../advanced/MapCappedDesign.lean) puts one nonzero
coefficient at $p(S)$, specified zeros at the other letters of $S$, and
blanks elsewhere. The hit property rejects every forbidden support.
Larger supports have no active row. All nonzero coefficients may be one.

## Every optimal table has this form

**optimal_iff** in [MapCappedRigid](../advanced/MapCappedRigid.lean)
classifies all minimizers for $1\le k<n$. Up to row permutation and
nonzero rational rescaling, they are exactly the tables of selectors
satisfying **Hits**. The construction above gives one such selector.

At equality, the injection from $k$-sets to rows is a bijection. On a
$k$-set $S$ its unique active row must have a kernel containing no vector
of full support $S$. Over the rationals, if every coordinate were nonzero
on some kernel vector, a linear combination could make them all nonzero
at once. **MapCore.stable_iff** formalizes this step. Some coordinate
$i\in S$ therefore vanishes throughout the kernel. The row functional
is a nonzero scalar multiple of coordinate $i$ on $S$. Testing individual
basis vectors identifies every specified entry. Applying the forbidden
direction test to the indicator of each smaller nonempty support forces
the hit condition.

## Verification

The five modules were checked with Lean 4.19.0. Importing **MapCapped**
and inspecting all 40 named declarations, including 32 theorems, found
only the standard axioms **propext**, **Classical.choice** and
**Quot.sound**. The construction uses finite choices and provides
mathematical witnesses. No enumeration of sample instances is needed.
