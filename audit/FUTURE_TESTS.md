# Theorem 11. Finite future tests and precision

The combined Lean statement is `SSM.FutureTests.Model.theorem_eleven` in [FutureTestsBits.lean](../advanced/FutureTestsBits.lean). It selects **one family of actual experiments** before assuming forgetting or choosing a tolerance, initialization or code. It proves the state and integer-bit bounds for that same family.

## Model and quantifiers

[FutureTests](../advanced/FutureTests.lean) takes $P$ public phases with nonempty compact subsets of $\mathbb R^d$, each with a finite menu of ratios of affine forms with strictly positive denominators. Homogeneous coordinates put the constant 1 first. Edges are externally selected, typed by their source and target phases, and required to carry every source point to a target point. Only their action on the invariant domains matters. An edge alphabet may be infinite. A legal experiment comprises a finite composable path, possibly empty, and an immediate read at its destination.

[FutureTestsRounding](../advanced/FutureTestsRounding.lean) defines one fixed set of $m$ labels shared across all phases. Initialization sees the supplied point. Updates see only the public edge and old label, and readout sees the phase, query and label. Correctness quantifies over every allowed initial point and every experiment. An initial set may be prescribed at each phase. `DenseStart` requires that histories actually reachable at each phase are dense in its domain. `any_start` verifies the special case where every point is an allowed initialization. There is no free clock, supplied read index or finite horizon.

## Selected experiments and contraction

1. The skew cross product of each ratio pulls back linearly when an edge is prepended. `field` is the least phase-indexed family containing the immediate forms and closed under these pullbacks. Restriction to a strict triangle is injective on skew forms, giving dimension at most $\binom{d+1}2$ per phase.
2. [FutureTestsBasis](../advanced/FutureTestsBasis.lean) chooses a basis **after restriction** to pairs of actual domain points. Thin sets and empty menus are allowed. Each selected basis vector comes from a legal experiment. The total count is at most $P\binom{d+1}2$ and equal signature vectors force equal answers to every experiment, independently of forgetting.
3. The finite union of compact immediate denominator images, enlarged by $\{1\}$, gives a positive lower bound and a finite upper bound for every unscaled pulled-back denominator. [FutureTestsOscillation](../advanced/FutureTestsOscillation.lean) uses the operator norms of coordinates in the restricted basis to prove
   $$
   |f(x)-f(y)|\le C\,\operatorname{osc}(f)\,\|F_p(x)-F_p(y)\|_\infty.
   $$
   Oscillation is the sup norm of the continuous difference function on domain pairs. `Forgets` requires convergence to zero of the length-specific supremum, with zero included to handle empty sets. Appending retained reads to a sufficiently long path contracts the signature distance by a factor at most $1/2$. Splitting paths into blocks yields the bound $K\theta^t\|F_p(x)-F_p(y)\|_\infty$ for $0<\theta<1$. No exponential rate is assumed.

## Minimum number of labels

If reachable histories at one phase share a label, every common continuation has identical decoded output. One representative per occupied label covers reachable signatures by closed balls of radius $2\epsilon$. Finite closed unions cover the reachable closure as well. Conversely an internal net of radius $\epsilon(1-\theta)/K$ per phase allows rounding at initialization and after every update. `chronological` inserts roundings one at a time with the remaining suffix exact, including the initial rounding. The resulting geometric bound is uniform over all path lengths.

[FutureTestsNets](../advanced/FutureTestsNets.lean) proves the internal covering numbers are attained and compares any constant change of positive radius by subdividing a normalized closed unit ball. Writing $N(\epsilon)=\max_p\mathcal N(F_p(X_p),\epsilon)$ and $M_*(\epsilon)$ for the least attainable label count, the proof gives positive integers $L,U$ with

$$
N(\epsilon)\le L M_*(\epsilon),\qquad M_*(\epsilon)\le U N(\epsilon)
$$

for every $\epsilon>0$, uniformly over all dense prescribed initializations.

## Full-dimensional polytopes

Assume $P>0$ and that each domain is the convex hull of finitely many points with nonempty ambient interior.

- [FutureTestsJacobian](../advanced/FutureTestsJacobian.lean) uses the ordinary Fréchet derivative of the ambient fractional map and proves that $F_p(y)=F_p(x)$ iff $DF_p(x)(y-x)=0$. The signature is Lipschitz on each compact convex domain. The maximum rank $r$ over actual phase points is attained.
- [FutureTestsCharts](../advanced/FutureTestsCharts.lean) applies Carathéodory's theorem in the range of $DF_p(x)$. Lifting a convex combination of at most $r+1$ projected vertices gives a point of the same fiber. These choices fit a finite family of charts with $r$ weights in $[0,1]$. This supplies the upper bound without selecting vertices of fiber intersections.
- [FutureTestsLower](../advanced/FutureTestsLower.lean) splits the derivative onto its range and uses strict differentiability at a rank-maximizing point to separate nearby pairs in a fixed $r$-dimensional direction space. The maximizing point may lie on the boundary. Translating a small cube to a nearby interior point keeps its pairs inside the strict derivative estimate. This supplies the lower bound without an inverse function theorem.
- [FutureTestsGrid](../advanced/FutureTestsGrid.lean) proves the chart mesh and separated cube grid counts, including $r=0$. Together the estimates yield $0<a\le M_*(\epsilon)\epsilon^r\le b$ for $0<\epsilon\le1$. [FutureTestsBits](../advanced/FutureTestsBits.lean) proves that the least fixed-length bit count equals the integer ceiling logarithm of $M_*$ and differs from $r\log_2(1/\epsilon)$ by a bounded additive constant.

The Lean proof uses classical selection and exact real arithmetic. The [finite rational-data search](FUTURE_TESTS_COMPUTE.md) is proved separately and feeds a second form of the theorem. The Python implementation is outside the formalization. The geometric argument imports Mathlib's `Mathlib.Analysis.Convex.Caratheodory` module.
