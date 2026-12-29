# Proposition 10 · Snapshot and online costs with two addresses

[Paper v001](../papers/2026-12-28_v001_paper.pdf) · [Lean statement](../advanced/PropTenLimit.lean) · [Numerical instance](../advanced/PropTenExample.lean)

**SSM.Slice.Rate.proposition10** holds for every fixed real $0<\alpha<1$. The argument uses $\delta=2\epsilon>0$ as the precision parameter. With $M=\lceil1/\delta\rceil$ and $M_1=\lceil\alpha/\delta\rceil$, the optimal snapshot cost is $S(\delta)=2MM_1-M_1^2$. Write $N(\delta)$ for the minimum number of reachable labels of a stationary online code.

- If $1/\alpha$ is a natural number, $N(\delta)=S(\delta)$ for every $\delta>0$.
- Otherwise $\liminf_{\delta\downarrow0}N(\delta)/S(\delta)>1$. Lean takes this lower limit in the reals, with an eventual upper bound proved separately.

## Histories and the two minima

[PropTenModel](../advanced/PropTenModel.lean) defines a full overwrite at the selected key and multiplication by $\alpha$ at the other. The two coordinates start at zero. Words record the newest write first. Correctness quantifies over every finite legal word and individual read. **Rate.reachable** and **Rate.realize** show that the union of the two strips contains all reachable points and is attained in two writes. **Rate.online** minimizes over arbitrary state types with finite reachable image. [PropTenFinite](../advanced/PropTenFinite.lean) gives a finite grid code for every precision, proving attainment.

[PropTenBins](../advanced/PropTenBins.lean) counts the union of the two rectangular sets of digit pairs and exhibits the snapshot encoder and decoder. [PropTenSnapshot](../advanced/PropTenSnapshot.lean) packs a single grid into both strips with pitch strictly greater than $\delta$. The lower bound even permits length at readout. [PropTenInteger](../advanced/PropTenInteger.lean) proves the integer case by identifying the full overwrite with the physical recurrence of Theorem 9 and injecting its admissible two-digit states into the snapshot cells.

## Noninteger reciprocal

Write $1/\alpha=k+u$ where $k$ is a positive integer and $0<u<1$. [PropTenLines](../advanced/PropTenLines.lean) obtains the four inequalities of the paper for some natural $Q,T$ for every correct machine with $N$ reachable labels.

$$
1\le Q\delta,\qquad \alpha\le T\delta,\qquad
\alpha Q+(1-\alpha)T\le N\delta,\qquad
1\le\delta\bigl(uQ+k(1-u)T\bigr).
$$

The formal proof uses the two readout intervals of radius $\delta/2$ at each reachable label. Minimize line counts over heights in $(0,\alpha)$ and $(\alpha,1)$. [PropTenMeasure](../advanced/PropTenMeasure.lean) integrates those counts by splitting at the finitely many interval endpoints and summing clipped lengths. A single overwrite at the higher height sends each source label to a target label meeting that line. For every actual low-line point $(x,y)$ its updated first coordinate is $\alpha x$, so $x$ belongs to the source readout interval and to the rescaled target interval. This avoids any assumption that every point of a readout box is attainable or transported into its successor box.

[PropTenGrouping](../advanced/PropTenGrouping.lean) covers the unit interval by retaining the source intervals of groups with $n\le k$ sources and the rescaled target interval of groups with $n>k$ sources. The length charged per target is at most $\delta\min(n,k+u)\le\delta(un+k(1-u))$. [PropTenBound](../advanced/PropTenBound.lean) deduces the pointwise bound

$$
N(\delta)\delta^2\ge 2\alpha-\alpha^2+
\alpha u(1-u)\min\left(\frac{\alpha}{u},\frac{1-\alpha}{k(1-u)}\right).
$$

[PropTenLimit](../advanced/PropTenLimit.lean) proves $S(\delta)\delta^2\to2\alpha-\alpha^2$, bounds the scaled online cost above with the auxiliary finite code, and proves the strict lower limit. For $\alpha=2/3$ and $\epsilon=1/6$, **SSM.Slice.eight_nine** gives a snapshot optimum of eight and an online lower bound of nine. Exact online optimality at nine remains unspecified.
