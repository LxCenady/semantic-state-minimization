# Which fixed counters can be reused?

[Count-query model](SEMANTIC_RANK.md) · [Main criterion](../advanced/MapCore.lean) · [One-bit representation](MAP_BINARY.md) · [Prior work](PRIOR_ART.md) · [Exact comparison](../checks/map_core.py)

Consider two insertion-count queries $f,g$ on the same $n$ letters. Ask whether **every** fixed rational counter map that supports $f$ with finite control also supports $g$. Width, coefficients and letter names are held fixed. The finite control and output rule can be chosen afresh. This asks about valid implementations across all lengths. It does not imply that the state of a running $f$ implementation can be migrated to $g$ without revisiting its past.

## A line tests an entire class of maps

For $S\subseteq[n]$, let $H_f(S)$ be the rational span of differences of count histories supported on $S$ that agree after **every** common extension. The extension may use letters outside $S$. Write $v$ as good for $f$ when $v\in H_f(\operatorname{supp}v)$. By the [online criterion](../advanced/OnlineCriterion.lean), a map $A$ is admissible exactly when every vector of its kernel is good. This uses rational linear algebra and auxiliary finite control.

Every rational line is the kernel of a square rational map. Testing such maps shows that the implication for all widths is equivalent to inclusion of the sets of good directions. The zero direction is always good. A single nonzero line witnesses failure. See **online_good**, **line_test**, **transfers_iff** and **square_suffices** in [MapCore](../advanced/MapCore.lean).

## Eliminate coordinates that can never participate

For an input face $S$, delete coordinates that vanish on every vector of $H_f(S)$ and repeat on the smaller face. There are at most $n$ strict decreases. The resulting $C_f(S)$ is the greatest stable subset of $S$. Define
$$
K_f(S)=H_f(C_f(S)).
$$
**span_good** identifies this with the span of all good directions supported in $S$. One inclusion uses stability of the exact support of a good vector. For the other, the space on a stable face contains vectors nonzero in every coordinate of that face. Such vectors span the space over the rationals. The empty face has zero space.

It follows that $f$ transfers to $g$ exactly when $K_f(S)\subseteq K_g(S)$ on all faces. Equality of $K$ characterizes equality of all admissible counter maps. Equality of the original $H$ is stronger. See [the canonical family](../advanced/MapEnvelope.lean) and [examples with an exponential row gap](FACE_EXPONENTIAL.md).

## Comparing explicit partial tables

A row $i$ has a specified domain $D_i$ and linear score $L_i$. It is disabled by any occurrence outside its domain. Zero is a specified coefficient. For a target table $P$, **transfers_table** gives the test
$$
\forall i,\qquad L_i(K_f(D_i))=0 .
$$
For a source table too, compute $H_f(S)$ by restricting the rows whose domains cover $S$ and taking their kernel on $S$. Cache repeated target domains. For $a$ source rows, $b$ target rows and $d$ distinct target domains, this needs at most $d(n+1)$ kernel computations on matrices of at most $a$ by $n$, plus the row tests. With dense elimination, a coarse arithmetic bound is $O(d(n+1)^2(a+n+1)^2+b(n+1)^2)$ rational operations. Each elimination starts from a submatrix of the input. The statement counts ordinary arithmetic operations, with no formal bit-runtime proof for the Python implementation.

If a test fails, combine basis vectors of the final kernel to keep every active coordinate and the offending linear form nonzero. Each addition excludes at most $n+1$ scalar choices. For a nonzero coordinate $v_p$, the square map $A x=v_p x-x_p v$ has kernel $\mathbb Qv$. The witness identifies the row, direction and separating matrix. [failure](../advanced/MapCore.lean) proves the existence equivalence. The implementation uses exact rational elimination. Its deletion pass produces an inclusion-minimal subset of the supplied rows in the chosen order. Global row minimization is a separate question.

Try a two-letter example from the repository root.

~~~sh
python3 -B - <<'PY'
import sys
sys.path.insert(0, "checks")
from map_core import compare
a = [[1, 0], [None, 1]]
b = [[1, 0], [0, 1]]
print(compare(2, a, b)["transfers"])
print(compare(2, a, b, faces=True)["transfers"])
PY
~~~

Both queries require an injective map. In the first query the second row is disabled once letter 1 appears. On the full face, coordinate 2 is then hidden. However its direction has support only on letter 2, where the second row is active. This gives **True** for transfer and **False** for pointwise inclusion of $H$. The distinction is visible even at two letters.

## Exactly which adaptive exponents remain possible?

A regular family $H$ is monotone under face inclusion and supported on its face. [MapFamilies](../advanced/MapFamilies.lean) realizes every regular family by a query. For such a query the adaptive exponent is the largest cardinality of a face with zero hidden space.

Fix the class of admissible maps of $f$. Every other query in this class must agree with $H_f$ on stable faces. On each unstable face $T$, choose a coordinate in $T\setminus C_f(T)$ and require that coordinate to vanish. For each choice $p$, form $U_p(S)$ from vectors supported on $S$ obeying all requirements on **supersets** $T\supseteq S$. At a stable superset the requirement is membership in $H_f(T)$. At an unstable one it is the chosen zero coordinate. [exact_families](../advanced/MapPins.lean) proves that the possible families are precisely the regular ones with
$$
K_f\ \subseteq\ H\ \subseteq\ U_p
\quad\text{for some valid }p .
$$

For a family $H$ let $d(H)=\max\{|S|:H(S)=0\}$. The lowest possible exponent is $\min_p d(U_p)$ and the highest is $d(K_f)$. Every intermediate integer $k$ is achieved by using $K_f$ on faces of size at most $k$ and a minimizing $U_p$ on larger faces. For $k$ below the maximum, any $k$-subset of a maximizing face has zero space. Monotonicity is preserved at the join. [interval and table_interval](../advanced/MapSpectrum.lean) prove the exact interval for queries and partial tables. The [Boolean version](MAP_BINARY.md) uses the original letters.

The [reference search](../checks/map_spectrum.py) branches over choices on unstable faces. It can take exponential space in the alphabet size and examine up to $n^{2^n}$ assignments for positive $n$. The polynomial comparison above solves a different decision problem.

## Checks

[The comparison suite](../evidence/map_check.json) records 2,489 ordered pairs, 1,125 successful transfers, 1,364 negative certificates and 40 cases where the stronger face implication fails despite transfer. [The spectrum suite](../evidence/map_spectrum_check.json) checks 269 small tables, compares against complete enumeration of 558 choices, and verifies both transfer directions on 326 interpolated outputs. These are finite tests, separate from the universal Lean statements. See also [the sharp face budget](FACE_ANTICHAIN.md) and [the capped family](MAP_CAPPED.md).
