# The exact number of rows for all face kernels

[Lean proof](../advanced/FaceMinimal.lean) · [Construction](CONSTRUCTION.md) · [Prior art](PRIOR_ART.md)

Fix any total query $f:\mathbb N^n\to Y$ on a finite insertion alphabet. Write $H_S(f)$ for the rational span of differences of histories supported in $S$ that agree under **every common continuation over the full alphabet**. A competitor is any partial rational table $P$ on those same $n$ letters, interpreted by `readTable`. A blank disables its row when that letter is present. A specified zero keeps that letter in the row domain. The requirement is

$$
\forall S\subseteq [n],\quad H_S(\operatorname{readTable}P)=H_S(f).
$$

The number of rows counts duplicates. There is no restriction on the row order or the choice of coefficients. The empty face, zero rows and $n=0$ are allowed.

## Result

In the dual of $\mathbb Q^S$, put

$$
V_S=H_S(f)^\perp,\qquad
I_S=\sum_{T\supsetneq S}V_T|_S
=\sum_{j\notin S}V_{S\cup\{j\}}|_S,\qquad
d_S=\dim_{\mathbb Q}(V_S/I_S).
$$

Every preserving table needs **at least $d_S$ rows with domain exactly $S$**. A single table realizes equality for every $S$. The minimum total is $\sum_S d_S$ and every minimizer has that same distribution of domains.

## What Lean checks

The following results are in `SSM.FaceMinimal`.

1. `visible` uses the annihilator of the preimage of $H_S$ under the coordinate projection onto $S$. This represents face functionals as ambient functionals that vanish off the face. `supported` and `restrict_le` verify zero extension and compatibility. `covers_suffice` proves both sums defining $I_S$ agree. `need` takes the dimension of the actual quotient.
2. `table_split` invokes [the active-row kernel theorem](../advanced/FaceTests.lean) for arbitrary tables. The tests inherited from larger domains together with the rows of exact domain $S$ span the table's visible space at $S$. `preserves_iff` gives a local check against the original query. For each $S$, add its exact-domain row span to $I_S$ and test equality with $V_S$. Sufficiency uses descending induction on faces.
3. `face_bound` bounds the dimension contributed by these rows by their number. `total_bound` sums over disjoint fibers of the domain map. `complement_basis` chooses a basis of a complement of $I_S$ in $V_S$. `small` encodes its values on coordinate vectors as entries of an actual `FixedMatrix.Table`. `small_domain` and `small_score` check its domains and scores. `small_preserves`, `small_count`, `optimal_iff` and `exact_minimum` establish attainment and the exact minimum.
4. For every preserving table, `online_equiv` preserves feasibility of each fixed rational counter map with finite control. `width_equiv` gives the completion criterion, while `rank_equiv` and `degree_equiv` retain every block rank and the unrestricted exponent. `packed_readout` proves online decoding of $f$ at every word using the table on excess counts together with any sound finite label policy for $f$.

The proof uses classical choice of bases. It does not certify the Python extraction of a basis or its serialized output. Equality of the rational spaces alone need not retain raw answers or all finite distinctions. Minimizing the number of rows while preserving only feasible counter maps is a separate problem. The underlying quotient calculation is standard for poset representations, as discussed in the [priority audit](PRIOR_ART.md).

## An unbounded ratio between the two objectives

[FaceMinimalExample.lean](../advanced/FaceMinimalExample.lean) proves a family extending the three-letter example. Fix $n\ge1$ and a distinguished coordinate $r$. Until every letter has appeared, report the full count vector with one tag. Once all letters have appeared, report $x_r$ with a different tag.

| Required preservation on the original alphabet | Minimum rows | Checked theorem |
|---|---:|---|
| Every rational face kernel | $(n-1)^2+1$ | `space_minimum` |
| Feasibility of every fixed rational counter map | $n$ | `map_minimum` |

Every proper face has zero hidden space because the present answer already reveals the count vector. On the full face the hidden space is $\{v:v_r=0\}$. Adding a common positive vector makes both answers expose the $r$-th count. Conversely, after clearing denominators, any such difference is realized by two strictly positive histories that agree forever on that coordinate.

The full face needs one test. The facet omitting $r$ inherits a zero test, so needs $n-1$ new rows. Each of the other $n-1$ facets inherits one independent test and needs $n-2$ new rows. Smaller faces inherit their entire dual from a proper larger face. Summing gives $1+(n-1)^2$. For three letters, the full face and the three facets contribute $1+2+1+1=5$.

For a feasible map, every kernel vector has $v_r=0$ by the full-face test. It therefore lies on the facet omitting $r$, where the hidden space is zero. Thus feasibility is equivalent to injectivity. The fully specified identity table has exactly the same feasible maps. Conversely, every $m$-row table admits its own $m$-coordinate score map after replacing blanks by zero. Preserving every feasible map forces this map to be injective, hence $m\ge n$.

**Quantifiers.** `both_objectives` exposes both upper and lower bounds. The table for the first objective is chosen once for all faces. The identity table works simultaneously for every width $k$ and every rational map $A:\mathbb Q^n\to\mathbb Q^k$, with the **same $A$ on both sides** of each feasibility comparison. Each side may use its own finite control and decoder. Both lower bounds quantify over all competing partial tables. `five_vs_three` instantiates the two minima at $n=3$ with the third coordinate distinguished. `unbounded_ratio` takes $n=B+3$ to exceed any prescribed natural factor $B$. This separates row counts. It gives no separation of the two tables' minimum fixed counter widths.
