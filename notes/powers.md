# A trichotomy for strict powers of incomplete score tables

Let $M$ be a fixed finite rational matrix with independently unspecified cells. Let $c_n$ be the minimum rational completion rank of $M^{\otimes_s n}$, where the entry of a product is prescribed exactly when **every** factor is prescribed. For profiles this is the fixed-counter cost of the product menu. [The realization lemma](fixed.md) also realizes these invariants for optimization by adding actions and events to the product table. That lemma need not commute with taking products.

Let

$$
\gamma(M)=\lim_{n\to\infty} c_n^{1/n}.
$$

The limit exists by submultiplicativity. Exclude the trivial case where every prescribed entry is zero, which has $c_n=0$. The adaptive exponent for the same table is $q(M)^n$, with $q$ the maximum rank on a fully specified rectangle.

## 1. Statement and dependence on prior work

Draw a bipartite graph with row and column vertices. Its edges are precisely the specified entries, **including specified zeros**. The two matchings around a simple cycle have alternating edges. Call a cycle balanced when the products of its labels on the two matchings are equal.

|Condition|Consequence for every positive $n$|
|---|---|
|An unbalanced cycle of length $2k$ exists|$c_n\ge(k/(k-1))^n$|
|Every cycle is balanced, but some specified zero has a nonzero prescription in both its row and its column|$n+1\le c_n\le nh+1$ for a computable $h\ge1$|
|Every cycle is balanced and no such zero exists|$c_n=1$|

Since $c_n\le c_1^n$, this is a constant, linear or exponential classification. In particular there is no intermediate subexponential growth here. The conditions and certificates can be obtained in polynomial time on the original matrix.

**Attribution.** The cycle and zero conditions are classical. [Hadwin, Harrison and Ward, *Rank-One Completions of Partial Matrices and Completely Rank-Nonincreasing Linear Functionals*](https://doi.org/10.2307/4098253) characterize exact rank-one completion in Theorem 5 and partial limits in Theorem 8. Their Lemma 11 uses the singular cycle test underlying Section 2. We apply those structural facts to growth under strict powers, construct finite exact rational factorizations and obtain matching rates on specific families. We do not claim the cycle test as new.

## 2. A rank witness amplifies

Let $B$ be any nonzero rational test matrix supported on the prescribed cells. Write $M\circ B$ for the entrywise product, taken as zero on blanks. If $X$ is any completion of the strict power, then

$$
X\circ B^{\otimes n}=(M\circ B)^{\otimes n}.
$$

The ordinary rank of a Hadamard product is at most the product of ranks, by expanding both factors into rank-one sums. Ordinary Kronecker ranks multiply. Hence

$$
c_n\ \ge\ \left(\frac{\mathrm{rank}(M\circ B)}{\mathrm{rank}(B)}\right)^n.
$$

On a cycle of length $2k$ take $+1$ on one matching, $-1$ on the other, zero elsewhere. Restricted to the $k$ rows and columns this is identity minus a cyclic permutation, of rank $k-1$. After entrywise multiplication the determinant is the difference of the two matching products, up to sign. A failed cycle test therefore gives rank $k$. The strict power argument never fixes values at blanks.

## 3. Constructing the low-growth certificate

Call a vertex active if it touches a prescribed nonzero. Ignore other vertices while constructing weights. In each component of the graph of nonzero entries use a spanning tree to assign nonzero rational weights $a_i$ to row vertices and $b_j$ to column vertices such that $M_{ij}=a_i b_j$ along the tree. Fix one weight to one. Check every remaining nonzero edge. A failure gives an unbalanced cycle along the tree path and that edge.

Each prescribed zero between active vertices now contributes an arc from the component of its row to the component of its column. A directed cycle, including a loop, gives an unbalanced cycle in the original graph. At each visited component join the incoming column to the outgoing row by the nonzero tree path. The path has odd length, so all zero edges belong to the same alternating matching. The other product is nonzero. A simple directed cycle visits distinct components and gives a simple bipartite witness.

If no cycle is found, assign to each component the length of a longest directed path from it to a sink. Put $h$ equal to the maximum length. Give row $i$ the level $u_i$ of its component and column $j$ the level $v_j$ of its component. Set weights and levels of inactive vertices to zero. For any prescription between active vertices,

$$
u_i\ge v_j,\qquad
M_{ij}=a_i b_j\,\mathbf 1_{u_i=v_j}.
$$

Thus at a prescribed product cell either an inactive vertex makes the whole product zero, or each level difference is nonnegative. Their sum vanishes exactly when all vanish. For row tuple $I$ and column tuple $J$ complete by

$$
X_{I,J}=\left(\prod_{t=1}^{n}a_{I_t}\right)\left(\prod_{t=1}^{n}b_{J_t}\right)
\mathbf 1_{\sum_t u_{I_t}=\sum_t v_{J_t}}.
$$

Factor through one coordinate per level sum in $\{0,\ldots,nh\}$. This gives rank at most $nh+1$. When $h=0$ it is rank one.

If $h>0$, choose an active zero and two nonzeros witnessing its active endpoints. Reordering those two rows and columns gives a two-by-two pattern with two nonzero diagonal entries and zero below. Its upper-right cell must be blank since otherwise this four-cycle is unbalanced. The $n$-th power contains a triangular minor of size $n+1$ by taking the monotone path from all first indices to all second indices. This proves the linear lower bound. The [nested example](chains.md) attains the upper bound for every $h$.

The algorithm uses tree propagation, a directed acyclicity check and longest paths in a directed acyclic graph. Propagated rationals use products and quotients along simple paths, with polynomial bit length. The graph tests thus produce certificates without enumerating all cycles or computing any large power. [Levels.lean](../lean/Levels.lean) verifies the scalar product identity, inactive entries, the level range and the no-cancellation step used for nested domains. See its [axiom reports](../evidence/Levels-check.txt).

There is a sharper bound if every active zero has level drop at most $g<h$. Replace each active prescribed zero by $a_i b_j z^{u_i-v_j}$. At nonzero rational $z$ the prescribed table has a rank-one completion using row weights $a_i z^{u_i}$ and column weights $b_j z^{-v_j}$. Inactive rows or columns stay zero. Interpolating the prescribed product cells at zero from $ng+1$ values gives $c_n\le ng+1$. For example a diagonal of ones with zeros only on the first subdiagonal and blanks everywhere else has $c_n=n+1$ for every matrix size at least two.

## 4. Matching exponential rates

Consider the table with only a cycle of length $2k$ prescribed, with unequal matching products. For $k\ge3$ it has no fully prescribed two-by-two submatrix. Consequently $q=1$ even while the following exact rate holds.

$$
\gamma(M)=\frac{k}{k-1}.
$$

The lower bound is Section 2. Deleting any one row breaks the cycle. All resulting restrictions have linear or constant growth by Section 3. To cover row tuples of the $n$-th power, independently omit one uniformly chosen row at each coordinate. Every tuple survives with probability $((k-1)/k)^n$. Taking

$$
\left\lceil(n\ln k+1)\left(\frac{k}{k-1}\right)^n\right\rceil
$$

such products makes the expected number of uncovered tuples less than one. A cover exists. In each box the level construction applies to the possibly different factors using one total level sum, with rank at most $nh_{\max}+1$. Assign each row tuple to its first covering box, zero the other rows of the box's completion and sum the resulting matrices. This costs a polynomial factor over the lower bound. When all prescribed entries are nonzero, the row-deleted restrictions have rank-one completions and the extra level factor disappears.

More generally let $\tau$ be the minimum total nonnegative weight of a fractional cover of the rows by subsets inducing only balanced cycles. Every row must receive weight at least one. Sampling a subset with probability proportional to its weight at each factor proves $\gamma(M)\le\tau$ by the same argument. The analogous column bound holds. This extends the exact rate to graphs with one unbalanced cycle and only balanced cycles elsewhere when deleting any one of the offending cycle's rows removes all unbalanced cycles.

**Small counterexample to a global collapse.** Take

$$
M=\begin{pmatrix}1& * & 2\\1&1&*\\ *&1&1\end{pmatrix}.
$$

Every fully specified rectangle has rank at most one. Its alternating products are one and two. Thus the adaptive exponent stays one for every strict power, while the fixed cost has exponential rate $3/2$. Each batch is a profile of the separately specified product process.

The [block-certificate construction](amplify.md) recovers the nonzero cycle rate from fractional minimal rank, sharpens the finite upper bounds and extends it to zero labels by interpolation. That note also gives a graph with adaptive rate four and fixed rate $9/2$.

## 5. Strict powers of a pentagon and other graphs

Let $F$ be the graph of prescribed off-diagonal zeros in a table with diagonal ones and blanks elsewhere. In the notation of [Products](products.md) this is $P(\bar F)$. Its $q$ is the clique number of $F$. Strict powers put zeros precisely on edges of strong powers of $F$, with ones on the diagonal.

Order the vertices, numbered from zero, and give them integer labels so adjacent vertices have different labels. Suppose the earlier neighbors of each vertex have at most $r-1$ distinct labels. For vertex $i$ take the row of powers $v_i=(1,x_i,\ldots,x_i^{r-1})$ of its label. For vertex $j$ choose a polynomial of degree at most $r-1$ vanishing at the earlier neighbors' labels and normalized to one at $x_j$. Let $w_j$ be its coefficient vector. Then $v_i w_j=0$ for every edge with $i<j$ and $v_j w_j=1$.

Scale the row by $z^i$ and the column by $z^{-j}$. On specified cells the result is a polynomial of degree at most $m-1$ for a graph of size $m$, and its constant coefficient is exactly the prescription. Interpolation on the $n$-th power gives

$$
c_n\le (n(m-1)+1)r^n.
$$

For every cycle on $m\ge4$ vertices in cyclic order give vertices zero and $m-2$ the same label and all others different labels. Only the last vertex has two earlier neighbors and their labels agree. Thus $\gamma=q=2$, in particular for the pentagon. For the shift graph on pairs $(i,j)$ with $0\le i<j<m$ and edges $(i,j),(j,k)$ use lexicographic order and label $(i,j)$ by $j$. All earlier neighbors have label $i$. Again $\gamma=q=2$ for $m\ge3$.

## 6. Checks

[The certificate generator](../checks/powers.py) uses the graph algorithm. [The independent check](../checks/power_check.py) enumerates actual simple cycles and computes their two products. It tests all 19,683 three-by-three tables over blank, zero and one, plus 450 seeded four-by-four tables with signs and fractions. The first sweep has 512 zero cases, 8,473 constant, 2,862 linear and 7,836 exponential. The [record](../evidence/power_check.json) also includes 33,062 prescriptions of mixed low-growth examples and explicit rank witnesses and covers for small cycle powers. Greedy cover sizes in these tests are upper bounds, not assertions of optimality.

The pentagon test in the same run verifies a two-dimensional construction using levels $(0,0,1,2,1)$ instead of five distinct levels. It checks every prescribed position through power three. [The block audit](../checks/amplify_check.py) checks the ordered construction above for 38 cycles and 11 shift graphs.

## 7. A sharper binary-subcube reference

For $k=3$ the row boxes used in Section 4 are exactly the binary subcubes of the ternary cube. [Kuang and Wang, Theorem 1.2](https://arxiv.org/pdf/2608.13252#page=2) give a cover of size at most $2(3/2)^n-1$, improving the simple probabilistic count. For general $k$ these covers are the skirting sets of [Adriaensen, Ihringer, Martin and Villagrán](https://arxiv.org/abs/2602.01080). Covering by Cartesian products of row deletions is only one possible factorization. The [block transfer](amplify.md) can mix coordinates linearly.
