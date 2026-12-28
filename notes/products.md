# Extracting and generating identities from a partial matrix

[The stream theorem](memory.md) and [fixed counters](fixed.md) attach two numbers to a rational partial matrix $M$. The largest rank of a rectangle containing no blanks is $q(M)$. The least rank of a rational completion is $c(M)$. Every such pair occurs as the adaptive memory exponent and the fixed counter cost of an event menu.

The useful question from tensor complexity is what happens under composition. It forces us to decide what a blank means. In particular, is the product of zero and a blank known? Two reasonable answers give different theorems, including different exponents on the same example.

## 1. One use

Write $A\to B$ when there exist fixed rational matrices $L,R$ such that for **every** completion $X$ of $A$, the matrix $LXR$ agrees with all prescriptions of $B$. No relation is imposed across blank cells. This is a transitive preorder.

$$
q(M)=\max\{k:M\to I_k\},\qquad c(M)=\min\{k:I_k\to M\}.
$$

For the second identity use ordinary rank factorization. For the first, a fully specified nonsingular minor can be selected and inverted. Conversely, if $LXR=I_k$ for all completions, changing one blank $X_{ij}$ shows that the outer product of column $i$ of $L$ and row $j$ of $R$ is zero. The active rows and columns therefore select a fully specified rectangle. Its rank is at least $k$. This is a rank and subrank interpretation in the sense of local linear restrictions. No tensor geometry theorem is required for the identities.

For block sums with specified zeros off the diagonal, both invariants add. For sums leaving the two off-diagonal blocks entirely blank, both take the maximum. In the latter case any fully specified rectangle belongs to one block, and two rank factorizations can share a common middle space of the larger dimension.

## 2. Two products

Each row and each column of a product is a pair of indices. Define the product entries by the following rules.

|Factor entries|Strict product $A\otimes_s B$|Absorbing product $A\otimes_0 B$|
|---|---|---|
|Two numbers|Their product|Their product|
|One zero and one blank|Blank|Zero|
|Every other pair involving a blank|Blank|Blank|

In both cases all blanks of the resulting table vary independently. Neither product means running two unrelated streams and reporting two outputs. The product defines a new table on pairs of events and pairs of actions. In the profile model a blank means infeasibility. The strict rule requires both component actions to accept the event. The absorbing rule additionally allows a specified zero to suppress the missing component. It needs that extra semantic assumption.

For either product the tensor of two completions is one possible completion. Thus $c$ is submultiplicative. Taking products of fully specified rectangles proves supermultiplicativity of $q$. Both exponential rates under repeated powers exist by subadditivity or superadditivity of their logarithms for nonzero instances.

**Strict product.** Here $q(A\otimes_s B)=q(A)q(B)$. Project the rows and columns of any known rectangle onto each factor. Both projections are fully specified rectangles. The original is a submatrix of their ordinary Kronecker product, which has the product of their ranks. Universal linear restrictions commute with this product in the sense that the product of two valid restrictions is valid. For a required entry, each factor uses only known cells, by the same one-blank perturbation argument as in Section 1.

There is a qualification about algebraic structure. The strict product distributes over the block sum with **blank** off-diagonal entries. It can fail to distribute up to mutual restriction over the sum with **zero** off-diagonal entries. To see this, let $T$ have two diagonal ones, zero below and a blank above. Compare $I_2\otimes_s T$ with two copies of $T$ in a block sum with zero cross entries. After reordering, every completion of either is triangular with diagonal ones. The first has four independent blanks, the second two. A restriction from the first to the second would require invertible square maps to preserve full rank. These cannot send a four-dimensional affine family into a two-dimensional one.

**Absorbing product.** This product distributes over zero-padded block sum. Its fully specified rectangles can be richer than products of fully specified rectangles. Even the one-use restriction order need not be preserved under products, as Section 4 shows. Consequently neither choice of conventions justifies applying a spectral duality theorem to the entire class without additional work.

## 3. A five-cycle and two asymptotic rates

For a graph $G$, write $P(G)$ for the matrix with ones on the diagonal, blanks on edges, and zeros on other off-diagonal pairs. Then

$$
q(P(G))=\alpha(G),\qquad c(P(G))=\mathcal H_{\mathbb Q}(G),
$$

where $\alpha$ is the independence number and $\mathcal H$ is the ordinary Haemers bound. For the first identity a rectangle has rank equal to the number of diagonal positions it contains. Their indices are independent. The second is the fitting-matrix definition with diagonal scaled to one. This convention uses graph edges for free positions.

Under the absorbing rule $P(G)\otimes_0 P(H)=P(G\boxtimes H)$ for the strong graph product. The repeated adaptive exponent, taking the root of the exponent for a product menu, is therefore exactly the **Shannon capacity** of $G$. [Zuiddam, Theorem 1.1](https://arxiv.org/pdf/1807.00169#page=2) gives a spectral characterization on the graph semiring. The graph result is inherited. The stream interpretation comes from the partial matrix theorem.

Take the cycle on five vertices, numbered modulo five.

|Table|Adaptive exponent $q$|Fixed rational width $c$|
|---|---:|---:|
|One copy|2|3|
|Two strict copies|4|5|
|Two absorbing copies|5|8|
|Asymptotic rate per strict factor|2|2|
|Asymptotic rate per absorbing factor|$\sqrt5$|$5/2$|

For the strict rate see [the ordered construction](powers.md). For more general rate bounds and the distinction from fractional minimal rank see [block certificates](amplify.md).

For the absorbing square the five pairs $(i,2i\bmod5)$ are independent. [Lovász's pentagon theorem](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf) gives the matching capacity bound. The two-copy fixed upper bound is the eight-clique cover in [Bukh and Cox, Proposition 9](https://arxiv.org/pdf/1802.00476), with an explicit cover also checked [here](../checks/products.py). Each vertex is assigned a single covering clique. The matrix indicating equal assigned colors is a completion of rank at most the number of cliques.

The fixed rate follows from [Bukh and Cox, Theorem 3 and Proposition 4](https://arxiv.org/pdf/1802.00476#page=2). Their fractional Haemers bound is multiplicative, lower bounds ordinary Haemers, and equals $5/2$ on the pentagon. For the square, the stronger integer bound eight follows by a block argument. Factor a fitting matrix of the square through a $d$-dimensional space. Each diagonal block fits a pentagon and therefore has rank at least three. For each vertex $i$ of the outer cycle choose a three-dimensional subspace $U_i$ of the corresponding right-factor column span on which the corresponding left-factor block is injective. That left block kills the spaces of both nonneighbors. Hence

$$
U_i\cap(U_{i+2}+U_{i+3})=0.
$$

Every adjacent pair thus intersects in dimension at least $9-d$. Inside $U_i$, its intersections with its two neighbors are disjoint since those neighbors are nonadjacent. So $2(9-d)\le3$ and $d\ge8$.

For the **strict** square keep just inner indices $0,2$ at each outer index. Diagonal blocks are now prescribed identities of size two, and the blocks for outer nonneighbors are zero. The same argument with two-dimensional subspaces gives $2(6-d)\le2$, so $d\ge5$. For the upper bound color a pair $(i,j)$ by $i+2j\bmod5$. Two different pairs with a prescribed entry have coordinate differences in $\{0,2,-2\}$ and cannot have the same color. The matrix indicating equal colors is a rank-five completion.

For the absorbing rate upper bound, in $t$ factors independently choose a uniform edge of the cycle in each coordinate. Their Cartesian product is a clique covering any fixed vertex with probability $(2/5)^t$. Taking $\lceil(t\ln5+1)(5/2)^t\rceil$ independent such cliques leaves fewer than one uncovered vertex in expectation. Some cover therefore suffices. Taking $t$-th roots gives the claimed rate. The gap $\sqrt5<5/2$ persists under arbitrary batching of this particular product.

## 4. Why composition can invalidate a legal simplification

Put $B=P(C_5)$. Replace each row by two rows. In the first add one to every specified entry. In the second replace every specified entry by one. Keep the blanks in both. Call the result $A$. Subtraction gives $A\to B$ on every completion. There are no specified zeros in $A$.

Yet $q(A)=2$. A rectangle using one original row group has at most two rows. Two distinct groups have at most two common specified columns, since each domain is a distinct three-element subset of a five-element set. Rank two is attained by taking both rows of one group and its diagonal and a specified off-diagonal column.

Thus $q(A\otimes_0 A)=4$, since with no specified zeros the product is strict. Meanwhile $q(B\otimes_0 B)=5$. By monotonicity for a single restriction there cannot be a universal restriction between those squares in the same direction. A cancellation that produces a zero on known entries does not supply a structural zero when the second factor is unknown.

The [numerical checks](../evidence/products.json) include these examples, 140 seeded product pairs, and 799 matrices testing the conversion to stream menus. The [nested-domain case](chains.md) gives exact and asymptotic results for strict composition. See [the reading notes](reading.md) for the motivating tensor results and the distinction between local linear maps and stream memory.
