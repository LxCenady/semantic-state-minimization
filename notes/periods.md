# When does a product of incomplete tables need only one extra coordinate?

Take finite partially specified matrices $A_1,\dots,A_n$ with **nonzero rational prescriptions** and independent blanks. In their strict product $P$, a cell is prescribed only if every factor is prescribed, in which case the values multiply. Let $c_d(P)$ be the least rational completion rank after replacing each known entry $a$ by $aI_d$ and each blank by a free block. Thus $c_1$ is the number of [fixed linear counters](fixed.md) for a score profile.

Each factor's bipartite graph of rows, columns and known entries is assumed connected with at least one edge. On a row walk traversing $r\to c\to r'$ multiply by $A_{r'c}/A_{rc}$. The product around a closed walk is its **gain**. Call a factor active if some gain differs from one. By the classical [rank-one completion test](https://doi.org/10.2307/4098253), inactive factors have rank-one completions and can be removed without changing $c_d$. If any factor is active then $c_d\ge d+1$. Indeed width $d$ would make every row and column map invertible, so the row maps would propagate by the prescribed ratios and return unchanged on every loop.

Here are two consequences of the criterion below.

* If each factor is a cycle of $q$ row vertices and all gains in the chosen orientations are two, then $c_1=2$ exactly when $2n\le q$. For $q=2n$ change those gains to $n$ different primes. The minimum becomes $n+1$ by the [dimension argument](dimension.md). The two problems have the same known positions, the same rank on every fully known rectangle and the same fractional minimal rank.
* For arbitrary **positive** prescriptions with at least two active factors, one can decide $c_d=d+1$ in polynomial time from the factors alone. For signed prescriptions the same question is NP-complete, already when $d=1$ and one of just two factors is fixed. The signed example has a direct interpretation in terms of coloring a graph.

## 1. The criterion

Assume at least two factors are active. For a table of integers $k_{rc}$ on the edges of a factor define

$$
 \sigma(k)=
 \max_{C}\frac{\left|\sum_{r\to c\to r'\ {\rm in}\ C}(k_{r'c}-k_{rc})\right|}{\ell(C)} ,
$$

where $C$ ranges over simple cycles and $\ell(C)$ counts its row steps, half its length. Use zero for a tree. The same upper bound holds for closed walks by decomposing them into cycles and backtracks.

**Theorem.** $c_d(P)=d+1$ if and only if there exist a common $\beta\in\mathbb Q^\times$ with $\beta\ne1$, nonzero row and column scalars $s^i_r,t^i_c$, and integer tables $k^i$ satisfying

$$
 A^i_{rc}=s^i_r t^i_c\beta^{k^i_{rc}}\quad\text{at every prescription},\qquad
 \sum_i\sigma(k^i)\le\frac1{d+1}.
$$

The integrality of the exponents matters. For $\beta=-1$, parity determines gains but different integer lifts can have different costs. When a factor is a single cycle, its cost is $|m_i|/q_i$ if its loop exponent is $m_i$ and its number of row vertices is $q_i$. The statement for cycles also holds with just one active cycle by the single-cycle rank calculation.

## 2. A constructive upper bound

For a fixed exponent table, $\sigma(k)$ is the least $\lambda$ for which one can assign rational row potentials $z_r$ so that the numbers $z_r-k_{rc}$ in each column have range at most $\lambda$. Necessity follows by summing around cycles. Conversely add the constraints

$$
 z_{r'}\le z_r+(k_{r'c}-k_{rc})+\lambda
$$

for all row steps. There is no negative cycle, so shortest distances from a new source with zero arcs to every row suffice. The optimum is rational and can be found by a maximum cycle mean computation, or by testing the finitely many candidates when the exponents are bounded.

Remove the row and column scalars for now. Put $D=d+1$. Use a doubly infinite sequence of $D$ by $d$ frames $U_t$ with a common left inverse $V_t$ for $U_t,U_{t+1}$ and $U_{t+D}=\beta U_t$. Here is an explicit construction. Start with $U_0$ consisting of the $d$ by $d$ identity followed by an all-ones row. At step $j=0,\ldots,D-1$ multiply row $j$ by $\beta$, indexing from zero. The other $d$ rows are independent, so invert those rows and ignore row $j$ to obtain the common left inverse. Extend periodically with the stated scalar and its inverse. This uses the [single-cycle block construction](amplify.md) with orientation chosen for the height.

At a row tuple $R$ use the frame of index

$$
 h(R)=\left\lfloor D\sum_i z^i_{r_i}\right\rfloor.
$$

For every fixed column tuple $C$, put $K_{RC}=\sum_i k^i_{r_ic_i}$. On its prescribed rows the integers $h(R)-D K_{RC}$ differ by at most one. This follows by moving the integer inside the floor and applying the range bounds. Use the common left inverse at the least such index. Its product with the row frame is $\beta^{K_{RC}}I_d$. Reinsert the scalars. The construction need not store the product table.

## 3. Necessity from paths in a graph

Suppose we have width $D=d+1$, with $D$ by $d$ row maps $U_R$ and $d$ by $D$ column maps $V_C$ such that $V_C U_R=P_{RC} I_d$ on prescriptions. All have rank $d$. Form a bipartite graph $H$ of their classes up to multiplication by a nonzero scalar, keeping row and column vertices separate. Keep one edge per observed pair of classes. Fix one representative per vertex. Its edge label is the nonzero scalar in the product of the representatives. The ratio between an original label and its representative label factors into vertex scalars. Hence gains of closed walks are preserved.

Orient edges of $H$ from column to row. A walk has an integer vector counting forward minus backward uses of each edge. On a closed walk it is a circulation, with zero net flow at every vertex. Its gain is $\chi(v)=\prod_e a_e^{v_e}$, using the representative edge labels $a_e$.

**A row step has a well-defined reduced path.** Move in a single factor from one row to another through a chosen column and keep all other rows fixed. In the other factors any adjacent columns can supply the product column. If the endpoint frames are proportional the path immediately backtracks in $H$. Otherwise their images span all $D$ dimensions. In fact equal images would give $U'=US$ for some $S$, and applying the common column map forces $S$ to be scalar. The ratio of the two prescriptions is fixed independently of the other column choices. After scaling the first pairing to identity, the two restrictions therefore determine the entire column map. Its vertex in $H$ is unique.

**Different factors commute after removing backtracks.** Move in two different factors in either order. The four corners have a common product column using the two specified moves and arbitrary incident columns elsewhere. Both two-step paths reduce to the same path through that column. Interchanging moves repeatedly proves the same for any two walks in different factors. More generally a simultaneous move through one product column can be expanded into individual steps with the same reduced path.

**Commutation forces proportional counts.** Fix a base row in each factor. For a closed walk in one factor based there use the resulting integer edge counts in $H$. For two different factors the walks at the product base commute after removing backtracks. For distinct edges $e,f$, and a path written as a sequence of signed edge vectors $v_1,\ldots,v_l$, define

$$
 J_{ef}=\sum_{j<k} v_j(e)v_k(f).
$$

Deleting an adjacent inverse pair preserves this sum. Concatenating paths of total counts $a,b$ adds the cross term $a_e b_f$ to the sum of their two values. Commuting paths give $a_e b_f=b_e a_f$ for every pair. Thus nonzero count vectors from different factors are proportional. Each active factor supplies a nonzero vector by its nontrivial gain. With two active factors, all vectors, including those within any one factor, lie on the same rational line.

The counts for a closed walk do not depend on where the other coordinates are fixed. Transport between two choices by a path in the other factors, commute it past the closed walk, then cancel it with its reverse. Within one factor a change of basepoint is handled by conjugating the given walk. Connectivity is used here.

The subgroup generated by all these integer vectors is cyclic. Write it as $\mathbb Z h$, with $h$ an integral circulation, and put $\beta=\chi(h)$. At least one gain is nontrivial, so $\beta\ne1$. Each factor walk has count vector $m(C)h$ for an integer $m(C)$ and gain $\beta^{m(C)}$.

Choose a spanning tree in each factor. Set exponents zero on the tree. For an edge outside the tree, traverse it in the positive direction and close the walk along the tree. Use its integer $m$ as that edge's exponent. The exponents then give $m(C)$ on every closed walk. To see this, write a based walk as the product of its edge traversals with paths to and from the base vertex along the tree. Adjacent inverse tree paths cancel and tree edges contribute zero. Finally scale the original entries along the tree to one. Every remaining entry is exactly the corresponding fundamental gain. This gives the scalar and exponent representation in the theorem.

## 4. The length bound

**A nontrivial circulation costs at least $2D$ edge traversals.** First consider a closed walk in $H$ with gain different from one. Lift its successive row vertices to representatives $U_0,\ldots,U_l$, rescaling at each step so the two adjacent frames have a common left inverse. The last frame is a scalar multiple $\lambda U_0$ with $\lambda\ne1$, since the scalar is the inverse walk gain. The image of each difference $U_{j+1}-U_j$ lies in a one-dimensional kernel. The sum is $(\lambda-1)U_0$ of rank $d$. Thus at least $d$ differences are needed. If exactly $d$ suffice, their images span precisely the image of $U_0$. But the first nonzero difference lies in a kernel disjoint from that image, a contradiction. Therefore $l\ge d+1$.

An integral circulation decomposes into directed cycles by following edges with remaining multiplicity, oriented according to their signs. Lengths add to the sum of absolute counts. Since $\chi(h)\ne1$, at least one cycle has nontrivial gain. Hence $\|h\|_1\ge2D$.

For each factor of positive cost choose a cycle realizing $\sigma_i=|m_i|/\ell_i$ and orient it to have $m_i>0$. Run them simultaneously for $L$ row steps, a common multiple of their lengths in row steps, keeping the remaining factors fixed. There are $2L$ edge traversals. Expanding the simultaneous moves and commuting steps gives total vector $L(\sum_i\sigma_i)h$. Taking its norm gives

$$
 2L\ge L\left(\sum_i\sigma_i\right)\|h\|_1
 \ge 2LD\sum_i\sigma_i.
$$

This completes the converse. A single active cycle can use its own walk vector for $h$ directly.

## 5. Positive and signed inputs

For positive rational prescriptions select a fundamental gain $g\ne1$. If the criterion is met it can be met with $\beta>0$ by taking absolute values. Its exponent on this cycle has nonzero absolute value at most the cycle's row length divided by $D$. Try these positive integers, reversing the common generator if needed. Compute an exact rational root of the numerator and denominator by integer binary search. For each possible base all other fundamental exponents are unique, bounded by the respective lengths divided by $D$ and can be found by bounded multiplication. Then test the cycle means and construct the potentials. This is polynomial in the bit size of the factors and $d$, even when $d$ is given in binary. The bound tests reject $d$ larger than an active cycle's length before any large frame is built.

For arbitrary nonzero rational prescriptions, a signed generator other than $-1$ works the same way, including a test of its sign. For $\beta=-1$ guess the integer fundamental exponents in the same finite ranges and verify their parities and the cost. This gives membership in NP. Here and throughout, the input promises at least two active factors unless otherwise noted. A product presentation with only one active arbitrary factor retains the original completion problem.

**A fixed second factor already makes signs count.** Take a connected simple graph $G$ with at least one edge. Make $A_G$ with a row for each vertex and a column for each edge, with $1,-1$ at its two ends and blanks elsewhere. Pair it with a cycle $C_6(-1)$ of six row vertices with one negative edge and the rest positive. Then

$$
 c_1(A_G\otimes_s C_6(-1))=
 \begin{cases}
 2 & G\text{ is 3-colorable},\\
 3 & \text{otherwise}.
 \end{cases}
$$

A bipartite $G$ has an inactive first factor. Otherwise both factors are active, the common generator must be $-1$, and the second factor costs at least $1/6$, attained by a single unit exponent. In the first factor we can use odd differences of the two exponents of each edge. Indeed, after fixing signs on a tree the vertex signs can be absorbed into the row and column potentials by integer shifts, so the prescribed signs themselves can be used.

The potential condition on $A_G$ now asks for points $z_v$ on a circle of circumference two with adjacent points at distance at least $2/3$. Equivalently the potential difference on every edge is within $1/3$ of an odd integer. Three equally spaced points implement a proper coloring. Conversely partition the circle into three half-open intervals of length $2/3$ to recover a coloring. Thus the two-coordinate decision is NP-hard even for non-bipartite connected graphs, to which one can reduce by connecting components with bridges and attaching a triangle by a bridge. A width-three completion always exists. Assign distinct directions $(1,t)$ to the rows of $A_G$, solve the two prescriptions per column and apply the cycle lift at width two to the second factor. The two factors individually have width at most two.

The product has four prescriptions per column, only $1,-1$ labels and maximum fully known rank one. This gives NP-completeness on this family of products, with no assumption on the complexity of general rank-two completion. For an arbitrary fixed $d$ replace the second factor by $C_{2D}(-1)$. The required separation on the circle becomes $1-1/(2D)$. Scaling to circumference $4D$ and rounding down gives a homomorphism to the graph joining residues of cyclic distance at least $2D-1$. Conversely such residues give a feasible assignment. The target is loopless and non-bipartite. It contains the cycle generated by $2D-1$ and the antipodal edge from 0 to $2D$ joining vertices of the same parity on that cycle. The [Hell–Nešetřil theorem](https://www.sciencedirect.com/science/article/pii/009589569090132J) yields NP-hardness for every fixed $d$. One may attach a sufficiently long odd cycle accepted by the target to ensure the two-active-factor promise. See also [circular coloring for signed graphs](https://arxiv.org/abs/2010.07525) for the broader coloring context.


## 6. Replay

[periods.py](../checks/periods.py) implements the common-generator test, the search over lifts in the signed case, the difference constraints, and on-demand row and column evaluation. [period_check.py](../checks/period_check.py) checks 1,152 pairs of cycles, signed edge incidence matrices against independent coloring enumeration, exact cycle means against direct cycle lists, and the [full flags](dimension.md) for four products. The [record](../evidence/period_check.json) includes a case where each comparison of one cycle from each factor permits a common generator, yet the global choice fails.

For that example one factor consists of two cycles sharing a single row, with lengths in row steps $6,20$ and gains $4,2$ respectively. The other is an eight-row cycle of gain $4$. Considering the first loop alone permits base four and cost $1/6+1/8$. The second alone permits base two and cost $1/20+2/8$. With both loops present the first factor costs at least $2/6$ and the second at least $2/8$, exceeding $1/2$.

[Periods.lean](../lean/Periods.lean) checks invariance of the ordered pair count and the resulting proportionality minors, plus the saturation calculation for the [copying construction](positive.md). See [axiom reports](../evidence/Periods-check.txt). The program does not formalize the entire criterion.
