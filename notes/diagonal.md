# How many coordinates can a fixed excess buy?

Let $f(n,q)$ be the least number of rows of length $n$ over $[q]$ such that **every** word differs from some row at every coordinate. This is the skirting number, or equivalently the total domination number of the direct product of $n$ copies of $K_q$. We study the growing alphabet $q=n$. Throughout, $\log$ is base two and $\ln$ is natural.

Define

$$
B(p)=\binom{p+1}{\lfloor p/2\rfloor},\qquad
M(p)=\max\{n\ge 2:f(n,n)\le n+p\}.
$$

Use zero for an empty maximum. The claim of this note is

$$
 B(p)\le M(p)\le B(p)\left(1+O\left(\frac{(\ln p)^{3/2}}{\sqrt p}\right)\right)
 \qquad (p\to\infty).
$$

In particular,

$$
\boxed{f(n,n)=n+\log n+\tfrac12\log\log n+O(1).}
$$

There is a rounding issue in inverting the first formula. It does **not** give equality with the binary construction for all large integers. For instance $M(3)=5>B(3)=4$.

## 1. Source of the comparison

Consider one partially specified $q$ by $q$ matrix $C_q$ with nonzero labels on a single bipartite cycle, unequal alternating products and blanks elsewhere. In the [strict power](powers.md) a product cell is specified only when all its factors are. Suppose we cover the **row** tuples by Cartesian products and pay one linear coordinate per product, requiring a rank-one completion on the rows of each product against all columns.

Each nonempty admissible box omits at least one letter in every dimension. Otherwise freeze the remaining row indices and choose known nonzero column partners there. The resulting slice contains a nonzero multiple of the original inconsistent cycle. Conversely any proper subset of the rows in one factor breaks its cycle into a forest. Propagating rational weights along the forest gives a rank-one completion. Tensor the completions for a product. Enlarge each side to omit just one letter and assign overlapping rows to their first box. Thus the minimum cost of **this Cartesian cover method** is exactly $f(n,q)$.

The [block transfer](amplify.md) uses unrestricted linear combinations. For the same nonzero cycle it constructs widths $h_0=1$ and $h_{i+1}=\lceil qh_i/(q-1)\rceil$. For $q=n\ge3$ this gives $h_i=i+1$ through $i=n-1$ and $h_n=n+2$. The same recurrence is a lower bound for box covers, by discarding all rows with a most frequent letter in one position and projecting the remaining rows to the other positions. The diagonal shows how much rounding that bound misses. The **constructed** linear width saves $\log n+\tfrac12\log\log n+O(1)$ coordinates compared with an optimal Cartesian cover. We have not proved that $n+2$ is a minimum linear width, or bounded the cost of arbitrary non-Cartesian groupings by the skirting number.

A sharper comparison is now available. The [dimension and common-gain constructions](dimension.md#4-revisiting-the-diagonal) use at most **five** linear coordinates on the diagonal with identical gains of two. For independent prime gains they give a lower bound of $n+1$. The Cartesian minimum is unchanged in the two cases.

## 2. Turning the problem into a selection from partitions

Use exactly $n+p$ rows, padding with duplicates as necessary. In column $i$ record the non-singleton equality classes as a collection $\mathcal P_i$ of disjoint sets of row IDs. Call each such set a cell and give it weight $|C|-1$. The sum of the weights is at least $p$ because the number of letters is at most $n$. Call a choice of $r$ cells from **distinct** columns with union of size at least $p+r$ a certificate.

A certificate gives a word agreeing with every row somewhere, called a blocker. Use the selected letters, then match the at most $n-r$ remaining rows individually with the unused columns. Conversely, assign each row to one column at which a blocker agrees. The total excess of the nonempty assignment classes is at least $p$. Keep classes of size at least two until their excess reaches $p$ and enlarge them to the corresponding cells. This uses at most $p$ columns. Thus a table is a cover exactly when there is no certificate. At most $n$ rows can always be blocked by matching one row per position.

For the upper bound on $M(p)$ we prove the following more general assertion. On **any finite ground set**, take $m$ collections of disjoint cells, each of total weight at least $p$. If there is no certificate, then

$$
 m\le (1+O((\ln p)^{3/2}/\sqrt p)) B(p).
$$

For instance this bounds the number of positions with at most $n$ available letters in a mixed-alphabet cover of length $n$ on $n+p$ rows. Other positions can still be used to match single rows. For the proof, trim each column to total weight exactly $p$ by dropping cells and possibly shrinking one. Any certificate for trimmed cells works before trimming. There are at most $p$ cells and at most $2p$ supported points per column.

## 3. Concentrating the information on a small set

Assume no certificate exists. Greedily select a cell in an unused column maximizing the number of fresh points. Stop if the maximum falls below two. Write $D_i$ for the disjoint sets of fresh points, $h_i=|D_i|$, $T=\bigcup_i D_i$, $N=|T|$, and $r$ for the number of selections. Then

$$
 2\le h_i\le p,\qquad s=\sum_i(h_i-1)=N-r\le p-1,\qquad r\le p-1.
$$

Every cell in a remaining column has a nonempty trace $A=C\cap T$ and at most one outside point, called its tip. Greedy maximality at step $i$ gives

$$
 \left|A\cap\bigcup_{j\ge i}D_j\right|\le h_i.
$$

**Replacement rule.** For each distinct trace, mark some remaining columns as follows. If the cell without a tip occurs in fewer than $2p+2$ columns, mark all its columns. For tipped cells with this trace, if at least $12p$ distinct tips occur, mark none on their account. Otherwise, for each individual tip occurring in fewer than $2p+2$ columns, mark all of its columns. At most $(12p+1)(2p+1)$ marks are needed per trace.

A cell for which its column is unmarked by this rule for its trace can be reassigned to a fresh column in a list involving cells from at most two trimmed columns and possibly one extra cell. Keep cells that must stay in their original columns first, at most one per such column. Process all other requested cells one by one. For an exact copy there are at least $2p+2$ available columns before excluding at most $2p$ that have been used. In the many-tip case, $12p$ tips give as many distinct columns because cells in one column are disjoint and the trace is nonempty. Choose a tip avoiding all original points in the list, any new tips and the used columns. There are at most $5p$ original points, $2p$ previously changed tips and $2p$ used columns. Replacing that tip by a fresh point cannot decrease the union size. The columns available for replacements need not themselves be unmarked.

If a whole column is unmarked for all its cells, reassign all its cells. Their original disjoint union has size equal to $p$ plus the number of cells. This would give a certificate. Consequently, if $L$ is the number of **distinct actual traces** in the remaining columns, then

$$
 m\le r+(12p+1)(2p+1)L.
$$

The independent [weighted count](traces.md) gives a finite bound for every $p$. For the sharp asymptotic result it suffices to consider $m\ge 2^p/p$, since the other case is smaller than $B(p)$ for large $p$. Hence $L\ge 2^p/p^{O(1)}$.

**Why $N=p+O(\log p)$.** Group the $D_i$ by dyadic sizes $H\le h_i<2H$, $H$ a power of two. A group with fewer than 32 members costs at most 31 extra bits beyond its contribution to $s$ if all subsets are counted. In a group with at least 32 members and union size $b$, the suffix bound at its earliest step allows at most $2H\le b/16$ points of any trace. The number of subsets is at most $2^{H_2(1/16)b}$, where $H_2$ is binary entropy. This follows by bounding the binomial sum with the generating function at $1/15$. As $H_2(1/16)<0.34$ and the contribution to $s$ is at least $b/2$, the saving is at least $0.16b$ bits. Multiplying the bounds group by group gives

$$
 \log L\le s+31(1+\log p)-0.16\sum_{\text{groups with at least 32 members}} b.
$$

It follows that the sum on the right is $O(\log p)$ and $r=O(\log p)$. Now $\log L\le N=s+r$ gives the assertion.

## 4. Two colors with only two irreplaceable cells

Let $u=\lceil\sqrt p\,\ln p\rceil$. Call a cell small if its trace has size less than $p/2-u$. Only $2^p p^{-\omega(1)}$ such traces are possible, by the binomial tail on $N=p+O(\log p)$ points. Discard the greedy columns and columns marked **for small traces**. Only $2^p p^{-\omega(1)}$ columns were discarded. Their cells are still available for replacements.

Each remaining column has at most two large cells since three would have total weight greater than $p$. If it has at most one, keep that one and reassign all small cells. This gives a certificate. Hence every remaining column has exactly two large cells.

Color every point independently red or blue with equal probability. A column has its event when each cell is monochromatic and the two large cells have opposite colors. Each event has probability $2^{-p-1}$ because the cells are disjoint, have total weight $p$, and their colors conditional on being monochromatic are independent fair bits.

For events at red sets $X\subseteq Y$ in **different** columns $i,j$, put $D=Y\setminus X$ and $d=|D|$. Write $R_i,R_j$ for the respective red weights and $\delta=R_j-R_i$. In the following choices keep the single large cell from each selected side in its original column. The small cells can all be reassigned by Section 3.

* Red at $Y$ and blue at $X$ have total weight $p+\delta$. Only points of $D$ can be counted twice. Thus $\delta\ge d$ gives a certificate.
* Red at $X$ and blue at $Y$ are disjoint, have total weight $p-\delta$ and miss all of $D$. If $\delta<d$ and a cell from a **third** column contains $D$, add that cell. The gain in union size minus number of selections is at least $d-1$, enough for a certificate.

When $d=0$, one of the two directions without an extra cell always suffices. Consequently the events of different columns are disjoint. Moreover, distinct columns cannot occur at comparable red sets if their difference is contained in a cell from a third column.

Equivalently, add the two union bounds point by point. Every point duplicated in the first direction is newly covered by the extra cell in the other. The combined surplus is at least $2p-1$, so one integer surplus reaches $p$. [Colors.lean](../lean/Colors.lean) checks this formulation and the last-visit summation below. It takes the side union counts and cell costs as inputs. The distinct-column replacements are proved separately above. See the [axiom reports](../evidence/Colors-check.txt).


## 5. A random chain fixes the leading constant

We first prove an elementary statement about a dense family of subsets. Let $\mathcal F\subseteq 2^T$ have density at least $p^{-c}$, for fixed $c$. For any $W\subseteq T$ of size $b\ge N/3$, a uniformly chosen $l$-subset of $W$, with $1\le l=O(\sqrt{p\ln p})$, is contained in some member of $\mathcal F$ with probability

$$
 1-O(l\ln p/p).
$$

Indeed the downward closure of the projections onto $W$ has fair-bit probability at least $p^{-c}$, since deleting $N-b$ coordinates loses a factor of at most $2^{N-b}$ in cardinality. Take $k=\lfloor b/(4l)\rfloor$ independent random subsets of $W$, each with independent inclusion probability $z=1/(2k)$. Their union has independent bits with inclusion probability at most $1/2$. By downward closure it belongs to the family with probability at least $p^{-c}$. For the union to belong, all $k$ samples must belong. Each sample therefore belongs with probability at least $p^{-c/k}$. The expected sample size is $b/(2k)\ge2l$. The probability of size at least $l$ is bounded below by an absolute positive constant by the second moment bound. Failure probability is nondecreasing with size by a uniform chain coupling. At size $l$ it is thus $O(1-p^{-c/k})=O(l\ln p/p)$, as claimed.

Partition a selection of the actual traces into three dense families carried by **disjoint groups of columns**. To see that this is possible, choose one occurrence of each of the $L$ traces. Each column has at most $p$ occurrences, so at least $L/p$ columns are used. Pick one of the assigned traces per used column, then divide the used columns into three nearly equal parts. Since $N=p+O(\log p)$, each part has density at least $p^{-O(1)}$ on $T$. Thus the random set above lies in cells of at least three different columns except with probability $O(l\ln p/p)$, by a union bound. This uses the full supply of cells before discarding marked columns.

Now fix the colors outside $T$ arbitrarily. Expose a random permutation of $T$, turning its points red in order, starting with $T$ all blue. Use the window of indices

$$
 |t-N/2|\le w,\qquad w=\lceil\sqrt{2N\ln p}\rceil .
$$

Condition only on the red set at a particular index $t$ in this window, and suppose a surviving event occurs there. The continuation is still uniform. The unused part of $T$ has size at least $N/3$ for large $p$. Apply the preceding bound to the next $2w+1$ points. Except with probability $O(w\ln p/p)$, their set lies in cells of three distinct columns. Every later difference in the window is a subset of that set. Section 4 rules out any different surviving column at all those later indices.

The **same** column can recur only if the next point is outside its two large cells. The red large cell stays red and the blue large cell must stay blue. Together their traces occupy at least $p-2u$ points of $T$. The probability of a next point outside them is at most $(N-p+2u)/(N/3)=O(u/p)$.

Let $E_t$ denote the occurrence of any surviving event at index $t$. With $\epsilon=O((\ln p)^{3/2}/\sqrt p)$, the conditional probability of a later event in the window given $E_t$ is at most $\epsilon$. No conditioning on earlier failures was used. The events of being the **last** occurrence in the window are disjoint. Hence

$$
 (1-\epsilon)\sum_{t\text{ in window}}\Pr(E_t)\le 1 .
$$

A uniformly random coloring of $T$ is a uniformly random chain observed at an independent $\mathrm{Bin}(N,1/2)$ index. The binomial tail outside the window is at most $2p^{-4}$. For every fixed outside coloring the probability of any surviving event is therefore bounded above by

$$
 \frac{2^{-N}\binom N{\lfloor N/2\rfloor}}{1-\epsilon}+2p^{-4}.
$$

Average over the outside coloring. Section 4 evaluates the left side as the number of surviving columns times $2^{-p-1}$. Put back the discarded columns and use Stirling's formula with $N=p+O(\log p)$. This proves

$$
 m\le (1+O((\ln p)^{3/2}/\sqrt p))\,2^{p+1}\sqrt{\frac{2}{\pi p}}
 = (1+O((\ln p)^{3/2}/\sqrt p))\, B(p).
$$

## 6. Attainment and inversion

Take $h=p+2$ and $2\le n\le B(p)$. Choose $n$ distinct subsets of an $h$-element set, each of size $\lfloor h/2\rfloor$ and containing a common point. Their binary incidence columns realize all four binary pairs in any two positions. The common point gives 11, the differences give 01 and 10, and the union misses at least one point, giving 00.

Add $n-2$ constant rows, one for each of the other letters. If a word misses any such letter, the corresponding constant row differs everywhere. Otherwise it has at most two binary positions, and one of the binary rows differs at both, as required. The number of rows is $n+p$. This is the classical binary strength-two construction combined with [Adriaensen, Ihringer, Martin and Villagrán, Proposition 8](https://arxiv.org/pdf/2602.01080#page=5).

The general upper bound and this construction give $M(p)\sim B(p)$. Since $B(p)=\Theta(2^p/\sqrt p)$, a cover with $p=f(n,n)-n$ requires $\log n\le p-\tfrac12\log p+O(1)$. Conversely $p=\lceil \log n+\tfrac12\log\log n+C\rceil$ suffices for a sufficiently large constant $C$. This proves the second formula without any monotonicity assumption on the diagonal.

## 7. Related results and verification

[Skirting the n-tuples](https://arxiv.org/abs/2602.01080) provides the terminology, constructions, small cases including $f(4,4)=7$, and estimates for fixed alphabets. [Kuang and Wang](https://arxiv.org/abs/2608.13252) study the special case $q=3$. The diagonal here has a growing alphabet and a different scale. For ordinary domination see [Defant and Iyer](https://arxiv.org/abs/1708.01305) and [Vemuri](https://arxiv.org/abs/1908.02445). The [finite bounds and small-case note](traces.md) explains the distinction and gives a condition under which ordinary and total domination agree.

One combinatorial ingredient is selection across different collections of disjoint sets. In the special case of pairs with each column trimmed to $p$ disjoint pairs, a certificate exists exactly when a rainbow matching of size $p$ exists. In general, if cells of size greater than two are permitted, the certificate uses the union size minus the number of selections and need not be a matching. The [rainbow matching literature](https://arxiv.org/abs/2501.03216) treats different selection guarantees.

[The event checks](../checks/colors_check.py) test the two orientations, the third-column argument, and the passage from conditional chain probabilities to fair-bit mass. [The recorded results](../evidence/colors_check.json) are finite checks. The limiting bound above is a mathematical argument. The independent [trace proof](../lean/Traces.lean) concerns the finite estimate. No claim of priority or full machine verification of the asymptotic argument is intended.
