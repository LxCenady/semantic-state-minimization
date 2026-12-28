# Independent cycle gains force independent coordinates

We give an additive lower bound for fixed linear counters that cannot be read off from the known positions, the ranks of known rectangles or the fractional minimal rank. The proof uses a cubical grid and the Brouwer fixed point theorem. It also applies to identity block amplifications.

## 1. A pair of inputs

For $q\ge3$ let $C_q(b)$ have known ones at $(j,j)$ and $(j+1,j)$, using indices from zero, with the wrap $(0,q-1)$ set to $b\ne0,1$ instead. Other cells are independently blank. Consider the strict product of $n\ge2$ cycles of the same length parameter $q\ge 2n$. Let $P$ use $b_i=2$ everywhere and $Q$ use $n$ distinct prime numbers.

|Quantity|$P$|$Q$|
|---|---|---|
|Known positions|Same|Same|
|Maximum rank of a fully known rectangle|1|1|
|Adaptive exponent for profiles|1|1|
|Minimum number of fixed rational counters|2|$n+1$|
|Fractional minimal rank|$(q/(q-1))^n$|$(q/(q-1))^n$|
|Exponential rate of fixed counters on strict repetitions|$(q/(q-1))^n$|$(q/(q-1))^n$|
|Cost of Cartesian row covers|$n+1$|$n+1$|

The strict product has no known zeros. Every fully known rectangle projects to a known rectangle in each factor, of rank one. The [stream theorem](memory.md) and the [fixed-counter equivalence](fixed.md) give the memory interpretations. For other outputs the general realization lemma can be applied after forming each product. Its extra events need not preserve the original pattern.

The fractional and exponential rates follow from [the supported cycle test and block certificates](amplify.md). The lower ratios multiply and tensoring the optimal block certificates gives the matching upper bound at block size $(q-1)^n$. The [Cartesian cost](diagonal.md) follows because $n$ rows can be blocked one per position while $n+1$ different constant words suffice. Taking $q=n^2$ makes the common fractional cost tend to one, even though the fixed cost for $Q$ grows without bound. The finite separation persists over every field of characteristic zero.

## 2. The dimension bound

Suppose $A_1,\ldots,A_n$ are arbitrary partial matrices with nonzero known entries. Suppose that in $s$ distinct factors one can select a cycle each so their gains $b_1,\ldots,b_s$ are multiplicatively independent. That is, $\prod b_i^{m_i}=1$ with integer exponents only for $m=0$. Assume every other factor has at least one known entry. Write $c_d$ for the minimum rank with known entries amplified to scalar multiples of $I_d$. Then

$$
 \boxed{c_d(A_1\otimes_s\cdots\otimes_s A_n)\ \ge\ d+s.}
$$

Here the subscript on $\otimes_s$ denotes the strict product regardless of the integer $s$. Freeze other factors at one known position. Restrict to the selected cycles, forget extra prescriptions and normalize labels along spanning paths by scaling rows and columns. It remains to handle the product of $C_{q_i}(b_i)$. The case $s=0$ is immediate.

Take a rank $r$ completion with row frames $U_R$ of size $r$ by $d$ and column maps $V_C$ of size $d$ by $r$, with $V_C U_R=M_{RC}I_d$ on known blocks. This convention factors the transpose, harmless since every prescribed block is scalar. For an integer point $x\in\mathbb Z^s$, use the residues $\bar x_i$ modulo $q_i$ and set

$$
 a(x)=\prod_i b_i^{\lfloor x_i/q_i\rfloor},\qquad
 \widetilde U_x=a(x)^{-1} U_{\bar x}.
$$

The $2^s$ frames at the corners of every unit cube $y+[0,1]^s$ have a common left inverse, namely $a(y)V_{\bar y}$. Each wrap contributes exactly the corresponding $b_i$ in the entry, canceled by the ratio of the two scalings.

**Labels on faces.** For every nonempty face $F$ of the grid, let $L_F$ be the sum of the images of the corner frames. There is a unique linear map $W_F:L_F\to\mathbb F^d$ sending $\widetilde U_x v$ to $v$ at each corner. A cube containing the face supplies such a map and the corner images span its domain. In particular $W_F$ is nonzero. If $F\subseteq G$, then $L_F\subseteq L_G$ and $W_G$ restricts to $W_F$. If the dimensions agree, the two labels $(L,W)$ are identical.

Along any flag of faces there can thus be at most $r-d+1$ distinct labels. Translation by the vector $(q_i m_i)_i$ fixes $L$ and multiplies $W$ by $\prod b_i^{m_i}$. This action on labels is free by multiplicative independence. For each orbit of labels choose a representative and give it position zero in $\mathbb R^s$. Give its translate by $(q_i m_i)_i$ position $(q_i m_i)_i$. Freeness makes this well-defined. Only finitely many orbits are needed, since the grid modulo these translations has finitely many faces.

**Why a full flag is forced.** Map each face barycenter to the position of its label. Extend affinely on every simplex of the barycentric subdivision, whose simplices are exactly the flags of faces. This gives a continuous map $f\colon\mathbb R^s\to\mathbb R^s$ satisfying $f(x+t)=f(x)+t$ for each period $t$. Hence $g(x)=f(x)-x$ is bounded by some constant $B$. For any $z$ the map $x\mapsto z-g(x)$ sends the closed ball of radius $B+1$ about $z$ into itself. The [Brouwer fixed point theorem](https://people.math.sc.edu/howard/Notes/brouwer.pdf) gives a fixed point, so $f(x)=z$.

If $r-d<s$, the image of every simplex lies in an affine space of dimension at most $r-d<s$. A bounded target ball can only be reached from a bounded region since $g$ is bounded. That region meets finitely many grid simplices. Finitely many proper affine subspaces cannot cover a ball. This contradicts surjectivity and proves the bound.

Only the label positions and the grid use real geometry. No embedding of the scalar field into the reals is needed. In particular distinct positive rational primes furnish the same obstruction over any field of characteristic zero. The bound is also valid for arbitrary fields with the stipulated independent gains.

## 3. When the bound is attained

Let the factors be $n$ cycles with independent gains. If they can be ordered with $q_i\ge d+i$ for $1\le i\le n$, then

$$
 c_d=d+n.
$$

Start with the identity at width $d$ and use the [width-one increase for a single cycle](amplify.md) successively. Each input width $d+i-1$ fits into $q_i-1$, so each step adds just one. The dimension bound proves optimality. For arbitrary finite $d,n$, choosing $q\ge(d+1)n$ gives the sharp contrast $d+1$ versus $d+n$ for identical and independent gains, by the [one-extra-coordinate criterion](periods.md).

At a common gain of two the scalar width-two construction is explicit. For row indices $x_i$ set $h=\lfloor2\sum x_i/q_i\rfloor$. Give the row the vector $2^{\lfloor h/2\rfloor}e_{h\bmod2}$ in two dimensions. After correcting for wraps, heights seen by any column range over at most two successive integers if $\sum 1/q_i\le1/2$. The column can pair to one on these two independent vectors. Correcting back realizes the required known entries. This particular solution even groups rows by parity of height, paying one coordinate per group. These groups need not be Cartesian.

## 4. Revisiting the diagonal

For a common gain of two and $q=n\ge3$, grouping the axes before using this construction gives

$$
 3\le c_1(C_n(2)^{\otimes_s n})\le
 \begin{cases}
 4& n\text{ even},\\
 5& n\text{ odd}.
 \end{cases}
$$

For even $n$ split into two halves. Each half needs only two coordinates and tensoring uses four. For odd $n\ge5$ use two groups of $(n-1)/2$ and add the last cycle to width four by the width-one increase. For $n=3$ the upper recurrence gives five directly. The lower bound follows from the supported cycle ratio $(n/(n-1))^n>2$. This leaves a small finite-width question open.

In particular the gap between Cartesian row covers and unrestricted linear coordinates grows **linearly** on this diagonal, since [the optimal Cartesian cost](diagonal.md) is $n+\log_2 n+\tfrac12\log_2\log_2 n+O(1)$. For independent gains the same diagonal has $n+1\le c_1\le n+2$. Thus changing the numerical labels can affect how efficiently a non-Cartesian implementation reuses its coordinates.

## 5. Comparison with other lower bounds

[Alishahi and Meunier](https://arxiv.org/abs/1909.06823) prove topological lower bounds for graph representations over arbitrary fields. Here the data are numerical prescriptions on a bipartite graph. The independent characters of grid translations act on common inverses of frames. The obstruction can grow even as the fractional minimal rank approaches one. The single-cycle fractional formula is due to [Grossmann and Woerdeman](https://arxiv.org/abs/1710.07343). This argument does not use hardness assumptions or a limiting identity amplification.
