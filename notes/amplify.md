# Two certificates for the cost of repeating a partial table

Let $M$ have independently unspecified cells over $\mathbb Q$. The [strict product](products.md) only prescribes a product cell if every factor is prescribed. Write $M^n$ for its strict powers, $c(M)$ for minimum completion rank, $q(M)$ for maximum rank on a fully specified rectangle and $\gamma(M)=\lim_n c(M^n)^{1/n}$. These compare [fixed linear counters](fixed.md) with [adaptive memory](memory.md) in a product menu. This is a joint menu on product events. The construction does not price independent streams.

Here are two ways to certify a rate without constructing large powers. One uses a supported rank test. The other reuses a block factorization as a linear map at every step.

$$
q(M)\ \le\ \Lambda(M)\ \le\ \gamma(M)\ \le\ f(M)\ \le\ c(M).
$$

The two intermediate quantities agree on examples where $\gamma>q$ and on examples where $\gamma=q$ but **no finite power** has $c=q$. They need not agree in general. For the triangular table $T_m$ of [Nested domains](chains.md), $\Lambda=\gamma=1$ and $f=c=m$.

## 1. Lower certificates

Let $B=[B_{ij}]$ be a nonzero rational matrix of square blocks of a common size $d$, with zero blocks at all blanks of $M$. Write $M\odot B$ for blockwise scalar multiplication. Define

$$
\Lambda(M)=\sup_{d,B}\frac{\mathrm{rank}(M\odot B)}{\mathrm{rank}(B)}.
$$

Take zero for an empty supremum. A rank-one mask of ones on a known rectangle proves $q\le\Lambda$. A rank-$r$ completion gives $\Lambda\le r$ by expressing the scaling as a sum of $r$ left and right diagonal multiplications.

**Strict multiplicativity.** Tensor two tests and permute into block order to multiply ratios. Conversely, group a test on $M\otimes_s N$ by the indices of $M$, treating the indices of $N$ as part of the blocks. The first scaling costs at most $\Lambda(M)$ in rank. Its result remains supported where $N$ is specified. Group by $N$ and apply the second bound. If either result vanishes the upper bound is automatic. Thus
$\Lambda(M\otimes_s N)=\Lambda(M)\Lambda(N)$ and $c(M^n)\ge\Lambda(M)^n$.

**Other operations.** Under a direct sum with blank cross blocks, tests are block diagonal and $\Lambda$ is the maximum. For specified zero cross blocks the result is the sum. The upper bound uses the diagonal submatrices, each of test rank at most the total. For the lower bound make the ranks of two tests equal by taking copies and pad their block sizes to agree. Factor both through the same space of that common dimension. Stacking the left factors and concatenating the right factors gives the desired diagonal tests with free cross blocks at unchanged total rank. Scaling kills those cross blocks. Passing to the supremum proves the assertion.

For a universal restriction $M\to P$ via $X\mapsto LXR$, lift a supported test $Y$ for $P$ to blocks indexed by $i,j$ with internal subblocks
$B_{i\alpha,j\beta}=L_{\alpha i}Y_{\alpha\beta}R_{j\beta}$. A blank in $M$ must have zero coefficient at every prescribed position of $P$ by independent perturbation. Thus $B$ is supported. Its rank is at most the rank of $Y$ by left and right multiplication. Summing over $i,j$ after scaling gives $P\odot Y$, proving monotonicity.

**Prior formulation.** On matrices supported on the known pattern consider the linear functional $Z\mapsto\sum M_{ij}Z_{ij}$. Its amplification sends the blocks above to $\sum M_{ij}B_{ij}$. Summing block rows and columns does not increase rank. Conversely embed each $B_{ij}$ into internal row group $i$ and column group $j$ of a larger block, padding the other entries by zero. The input has unchanged rank up to zero rows and columns, and the summed output now contains $M\odot B$ itself. Rectangular blocks can be padded to square. Hence $\Lambda$ is the optimal rank amplification factor for that functional. The threshold one and the cycle obstruction belong to the theory of [Hadwin, Harrison and Ward](https://doi.org/10.2307/4098253). See [the growth trichotomy](powers.md) for the exact quantitative use of a failed cycle.

## 2. Reusing upper certificates

Use the fractional minimal rank of [Grossmann and Woerdeman](https://arxiv.org/abs/1710.07343),

$$
f(M)=\inf_{d\ge1}\frac{c(M\otimes_s I_d)}d.
$$

Each prescribed entry $m$ becomes $mI_d$ and each blank becomes an entirely free block. In particular $f(T_m)=m$ by a forced block triangle. A block certificate of width $r$ consists of rational matrices $U_i$ of size $d\times r$ and $V_j$ of size $r\times d$ with $U_i V_j=M_{ij}I_d$ on all prescriptions.

**Transfer lemma.** If a completion of $N$ has a factorization of width $h$, then

$$
c(M\otimes_s N)\le r\left\lceil h/d\right\rceil.
$$

Split each old row and column factor into successive length-$d$ pieces with zero padding. For a new row $(i,I)$ send each old row piece $u$ to $u U_i$. For a new column $(j,J)$ send each column piece $v$ to $V_j v$. Concatenate matching pieces. At a prescribed position the pairing of each piece has been multiplied by $M_{ij}$. Summing gives the required product.

Iterate from width one. With $\tau=r/d>1$ the recurrence $h_{n+1}\le\tau h_n+r$ gives $h_n=O(\tau^n)$. For $\tau=1$ it gives $O(n+1)$. Every nonzero prescription requires $r\ge d$, and the all-zero case is immediate. Taking roots and the infimum proves $\gamma\le f$.

In fact

$$
\gamma(M)=\inf_n f(M^n)^{1/n},
\qquad \gamma(M\otimes_s I_d)=d\,\gamma(M).
$$

The first formula squeezes $f(M^n)$ between $\gamma(M)^n$ and $c(M^n)$. For the second, $c(M^n\otimes_s I_{d^n})\ge d^n f(M^n)$ gives the lower bound, and ordinary tensoring with the identity gives the upper bound.

**Interpolation.** Suppose the prescribed cells of $M(z)$ are polynomials of degree at most $l$, with the same blank pattern, and a width-$r$ certificate at a fixed block size $d$ exists for infinitely many rational $z$. For each $n$ choose $ln+1$ such values. Take completions of the powers by the transfer lemma and interpolate at zero. Each prescribed product has degree at most $ln$. Nothing is required of the values at blanks. The rank of the resulting linear combination is at most the sum of the ranks, giving $\gamma(M(0))\le r/d$.

## 3. A cycle with and without zeros

Prescribe a single $2k$-cycle with unequal alternating products. Its rate is $k/(k-1)$ by [the cycle argument](powers.md). For all labels nonzero the fractional minimal rank $k/(k-1)$ is already [Grossmann and Woerdeman, Theorems 3.1 and 3.2](https://arxiv.org/pdf/1710.07343#page=7). We give explicit factors at every block size to improve finite upper bounds for powers.

Scale rows and columns along a spanning path to put ones on the diagonal and at $(i+1,i)$, $1\le i<k$. Let the last entry $(1,k)$ be $b\ne0,1$. At any block size $1\le d\le k-1$, start from $D=[I_d\mid\mathbf1]$. Any $d$ columns are independent. For $U_i$ multiply the first $\min(i-1,d+1)$ columns by $1/b$. Take $V_i$ to be its right inverse supported off column index $\min(i,d+1)$, using the inverse of the other $d$ columns. Then $U_iV_i=I_d$, and the column changed on passing to $U_{i+1}$ is ignored. At the wrap the same rule gives $U_1V_k=bI_d$, also when $k=d+1$ and the last column has yet to change.

This gives width $d+1$ for a block of length $d$. Group an arbitrary input width $h$ into full blocks of $k-1$ and at most one shorter block. The new width is exactly $\lceil kh/(k-1)\rceil$ in this construction. For one identity amplification this is optimal by the supported cycle test and identity scaling. For successive strict powers it gives an **upper bound**. With $k=3$ the widths start $2,3,5,8,12$.

If any label on the unbalanced cycle is zero, the other alternating matching has all labels nonzero. That zero forces a triangular two-by-two block minor with nonzero diagonal. Thus $f\ge2$. Two generic row coordinates per row with any pair independent let each column meet both of its prescriptions, so $f=c=2$. But replacing all zero labels by a variable and interpolating preserves the upper rate $k/(k-1)$. This exhibits $\gamma<f$ for $k>2$ in the exponential regime.

## 4. Equal rates and an obstruction at every finite length

Consider the rational table

$$
M=\begin{pmatrix}
1&0&0& * &1\\
0&1&0&0& * \\
0&0&1&1&-1\\
 * &1&0&2&0\\
1&1& * &0&1
\end{pmatrix}.
$$

Write $I$ for $I_d$. In $M\otimes_s I_d$ the first three block rows and columns give a $3d$-identity. Rank $3d$ would force the lower right block to equal

$$
\begin{pmatrix}X&I&0\\I&I&-U\end{pmatrix}
\begin{pmatrix}Y&I\\0&-V\\I&-I\end{pmatrix}
=\begin{pmatrix}2I&0\\0&I\end{pmatrix}.
$$

Consequently $X=V=U=Y$ and $X^2=2I$. For odd $d$ a rational determinant cannot square to $2^d$. For even $d$ take copies of the rational block $\left(\begin{smallmatrix}0&2\\1&0\end{smallmatrix}\right)$. For odd $d$ add one scalar one and correct its single missing unit with an extra rank-one term. This proves

$$
c(M\otimes_s I_d)=3d+(d\bmod 2).
$$

There is a rank-three completion over $\mathbb Q(\sqrt2)$, so no fully specified rational rectangle has rank greater than three. Thus $q(M)=3$, $c(M)=4$, and the size-two certificate gives $\gamma=f=3$. Yet $M^n$ contains $M\otimes_s I_{3^{n-1}}$ as a restriction. Since $3^{n-1}$ is odd,

$$
3^n+1\ \le\ c(M^n)\ \le\ 4\cdot 3^{n-1}.
$$

The upper bound iterates the size-two certificate starting at width four. Every finite batch misses the adaptive exponent, even though the exponential rates agree. This example uses only elementary rational linear algebra.

More generally the values of $\Lambda,f,\gamma$ for rational prescriptions are unchanged by extending the ground field in characteristic zero. A finite rank witness or upper certificate over an extension is a finite collection of polynomial equations and inequations over $\mathbb Q$. Replace inequations by inverse witnesses. By the [weak Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV) a solution exists over a finite extension. Replacing every scalar by the matrix for multiplication on that extension multiplies ranks and block sizes by the same degree and sends each rational constant to a scalar matrix. This proves the assertion for $\Lambda$ and $f$. The formula using $f(M^n)$ gives it for $\gamma$. The one-use $c$ can change, as the table shows.

## 5. A graph example with genuinely different rates

For $P(G)$ as in [Products](products.md), $f(P(G))$ is the [fractional Haemers bound](https://arxiv.org/abs/1802.00476). For a vertex-transitive graph on $m$ vertices the test parameter satisfies

$$
\Lambda(P(G))=\frac{m}{\mathcal H_f(\bar G;\mathbb Q)}.
$$

Indeed scaling keeps only diagonal blocks of a test. Their total rank divided by test rank is its ratio. Direct-sum copies permuted by every automorphism, so each diagonal block has the same rank and the ratio is unchanged. Compress each diagonal block of positive common rank to an identity of that size by independent left and right maps. The result fits $\bar G$ at no greater total rank. Conversely any such fitting matrix gives a supported test. A zero numerator needs no compression.

A separate example needs no transitivity assumption. Take $m$ rational rays in dimension $r$, covered by orthogonal bases with each ray occurring $d$ times. Join pairs of orthogonal rays in $G$. The Gram matrix is supported on the prescribed positions of $P(G)$. It has rank $r$ and becomes an invertible diagonal matrix under scaling. This gives $\Lambda\ge m/r$. Assign each ray's $d$ copies to its containing bases using the corresponding distinct unit coordinates in a space of dimension $md/r$. Two distinct nonorthogonal rays never share a base. This gives the matching upper certificate $f\le m/r$.

The [18-vector construction of Cabello, Estebaranz and García-Alcaine](https://arxiv.org/abs/quant-ph/9706009) motivates the following parity fixture. The code searches among the 24 unoriented rays with coordinates $0,\pm1$ and one, two or four nonzero coordinates in dimension four. It finds 18 rays in nine bases, each ray appearing twice. All orthogonal pairs are taken as edges. An independent set can meet each of the nine bases at most once, forcing size at most four. A four-element witness attains this. Hence for this graph

$$
q(P(G))=4,\qquad \Lambda(P(G))=\gamma(P(G))=f(P(G))=9/2.
$$

In particular the ratio of fixed to adaptive costs at power $n$ is at least $(9/8)^n$. The zero pattern, the choice of product and the Gram certificate all matter.

## 6. Replay

[amplify.py](../checks/amplify.py) implements the factor transfer, rational lifts and search over small rays. [amplify_check.py](../checks/amplify_check.py) verifies 180 cycle lifts, nonzero and zero-label products, 13 block sizes for the quadratic example, the first two powers of the 18-ray example, and 66 supported tensor tests. The [evidence](../evidence/amplify_check.json) records the actual widths constructed. Unmatched upper and lower bounds are reported separately.
