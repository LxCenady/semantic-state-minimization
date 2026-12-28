# Nested domains under repeated strict composition

Suppose the sets of prescribed columns of a rational partial matrix $M$ are nested by inclusion. Let $r=q(M)$ be its adaptive exponent and $s=c(M)$ its fixed rational width, as in [the two storage models](fixed.md). Use the [strict product](products.md), which requires every factor to be specified before prescribing a product entry. The question is whether one fixed coordinate system can be shared across a batch of $n$ jointly indexed event types and actions.

**Theorem.** If $r>0$, then for all $n\ge1$,

$$
r^n\ \le\ c(M^{\otimes_s n})\ \le\ r^n+n(s-r)r^{n-1}.
$$

In particular the fixed width per factor, measured by the $n$-th root, converges to $r$. This is an exact rational construction. It never approximates a stream answer. The bound can be tight for every $n$. If $r=0$ the zero completion suffices for all powers.

## 1. Elimination gives intervals

Reorder columns so that each row is specified on a prefix $1,\ldots,t$. Ignore rows with no prescriptions. Process rows in decreasing $t$. Within one length any order works.

For each row, eliminate previously selected pivots in increasing pivot-column order within its prefix. Every earlier row used in this operation is defined throughout that prefix. If the residual is nonzero, normalize its first nonzero entry, at column $a$, to one and keep it. Associate to this new residual vector the closed interval $[a,t]$. All pivot columns are different.

**There are exactly $s$ intervals.** Each original row is a linear combination on its domain of the selected residual vectors defined there. Extend residuals arbitrarily and use these same coefficients to get a completion. In the opposite direction take any completion and do the recorded row operations using whole rows. Each selected residual still vanishes before its pivot and is one at it. Ordering by pivot gives an upper triangular minor with unit diagonal. Thus the number of residuals is the minimum completion rank.

**The maximum number of intervals through a position is $r$.** At a cut $j$, keep rows defined through column $j$ and restrict to the first $j$ columns. Their rank is exactly the number of intervals containing $j$. The earlier elimination steps apply, and the surviving residuals are independent by their distinct pivots. Every fully specified rectangle is contained in one of these cut rectangles, taking $j$ to be its largest column.

The one-use statement is classical triangular completion in these coordinates. See [Woerdeman on minimal rank completions](https://arxiv.org/abs/math/0608130) and [Fractional Minimal Rank](https://arxiv.org/abs/1710.07343). The intervals also admit the language of [persistence module decomposition](https://arxiv.org/abs/1210.0819). No structure theorem for modules is needed here.

## 2. Reusing a fixed coordinate across a power

Greedily color the intervals in order of their left endpoints, using a color whose preceding interval ends strictly before the new start. At most $r$ colors suffice since all unavailable colors have an interval through the new start. Within each color number the intervals from left to right starting at zero. Write $m_c$ for the number in color $c$, so $\sum_c m_c=s$.

An original row ending at $t$ can use only residuals whose intervals contain $t$. A nonzero residual contribution to column $j$ inside its prescribed domain requires an interval containing $j$. Thus a row and a column each have at most one active interval in each color. Use the elimination coefficient on the row side and the residual entry on the column side. If the two intervals are the same, multiply these coefficients. If not, the contribution of this color is zero. Summing over colors gives the prescribed entry.

The crucial order property is that at a prescribed pair $j\le t$, for every color with two active intervals the row interval number is at least the column interval number. For $n$ simultaneous factors and a tuple of colors $(c_1,\ldots,c_n)$, equality of the row and column interval numbers in **every** component is therefore equivalent to equality of their **sums**. There is no cancellation of opposite discrepancies.

Give the factorization one coordinate per tuple of colors and possible sum. The row places the product of its coefficients at its own sum, and zero elsewhere. The column does likewise. Omit a tuple if any corresponding coefficient is absent. The dot product is correct at every prescribed cell. Elsewhere its value gives a permitted completion. The coordinate count is at most

$$
\sum_{c_1,\ldots,c_n}\left(1+\sum_{i=1}^n(m_{c_i}-1)\right)
=r^n+n(s-r)r^{n-1}.
$$

For the lower bound take the product of fully specified rectangles attaining rank $r$. This proves the theorem.

An alternative description assigns a monomial $z^a$ to a row coefficient at interval number $a$, and $z^{-b}$ to a column coefficient at number $b$. At prescribed cells all exponents are nonnegative and the constant term is correct. The proof above extracts that coefficient without interpolation and counts the exponents separately for each tuple of colors. The more general technique of turning a degeneration into a bound on exact tensor powers is classical. See [Le Gall's tutorial on border rank](https://www.issac-conference.org/2014/tutorials/ISSAC2014_tutorial_handout_LeGall.pdf). Here the uncontrolled entries really are free variables, not errors in the prescribed cells.

## 3. Sharp examples and the role of zero

Let $T_m$ have ones on its diagonal, zeros strictly below and blanks above. Its adaptive exponent is one, and its fixed width is $m$. Its strict $n$-th power has prescriptions precisely when the column tuple is coordinatewise at most the row tuple. The theorem gives width at most $1+n(m-1)$. Any monotone grid path from $(1,\ldots,1)$ to $(m,\ldots,m)$ increasing one coordinate at a time forces a triangular minor of that same size.

Replacing each scalar position by a fully specified identity block of size $r$ on the diagonal, zero blocks below and entirely blank blocks above multiplies that lower bound by $r^n$. The one-use parameters are $s=mr$ and $r$, so the bound remains tight.

For the absorbing product, even the scalar example behaves differently. Two distinct index tuples have a prescribed zero whenever some row coordinate is larger than its column coordinate. In lexicographic order the entire strict lower triangle is therefore zero. The diagonal is one. Every completion has full rank $m^n$. The two products give linear versus exponential fixed width on the same input.

## 4. Replay

[chains.py](../checks/chains.py) constructs the row and column factors without a completion solver and checks every required product entry. The [run record](../evidence/chains.json) covers 405 powers of 135 random small matrices, 56,839 prescribed entries, four path lower bounds and rejection of an incomparable pair of domains. For $m=5,n=3$ the separate fixed bases would give $125$ coordinates. The constructed basis has $13$, a monotone path proves optimality, and the adaptive exponent is one.

The nested hypothesis makes the row operations valid on the whole later prefix and prevents cancellation of interval displacements. [An unbalanced six-cycle](powers.md) disproves exponent equality for general strict products.

[Levels.lean](../lean/Levels.lean) verifies the equality-of-sums argument used for each tuple of colors. The [block lower and upper certificates](amplify.md) distinguish strict powers from identity amplifications.
