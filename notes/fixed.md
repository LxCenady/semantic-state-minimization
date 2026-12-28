# The cost of keeping counters fixed

The [stream theorem](memory.md) allows a counter to change its meaning when an action becomes infeasible. What happens if the counter definitions must be published once and used forever? This distinction changes both the optimum and the computational problem of finding it.

## 1. The same matrix, a second invariant

Let $P$ be the partial matrix derived from the required output in the stream theorem. Every blank may be completed independently over $\mathbb Q$. Define

$$
q(P)=\max\{\mathrm{rank}(P[I,J]):P[I,J]\text{ fully specified}\},\qquad
c(P)=\min_{\widehat P\text{ completing }P}\mathrm{rank}_{\mathbb Q}(\widehat P).
$$

A fixed summary has $k$ rational linear counters $Ax$ on the count vector $x$, plus any finite control of size independent of the horizon, with arbitrary readout. Each event adds the same column of $A$ throughout the computation. Both $A$ and the control are fixed for all stream lengths. The state may store scaled integer counters. It cannot encode a length-dependent radix in the counter definitions or use irrational coefficients to pack several counts into one real number.

**Theorem 1.** The least number of such counters is $c(P)$ for profile, value, any maximizing action, or all maximizers. The corresponding adaptive memory exponent is $q(P)$.

**Sufficiency.** Take a rational row basis of a minimum-rank completion. Maintain its evaluations and the actual support $C$. For every row of $P$ whose domain contains $C$, all its unspecified positions have zero counts. Its value is therefore a known linear combination of the counters. [Lemma 2 of the stream theorem](memory.md) and the readout there suffice.

**Necessity.** Take a specified row $v$ on a domain $S$. If $v$ does not lie in the row span of $A$ restricted to $S$, there is an integer vector $u$ supported on $S$ such that $Au=0$ and $v u\ne0$. Use rational nullspace elimination and clear denominators. Let $b$ exceed the number of control states. Choose an integer offset $x_0$ so that $x_0+tu$ is strictly positive on $S$ and zero outside it for $1\le t\le b$. The $b$ prefixes with counts $2(x_0+tu)$ have identical counters. Two must collide in the control. Their evaluations on $v$ differ. The separation lemma in the stream theorem produces a common suffix requiring incompatible answers, a contradiction.

For each row extend its representation in the restricted row span of $A$ to the same linear combination of the full rows of $A$. These extensions complete $P$ at rank at most $k$. The proof even allows the finite control to depend on the entire order of the prefix. This lower bound is about *one fixed additive map*. It does not rule out other memory models of the same bit size.

## 2. An explicit, unbounded separation

Use $m$ priority levels. Events at each level carry a plus or a minus sign. Each level has two actions, feasible only if no higher level has appeared. Each counts events of its own sign at its level. The required output is any maximizing action.

If the stream is nonempty, only the highest level seen can win. Keep its index and one signed counter, resetting on a new maximum and ignoring smaller levels. The counter compares the two signs. A majority test at one level proves the adaptive exponent is one, including for all ties.

On the first $i$ levels the exposed difference of the two actions at level $i$ is $+1$ on its plus event, $-1$ on its minus event and zero earlier. Restrict these $m$ rows to the plus columns. Every completion is upper triangular with diagonal ones, so at least $m$ fixed counters are needed. One difference per level suffices. The profile and value versions need two adaptive counters and $2m$ fixed ones. For the latter, the two unit rows of each top level are exposed, forcing a block triangular minor of size $2m$.

This example uses a growing menu to compare the coefficients of $\log n$. Control for the adaptive rule also needs the index of the top level. The claim is not a uniform constant-bit bound in $m$.

## 3. Every rational partial matrix occurs

**Theorem 2.** Given any rational partial matrix $B$, one can construct a finite menu such that all four tasks have adaptive exponent $q(B)$ and fixed counter requirement $c(B)$. Its size is polynomial in that of $B$.

Discard rows whose prescribed entries are all zero. Completing them by zero changes neither quantity. If all are discarded, use just a zero fallback. Otherwise add a zero fallback on the full alphabet. For each remaining row $b_i$ make an action feasible on its prescribed columns and one fresh private event $s_i$. On ordinary columns give it the prescribed scores. On $s_i$ give it the negative of one chosen nonzero specified entry $b_{ij_i}$. No other nonfallback action accepts $s_i$.

On the domain of $i$, only $i$ and the fallback survive. Both are exposed, since the row takes values of opposite signs. Hence each row, extended to its own marker, is a required direction even for choice. Conversely all directions required on smaller common domains are linear combinations of restrictions of these extended rows. The same reasoning applies to profiles and values. Thus it suffices to calculate the two invariants of the extended matrix.

A fully specified rectangle using a private column can involve at most one nonfallback row. Its rank is at most one. All old rectangles remain. For completions, append the negative of the completed column $j_i$ as column $s_i$. This meets the sole prescription and costs no additional rank. Restricting back proves the reverse inequality. Both invariants are preserved.

The construction allows signed payoffs. The priority example needs only zero and one.

## 4. A conditional consequence of a recent preprint

The following argument uses three fixed counters and a three-dimensional adaptive lower bound. A [separate reduction to two fixed counters](positive.md) now works even at adaptive exponent one. It uses a different construction.

The following implication separates an elementary equivalence from a substantial external theorem. No result about the decidability of rational equations is proved in this repository.

1. [Shitov, *How hard is the tensor rank?*, Theorem 7 and Section 4](https://arxiv.org/pdf/1611.01559#page=4) reduces simultaneous polynomial equations to rank-three completion. The constructed partial matrix contains a prescribed identity of size three. On these instances **at most three** and **exactly three** are equivalent. Take integer coefficients and completions over the rationals.
2. Theorem 2 above sends that partial matrix to a stream menu. A fixed summary with at most three rational counters exists exactly when the equations have a rational solution.
3. Conversely, checking for a rational completion of rank at most three can be written using unknown entries of two rational factors of inner dimension three and equations for specified positions. Clear denominators and, if desired, combine a finite system by summing squares.

Thus the decision problem for three fixed counters is computationally equivalent, under effective reductions, to rational solvability of polynomial equations. [OpenAI's October 6 preprint, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf) states that no algorithm decides rational solvability for integer polynomials in an input-dependent number of variables. **Using that theorem**, existence of three fixed rational counters is undecidable, even though the adaptive exponent is computable. [Zhi-Wei Sun's subsequent preprint](https://arxiv.org/abs/2610.20691) uses the same external result. We checked the upstream statements, not a complete independent proof of the arithmetic result.

**Even if the adaptive exponent is promised to be exactly three.** The identity in the reduction gives $q(B)\ge3$. Testing $q(B)>3$ only requires enumerating minors of order four. If true, the completion answer is already negative. Replace such an instance by the following fixed negative example. Place a fully specified $I_3$ and a four-by-four matrix with diagonal ones, zeros below it and blanks above it in disjoint blocks, leaving both cross blocks entirely blank. A fully specified nonempty rectangle uses just one block, so $q=3$. The triangular block forces completion rank at least four. Applying Theorem 2 now yields inputs with adaptive exponent exactly three in all cases. The issue is whether one fixed additive map can attain the known adaptive number.

The reduction to matrix completion and the adaptive formula stand independently of that preprint. This statement concerns synthesis of a single summary for all stream lengths. Any given finite horizon can be handled by finite storage, and a proposed rational matrix can be tested for the required row-span conditions.

## 5. What is inherited

[Bar-Yossef, Birk, Jayram and Kol](https://webee.technion.ac.il/people/zivby/papers/indexing/indexing.full.pdf) relate optimal linear index coding to graph minrank. Recovering a requested linear form from a linear message and known side information has the same row-span mechanism. Here a prefix support and its future extensions determine which forms are required. The lower bound has to survive arbitrary finite control and arbitrary decisions on ties.

[Kallaugher and Price](https://www.cs.utexas.edu/~ecprice/papers/turnstile-sketching.pdf) study when general stream algorithms can outperform linear sketches in other models. Our counters are exact fixed rational functionals on insertion counts, and the menu size is fixed while the horizon grows. Claims about general turnstile sketches or approximate recovery would require different arguments.

See [products of partial matrices](products.md) for the difference between extracting and generating an identity, and for two ways in which repetition changes the gap.
