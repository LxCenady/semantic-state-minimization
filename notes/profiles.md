# Which optimal memory curves can a stream produce?

Fix the deterministic integer-register model and the two state counts in [Computing optimal state counts](affine.md). An answer is specified after every word. A design that knows the deadline $H$ attains the optimal cumulative counts $M_H(N)$ simultaneously for every prefix cutoff $N$. A machine that must work indefinitely attains $U(N)$. This note characterizes the leading **whole curve**, including the converse problem of generating a program with a prescribed curve.

Suppose $U(H)=\Theta(H^d)$ for $d>0$. Define

$$
F(s)=\lim_{H\to\infty}\frac{M_H(\lfloor sH\rfloor)}{U(H)},\qquad 0\le s\le 1.
$$

This normalization keeps the endpoint saving visible. In the vote example $F(s)=\min(s,1/2)$. In the swap example $F(s)=s^2$.

## 1. Characterization

For rational $\lambda_i\ge1$, let

$$
J_\lambda(s)=d!\,\mathrm{vol}\{y\in\mathbb R_{\ge0}^d:
                 \sum_i y_i\le s,\ \sum_i\lambda_i y_i\le1\}.
$$

**Theorem 1.** At degree $d$ the possible curves are exactly the finite convex combinations of $J_\lambda$ with rational weights. The convergence error is uniformly $O(1/H)$ on $[0,1]$ for each fixed program. For a finite answer alphabet use only $\lambda_i>1$. Conversely every combination satisfying that strict condition is realized with Boolean answers. All constructions use a binary input alphabet, finite control and $d$ integer registers with translations only. A scalar integer answer suffices for the unrestricted version.

**Consequences.**

* $F(s)=s^d$ on some initial interval. In the variable $s^d$ the curve is nondecreasing and concave.
* $F(1)$ is rational. Every rational in $(0,1]$ is attainable, and for finite answers precisely those in $(0,1)$ are attainable. Indeed $J_\lambda(1)=1/\prod_i\lambda_i$. For a target $r<1$ and $d>1$, take the first $d-1$ slopes rational just above one and the last equal to the rational needed for product $1/r$.
* For finite answers and positive degree there exists a constant $c<1$ such that for all large $H$, $M_H(\lfloor cH\rfloor)=M_H(H)$ **exactly**. All state configurations needed through the deadline are already present among earlier histories. The saving in the total number of states can be arbitrarily large as a factor across programs. The saving in bits is bounded for each fixed program.
* The program-to-curve and curve-to-program statements concern asymptotic counts. A normalized curve alone does not determine the finite counts, the unnormalized leading coefficient, the transition cost or the program.

## 2. Necessity from the two times

Every permanent name has a first reach time $a$ and a first forcing horizon $b\ge a$. On a disjoint simple linear piece of the joint graph these are

$$
a=a_0+\sum_i A_i z_i,\qquad b=b_0+\sum_i B_i z_i,\qquad z_i\in\mathbb N,
$$

where $B_i\ge A_i>0$. Distinct parameter tuples count distinct names. For finite answers every period has **strict** inequality. Otherwise fix all other parameters. Infinitely many names would have the same finite observation budget $b-a=k$. Each name must differ from every earlier name on some word of length at most $k$. There are only finitely many answer trees of that depth. This contradiction applies to every positive-dimensional piece, including pieces below degree $d$. Taking a maximum of $A_i/B_i$ over these finitely many periods and allowing for the base offsets proves exact early saturation.

In a dimension-$d$ piece put $y_i=A_i z_i/H$, $\lambda_i=B_i/A_i$. The constraints $a\le\lfloor sH\rfloor$ and $b\le H$ give the two half-spaces in $J_\lambda$ up to base offsets of order $1/H$. In unscaled coordinates all these regions lie in a box of side $O(H)$. Unit cells meeting any facet or changed by the offsets lie in finitely many slabs of bounded thickness and volume $O((H+1)^{d-1})$, uniformly in $s$. Thus the contribution is

$$
\frac{H^d}{d!\prod_i A_i}J_\lambda(s)+O(H^{d-1}).
$$

Divide the sum by $U(H)$. Lower-dimensional pieces vanish and the mixture weights are proportional to $1/\prod_i A_i$. This proves necessity.

## 3. An intrinsic version and a recognition test

Let $W$ be uniform on the simplex $\{w\ge0:\sum_i w_i=1\}$. Slicing a point by radius $\sum_i y_i$ and direction $W$ yields

$$
J_\lambda(s)=\mathbb E\min\big(s^d,(\lambda\cdot W)^{-d}\big).
$$

So each curve has a probability measure $\mu$ on $[1,\infty)$ with
$F(s)=\int\min(s^d,t^{-d})\,d\mu(t)$. This measure is **unique**. At $s=1/x$ the left derivative divided by $d s^{d-1}$ gives $\mu([1,x])$. In particular, the distribution can be recovered from the curve even when several program decompositions give the same result.

**Theorem 2.** At fixed $d\ge1$, the possible measures are precisely finite sums of the following parts, of total mass one.

* Atoms at rational positions at least one, with positive rational masses.
* On finitely many disjoint bounded open intervals with rational endpoints at least one, strictly positive polynomials with rational coefficients and degree at most $d-2$. Outside those intervals the density is zero. This part is absent for $d=1$.

For finite answers require the support to be bounded away from one. Interval endpoints can be excluded without affecting any density. In particular a rational polynomial density with an isolated irrational zero in its interior may be impossible even when it is nonnegative. Equality here is equality of measures, independent of the value assigned at one point.

**Proof of necessity.** A tuple of equal slopes yields an atom. For more than two different slopes, cut the directional simplex along an edge joining a minimum value $a$ and a maximum value $b$. Choose the point of an intermediate slope $c$ on this edge. Joining this point to the other vertices partitions the simplex into two simplices with relative volumes $(c-a)/(b-a)$ and $(b-c)/(b-a)$. The first replaces one occurrence of $b$ by $c$, the second replaces one $a$ by $c$. Recurse. With the same extrema the number of their occurrences decreases, and removing an extremum decreases the number of distinct values. All mixing weights are rational.

For two slopes $a<b$ with $j+1$ of the $d$ copies equal to $b$, the sum of the corresponding directional coordinates has the beta distribution with parameters $j+1,d-1-j$. This follows by multiplying the volumes of the two simplex slices with totals $u$ and $1-u$ and normalizing. With $u=(t-a)/(b-a)$ the density in $t$ is

$$
\frac{d-1}{b-a}\binom{d-2}{j}u^j(1-u)^{d-2-j},\qquad a<t<b.
$$

This is positive throughout the interval. Refining at every endpoint gives the required description. The formula also shows $F$ is piecewise polynomial in $s$ with rational coefficients. In the integral, powers $t^k$ from the density have $k\le d-2$, so no logarithm occurs.

**Sufficiency.** Put $n=d-2$ when densities occur. On an interval $[l,r]$ write the density in the Bernstein basis of degree $n$ using $u=(t-l)/(r-l)$. Whenever all coefficients $c_j$ are nonnegative, take the two-slope terms above with weights $(r-l)c_j/(d-1)$. These give the density exactly.

Finite rational subdivision always achieves nonnegative coefficients for a polynomial positive in the open interval. Near a zero at the left endpoint factor out $(t-l)^k$ and use positivity of the remaining factor at $l$. On a sufficiently short interval its Bernstein coefficients at degree $n-k$ are positive by continuity. Multiplying by the endpoint factor preserves nonnegativity at degree $n$. The right endpoint works in the same way. Subintervals of an interval with nonnegative coefficients retain nonnegative coefficients, by expanding each of the two original affine coordinates in the new coordinates with nonnegative coefficients. On a compact subinterval away from zeros the coefficients converge uniformly to local values as the mesh shrinks. Thus repeated bisection terminates, using rational arithmetic. Atoms use equal slopes. This proves sufficiency together with the binary construction below.

For example, on $(2,3)$ a density proportional to $(2t-5)^2$ is allowed at degree four by splitting at $5/2$. A density proportional to $(t^2-5)^2$ on the same interval is impossible at any degree. The irrational zero lies inside a rational cell of any proposed partition, and two polynomial densities equal almost everywhere in that cell are the same polynomial. A positive mixture cannot have that interior zero. For a nonatomic part of maximum piece degree $k$, the least possible degree is $k+2$ when the support and positivity tests pass. A purely atomic distribution already works at degree one.

## 4. Realizing one tuple

Sort the slopes. Write $\lambda_i=(A_i+D_i)/A_i$ with coprime integers $A_i\ge1,D_i\ge0$. Let $z$ be the number of unit slopes, so $A_i=1,D_i=0$ for $i\le z$. First suppose $z<d$.

Write $[n]=0^n1$. Choose nonnegative integers $x_1,\ldots,x_d$. The binary words at which a response is possible are

$$
[A_1 x_1]\cdots[A_d x_d]\ [D_d x_d]\cdots[D_{z+1} x_{z+1}].
$$

The first $d$ runs fill registers and the remaining runs drain them in reverse order. For $i>z$, register $i$ receives $D_i$ per filling zero and $-A_i$ per draining zero. At the end require all these registers to be zero. Coprimality enforces the displayed multiples. The $z$ remaining registers just count filling zeros. When $z=0$ the response is one. For $z>0$ allow another $h$ zeros for $0\le h<z$ and return $1+x_{h+1}$. All other answers are zero. In particular the marker pattern is part of the input. There is no test of a register during an update.

For $z=0$ this is also a bounded deterministic one-turn pushdown language. A stack can record one token per group of $A_i$ filling zeros, with separators, then consume those tokens in groups of $D_i$ draining zeros. The constant divisibility checks use finite control.

Only two phases supply degree $d$. During earlier fills fewer than $d$ amounts have been chosen. After the first drain, completed matching runs are forgotten. Any mismatch makes the residual identically zero. During later drains only the previous amounts and one remaining demand matter. Terminal probes keep at most $z<d$ amounts. Each lower-dimensional phase contributes $O((H+1)^{d-1})$ residuals reached through $H$.

In the last fill the coordinates are $x_1,\ldots,x_{d-1}$ and the number $p$ of zeros already read in the current run. In the first drain they are the same earlier coordinates and the remaining demand $t$ of draining zeros. Future success requires a nonnegative integral demand. For $t\ge0$ the earliest completion of the last fill that can leave this demand uses $x_d=\lceil t/D_d\rceil$ and has already consumed $D_d x_d-t$ draining zeros.

Let $A\cdot x$ and $(A+D)\cdot x$ in the next table sum over $i<d$ only. The two leading times are as follows, up to bounded constants independent of all amounts.

|Phase|First reach $a$|First forcing horizon $b$|
|---|---|---|
|Last fill|$A\cdot x+p$|$(A+D)\cdot x+\lambda_d p$|
|First drain|$A\cdot x+(A_d/D_d)t$|$(A+D)\cdot x+((A_d+D_d)/D_d)t$|

To justify $b$, a dead prefix of bounded length is available. A name reached later must enable at least one nonzero answer to distinguish itself from that prefix. Conversely take a shortest successful continuation, finishing the last fill at its next multiple if necessary. Its number of remaining separators identifies the phase. Its run lengths determine every earlier matched amount and either $p$ or $t$. If $z>0$, append up to $z-1$ probing zeros to recover the free coordinates as well. These tests distinguish the name from *every* different residual within bounded extra length. The finitely many earliest exceptions do not affect the estimates.

Both phases have the same slope tuple in the counting argument of Section 2. Their contributions to the leading coefficient of $U$ sum to

$$
\kappa_\lambda=\frac{A_d+D_d}{d!\prod_i A_i}.
$$

For all unit slopes use a different device. It cycles through $d$ registers on symbol one, increments the current register on zero and always reports one plus the current value. Residuals are precisely the vectors in cyclic order starting at the current register. A bounded number of ones reveals the whole vector. Every vector can be reached with its coordinate sum plus at most $d$ steps, by filling the registers in order and returning to the initial position. Here $\kappa_\lambda=1/d!$ and $F(s)=s^d$.

## 5. Mixing tuples on a binary alphabet

For rational weights $w_j$ take integer numbers of copies proportional to $w_j/\kappa_j$. Use distinct fixed-length binary selectors. Invalid selectors lead to a dead response. To keep successful continuations separate across run-based copies, append one extra run $[j]$ specific to the copy between the last drain and any probes. In either dominant phase there are at least two remaining separators and the gap between the last two specifies $j$. Positions inside this extra run have at most $z$ free values. Distinguish the cycling copies by encoding their index modulo the number of copies in their always-positive integer readouts. No run-based residual can stay positive on arbitrarily long sequences of ones.

Only finitely many selector prefixes precede a branch. Cross-branch comparisons still cost at most the shortest success length plus a bounded constant in the two dominant phases. In detail, each selector prefix with a possible positive response has some fixed positive test. It already distinguishes a branch whose shortest success is longer. If the shortest success is bounded, the family of successful probe words of bounded length is finite and its answers determine the whole branch key. For each fixed selector prefix this leaves at most finitely many exceptional keys that could agree on those probes. Actual coincidences affect only finitely many residuals. The other exceptions have fixed finite distinguishing words. An always-zero prefix is covered by the dead-prefix argument. For cycling keys a bounded vector of probes determines the key directly. This proves additivity of the leading counts with the desired mixture weights.

## 6. Algorithms and checks

[horizons.py](../checks/horizons.py) builds rational mixtures, integrates the profile exactly, recognizes rational piecewise-polynomial densities on supplied cells using rational roots and Sturm tests, and generates binary register programs. Rational-root enumeration and integer multiplicities can be expensive. The generator has a configurable branch guard. [horizon_check.py](../checks/horizon_check.py) compares 682 values to a separate truncated-power formula for distinct slopes, checks 28 beta-density round trips, exercises a positive density requiring subdivision and tests the irrational obstruction. It compares the programs to literal parsing on 14,809 inputs, including targeted successful words. [Record](../evidence/horizon_check.json).

For a single Boolean branch an additional direct count is useful. In phase $i$ (one-based), set $S_i=A_i+D_i$. Each earlier vector $x_1,\ldots,x_{i-1}$ with $R=H-2d-\sum_{j<i} S_jx_j\ge0$ contributes

$$
2+S_i\lfloor R/S_i\rfloor
$$

to $M_H(H)$ across its fill and drain phases. The fill has one partial length zero and $A_i$ further lengths per permitted group. The drain has zero demand and $D_i$ further demands per group. Successful suffixes of distinct nonempty residuals are disjoint. Add the terminal state and, once necessary, the dead state. The latter is reached by length $d+1$ and is necessary by $H\ge2d+(d+1)\max_i S_i$, since every earlier viable prefix can then show success within $H-(d+1)$ letters. For $U(H)$ use shortest prefix lengths instead. Each drain demand with $\lceil t/D_i\rceil=k>0$ contributes an offset in $A_i k,\ldots,A_i k+D_i-1$ besides the fixed separators and earlier amounts. The checks compute both counts by integer convolutions through $H=65{,}536$ for four tuples.

Finally [affine_check.py](../checks/affine_check.py) compiles four synthesized programs through the general integer-set procedure, checks all eight simulations and tests two Boolean cases against the phase formulas. It compares 72 endpoint counts and matches the full sets of names at every horizon from the sufficient threshold by symbolic set equality. [Record](../evidence/affine_check.json). These checks complement the proofs, which cover arbitrary finite dimension.
