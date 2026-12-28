# A common linear update can separate two memory exponents

Let $M(H)=M_H(H)$ and $U(H)$ be the optimal cumulative state counts [with and without a known deadline](affine.md). Both machines answer after every word, including the empty word. The second must handle arbitrarily long continuations. Its states are counted only through length $H$.

The finite-monoid hypothesis ensured a common integer degree. Here is what happens when every letter instead uses **the same matrix** $A=I+L$ with $L^2=0$. In this note all inputs are binary, all registers start at zero, translations use only zero and one, transitions have no register tests, and the observation is Boolean. A finite control selects the translation and indicates when to apply the final conjunction of linear tests. All other observations are zero. Products $A^n=I+nL$ grow at most linearly, and registers are $O(n^2)$.

**Results.**

1. One language has $M(H)\sim 3H/2$ and $U(H)\sim 3H^2/8$. Its automaticity fails eventual quasipolynomiality.
2. For every rational pair $1\le\alpha\le\beta$ there is a fixed program of this kind with $M(H)=\Theta(H^\alpha)$ and $U(H)=\Theta(H^\beta)$. The number of registers and control states may depend on the pair.
3. For a different, fixed program with one integer parameter in its readout, it is undecidable whether its output is identically zero or it requires $\Theta(\log H)$ bits. This uses the classical DPRM theorem over the natural numbers.

The second result is a realization theorem. It makes no assumption that these are the only possible rates in the larger model.

## 1. Encoding with runs

Write a run of length $x$ as $0^x1$, allowing $x=0$. Require exactly a fixed number of complete runs and no trailing symbols. The control counts separators. For each run $i$ keep a count $C_i$ of its zeros and a register $T_i$. At each symbol simultaneously add the old $C_i$ to $T_i$ and increment $C_i$ if the symbol is a zero of run $i$. Thus $T_i$ sums the numbers of later symbols over these zeros.

In two adjacent runs of equal length $x$, corresponding zeros are $x+1$ positions apart. Hence $T_1-T_2-x=x^2$. For four consecutive runs with lengths $x,y,x,x$, the first and third such runs are $x+y+2$ positions apart, the third and fourth $x+1$ apart. Therefore

$$
T_1 - 2T_3 + T_4 - x = xy.
$$

These identities hold for every prefix and suffix outside the indicated complete runs. All repetitions and computed values can be checked by linear equalities, with no product in the program's readout. [Moments.lean](../lean/Moments.lean) verifies the recurrence and both identities. [Axiom reports](../evidence/Moments-check.txt) cover these three statements.

## 2. A fully counted language

Consider exactly the three runs $(x,x,x^2)$ for $x\ge0$. The equality of the first two lengths and the square test above give a legal program. In this example a single accumulating register suffices if signed translations are allowed, by storing $C_1-C_2$ and accumulating it in place of $T_1-T_2$. We retain the nonnegative version throughout.

A residual language is the set of suffixes completing a prefix to acceptance. List the distinct nonempty residuals.

|Position|Key|Successful continuations|
|---|---|---|
|First run after $p$ zeros|$p$|$0^{x-p}1\,0^x1\,0^{x^2}1$ for $x\ge p$|
|Second run after $j$ zeros|$(x,j)$ with $0\le j\le x$|$0^{x-j}1\,0^{x^2}1$|
|Third run|remaining $t\ge0$|$0^t1$|
|Just accepted|one key|empty word|

Different nonempty residuals are disjoint, by the number of remaining separators and the displayed lengths. The empty residual first occurs at the word 10. For $H\ge11$ it contributes exactly one more state. In fact, all nonempty residuals first reached by length two have a successful suffix of length at most nine. Hence none can hide the empty residual at depth two. Every nonempty residual observed on a successful word of length at most $H$ forces a separate state, since its successful suffix separates it from all other residuals at earlier or equal depth. Residuals with no such successful word have empty truncated behavior. Those first reached after length two are covered by the empty residual.

Put $k=\lfloor\sqrt{H-2}\rfloor-1$, the largest $x$ with $x^2+2x+3\le H$. Then

$$
M(H)=(k+1)+\frac{(k+1)(k+2)}2+(k^2+1)+2
     =\frac32 H+O(\sqrt H).
$$

There are arbitrarily long plateaus. An eventually quasipolynomial sequence asymptotic to $3H/2$ has positive increment along each fixed residue step for all sufficiently large $H$, which contradicts these plateaus.

For $U(H)$ the first run has $H+1$ keys. The second has $\sum_{x=0}^{H-1}(1+\min(x,H-x-1))=H^2/4+O(H)$. Third-run keys form the union of integer intervals

$$
[\max(0,x^2-(H-2x-2)), x^2],\qquad 0\le x\le (H-2)/2.
$$

Consecutive intervals join through $x=\lfloor H/4\rfloor$, since the left endpoint for $x\ge1$ exceeds $(x-1)^2+1$ exactly when $4x>H$. This first part contributes $H^2/16+O(H)$. The remaining disjoint intervals have lengths $H-2x-1$ in integers, totaling another $H^2/16+O(H)$. Adding the two exceptional residuals gives $U(H)=3H^2/8+O(H)$.

At $H=65{,}536$ the exact counts are 97,414 and 1,610,678,277, or 17 and 31 bits. These are counts from the formulas. They refer to memory states under optimal encoding, independent of any particular hardware layout or time cost.

## 3. Prescribing both exponents

For $\alpha=\beta=1$ use equal runs $(x,x)$. There are $O(H)$ full residuals reached through $H$ and $\Omega(H)$ distinct visible first-run residuals. For $\beta>1$ choose integers $p,q,t$ with

$$
2\le q\le t\le p,\qquad p>q,\qquad
\alpha=p/t,\quad \beta=p/q.
$$

For example take twice a common multiple of the two numerators as $p$, then set $q=p/\beta$ and $t=p/\alpha$.

For $s\ge0$ choose $p-1$ integers $v_i$ between zero and $s$ inclusive. Write the following sequence of run lengths. The separators and all empty runs are mandatory.

1. One run of length $s^q$.
2. The $p-1$ payload runs $v_1,\ldots,v_{p-1}$, then a second copy in the same order.
3. For $j=2,\ldots,t$, four runs with lengths $(s,s^{j-1},s,s)$.
4. One final run of length $s^t$.

The first quadruple supplies $s$. Compare each subsequent second run to the previous quadruple's product expression. Check the two large runs against the corresponding product expressions, the equalities between repeated runs and the payload bounds. These are all linear checks on the final registers. For fixed parameters the total word length is $O((s+1)^t)$ uniformly over the payload.

**Lower bounds.** Cut after the first copy of the payload. Each $(s,v)$ has a successful continuation that distinguishes it from all other such prefixes. The continuation spells out $v$, certifies $s$, and forces the leading run to have length $s^q$. For the unrestricted problem take $s\le cH^{1/q}$, so these prefixes fit. For the bounded problem take $s\le cH^{1/t}$, so the *whole words* fit. A sufficiently small positive constant $c$ works for all large $H$. The sum of $(s+1)^{p-1}$ over the respective ranges gives $\Omega(H^{p/q})$ and $\Omega(H^{p/t})$.

**Upper bound for $U$.** Prefixes in the leading run give $O(H+1)$ keys. A viable prefix past its separator fixes $s\le H^{1/q}$. For each $s$ there are $O((s+1)^{p-1})$ distinct residuals during the two payload lists. During the first list remember the completed and partial lengths. During replay remember only the remaining amount in the current run and the later lengths, since the consumed entries have no further use. An inconsistent prefix always has empty residual. After replay, the residual is determined by $s$, the phase and progress in the current run. This gives at most $O((H+1)(H^{1/q}+1))$ additional keys through $H$. This is $O(H^{p/q})$ since $p\ge q+1$. Add the terminal and dead cases.

**Upper bound for $M$.** For counting nonempty truncated behaviors only prefixes with an accepting completion through $H$ matter. For each distinct full residual at most its earliest occurrence can supply a name. The remaining all-zero behaviors contribute at most one further name. Now $s\le H^{1/t}$ after the first separator. Payloads give $O(H^{p/t})$ keys. For each $s$ the quadruples occupy $O((s+1)^{t-1})$ symbols after the payload is forgotten. Summed over $s$ this is $O(H)$. In the final long run only the remaining number of zeros matters, with at most $H+1$ possibilities. The leading run and the exceptional states also fit in $O(H+1)$. This proves the asserted exponents.

In particular, the gap in optimal bits can be $(\beta-\alpha)\log_2 H+O(1)$ for any nonnegative rational difference. Each language is a subset of a fixed bounded expression $(0^*1)^m$.

## 4. An effective boundary

Fix a recursively enumerable, undecidable subset $D$ of the natural numbers. By the [Davis–Putnam–Robinson–Matiyasevich theorem](https://isa-afp.org/entries/DPRM_Theorem.html), it is defined by existence of natural witnesses for one fixed polynomial equation with parameter $n$. See also the [Coq formalization](https://arxiv.org/abs/2003.04604). Use addition, multiplication, constants and equalities by giving intermediate values their own variables and moving negative terms to the other side.

Give each variable a unary run. Check the designated input run against $n$. Append a quadruple $(x,y,x,x)$ for each multiplication gate, comparing those lengths to its operand runs and its product expression to the result run. All remaining equations are linear. Finally append two runs of equal arbitrary length $k$. Every update matrix is the same, and only the readout constant $n$ varies between instances.

If $n\notin D$ every observation is zero. Otherwise fix any successful witness prefix of length $C$. The prefixes obtained by appending $0^k$ are distinguished by the common test for each chosen $k$, namely $1\,0^k1$. For $k\le (H-C-2)/2$ these tests fit even on pairs of such prefixes. This gives $\Omega(H)$ states. Polynomially bounded registers in fixed dimension give $\Theta(\log H)$ bits in both models. A decision procedure for the two cases would decide membership in $D$.

Undecidability results for broad affine models are established, for example [Blondin and Raskin on affine VASS reachability](https://arxiv.org/abs/1909.02579). Here the reduction specifies a common matrix, deterministic binary input and the precise alternative in state growth. No claim is made about a complete classification of infinite matrix monoids. The proof uses natural-number Diophantine representability only.

## 5. Checks

[moments.py](../checks/moments.py) implements the common update and linear observations, the rational parameter construction and both square counts. [moment_check.py](../checks/moment_check.py) checks the output at every binary prefix through horizons 0 to 15, compares the bounded count against explicit suffix sets through 150, tests 1,936 product identities, 527 rational parameter pairs and 2,574 words for five programs including near misses. The [record](../evidence/moment_check.json) separates the enumerated tests from the larger formula evaluations. The asymptotic and undecidability arguments above are mathematical proofs. The finite tests check the implementations and examples.
