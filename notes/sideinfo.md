# What short counts leave out

Two strings, 00001000 and 00010000, have identical counts of every contiguous substring of length at most four. Only the second has a one in an even position. The strings 1110011111 and 1111001111 also agree on all those counts. They differ in the maximum number of disjoint copies of 11. The two failures have different sizes. For a long input, increasing the window can shrink the uncertainty in the disjoint count by a large factor while leaving the positional count uncertain by a linear amount.

This note gives an algorithm to tell these behaviors apart from the transition table. It also treats decisions in which the desired output is just one winner. The [inverse problem](inverse.md) asks which sequences of savings can occur.

## 1. Input and result

Fix a **strongly connected**, complete deterministic machine with $q$ states $Q$, initial state $o$, alphabet $A$ of size $b\ge1$, and integer vector $w(p,a)$ on each transition $p\xrightarrow{a}pa$. Write $F_p(x)$ for the sum over the path spelling $x$ from $p$ and $F=F_o$. Rational weights can be scaled to integers. The full profile is $F(x)$. Three other readouts are the largest coordinate, any maximizing index, or the set of all maximizers. There is at least one index for a decision.

A one-pass algorithm may stop at **any** prefix through length $N$. At readout it is given

$$
H_K(x)=(\#_v(x))_{1\le |v|\le K},
$$

where occurrences are contiguous and overlaps count. The answer must be exact. Count all possible persistent memory configurations, including finite control, over all these prefixes. A design may depend on $N,K$ and the machine. The upper bound needs no clock and no access to the counts during input. The lower bound even allows the current length and current counts on each step. Neither grants access to earlier snapshots unless the algorithm saved them. We do not charge for calculating the readout or for the side information itself.

**Theorem 1.** There are computable integers $h\le r_K$ and a constant $C$ depending only on the fixed machine and readout. For $1\le K\le N/C$ the minimum state count is

$$
\boxed{\quad\Theta\left((1+N)^h(1+N/K)^{r_K-h}\right).\quad}
$$

The constants are uniform in $N,K$. When $h=0$ this holds for **all** $N,K\ge1$. The exponent sequence stabilizes by $K=q$. That cutoff is sharp. For the decision versions, even arbitrary history-dependent tie breaking costs the same order as reporting every winner. All exponents are computable in polynomial time from the finite machine without generating its strings of length $K$.

There are two effects of increasing $K$. Some dimensions disappear at discrete thresholds. Among those that remain, some cost only $\log_2(1+N/K)+O(1)$ bits each. Stabilization refers to the ranks, not the bit count. The formula with $h>0$ cannot extend unchanged to arbitrarily large windows. For instance $K\ge N$ gives the entire word.

## 2. Compute the ranks for a profile

All spans and dimensions are over the rationals. For each $j\ge0$ put two states in relation if they can result from reading **the same** $j$ letters starting in possibly different states. Let $E_j$ be the equivalence closure. Thus $E_0$ has one block. To obtain $E_{j+1}$, for each block and letter unite the images of all members under that letter, and take connected components. Images of a connecting path remain connected, which proves the recurrence.

The partitions refine because a common past of length $j+1$ gives one of length $j$. If a step makes no split, the recurrence makes no further split. There are at most $q-1$ strict refinements. One may process a spanning tree of each block. No list of contexts is needed. [Past.lean](../lean/Past.lean) checks the refinement, permanence of a plateau and finite cutoff. See its [axiom report](../evidence/Past-check.txt).

Normalize $w$ once. Find vector potentials $z(p)$ with $z(o)=0$ so that

$$
g(p,a)=w(p,a)-z(p)+z(pa)
$$

has the same sum over outgoing letters at every state. This is a square linear system with the common sum also unknown. In the homogeneous scalar system, the maximum and minimum of the potential force the common sum to vanish. An extremal value then propagates along every edge, so strong connectivity and the anchor force zero. This proves existence and uniqueness.

For $j=K-1$ set

$$
V_K=\operatorname{span}\{g(p,a)-g(t,a):p\,E_j\,t,\ a\in A\},\qquad r_K=\dim V_K.
$$

The last letter can be omitted since the sum of the differences vanishes. Use a tree in each block. Compute all ranks with one growing basis by traversing the partitions from fine to coarse. Only $q-1$ unions are needed after starting from singletons.

Use a second graph just for $h$. Its vertices are **ordered pairs**. On letter $a$, $(p,t)$ goes to $(pa,ta)$ with reward $w(p,a)-w(t,a)$. Let $D$ be the span of total rewards of directed cycles of this graph. Put $h=\dim D$. A cycle vertex admits arbitrarily long common pasts. Replacing $w$ by $g$ leaves cycle sums unchanged. Thus $D\subseteq V_K$ for every $K$.

Inside each strongly connected component a scalar weight has zero sum on all directed cycles exactly when it is a potential difference. For the forward implication, compare paths with common endpoints by appending a directed return. Hence one spanning forest with vector potentials suffices. Each remaining internal edge contributes its discrepancy with the tree potential, and the span of these discrepancies is $D$. Edges between components are ignored. The graph has $q^2$ vertices and $bq^2$ edges. Linear solves, basis updates and the graph steps take polynomial time, including rational bit complexity by ordinary determinant bounds. See [filtration.py](../checks/filtration.py).

### Example

A ten-state binary machine reports five quantities, in order, the number of ones, of 11, of 101, the maximum disjoint 11 count, and the number of ones in even positions. The fourth just keeps the current run parity and earns one for each completed pair.

|Free window|Full-scale dimensions $h$|Total dimensions $r_K$|Optimal states in the theorem's range|
|---|---:|---:|---|
|1|1|4|$\Theta(N^4)$|
|2|1|3|$\Theta(N^3)$|
|3 or larger|1|2|$\Theta(N(1+N/K))$|

For $K=\lfloor\sqrt N\rfloor$ this gives $1.5\log_2 N+O(1)$ bits. At $K=10^{50}$ the same rank calculation terminates after two strict refinements. The state formula at that window still requires a correspondingly large horizon.

## 3. The two linear tests

For a scalar row $u$, let $G=uF$. Two tests give the interpretations of the subspaces.

**Local score up to bounded error.** For $p\,E_j\,t$ and $a\in A$ form the rows

$$
B_{p,t,a}=e_p-e_t-e_{pa}+e_{ta},\qquad
Y_{p,t,a}=w(p,a)-w(t,a).
$$

Here $e_p$ is a state indicator. In both matrices it suffices to take the same spanning trees of the blocks. Then

$$
u\perp V_K
\quad\Longleftrightarrow\quad
Bv=Yu^{\mathsf T}\ \text{for some scalar state potential }v.
$$

One implication takes $v=uz$. For the converse, the corrected scalar increments are equal on $E_j$ blocks for each letter. The blocks form a deterministic quotient since each letter maps a block inside a single block of the finer $E_{j+1}$. This quotient is strongly connected. Normalize the corrected increments on the quotient and pull the potential back. Uniqueness of the normalized increments on $Q$ proves the implication. In particular

$$
V_K=\{c^{\mathsf T}Y : c^{\mathsf T}B=0\}
$$

by duality. This second computation supplies integral certificates after clearing denominators.

A local score is a linear combination of $K$-gram counts up to a bounded error for fixed $K$. After the first $j$ letters the state block is determined by the past $j$ letters, so the next corrected reward is a function of a $K$-gram. The prefix and the telescoping potential contribute the bounded error. For uniform bounds substitute the stabilization depth if smaller than $j$, using only shorter counts. Section 5 proves the converse even if the function of short counts can be nonlinear.

**Bounded loss at a cut.** We have

$$
u\perp D\quad\Longleftrightarrow\quad
\sup_{x,y}|G(xy)-G(x)-G(y)|<\infty .
$$

If all pair cycles have zero reward in direction $u$, remove cycles from any simultaneous path. Its discrepancy is bounded by the maximum absolute weight of a simple path. Apply this with start states $ox$ and $o$. Conversely every state is accessible. A uniform cut bound therefore bounds the discrepancy of any two starts on a common word. Repetition rules out every nonzero pair cycle. This is the bounded-defect, or quasimorphism, condition on the free monoid.

## 4. The encoder

Extend a basis of $D$ to one of $V_K$ and then to the entire output space. Use the dual rows scaled to integers. The first $h$ scalar scores are stored exactly in counters of range $O(1+N)$. The last rows, which annihilate $V_K$, need only a constant number of states each by Section 3. Given an estimate within $B$ of an integer, a residue modulo $\lfloor 2B\rfloor+1$ identifies that integer. The middle rows annihilate $D$. They need a more accurate estimate as $K$ grows.

Suppose $G(\epsilon)=0$ and the cut bound is $L$. For a nonempty word $v$ define $d(v)$ by subtracting the values with one endpoint deleted, then adding back the interior. For a single letter take $d(v)=G(v)$. Telescoping gives $G(x)=\sum_v d(v)\#_v(x)$ over all nonempty factors.

Cut $x$ into blocks every $K$ positions, with an offset uniform over the $K$ possible residues, keeping partial blocks at both ends. A particular occurrence of length $\ell\le K$ survives inside a block for exactly $K+1-\ell$ offsets. Longer occurrences never survive. Thus the average sum of block scores is the following deterministic function of the supplied counts.

$$
P_K(x)=\frac1K\sum_{1\le |v|\le K}(K+1-|v|)d(v)\#_v(x).
$$

The expected number of internal cuts is at most $N/K$. By the triangle inequality $|G(x)-P_K(x)|\le LN/K$. Store a residue with this error bound. The finite control follows the machine and adds the appropriate integer to each residue. The list of possible bases is finite as the partition stabilizes. This proves the uniform upper bound. [sideinfo.py](../checks/sideinfo.py) implements the encoder, readout and separating inputs.

## 5. Matching lower bound with real words

We build families of equal-length inputs with identical short counts, identical initial and final $j$ letters, and identical initial and final machine states. All are loops at $o$. These properties are preserved under concatenation within a given construction. The short counts of every extension by a common suffix agree as well. Hence even an algorithm receiving the free counts online must already have separated two prefixes if the readout can distinguish them later.

### One full-size dimension

Take a directed pair cycle at $(p,t)$ spelled by $v$ with reward $d$. Use fixed paths from $o$ to $p$, from $p$ to $t$, and from $t$ back to $o$. Put $v^{a+i}$ before the middle path and $v^{a+m-i}$ after it, where $a=\lceil j/|v|\rceil$ and $0\le i\le m$.

Each run has fixed boundary letters of length $j$. After the padding, adding one period adds the same short counts to either run. Moving one period between the runs therefore preserves all the required data and changes the score by $d$. Cost in letters is $O(K+m)$. Select $h$ independent directions of this type.

### One remaining dimension

Take an integral certificate $c^{\mathsf T}B=0$ and let $d=c^{\mathsf T}Y$. The following construction realizes **exactly** $d$ as a difference of scores of two words of length $O(K)$. The coefficients can be taken from a fixed finite list since the partitions stabilize.

Use a graph of contexts temporarily in the proof. Its vertices are $(p,s)$ with $|s|=j$ and $p$ possible after $s$. On a letter advance the machine and keep the last $j$ letters. Any vertex can reach any other in at most $q-1+j$ steps. Reach a preimage of the desired state and then spell its context.

Fix a lifted root by reading a word $z$ of length $j$ from $o$. For every lifted vertex $(p,s)$ choose an access path from the root with label $A_{p,s}$. From every state $p$ use a return word $R_p$ that starts with $z$, goes back to $o$ by a shortest path from $pz$, then spells $z$ once more. It returns to the lifted root from **every** possible history at $p$.

For a state $p$ with past $s$ compare the following two loops.

$$
A_{p,s}\ a\ R_{pa}\qquad\text{and}\qquad A_{p,s}\ R_p .
$$

Their score difference is $w(p,a)+f(pa)-f(p)$, where $f(p)=F_p(R_p)$. Their short-count difference has the form

$$
C(s,a)+H_K(R_{pa})-H_K(R_p).
$$

Indeed the access paths cancel. Any factor crossing from before a return into that return uses at most $j$ letters from it, which are fixed. Counting the inserted letter and the change in boundary factors therefore depends only on $s,a$.

For a pair with an actual common past $s$, subtract the comparison for $t$ from the one for $p$. The term $C(s,a)$ cancels. For any other pair in the same block, use a simple chain of at most $q-1$ actual pairs. The remaining expressions telescope along this chain. Finally multiply each comparison by its signed coefficient in $c$ and sum. All state potentials, including the return histograms, vanish by $c^{\mathsf T}B=0$.

Place positive loops on one side and negative loops on the other, repeating by the absolute multiplicities. Concatenate each side at the lifted root. The count of factors ending in each loop is independent of earlier loops since the incoming context is fixed. Prepend $z$ and append a common route back to $o$ on both sides. This produces actual equal-length words with the same short counts and boundaries and score difference $d$. There are a bounded number of loops of length $O(K)$.

Pick $r_K-h$ certificates independent modulo $D$. For each, concatenate $m'$ copies, varying how many are the first word rather than the second. This yields $m'+1$ independent settings at cost $O(Km')$.

### Packing

Concatenate all the families. Set $m$ a small constant times $N$ and $m'$ a small constant times $N/K$, with integer rounding. Taking $N\ge CK$ leaves room for every fixed connector and any fixed linear overhead in the following decision argument. Independence gives the product of distinct profiles in Theorem 1. When $h=0$ and $N<CK$ the claimed expression is bounded, so the trivial lower bound of one suffices.

In particular, for fixed $K$ a scalar score outside the local space has unbounded variation within count classes as their common length grows. An arbitrary nonlinear decoder of the counts alone cannot approximate it with a constant worst-case error. The [short test suite](short.md) bounds the witness length polynomially in both $q$ and $K$ and works simultaneously for all possible transition weights.

## 6. Values, winners and arbitrary ties

Work with **circulations** on the original labeled edges. These are edge counts with equal incoming and outgoing totals at every state. A strictly positive integral circulation can be spelled as a single closed walk from $o$ by an Euler tour. There exists a strictly positive circulation since every edge belongs to a directed cycle.

Each action gives a linear functional on circulations. Identify actions agreeing on every circulation and call a distinct functional exposed if it wins strictly over all the other distinct ones at some positive rational circulation. Keep one representative per exposed functional, in a list $E$. The maximum on any nonnegative circulation is attained by some representative, by small generic positive perturbations and continuity.

* For the **value** apply Sections 2–5 to the coordinates in $E$.
* For **one choice or all winners** apply them to the differences of these coordinates from one fixed representative.

These projections specify $h,r_K$ in Theorem 1. There is a subtlety on nonclosed inputs. Even an action losing on every positive circulation can be the only winner of a short input.

### Finite corrections

For each action $i$ some convex combination of the exposed scores dominates its score on **all** nonnegative circulations. To see this, take the compact section of the cone with total mass one. The maximum over exposed representatives of their differences from $i$ is nonnegative at every point of the section. The finite-dimensional minimax theorem exchanges the minimum over this section with the maximum over mixtures. All data are rational, so take a rational solution.

Let $c$ denote the resulting mixture minus action $i$ on edges. It has no negative directed cycle. Let $d(p)$ be shortest distances from $o$ with these costs. Every reduced edge cost $c(p,a)+d(p)-d(pa)$ is nonnegative. On a path ending at $p$ their accumulated sum $z_i$ equals the mixture of actual scores minus the actual score of $i$, less $d(p)$. Track $z_i$ exactly only through $-\min d$, with one overflow state thereafter. This is finite because the fixed costs are rational. On overflow the action is strictly below the mixture forever. Otherwise reconstruct its exact score or its difference from the reference. This includes actions which agree on all loops but differ on the current open path.

Exposure uses a linear program with flow conservation and strict comparisons scaled to gaps at least one. Equality of two functionals is tested on the circulation space. Mixtures and potentials can be found simultaneously by imposing the reduced edge inequalities. These polynomial-size descriptions avoid enumerating cycles. The small [reference implementation](../checks/decisions.py) uses simple cycles as an independent, explicit representation of the cone.

### Distinguishing two prefixes

Let the two packed loops have edge counts $x,y$, and put $\delta=x-y$. Compare their doubles. For value choose a positive integral circulation $w$ exposing a representative with nonzero slope on $\delta$. For choice there exist two exposed representatives with different slopes on $\delta$. Along a line segment between their positive exposing points some maximizing forms with different slopes must tie. Otherwise the maximizing slope would be constant along the segment. Choose a positive integral $w$ at such a tie, clearing denominators.

For sufficiently large integer $T$ the counts

$$
Tw-x-y
$$

are strictly positive and balanced. Spell them by one Euler tour. The doubled prefixes followed by this **same suffix** have circulations $Tw+\delta$ and $Tw-\delta$. For value, choose $T$ large enough to preserve the exposed winner and obtain different values. For choice, a winner common to both sides would maximize at the midpoint too. Every other midpoint winner would then have to tie it on both sides, since its two nonnegative gaps sum to zero. That contradicts the different slopes. Thus even an arbitrary tie rule must distinguish the memories.

Only finitely many exposing points and possible active sets are required. Select one positive integral witness for each realizable case. The needed $T$ and suffix length are then linear in one plus the length of the packed prefixes. This completes the proof. The midpoint argument also appears for independent events in [memory.md](memory.md).

## 7. Checks, scope and related work

* [The stream audit](../checks/sideinfo_check.py) compares normalized ranks and null relations on all 306 strongly connected labeled binary transition tables through three states, plus 60 seeded machines. An independent context-product computation uses cycle ranks before and after adjoining the profile to the $K$-gram counts. There are 1,027 comparisons with that expansion, 1,724 periodic families and 1,502 pairs from integral certificates. [Results](../evidence/sideinfo_check.json).
* [The decision audit](../checks/decision_check.py) checks both the numerical maximum and every tie. It also constructs positive integer circulations and spells the common suffix for 137 choice and 156 value separations. In 109 tested cases an action outside every exposed circulation class was the unique winner. [Results](../evidence/decision_check.json).
* [The inverse construction](inverse.md) includes sharp size examples. These notes concern information in persistent states. A large enumeration of candidate actions can still be prohibitive. The size of the free histogram can dominate every counter bound here.

Equality of $H_K$ is the established [k-abelian equivalence](https://arxiv.org/abs/1605.03319). The suffix partitions are related to [definite automata](https://cris.huji.ac.il/en/publications/the-theory-of-definite-automata/). Hartnick and Talambutsa study [factor counting functions modulo bounded differences](https://arxiv.org/abs/1508.03166) and give [efficient algorithms](https://arxiv.org/abs/2109.14947) when such counts are already the input representation. The problem here starts with a weighted controller and asks for exact additional streaming state, including directions that admit no finite counting representation even up to bounded error.

Cycle tests also occur in [variance and covariance of transducer outputs](https://arxiv.org/abs/1404.3680). [Additive register complexity](https://arxiv.org/abs/1304.7029) and [minimization of streaming transducers](https://arxiv.org/abs/2605.11190) address other resource models. The results above are proposed with these connections in mind. No priority claim is made.
