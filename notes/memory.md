# Exact memory for decisions that can become infeasible

**Research question.** A stream adds scores to a finite menu of actions. An event can also rule out an action permanently. What is the least state that lets us stop after any later event and still return the right decision?

Here is a family where looking at each decision problem separately misses the answer by an arbitrary factor. There are $m$ ordinary event types, with counts $x_i$, and $m$ switch types. Before any switch a temporary action worth two per ordinary event wins on every nonempty input. Switch $i$ removes it and all specialist actions except $i$. The remaining specialist scores $x_i$. A fallback scores the number of switches. A second distinct switch leaves only the fallback. At any fixed positive support, at most one independent score difference matters. Before the first switch all $m$ counts have to survive. A later switch can ask about any one of them.

This note derives a matrix from the event semantics. Its largest fully specified nonsingular square gives the exact leading coefficient of deterministic memory, including when the implementation can break ties arbitrarily. A [second note](fixed.md) studies the same matrix when counters must keep fixed meanings.

## 1. The stream model

Let $X$ be a fixed finite set of event types and $J$ a fixed finite set of actions. Action $j$ has domain $D_j\subseteq X$ and score vector $p_j\in\mathbb Q^{D_j}$. At counts $x\in\mathbb N^X$ it is feasible precisely when $\mathrm{supp}(x)\subseteq D_j$, and then earns $p_j x$. Each arrival increments one coordinate. Every word over $X$ is possible. Reordering a word leaves the valid answers unchanged. A machine may still use the order.

We allow four outputs. The **profile** lists all scores, marking infeasible actions. The **value** is the maximum feasible score. A **choice** is any maximizing action. The **winner set** lists all maximizing actions. Absence of any feasible action has a distinguished answer. The machine has to be correct whenever stopped. No outside counter supplies the current length. The finite description of the menu and of the machine is independent of the stream length.

For an integer horizon $n$, count the states of a deterministic one-pass machine for all words of length at most $n$. Even machines designed for the specified horizon are allowed. One state means one possible persistent memory configuration, including control. We measure persistent state, with no time bound on the transition function. In particular this is different from the number of gates needed to evaluate a score.

**Theorem 1.** For each output there is an effectively computable integer $r$ such that the optimum state count is $\Theta((n+1)^r)$, or equivalently $r\log_2(n+1)+O(1)$ bits. The constants may depend on the menu. An exact uniform implementation uses finite control and at most $r$ signed integer counters. The same exponent applies to any choice and to the complete winner set. This includes fixed-priority tie breaking. The lower bound for choice permits arbitrary order-dependent tie breaking.

## 2. A computable formula

For an event set $S$ keep the actions feasible throughout $S$. View their scores as vectors restricted to $S$ and identify equal vectors. A vector is **exposed on $S$** if some strictly positive rational vector on $S$ makes it strictly better than every other distinct feasible vector. Let $E_S$ denote those vectors. With no feasible action the set is empty. At empty support there is at most one distinct vector.

Taking a maximum over $E_S$ gives the right value everywhere in the nonnegative orthant on $S$. To see this, approximate the test point by strictly positive points outside the finitely many tie hyperplanes. Some one exposed vector wins along a subsequence and remains optimal at the limit. These witnesses can be rational by density. To compute exposure impose $x_i\ge1$ and $(p-q)x\ge1$ for every competitor $q$ distinct from $p$. Strict homogeneous inequalities can be scaled to this system.

Define the following local spaces over $\mathbb Q$.

|Output|Generators of $L_S$|
|---|---|
|Profile|All feasible vectors on $S$|
|Value|$E_S$|
|Choice or winner set|Differences $u-v$ with $u,v\in E_S$|

For a prefix supported on $C$ define

$$
V_C=\sum_{S\supseteq C} L_S\big|_C,\qquad
r=\max_{C\subseteq X}\dim V_C.
$$

Restriction drops coordinates outside $C$. The sum denotes the span of all the indicated restricted vectors. The order of operations matters. Take the union of the future tests **before** computing a dimension. The opening example has maximum local dimension one for choice, while $V_C$ on the ordinary symbols contains all $m$ coordinate vectors.

### A polynomial-sized partial matrix

It looks as though the formula requires separate exposure tests on every subset. The following construction avoids that enumeration in the matrix itself.

* For profiles include each score on its own domain.
* For values take each distinct domain $D_j$. Insert the exposed scores on that domain.
* For choices and winner sets take every $D_i\cap D_j$, including $i=j$. On each such domain insert the exposed scores minus any one reference exposed score on the same domain. Skip empty lists.

A row has specified entries throughout its indicated domain, with independent blanks elsewhere. Call the matrix $P$. Any spanning list can be used on one domain. The score of an absent event inside the domain can be zero. A blank has a different meaning.

**Lemma 2.** For any $C$, $V_C$ is spanned by the restrictions to $C$ of the rows of $P$ whose domains contain $C$.

One inclusion holds by construction. For the other, suppose a vector is exposed on $S$, represented by action $a$. Enlarge $S$ to $D_a$. This can only discard competitors. Add tiny positive masses on the new coordinates and perturb generically. A strict winner exists among distinct enlarged vectors and must agree with the original exposed vector on $S$, since all previously strict gaps persist. For a pair exposed at possibly different points of $S$, enlarge to $D_a\cap D_b$ and do this separately at the two points. Each extension is exposed there, so their difference lies in the inserted span. For profiles simply restrict the original row. This proves the lemma.

Let $q(P)$ be the largest rank of a fully specified rectangle, or zero if there is no nonzero specified entry. A rectangle of rank $k$ contains a nonsingular $k$ by $k$ minor. For a fixed column set $C$ it is optimal to include every row specified on $C$. Thus

$$
\boxed{r=q(P).}
$$

The matrix has polynomial size and uses polynomially many ordinary rational linear programs. Maximizing over rectangles can still be expensive. Section 6 addresses that distinction.

## 3. The state machine

Keep the current support $C$ and the evaluations on the prefix of an integer basis of $V_C$, obtained by clearing denominators. Initially these evaluations vanish. On event $i$, let $C'=C\cup\{i\}$. Every new basis vector restricted to $C$ lies in $V_C$. Recover its prefix evaluation by a fixed linear combination and add its coefficient at $i$. The resulting counters are integers of magnitude at most a menu-dependent constant times $n$. This gives the claimed upper bound.

For profile and value the readout follows from the definition. For choice compare exposed scores to a common reference. For the full winner set, take an action that ties at some point $x$ strictly positive on the actual support $C$. Its difference from the reference is in the span of exposed differences. Indeed a vector $z$ annihilating those differences moves all exposed scores by the same amount. In both small directions $x\pm\epsilon z$ the tied action cannot rise above the maximum. Its slope must match theirs. Taking the double annihilator proves membership. Compare every feasible vector whose difference is in that span, including duplicate actions. No winner at $x$ can be missed.

The support can be compressed for profile, value and any one winner. Define $\mathrm{cl}(C)$ as the intersection of the domains containing $C$, with empty intersection $X$. It has exactly the same surviving actions. Closure is increasing and $\mathrm{cl}(C\cup\{i\})=\mathrm{cl}(\mathrm{cl}(C)\cup\{i\})$. Store the closure and use its space. Exposed scores on the closure suffice even at its boundary. For all ties the implementation keeps the actual support because a boundary-only optimizer may matter. By Lemma 2 the maximum dimension is attained on a closed set, since every matrix domain containing $C$ also contains its closure.

## 4. Why nonlinear state and arbitrary ties do not beat the exponent

**Separation lemma.** Suppose $x,y$ are counts on $C$ and some vector in $V_C$ distinguishes them. Then one common nonnegative integer suffix makes the correct outputs on prefixes $2x$ and $2y$ disjoint. Its length is $O(1+\|x\|_1+\|y\|_1)$ with a constant depending only on the menu.

Put $\delta=x-y$. Some $S\supseteq C$ distinguishes $\delta$ in the local space. For a profile use a feasible row with nonzero slope on $\delta$. For a value use a strictly exposed row with nonzero slope and a positive integral exposing point $w$ on $S$. For a profile any positive integral $w$ on $S$ works.

For choice there are two exposed forms with different slopes on $\delta$. Join their positive rational exposing points by a line segment. The upper envelope along it has finitely many linear pieces. Somewhere two maximizing forms with different slopes on $\delta$ tie. Otherwise the common slope of the maximizers would be constant along the segment, contradicting the endpoints. A tie point can be taken rational since all forms and endpoints are rational. Scale it to a positive integral $w$ supported exactly on $S$.

Use the suffix

$$
z=Nw-x-y.
$$

For sufficiently large $N$ this is nonnegative, and the final counts are $Nw+\delta$ and $Nw-\delta$, both with support $S$. Every strict gap at $w$ beats the perturbations. For choice, the first set of winners maximizes slope among actions tied at $w$ and the second minimizes it. These sets are disjoint. For value the same exposed form wins on both sides and the scores differ. For profile the specified row differs. There are only finitely many supports and possible active sets. Choose a rational point once for each realizable active set, in its relative interior with the same ties. After clearing denominators the points, gaps and coefficients are fixed. Hence $N$ can be chosen linear in $1+\|x\|_1+\|y\|_1$.

For choice alone the strict-gap estimate is unnecessary. A common winner at the two endpoints would also win at the midpoint. Every action tied there would have to tie that winner at both endpoints, since the two nonnegative score gaps sum to zero. That would give all midpoint winners the same slope, a contradiction. The only scale requirement for this argument is a legal suffix and the common feasible set at both ends and the midpoint. [Separation.lean](../lean/Separation.lean) checks this argument, centering, the exposed-value step and state injectivity after clearing denominators. See the [axiom reports](../evidence/Separation-check.txt).

**Packing.** Fix a maximizing support $C$ and choose $r$ independent columns of a basis matrix of $V_C$. Start with one occurrence of each label in $C$ and vary the chosen counts independently over $\{1,\ldots,h\}$. The resulting evaluations are distinct. Take one word realizing twice each count vector. Every pair of words must reach different machine states by the separation lemma, regardless of tie breaking or of the order used by the machine. With $h$ a small constant times $n$, every distinguishing test still fits the total horizon $n$. This gives $\Omega(n^r)$ states. At $r=0$ finite control suffices.

**Why double?** Comparing counts of two labels, changing a margin from zero to one need not force a different allowed choice. Centering the doubled histories on a tie produces opposite strict preferences. Pairwise intersection of the sets of acceptable outputs is not generally a transitive relation.

**Exact future equivalence inside one support.** For profiles, values, all winners, or a fixed priority among winners, two histories with the same support have identical answers under every suffix exactly when their evaluations on $V_C$ agree. Sufficiency is the machine above. Profiles and values use the same exposure argument without doubling. For a prescribed choice or a winner set compare the three instances $Nw-\delta,Nw,Nw+\delta$. The outer winner sets are disjoint. At least one adjacent comparison changes the prescribed answer. Both adjacent comparisons are available by appending either $Nw-x$ or $Nw-y$ to the two original prefixes. This does not assert a minimal number of control states across different supports.

## 5. A bounded-error variant

The deterministic theorem also gives a lower bound for a randomized machine correct with probability at least $1-\epsilon$ on each fixed word, $0\le\epsilon<1/2$. Use the state as a one-way message. Public coins may be shared and the continuation uses fresh randomness as needed. As in the main model, any clock or random-tape cursor needed by the continuation is part of the persistent state.

For choice one can choose the generating differences within any $S$ from pairs of adjacent full-dimensional maximizing regions in its positive orthant. To see this, join generic interior points of any two regions by a generic segment, or a two-segment path. Avoid the finite intersections of distinct tie hyperplanes of codimension at least two. At a crossing all tied forms lie on one affine line in score space, since all tied differences are proportional to the normal of that hyperplane. The two extreme forms win on opposite sides. Telescoping along the path spans the desired differences. Duplicates are harmless. The one-dimensional orthant has no internal crossings.

Take $r$ independent restricted directions $b_1,\ldots,b_r$ of this kind on a peak support $C$. For values take exposed scores instead, and for profiles use feasible scores. Solve for integer vectors $u_j$ on $C$ with $b_i u_j=D\,\mathbf 1_{i=j}$ for a common positive integer $D$, using a rational right inverse. Let $t_1,\ldots,t_r$ be independent uniform $k$-bit integers. Encode

$$
x=x_0+\sum_j 2t_j u_j
$$

using a fixed positive offset $x_0$ on $C$ large enough to make all counts there positive. Its entries and total length are $O(2^k)$.

For the next bit of $t_i$, given its more significant bits, the split between halves is at a known integer $a$. Use $y=x_0+(2a-1)u_i$ and append $Nw-y$ to $x$, where $w$ is a positive tie point for the crossing defining $b_i$ on its future support. Choose $N=O(2^k)$ uniformly large to keep the suffix nonnegative, ensure full final support there and exclude all forms strictly below the tie. The sign of $b_i(x-y)$ selects one of the two disjoint extreme groups and recovers the bit. This suffix depends on the known prefix of the number, not its hidden bits. For profile or value, append a suitable large multiple of a positive point to expose $b_i$ and subtract its known contribution to recover the entire number.

Choose $k=\lfloor\log_2 n\rfloor-O(1)$ so every test fits. Condition on the shared coins. By the entropy chain rule and the binary prediction bound, the message must contain at least

$$
(1-H_2(\epsilon))\,r\log_2 n-O(1)
$$

bits, where $H_2$ denotes binary entropy. Indeed, each uniformly random bit has conditional entropy at most $H_2(\epsilon)$ given the message, coins and preceding bits, since the bit is determined by its prediction and the error indicator. This is the standard one-way [Augmented Index argument](https://arxiv.org/abs/1004.3304). It proves a constant-factor randomized lower bound. It does not give the optimal leading constant at positive error.

## 6. Cost of computing the exponent

For an explicitly given rational menu, deciding $r\ge k$ is NP-complete and W[1]-complete in $k$, for all four outputs. The upper bounds refer to ordinary binary-encoded rational input.

**Lower bound.** Take a nonempty simple graph with vertex set $U$, and add a symbol $s$. Action $i$ has domain $N[i]\cup\{s\}$, its closed neighborhood plus $s$. A fallback $s$ has full domain. Every action earns one on its own symbol and zero elsewhere. The profile and value exponents are $\omega(G)+1$, and the choice exponent is $\omega(G)$.

Indeed, for a current support $C$, the only old vertex coordinates contributing to a future score are $i\in C\cap U$ adjacent or equal to every vertex of $C$. Such vertices form a clique $A$. The fallback can contribute one extra coordinate. A maximum clique together with $s$ realizes all its unit directions as exposed and their differences have rank $\omega(G)$. For the upper bound on differences, if $s$ is absent the rank is at most $|A|$. If $s$ is present and no feasible vertex action lies outside $C$, all differences sum to zero on $A\cup\{s\}$. Otherwise an outside feasible vertex extends $A$ to a larger clique, giving $|A|+1\le\omega(G)$. This proves the claimed equalities using only scores zero and one.

**Upper bound.** Construct $P$ as in Section 2. A fully specified nonsingular minor is an NP certificate. For the parameterized upper bound clear denominators by row scaling. The bit length of every minor is bounded by a polynomial in the input length, by the determinant expansion. A nonzero determinant therefore stays nonzero modulo at least one of the first polynomially many primes. The primes used are polynomially bounded by the [standard prime counting estimate](https://encyclopediaofmath.org/wiki/Prime_number_theorem). One can enumerate them by sieving.

Choose $k$ row and $k$ column indices and one prime. A constraint on a row, column, prime and a residue rejects a blank or returns the entry modulo that prime. Distinct indices and the nonzero determinant test use only a function of $k$ many bounded-arity constraints of polynomial domain size. For example, give each addition, subtraction and multiplication in the signed permutation expansion its own output variable. Each arithmetic relation includes the common prime. Convert to multicolored Clique with one color per constraint, vertices for satisfying local tuples and edges for agreement on shared variables. This is a parameterized reduction with polynomial exponent independent of $k$. For a fixed finite alphabet of scores one can instead enumerate all nonsingular patterns and test them directly. The classification assumes neither ETH nor a separation of FPT from W[1].

## 7. Tests and related work

[The compiler](../checks/ranks.py) uses rational arithmetic and small vertex enumeration for exposure. The polynomial-size matrix argument uses polynomial-time linear programming. The executable is a reference implementation for small tables and can be exponential. Its output machine keeps transition and readout tables without consulting the prefix. [The audit](../checks/rank_check.py) recomputes answers directly from the original event sequence.

The [record](../evidence/rank_check.json) contains all 1,458 two-by-three or three-by-two tables over a blank, zero and one, plus 85 seeded rational menus and five tie or boundary examples. There are 70,385 streams with all four outputs checked, 30,420 comparisons of the reduced matrix spaces with full support enumeration, 4,509 independent minor tests, 1,029 explicit suffixes forcing disjoint choices and 5,086 value separations. Graph tests cover all labeled simple graphs on one through five vertices. The large constant in a suffix bound matters. A generated suffix can be much longer than its prefix.

The closest prior problem formulations are concrete.

* [Chevaleyre, Lang, Maudet and Ravilly-Abadie](https://ijcai.org/proceedings/2009/27) and [Xia and Conitzer](https://www.cs.cmu.edu/~conitzer/compilationAAAI10.pdf) ask how to summarize cast votes while still deciding the winner after later votes. This already supplies the future-extension question and the need to account for known lengths. Our unrestricted stopping time and fixed menu matter when comparing coefficients.
* [Kirschner, Lattimore and Krause](https://jmlr.org/papers/v24/22-1248.html) use observation spaces and differences of rewards in linear partial monitoring. Their learning objective and noise model differ. Here all past events are seen and the question is how much information can be discarded irreversibly.
* Related ideas include [elicitation complexity](https://arxiv.org/abs/1506.07212), polyhedral decision regions, ordinary linear sketches and distinguishability by common continuations. We use these ingredients openly. The specific claims to compare are the future restriction formula with permanent exclusions, its realization by an integer state machine, and the use of the same partial matrix for fixed and adaptive storage.

Nothing in the result bounds the size of a succinct menu, the number of support masks, the time per transition after compilation, or the memory for effectively unbounded event alphabets. Allowing deletion can reactivate an action and invalidates the transition argument. If a free external clock supplies the exact length, even a constant score of one per event no longer requires a counter. The model is deliberately explicit about that distinction.
