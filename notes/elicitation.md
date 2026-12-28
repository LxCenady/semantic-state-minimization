# Optimal memory and the number of questions

A small answer can depend on a large amount of earlier information. Can we actually recover those distinctions by asking only whether a particular action wins after appending ordinary inputs?

There are two models. In the first, every question starts from the same original history. In the second, every addition is permanent. In both, the experimenter sees the original free counts, knows a length bound $N$ for the old data, and receives **one bit** per test, membership of a named action in the current winner set. The old scores are unknown. All the following bounds count answers. The separate [length result](sessions.md) explains why even a very small number of questions can require huge continuations.

## 1. A vocabulary experiment

Use the [row model](locality.md) with all extra words of lengths 2 through $L$ allowed, and up to $k\ge1$ entries. Assume the alphabet contains at least $k$ distinct bigrams. Initial rows are terminated. The goal is to recover **all differences of maximal vocabulary scores on the original rows**. This also determines the scores of every smaller vocabulary under the entry-budget conditions in [the reconstruction theorem](saturation.md).

**Theorem 1.** The exact worst-case number of adaptive yes/no answers, up to an additive constant depending on the fixed menu, is

$$
\rho_K\log_2(1+N/(K+1))+O(1)
$$

in either model. Here $\rho_K$ is the choice rank. The total continuation length can be $O(N+1)$ for a fixed menu, with no uniform polynomial bound on the constant as the menu grows. With all queries prescribed before the answers, the complexity for $\rho_K>0$ is $\Theta(N/(K+1))$ when that ratio is sufficiently large.

### A real comparison from a vocabulary test

Take a reference set $R$ of $k$ bigrams. Arrange all maximal dictionaries in a tree directed toward $R$. From $D\ne R$ remove one $t\in D\setminus R$ and add one $p\in R\setminus D$. This reduces the number of missing reference bigrams. Write the endpoints as $D=C\cup\{t\}$ and $E=C\cup\{p\}$. To test the original gap $G_D-G_E\ge z$ for integer $|z|\le N$, set

$$
b=|t|-1-g_E(t)\ge1,\quad T=N+1,\quad V=bT+z,\quad J=N+T(|t|-1)+V+1.
$$

Append $T$ separate rows $t$, $V$ separate rows $p$, and $J$ separate copies of each word of $C$.

* Missing a core entry loses at least $J$ on its rows, more than the possible gain elsewhere.
* Among dictionaries containing the core, only $E$ can use the additional bigram on the $p$ rows. On the $t$ rows every competitor other than $D$ loses at least $T$ to $D$.
* The final gap of $D$ over $E$ is the old gap minus $z$. Asking whether $D$ wins therefore tests the stated inequality, including equality.

All appended rows are legal inputs. None is an instruction to adjust a score directly.

### Finding all necessary coordinates

Tree-edge differences span every pair difference. Choose $\rho_K$ edges that are independent coordinates on the tail subspace after subtracting the known short contributions. For each, [the block estimate](sideinfo.md#4-the-encoder) gives an interval of at most $1+\lfloor 2(L-1)N/K\rfloor$ integers at $K\ge1$. Also intersect with $[-N,N]$. At $K=0$ use that whole interval. Binary searches and one linear solve recover all gaps with the stated number of bits. If the tail rank is zero, no questions are needed.

The lower bound follows from the equal-count grid in [the row proof](locality.md#4-why-the-same-order-of-memory-is-necessary). Each different gap vector needs a different binary transcript. This lower bound holds even if returning to the original history is free.

### How to avoid resetting

Suppose completed earlier phases have appended text of length $P$ and added known gap $\delta$ for the next tree edge. Set $M=N+P$. In this phase use threshold $z+\delta$ and choose totals on rows $t,p$ satisfying

$$
T\ge M+1,\qquad V=bT+z+\delta,\qquad J=M+T(|t|-1)+V+1.
$$

Set $T$ to the smallest allowed value keeping both $T$ and $V$ at least their earlier totals in **this** phase. Then $J$ also never decreases. Append only the differences. The same comparison is valid because the earlier phases are fixed during this search and $|\delta|\le P$.

The total variation of successive binary search thresholds is $O(N+1)$. Increases in $T$ beyond its first setting are bounded by the sum of downward moves of the integer threshold. Hence each phase adds $O(M+1)$ letters with a menu-dependent constant. There are at most a fixed number of phases for a fixed menu. Iterating this estimate gives $O(N+1)$, potentially with an enormous coefficient.

### A bounded number of rounds

Let $U=N/(K+1)$, take positive rank, and consider $U$ sufficiently large. Along one coordinate of the equal-count grid there are $\Omega(U)$ possibilities. Each fixed question has a yes-set that is an interval of this ordered grid. Indeed the requested score must beat each other score, a conjunction of affine inequalities in the grid parameter. A batch of $q$ predetermined questions partitions the grid into at most $2q+1$ intervals. This holds even when the batch appends are cumulative.

With $R$ rounds and at most $Q$ total questions in the worst case, follow a largest interval at every round. The arithmetic-geometric mean inequality gives $1+2Q/R\ge\Omega(U)^{1/R}$. Conversely split each coordinate's remaining range into about $U^{1/R}$ intervals in each round by threshold tests. This gives $\Theta_R(U^{1/R})$ questions for every fixed $R$, with constants depending on the menu as well. In the append-only version the thresholds of one batch can be sorted, then implemented in consecutive phases. This includes the nonadaptive result at $R=1$.

## 2. A general controller experiment

Consider the [strongly connected machine](sideinfo.md), with one coordinate per action. The original history is a loop at the specified initial state. The goal is to recover its gaps among exposed representatives. These suffice for every subsequent **closed** continuation. Open paths can also need the finite corrections in that note.

**Theorem 2.** For this experiment the optimal number of yes/no answers in either model is

$$
h\log_2(1+N)+(r_K-h)\log_2(1+N/K)+O(1)
$$

in the same range as the state theorem, using its choice exponents. Thus the optimum memory in bits and the optimum number of adaptive binary questions agree to within an additive constant. A known terminal state also suffices. First append a fixed path back to the initial state, and account for its known scores.

Here are details of the comparison construction for this more general setting.

1. Join two distinct exposed representatives when some strictly positive circulation ties them above all other exposed representatives. The graph is connected. In the relative interior of the cone, join generic points of the strict winning regions by a generic polygonal path. Avoid intersections of distinct tie hyperplanes of codimension at least two. If three forms tie on the same hyperplane, they lie on one affine line of functionals on the circulation space. The middle one is a convex combination and cannot be strictly exposed. Hence each change of exposed winner crosses an edge of the graph. Positive witnesses can be taken integral. The case of one representative needs no queries.
2. For an edge let $u$ be its score difference and $w$ a positive integral tie circulation. Let $d>0$ be the greatest common divisor of its values on simple directed cycles. Their integral combinations give a signed circulation $v$ with $u(v)=-d$. Every original gap is divisible by $d$ by cycle decomposition. To test whether the gap is at least $dt$, append an Euler tour of $Tw+tv$ for a sufficiently large positive integer $T$. Positivity makes this a legal loop. Strict gaps at $w$ exclude all other exposed representatives for $T$ a sufficiently large constant times $1+N+|t|$. Unexposed actions never exceed the maximum on a circulation. Thus membership at the chosen endpoint tests the exact gap threshold.
3. In the cumulative version, close each phase at the same state, adjust thresholds by known earlier gaps divided by $d$ and keep a running total $Tw+tv$. A change in threshold by $a$ can be implemented by adding a tour of $Bw+av$, for $B$ a fixed sufficiently large multiple of $1+|a|$. This keeps the added circulation positive and preserves all required margins. Each phase again has linear length for a fixed machine.
4. Choose $h$ comparison forms independent on the full-scale space $D$, then extend to $r_K$ independent on $V_K$, then to a basis of all representative gaps. The first group costs $\log_2(1+N)+O(1)$ answers per coordinate. In the second group subtract a known linear combination of the first group to obtain a bounded-defect direction. The block estimate bounds the remaining integer range by $O(1+N/K)$. For the last group subtract a known combination of the preceding groups to get a local direction with only a bounded interval remaining. Comparisons always query the **original** edge gap with an adjusted threshold. There are finitely many possible rank spaces and basis choices.
5. The loop construction of the [state lower bound](sideinfo.md#5-matching-lower-bound-with-real-words) supplies distinct gap profiles at identical counts. Counting binary transcripts proves the matching lower bound.

## 3. Checks and limits

[The implementation](../checks/elicitation.py) targets Theorem 1. It queries a synthetic optimizer that actually rescores every maximal dictionary after each legal extension. [Tests](../checks/elicitation_check.py) make 9,978 questions in each of the two modes for the rank-based procedure, and check 1,755 individual threshold comparisons. In a further experiment the optimizer compares 3,160 maximal vocabularies. Just 72 membership questions recover six specified scores by the [reconstruction algorithm](../checks/saturation.py), using a simple tree walk. In that test the cumulative heuristic uses an enormous $5\,632\,948\,343\,174\,424$ appended positions **in multiplicity form**. This is an exact integer simulation, not a physical stream of that size or a proof of necessity for that case. See the [record](../evidence/elicitation_check.json).

These questions share the idea of learning from choices with [preference elicitation](https://www.cs.toronto.edu/~cebly/Papers/elicitation.chapter.pdf). The restrictions here concern precisely which threshold tests can be generated by appending ordinary rows or letters. The controller theorem is a mathematical construction. The implementation of cumulative experiments in this section is for the vocabulary model. The [session trade-off](sessions.md) studies a separate resource, continuation length when the menu grows.
