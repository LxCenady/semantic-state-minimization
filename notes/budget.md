# When does a short row make dictionary selection hard?

**Research note, 27 December 2026.** These are candidate results with proofs below. The variable here is the budget. Row length is bounded by a fixed constant, the alphabet may grow, and each row must be segmented separately. No time hypothesis is used.

A simple decision changes the smallest hard row length. If a letter can always be read on its own, rows of length three are tractable in the parameterized sense. Allow even a small credit for giving up that read, and the same length can encode the selection of an independent set.

## 1. Definitions and claims

A corpus is an explicitly listed multiset of finite rows over an alphabet. Each chosen entry is a distinct, nonempty word. A read emits one entire entry. Repeated reads are allowed. A row's cost is the fewest reads that concatenate to it. Every row must be readable. The score is the reduction in total reads from spelling all rows letter by letter. A target score and an upper bound on total reads are interconvertible by subtracting from total input length. An approximation ratio need not survive this change.

Write $D$ for the set of chosen words of length at least two and $U$ for the omitted single letters. The following table uses the maximum **input row** length $L$. The length of a candidate word is unrestricted, although words longer than a row cannot help parse it.

|Pricing|Parameter|Exact FPT algorithm|W[1]-complete for every fixed cap|
|---|---|---|---|
|All letters available, each new word costs one|$K$|$L\le3$|$L\ge4$|
|All letters available, pay total spelling length|$B$|$L\le3$|$L\ge4$|
|An omitted letter earns a fixed rational credit $0<\rho\le1$|$\lceil B\rceil$|$L\le2$|$L\ge3$|

In the last row the charge is $\sum_{w\in D}|w|-\rho |U|$ and must be at most $B$. Only letters present in the corpus are eligible for the credit. For $\rho=1$, this charge is exactly total storage in excess of one copy per active letter. For $\rho=0$ it is always safe to keep every letter. For arbitrarily small positive credits, the threshold uses exact rational arithmetic. Rounding to an integer before testing the cap can change the result.

All hardness constructions have a single shared order, no repeated letter within a row, no duplicate rows, and no supplied candidate list. The tractability proof for length three with free letters even allows repeated letters. The length-two refund algorithm assumes distinct letters within each row. Throughout, W[1] membership refers to explicit rows with unit weights or repetitions listed in full. The algorithms also accept nonnegative frequencies via weighted counts, but the membership proof below does not assume unit-cost arithmetic on unbounded weights.

FPT means time $f(k)N^c$ for input size $N$, parameter $k$ and a constant $c$ independent of $k$. We use the standard [parameterized Clique characterization](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.115/LIPIcs.ESA.2026.115.html) of W[1]. Independent Set is equivalent by complementation. Completeness would preclude an FPT algorithm if FPT and W[1] are distinct. It does not establish that separation or a quantitative exponent lower bound.

## 2. Free letters and rows of length at most three

For each row a nontrivial entry can occur in several places, but two such reads cannot fit together. Its score is therefore the maximum among 0, a gain of 1 from any selected bigram present in the row, and a gain of 2 if the whole trigram is selected. The incremental value of a set of new words is at most the sum of their separate incremental values at the current selection. Equality holds if no row contains two different new words.

Fix the remaining quotas $a$ for bigrams and $b$ for trigrams. Try all feasible initial quotas or, for each $b$, the largest feasible $a$. Benefits cannot decrease when a word is added.

1. Rank unchosen words by their current incremental value within each length, with any deterministic tie rule.
2. If $b>0$, retain the first $b$ trigrams. If $a>0$, retain the first $5a+2b$ bigrams or the whole list if shorter.
3. Branch on taking one retained word, decrement its quota and rerank. Stop at zero quotas.

**Why some branch is optimal.** Suppose an optimal completion avoids every retained word. For each positive quota there must then be a full retained list. Take the $b$ retained trigrams. They cannot share a row with one another. Discard from the bigram list their at most $2b$ distinct bigrams. If $a>0$ this leaves at least $5a$. At least $a$ are loops (words $xx$), or at least $4a$ are nonloops. Distinct loops cannot share a length-three row. For nonloops, independently color letters red or blue. A quarter of the directed bigrams go from red to blue in expectation, so some coloring supplies at least $a$ of them. Two such bigrams cannot occupy successive positions. This gives a completion with pairwise disjoint row supports and additive gain. By the ranking its gain is at least the sum of the individual marginals of the avoided completion, an upper bound on that completion's gain. This proves the branch rule. The coloring is used only for existence.

The depth is at most the budget and the branching factor is at most five times the remaining word count. Recomputing marginal gains by scanning the corpus gives $k^{O(k)}\operatorname{poly}(N)$ time (with constant budgets handled directly). See forced_short in [budget.py](../checks/budget.py).

## 3. Refunds and rows of length at most two

Ignore empty rows. Each distinct two-letter row becomes an edge of weight equal to its frequency. Opposite directions, when allowed, are separate edges. A length-one row forces its letter to remain available. Choosing an edge saves its weight. At a vertex with no forced singleton, a refund is available exactly when all incident edges were chosen. We may take every available refund.

An edge with two refundable degree-one endpoints forms an isolated component. Each such edge costs $2-2\rho$. Sort these by weight and fill from the best prefix after other choices are made, taking all when the charge is zero. For every other selected edge, distribute each collected vertex refund evenly over its incident edges. An edge can then receive at most $1+1/2$ in total, hence each remaining selected edge costs at least $1/2$. At most $r=\lfloor2B\rfloor$ can be selected.

Build a graph on the remaining edges. Two are neighbors when they share a refundable endpoint of degree at most $r$. Its maximum degree is at most $2(r-1)$ for $r\ge1$. Vertices of higher degree can never be refunded. Ignore this graph if $r=0$.

Enumerate all connected sets of at most $r$ edges in this graph. Compute each set's gain and charge in isolation. Every optimum on the remaining edges decomposes into connected components with exactly additive gains and charges, since each paid refund has all its edges in one component. Conversely, the union of disjoint candidate sets costs **at most** the sum of the charges, as the union can collect more refunds.

Each edge belongs to at most $H=f(r)$ candidates by counting walks of length up to $2(r-1)$ starting there that traverse a spanning tree. In each charge bucket retain the $rH+1$ most valuable sets, or all if fewer. There are at most $(r+1)(2r+1)$ different charges from the possible edge and refund counts. In an optimum decomposition the other sets together use at most $r$ edges, blocking at most $rH$ candidates. Replace any unretained set by a disjoint retained one of no smaller gain at the same charge. Repeat and enumerate disjoint retained collections, including the isolated-edge prefix for the remaining budget. This is FPT. See reclaimed_short in [budget.py](../checks/budget.py).

## 4. Three-letter hardness with positive refunds

Given a simple graph on $n$ vertices and desired independent set size $1\le h\le n$, orient edges by increasing index. Fix $R=n+4$. For vertex $i$ let the three intended words be

$$A_i=a_i x,\qquad F_i=a_i b_i,\qquad B_i=x b_i.$$

The shared letter $x$ lies between all $a$'s and all $b$'s. Include $x$ as a singleton row and every intended word as a two-letter row. For each edge $i<j$ include $a_i x b_j$. Pad each intended word $w$ to exactly $R$ occurrences using rows $w p$ with a different fresh final letter $p$ each time. Include each $p$ as its own singleton row. This operation creates no repeated row and every additional nontrivial word occurs only once.

Set $B=(6-2\rho)h$ and target $3Rh$. An independent set buys the three words for every selected vertex and omits its $a_i,b_i$. No edge row has two selected endpoints, so every occurrence of a purchased word can be used. All remaining positions have singletons. The cap and target hold with equality.

Conversely let $t$ be the number of purchased intended words, $e$ the number of other purchased words of length at least two, and $z$ the number of omitted singletons. Omission of $a_i$ forces both $A_i,F_i$ by their two-letter rows. Omission of $b_i$ forces $F_i,B_i$. For each vertex $3z_i\le2t_i$, with equality only for an empty group or all three words and both omissions. Hence

$$3z\le2t,\quad (2-2\rho/3)t+2e\le B,\quad 3Rh\le Rt+2e.$$

The last inequality follows by summing maximum possible savings per occurrence. Any unlisted word saves at most 2 in total. The middle bound gives $t+e\le3h$. Since $R>2$, the target forces $t=3h$ and $e=0$. Positive credit then forces $z=2h$, so exactly $h$ complete groups were selected. Two adjacent selected vertices would require both bigrams in their edge row to consume the single $x$. No other word can cover the two omitted endpoints. Hence the selected vertices are independent.

The sign of the credit matters exactly at the step forcing $z=2h$. At zero credit the same inequality no longer forces any omission.

## 5. Four-letter hardness with all letters available

Use the same graph and $R$. Introduce three common middle pairs $xz,yz,yx$ and four intended bigrams per vertex in this path order

$$A_i=a_i x,\quad C_i=z c_i,\quad D_i=d_i y,\quad B_i=x b_i.$$

All $a_i,d_i$ precede $y<x<z$, followed by all $b_i,c_i$. Use the following rows.

|Rows|Purpose|
|---|---|
|$a_i x z c_i,\ d_i y z c_i,\ d_i y x b_i$|One per consecutive pair of the four intended bigrams|
|$a_i x b_j$ for every edge $i<j$|A conflict between $A_i$ and $B_j$|
|$w p$ for intended $w$|Raise its frequency **outside** the four-letter rows to $R$|
|$w p$ for each of the three middle pairs|Add $M=R+4h+6$ occurrences of each pair|
|Each letter as a singleton row|Ensure all letters are independently readable|

Each padding letter $p$ is fresh. All words outside the seven roles (four per vertex and three common) of length at least two occur at most once. Each common pair occurs $C=M+n$ times. Each intended bigram occurs at most $R+2$ times.

Allow $4h+3$ words under count pricing or $2(4h+3)$ units under spelling pricing. Either permits at most $4h+3$ additional words. The score target is

$$T=3C+4hR+3h.$$

If only $p\le2$ common pairs are chosen then the score is at most $pC+(4h+3-p)(R+2)<T$, since $C\ge R+5h+3$. Thus every qualifying solution buys all three.

Consider first only common and intended pairs. A four-letter row gains 1 from its middle pair. Selecting either outside pair alone cannot improve that gain. Selecting both lets the parser replace the middle read and gain a further 1. An edge row loses exactly 1 relative to the sum of the two intended gains when both endpoints are selected. Hence the exact score is

$$3C+Rt+b-c,$$

where $t$ counts selected intended words, $b$ counts selected consecutive pairs on the disjoint four-vertex paths, and $c$ counts conflicts. Each path satisfies $4b_i\le3t_i$, tight only for an empty or full path.

If $e$ other words are selected, restoring their individual letters in an optimal parse loses at most $3e$ reads. Thus $t+e\le4h$ and reaching the target requires

$$4hR+3h+c\le Rt+b+3e.$$

Since $R>3$, this forces $t=4h$, $e=0$, $b=3h$, $c=0$. The selected paths are exactly $h$ complete paths with no graph conflict. Conversely any independent set of size $h$ gives such a selection. Both reductions use $O(n^2)$ explicitly written rows and polynomial bit length. No promise about greedy behavior is used.

## 6. Membership and the unbounded-row case

For fixed $L$, a corpus row contains at most $L(L-1)/2$ distinct nontrivial candidate types. Free-letter pricing selects at most $K$ or $B/2$ types. For fixed $0<\rho<1$, total selected spelling length is at most $B/(1-\rho)$, because every omitted letter has to appear in a purchased word. For full refunds, first [normalize to single-copy atoms](copies.md). Every retained nontrivial entry contains a duplicated atom, since two adjacent atoms appearing only once in the dictionary would already form one atom. Duplicated atoms have at most $2B$ physical occurrences, so there are at most $2B$ such entries, with at most $6B$ atom positions altogether. Only atoms in these entries can lose their singleton. Normalization never increases any row's reference cost. An atom's length must be charged in original letters.

For a direct membership proof, preprocess the row score as a function of Boolean decisions to purchase words and omit singletons. Give an impossible parse a negative score whose magnitude exceeds total input length. On a row this function has a constant number of arguments for fixed $L$. Expand it in multilinear monomials by inclusion and exclusion, and aggregate identical monomials over the corpus. Guess the bounded list of distinct positive decisions and sum the stored coefficients of its subsets of size at most the constant arity, including the constant term. Invalid omissions fail the score threshold. Reject duplicate decisions and enforce the budget separately. Numerical accumulators have range $f(k)N^{O(1)}$ for explicit rows and fixed $L$.

Here and below, a bounded number $f(k)$ of guesses, table lookups and bounded arithmetic tests on domains of size $f(k)N^c$, with constant arity and absolute $c$, gives a reduction to Clique. Write a variable for each guessed or computed value. Each test is a constraint. Make a part for each constraint and a vertex for every satisfying assignment to its variables. Join two vertices in different parts exactly when they agree on shared variables. A clique meeting all parts is a globally consistent run. Include domain constraints for any unused variables. Fixed-parameter case splits can use a selector variable and guarded tests. This gives W[1] membership, with no machine-model shortcut.

**Long rows with no repeated letter.** The spelling-budget variants remain in W[1] even without a row-length cap in the ordered model. After the size bounds above, guess the at most $f(B)$ letters or atoms involved and the small dictionary on them, with omissions. All remaining atoms have only singleton entries. Precompute counts $m(w)$ of every contiguous factor of length at most the support bound, storing only observed factors in a trie. A missing word has count zero. For each nonempty sequence $w$ of distinct elements of the guessed support $S$, the count of maximal contiguous runs on $S$ equal to $w$ is

$$m(w)-\sum_{a\in S}m(aw)-\sum_{b\in S}m(wb)+\sum_{a,b\in S}m(awb).$$

Terms longer than $|S|$ vanish. The table counts occurrences with multiplicity, not just rows. Reject any positive-count run that cannot be parsed. Otherwise sum the run savings and add the known effect of the initial contraction. The number of run patterns and lookups is a function of the budget alone. Each lookup uses binary trie steps. This closes the budget-only decision question in [copies.md](copies.md) for explicit unweighted ordered inputs. For $L=4$ the connection to pairwise scores is developed separately.

## 7. Audits and external context

- [Budget.lean](../lean/Budget.lean) checks the two local bounds, the passage from a tight sum to termwise equality, the necessity of common pairs given their frequency bounds, and both terminal counting arguments, including rational refunds via integer scaling. [Six axiom reports](../evidence/Budget-check.txt) are recorded. The string constructions, FPT algorithms and classification proofs remain mathematical arguments.
- [budget_check.py](../checks/budget_check.py) checks 1,100 free-letter cases against exhaustive dictionaries and 15,360 refund cases over all four-letter ordered row families of length at most two. It also replays 512 path activation masks and all positive witnesses on graphs through four vertices. [Results](../evidence/budget_check.json).
- [budget_mip.py](../checks/budget_mip.py) independently admits **every** observed substring. A binary variable opens each nontrivial word, another selects each interval occurrence, and a third can drop a singleton. Each position has at most one covering interval and must have one when its singleton is dropped. Maximize the sum of interval lengths minus the number of selected intervals. The oracle compares the solver's primal and dual bounds and replays each dictionary with a separate prefix DP. It checks every labelled simple graph through four vertices and every positive $h\le n$, plus 12 seeded larger cases, at both free-letter prices and credits 1 and 1/7. Among [1,188 runs](../evidence/budget_mip.json), 716 reach the target and 472 fall short. Floating-point MIP agreement is finite evidence only.
- [Lim et al.](https://arxiv.org/abs/2501.06246) use a graph reduction with a repeated separator. [Baliga, Xie and Byju, Fig. 1 and Thm. 60](https://arxiv.org/pdf/2611.07346) exhibit a middle-pair obstruction and prove approximation hardness with a different construction. The middle-pair phenomenon is prior work. Here three shared pairs enforce a disjoint path per graph vertex with only $4h+3$ available words.
- [Ion et al., §6.9](https://arxiv.org/pdf/2611.12348) give an FPT algorithm using a shared-type scope parameter and a W[P] upper bound in vocabulary size. [Bastan et al., §3.4 and Appendix C](https://arxiv.org/pdf/2611.15074) use spelling length with free letters and give a bicriteria approximation. The present dichotomy concerns exact selection. Hardness here needs a growing alphabet. It makes no claim of settling the binary cardinality problem.
