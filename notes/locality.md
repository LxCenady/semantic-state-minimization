# Rechoosing a vocabulary after the text is gone

Suppose a stream of text has been discarded and a table of short substring counts remains. How much additional state is needed to select an optimal vocabulary for the text seen so far, including after later appends?

Rows are ordinary strings. Letters can repeat in any order. After every append the algorithm may reselect the vocabulary and resegment all old rows. The objective is lossless segmentation. It makes no assumption about learned embeddings, perplexity or the training loss of a language model.

## 1. A two-letter example

Every letter is always available. Buy at most one word of length two. Compare rows of lengths 5 and 3 consisting entirely of the letter a with two rows of length 4 of that letter. The within-row counts through length four are identical, namely 8, 6, 4 and 2. Yet the first input can use aa three times and the second four times. Duplicate both inputs and append seven rows bb to each. The first now uniquely prefers bb and the second uniquely prefers aa. No policy for ties resolves this ambiguity.

This works at every even length $t\ge2$ in place of 4. Compare lengths $t+1,t-1$ with $t,t$, duplicate and append $2t-1$ rows bb. Thus no fixed length of ordinary substring counts suffices even for this small selection problem.

## 2. Model and exact rank formula

Fix an alphabet of size $m$ and a finite nonempty menu of dictionaries. A dictionary is a set of extra words of lengths 2 through $L$. Letters are free and each token costs one read. Rows can be empty and segmentation may not cross row boundaries. For a dictionary $D$ write

$$
g_D(w)=|w|-\min\{\text{number of tokens spelling }w\}.
$$

Scores are sums of these **savings** over rows. The aim is to maximize savings. The horizon $N$ charges one per letter and one per row separator. An unfinished row counts at readout. The algorithm is given all within-row counts $H_K$ of overlapping factors of lengths 1 through $K$, totaled across rows. At $K=0$ no counts are given, and the numerical value query means savings. For $K\ge1$ the original length is free so the minimum token count is equivalent.

Call a dictionary maximal if no other menu member properly contains it. Form the vector of functions $g$ according to the requested answer.

|Answer requested|Coordinates of $g$|
|---|---|
|Every dictionary score|All menu members|
|Maximum savings|Maximal dictionaries|
|One maximizing dictionary or every winner|Maximal scores minus a common reference maximal score|

Write $P$ for deletion of the final letter and $S$ for deletion of the first. For $|w|\ge2$ set

$$
h(w)=g(w)-g(Pw)-g(Sw)+g(PSw),
\qquad
\rho_K=\dim_{\mathbb Q}\operatorname{span}\{h(w):|w|>K\}.
$$

Set $h=0$ on shorter words. This is a mixed finite difference in the two endpoints.

**Theorem 1.** The minimum number of persistent states of a deterministic one-pass algorithm is

$$
\boxed{\Theta\left((1+N/(K+1))^{\rho_K}\right)}
$$

uniformly over integers $K\ge0$ and $N\ge1$. Constants may depend on the fixed menu. The result permits arbitrary tie breaking. One algorithm realizes the upper bound using finite control and $\rho_K$ integer residues. The ranks stabilize after a computable finite threshold. A disjoint union of automata suffices to compute them without constructing their product.

For fixed $K$ this gives $\rho_K\log_2 N+O(1)$ bits. The hidden constants and costs of evaluating a large menu can be considerable. Even the supplied table can be expensive.

## 3. Why the upper bound is sufficient

Let $d_i$ be the increment of $g_D$ when letter $i$ arrives in a row. Trying a final singleton or any matching final word gives

$$
d_i=\max\left(\{0\}\cup\left\{|t|-1-\sum_{j=1}^{|t|-1}d_{i-j}:t\in D,\ t\text{ ends here}\right\}\right).
$$

It lies between 0 and $L-1$. Retaining the last $L-1$ letters and increments suffices. A second copy skipping the first letter gives $h_D(w)$ by subtracting its latest increment from the first copy's. Thus $h$ is an output of a finite deterministic automaton.

Telescoping expresses $g(w)$ as the sum of $h$ over all nonempty factor occurrences. Sum over rows. The difference between the true scores and the contribution from factors of length at most $K$ belongs to the tail subspace defining $\rho_K$. Select $\rho_K$ coordinates giving an injective projection on that space. Exact scores in just those coordinates recover the rest by linear algebra.

Across one cut in a row, at most one token of an optimal segmentation is lost. Splitting it into individual letters costs at most $L-1$. Conversely concatenating segmentations is feasible. The block average from [the general theorem](sideinfo.md#4-the-encoder) therefore estimates an individual dictionary score from below with error at most $(L-1)N/K$ for $K\ge1$. For a difference of scores the error lies between the negative and positive of that bound. Each selected coordinate uses a modulus one larger than the floor of the interval width. For $K=0$ use exact counters. The control computes increments under each relevant dictionary and updates the chosen residues. No input replay is needed.

### Ties with smaller dictionaries

A maximizing dictionary has a maximizing maximal extension. To report every winner, for each menu member $D$ fix one maximal extension $T$. It suffices to know whether $g_T-g_D$ is zero and whether $T$ wins. The difference is computed by a finite controller with integer increments and is nonnegative on every prefix. Every reachable cycle therefore has nonnegative sum. Shortest distances $d(p)$ from the initial state turn the edge weights into nonnegative reduced costs. Their accumulated sum equals the difference less $d(p)$ at the current state $p$. Track it only through $-\min d$ and mark permanent overflow thereafter. Zero is then testable in finite control.

## 4. Why the same order of memory is necessary

For every word $w$ of length more than $K$ and at least two compare two **two-row inputs**

$$
(w,PSw)\qquad\text{and}\qquad(Pw,Sw).
$$

They have the same length and the same counts of every shorter factor. In the inclusion-exclusion difference, only occurrences touching both endpoints could survive. The score difference is exactly $h(w)$.

Take $\rho_K$ independent differences. Their words can be chosen of length at most $K+C$ with $C$ fixed by the menu. For any output possible strictly after $K$, read the first $K+1$ letters of a witnessing word and follow a shortest path to that output. A finite automaton bounds the remaining length. This existence argument may use the product, though the computation below avoids it.

For each independent pair concatenate a fixed number of copies, varying the split between its two alternatives. The choices independently range through a grid of side $\Theta(1+N/(K+1))$ when $N$ is a sufficiently large multiple of $K+1$. The resulting prefixes have identical free data and distinct projected scores. End each prefix at a row boundary and leave a fixed fraction of the horizon for the following tests. If $N/(K+1)$ is bounded the trivial lower bound suffices.

### Separating decisions without assuming a tie rule

Every maximal dictionary is strictly exposed among all menu members. Use one row for each of its words. Matching its one-token cost on every row requires containing it. The case of a menu with no extra words is immediate.

Choose a finite list $Z$ of row types containing all these exposing rows and enough rows to span every attainable score vector on the **maximal dictionaries**. This list exists by finite dimension. If $B$ is the matrix of their score columns, every prefix profile $x$ on maximal dictionaries has a representation

$$
B u_x=A x
$$

with integral, possibly signed $u_x$, fixed positive integer $A$, and $\|u_x\|_1=O(\text{prefix length})$. Take a rational inverse on a fixed column basis and clear denominators. Small positive perturbations preserve strict exposure on $Z$.

For a difference in a value coordinate, take a positive integral vector $w$ on $Z$ exposing that coordinate. For a difference in the choice projection, two maximal scores have different slopes on $x-y$. Along the segment between their exposing points there is a maximizing tie of different slopes. Take $w$ to be a positive integral vector there, using one fixed point per realizable tie set. As in [the additive decision proof](memory.md), use $2A$ copies of each prefix and append the same rows with counts

$$
Tw-u_x-u_y .
$$

For $T$ sufficiently large this is nonnegative and costs at most a fixed multiple of the prefix lengths plus a constant. The final maximal profiles are $TBw\pm A(x-y)$. For value the exposed winner persists and has different scores. For choice any common maximal winner would also win at the midpoint. Then all midpoint winners would have to tie on both sides, contradicting the different slopes. A common smaller winner would give a common maximal extension. All prefixes in the amplified grid must therefore have different persistent states. This proves the theorem.


## 5. Computing the entire sequence without a product

The joint finite state can be huge even on a binary alphabet. For each dictionary build a separate deterministic machine for its scalar $h_D$. Let $M$ be their **total** number of states. Take their disjoint union, optionally merging equivalent states. For each letter $a$, let $T_a v$ have coordinate $v_{pa}$ at state $p$. Let $f$ be the column of scalar state outputs. Compute

$$
W_0=\operatorname{span}\{T_w f:w\in A^*\},
\qquad W_{i+1}=\sum_a T_a W_i.
$$

Build $W_0$ by closing a basis under prepending letters. The space $W_i$ is spanned by words of lengths at least $i$. It is nested, and one equality makes the sequence permanent. There are at most $M$ strict dimension drops. Evaluate each basis vector of $W_{K+1}$ at the individual initial states, project to the required coordinates or contrasts and take its rank. This gives exactly $\rho_K$.

For alphabet size $b$, using full-space elimination at each level gives $O(b M^4)$ arithmetic operations. Keep original independent columns at each step. Entries are actual bounded outputs, so ordinary exact elimination can use polynomial bit complexity. The separate automata can still be large as $L$ grows. Constructing the list of dictionaries is a separate cost. The method follows the linear-space approach used for [equivalence of probabilistic automata](https://epubs.siam.org/doi/abs/10.1137/0221017) and [rational weighted automata](https://arxiv.org/abs/1302.2818).

### Independent implementation

The second method reads reversed words against reversed dictionaries. At each proper token prefix currently matched, store the opportunity cost of reserving it, the gain so far less the gain before this prefix started. Completing a token earns its length less one and less this opportunity cost. After finding the best increment, add it to the cost of each continuing match. The empty prefix is always available with zero cost.

Write $d(p,b)$ for the increment on letter $b$ at controller state $p$. For $w=avb$ the endpoint difference is

$$
d((oa)v,b)-d(ov,b).
$$

Represent each terminal column by its differences from the initial state of its own dictionary. The induced prepending operation sends coordinate $p$ to the difference of coordinates $px$ and $ox$ on letter $x$. Start with the terminal columns for every possible last letter. Take spans for middle words of length at least $\max(0,K-1)$ and evaluate the resulting differences at the states $oa$ for every possible first letter $a$. This recovers the same sequence. It uses different control states, a different representation of the linear maps and separate elimination code.

## 6. A checkable instance

Take two letters, all 12 words of lengths 2 or 3, at most three extra words, and thus $1+12+66+220=299$ dictionaries. Both computations give these dimensions.

|Window $K$|Every score|Best savings|Any choice or every tie|
|---|---:|---:|---:|
|0 or 1|209|199|199|
|2|207|197|197|
|3|201|191|191|
|4 or 5|197|187|187|
|6 and larger|193|187|187|

The [first method](../checks/series.py) starts with 9,259 separate states, merging them to 2,165. The first linear space has dimension 567. The [second method](../checks/overlap.py) starts with a space of dimension 506. The final ranks agree, including the eventual tail. [Checks](../checks/locality_check.py) compare against the direct dynamic program and the joint machine on smaller examples. See the [record](../evidence/locality_check.json).

The table is an exact memory statement for a fixed, small vocabulary family. It gives neither the bit count on a specific corpus nor the running time to train a tokenizer. For larger alphabets a stronger result can hold. See [when deciding costs as much as scoring](saturation.md), [one-word dictionaries](borders.md) and [bigram vocabularies](bigrams.md).

## 7. Relation to tokenization

The objective is closely related to direct vocabulary selection and [partition cover tokenization](https://papers.neurips.cc/paper_files/paper/2025/hash/605e59e78284907aa4fce5280838def3-Abstract-Conference.html). [Work on tokenization complexity](https://arxiv.org/abs/2611.12348) studies the difficulty of optimizing the vocabulary given the strings. Our resource is the extra online memory needed when the original strings will no longer be available. Exact optimal segmentation for the chosen vocabulary also differs from applying an ordered sequence of greedy pair merges.
