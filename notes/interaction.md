# Deriving the arity of an objective from its semantics

Can a compiler turn the exact cost of a decision into a sum of terms that each inspect, say, two choices? There is a sharp answer in one compilation model. It concerns the objective as a function of the **chosen entries** after fixing their equality pattern. The number of positions that a statistic inspects in an **input row** is a [different parameter](marginals.md).

## 1. What a term may see

Fix distinct template entries $t_1,\ldots,t_k$, strings over the variable set $X$ consisting of all symbols used by the template. A legal choice is an injective relabeling $\phi:X\to\Sigma$, shared across the entries. Its coordinates are the complete strings $\phi(t_i)$. The template is known, including repeated variables and all cross-entry equalities and inequalities.

A term supported on $I\subseteq[k]$ may inspect only the chosen entries in $I$. Its table can depend on the entire input data and on the template. A representation of arity $s$ is a sum of such terms with $|I|\le s$, required to agree on every legal choice. There are no auxiliary decision variables, adaptive changes of the template, or restrictions on table size. Each subset of coordinates reveals exactly the variables in the union of its entries. Write $c_T(Y)$ for the minimum number of entries covering $Y\subseteq X$, including $c_T(\varnothing)=0$.

We consider rational scores, additive across rows. An unlimited name supply is available for lower bounds. The alphabet on each instance is finite. The statements are uniform over allowed finite corpora and do not assert minimality for a particular restricted list of decisions.

## 2. A general test using partial matches

Assume a row score is invariant under simultaneous renaming of data and chosen entries. Given a row $w$, specify a partial injection $\eta$ from variables into the labels of $w$. Assign all remaining variables distinct fresh names outside that row. Let $F_w(\eta)$ be the score. Renaming invariance makes this well defined. Put

$$
a_w(\eta)=\sum_{\theta\subseteq\eta}(-1)^{|\eta|-|\theta|}F_w(\theta).
$$

Here inclusion means deleting assignments. Assume every permitted row may occur alone. Then the minimum uniform arity is exactly

$$
\max_{w,\eta:\ a_w(\eta)\ne0} c_T(\mathrm{dom}(\eta)),
$$

with an empty maximum equal to zero. For a bounded row length, enumerate equality patterns of the rows and their partial matches. This gives a finite procedure using just a score oracle.

**Upper bound.** Each choice induces its actual partial match to the row. Boolean inversion sums $a_w(\eta)$ over its submatches. Testing each submatch is possible from any cover of its variables. Sum these representations over rows.

**Lower bound.** For each pair in a maximizing partial match independently choose between the matching label and a private fresh label. Keep other variables fresh and fixed. The alternating sum over this cube is the displayed nonzero coefficient. Every term reading fewer than the cover number misses at least one varying variable. Its alternating sum is zero by pairing opposite settings of that variable. This is the standard mixed-difference argument for additive decompositions, applied to the variables exposed by whole entries. Compare [Kuo, Sloan, Wasilkowski and Woźniakowski, Section 3](https://web.maths.unsw.edu.au/~fkuo/pubs/preprint/ksww09-decomp.pdf).

On a fixed corpus, the same test with its full label set and *total* score gives the minimum for that corpus if choices can use enough fresh names. Row terms may cancel. Restricting choices to a pruned vocabulary can also lower the minimum. The following specialization exploits contiguous structure and gives a sharp worst case even with observed-word eligibility.

## 3. Exact test for whole-entry segmentation

All single letters are available. Every template entry has length at least two. For a row $w$ of length at most $L$, let $g(w)$ be the saving from the best segmentation using the template and singletons. The empty string and single letters have zero gain. Define an interval difference, zero below length two, by

$$
h(w)=g(w)-g(w[:-1])-g(w[1:])+g(w[1:-1]).
$$

The slices remove the last letter, the first letter or both. Each row gain is the sum of $h$ over all its intervals, counted with multiplicity. Indeed, summing over the starting point first gives the gain increment at each end, and these increments telescope.

**Cut test.** If some internal cut has no entry occurrence crossing it, every parse splits at that cut. The same split remains valid in the three trimmed strings, allowing empty sides. Additivity across the split cancels all four terms. Thus a nonzero difference has an entry crossing every internal cut. In particular every letter belongs to some occurrence, and the spelling lies entirely in $X$.

For corpus factor counts $m$ this yields the exact identity

$$
G(\phi)=\sum_{u\in X^{2\ldots L}} h(u)\,m(\phi(u)).
$$

In the sum use all symbolic strings with lengths from 2 through $L$. Only substrings completely in the image of $\phi$ can contribute. Each has a unique symbolic preimage.

**Theorem.** The minimum arity in Section 1 is exactly

$$
a_L(T)=\max_{2\le |u|\le L,\ h(u)\ne0} c_T(\mathrm{alph}(u)).
$$

To get an upper bound assign each term of the identity to a minimum cover. Covering entries need not themselves occur in $u$. For the reverse direction take a shortest maximizing $u$ with positive cover number $s$. Use one row spelling $u$ under the identity naming. Flip each variable occurring in $u$ independently between its original and a private fresh label. The full-interval contribution is $h(u)$ precisely when none flips and zero otherwise. Every proper interval contribution with nonzero coefficient has a cover of size below $s$ by minimality of the witness length. It therefore misses some flipped variable. The alternating sum of the score has magnitude $|h(u)|$, which terms of arity below $s$ cannot produce.

If all template entries fit the row cap and must occur in the input, add the orbit of the template rows under all these independent label swaps, as a symmetric multiset. Its score stays constant and every tested choice is observed. If a common order with no repeated label is imposed, use increasing templates and maximize only over increasing $u$. Each fresh twin can be placed next to its original. Restrict the identity and the same proof to these rows.

## 4. The sharp row bound

For $L\ge2$, the worst template requires exactly $\lceil L/2\rceil$ coordinates. For the upper bound cover the first uncovered position by choosing an occurrence crossing the next cut, covering at least the next two positions. If only one position remains, use an occurrence crossing the preceding cut. This covers all labels, even with repetition.

For the lower bound take a row of length $2r-1$ with all letters distinct and use all its successive bigrams as the template. For $r\ge2$, hold the even positions fixed. At each odd position independently retain the original label ($b_i=1$) or replace it by a private alternative ($b_i=0$). Every chosen entry sees just one bit. The gain on the original row is

$$
\sum_{i=1}^r b_i-\prod_{i=1}^r b_i.
$$

Each retained odd position can match at most one neighboring even position. If some odd position is missing, match all retained positions to its left toward the right, and all retained positions to its right toward the left. If all are present there are only $r-1$ even positions and all can be matched. The order-$r$ difference is $-1$. For even $L\ge4$ the construction uses $L-1$ positions. A single bigram suffices for $L=2$.

For example, rows of length four admit pairwise tables after fixing the template, even if three selected words overlap. At length five the template $ab,bc,cd,de$ can require ternary terms. This obstruction does not rule out reductions using new variables or larger domains.

## 5. An application of the weighted clique theorem

Consider the explicit free-letter selection problem with fixed word count budget $K\ge3$ and rows of length at most four. Let $N$ be the input size in words on a word RAM, with labels fitting a word and repetitions written out. An optimum may use just observed substrings. There are $O(N)$ candidates. We can compute the exact optimum and a witnessing dictionary in deterministic time

$$
O_K\!\left(N^{K-0.0017\lfloor K/3\rfloor}\right).
$$

Here we use the published maximum-weight clique result as a black box. The reduction is as follows.

1. Try each number $k\le K$ of selected nonsingletons, each length pattern and each equality partition of the at most $4K$ positions. Ignore templates with duplicate entries. This is a function of $K$ alone.
2. For each template prepare a part for each entry. Its vertices are candidates of the correct length and internal equality pattern. Pair compatibility tests all cross-entry equalities and inequalities. These local tests are equivalent to the existence of a single injective relabeling.
3. Assign the factor-count contributions from Section 3 to single vertices or pairs. Sorted factor counts suffice to look up any spelling. The number of lookups per table entry depends only on $K$. For $k\ge3$ add each unary score to edges incident to its vertex for exactly one other part. Pad parts to the same size and give pairs involving padding or incompatible labels a negative weight whose magnitude exceeds the sum of the absolute bounds on all other edge scores. A valid solution has nonnegative gain. Discard a template with negative maximum.
4. Counts and coefficients give polynomially bounded integer weights for fixed $K$. One can pad each part to at least $N$ vertices and at least a constant depending on $K$. Apply [Alman and Vassilevska Williams, Corollary 39](https://arxiv.org/pdf/2610.06783#page=58) to the complete multipartite graph. The number of parts is fixed. For $k<3$ enumerate directly. Preprocessing costs at most $O_K(N^2\log(2N))$, absorbed in the displayed bound. The exponent is increasing in $k$.

This consequence uses the **maximum** case of the published theorem. Its connection to Anthropic and the scope of the external Lean results are described in the [authors' methodology section](https://arxiv.org/pdf/2610.06783#page=63) and the [formalization guide](https://github.com/anthropics/formal-math/tree/main/3sum-apsp). We have not built the external formalization or implemented the weighted clique algorithm. This is an asymptotic transfer for fixed $K$. It gives neither a measured speedup nor an FPT algorithm. The [hardness result](budget.md) varies $K$.

## 6. All lengths for one template

A finite-state computation suffices to find the exact arity even with no row cap. It can also decide whether any finite factor cutoff works for the fixed template.

Let $b$ be the longest entry length, at least two. When appending a symbol, the increase in optimal gain is the maximum of zero and

$$
|v|-1-\text{sum of the last }|v|-1\text{ gain increments}
$$

over matching suffix entries $v$. Increments are integers in $[0,b-1]$. Store just the last $b-1$ letters and increments, or all of them while the prefix is short. Run two copies, one skipping the first letter, and store the set of symbols seen. The difference of the latest increments is $h$. A finite search gives the largest cover number among reachable states with nonzero $h$ and a shortest witness.

Keep the reachable states that can reach such an accepting state. A cycle in this subgraph gives arbitrarily long nonzero intervals. Otherwise a longest path gives the largest contributing length. These lengths really are necessary for ordinary factor counts. For nonzero $h(w)$ compare the two corpora consisting of the positive and negative slices in its definition. All counts of proper factors agree, yet the gain differs by $h(w)$. For the template consisting solely of $aa$, the arity is one and the required span is unbounded.

The direct construction uses at most $2^{|X|+1}(1+\sum_{j=1}^{b-1}(|X|b)^j)^2$ states. Minimum covers can be found by trying all subsets of entries. This crude bound establishes decidability. It is usually wasteful.

## 7. Reproducible tests

[The compiler](../checks/interaction.py) checks the odd-position construction through $r=9$, including the symmetric eligibility rows. On 120 small random templates its actual unary and pair tables agree with direct segmentation on 250 compatible assignments and exclude 20,214 inconsistent ones. The finite-state implementation is compared with enumeration of 116,280 words across 114 binary templates through length nine. See [recorded results](../evidence/interaction.json) for examples, including finite and infinite spans. These tests exercise the dictionary specialization. The general partial-match statement is a separate mathematical argument.

[Interaction.lean](../lean/Interaction.lean) proves the interval identity for arbitrary integer interval scores with zero baseline, cancellation given a valid split, and the mixed-difference obstruction for lists of terms. It leaves the string-specific hypotheses, the covering argument and the complexity transfer to the proofs here.
