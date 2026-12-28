# A finite computation for every alphabet size

Consider the extra memory exponent for scoring **all** vocabularies in [the row model](locality.md). For an alphabet of $m$ letters denote the exponent by $\rho_K(m)$. The free table contains within-row factor counts up to length $K$. Use either up to $k\ge1$ words of lengths 2 through $L$, or total spelling length $B\ge2$. Set

$$
s=k(L-1)\quad\text{or}\quad s=B-1
$$

respectively. Both the alphabet size and the free window may be supplied in binary.

## 1. The polynomial

**Theorem.** There are computable nonnegative integers $d_{K,a}$, nonincreasing in $K$, such that

$$
\rho_K(m)=\sum_{a=1}^{s+1}\binom{m}{a}d_{K,a}.
$$

The full sequence of coefficient vectors, stored through its last change, can be computed in $2^{O(s\log(s+1))}$ bit operations. Evaluation costs this bound times a polynomial in $\log(m+1)+\log(K+2)$. The same runtime bound holds for the rank for choosing an optimizer, the set of winners, or the best value, with small alphabets handled separately.

For a word $w$ let $E(w)$ be its set of directed adjacent pairs. Loops are allowed. For a set of extra tokens $S$ let $E(S)$ be the union of the pairs in its tokens. Change the dictionary coordinates of the endpoint difference $h$ by inclusion-exclusion,

$$
J_S(w)=\sum_{T\subseteq S}(-1)^{|S|-|T|}h_T(w).
$$

The dictionary family is downward closed, so this change is invertible. For $J_S(w)$ to be nonzero every token in $S$ has to occur, since otherwise subsets pairing on that token cancel. Further, every internal cut of $w$ must be crossed by some occurrence of a token from $S$. With a missed cut, optimal savings for every subset split into a sum on its two sides. The same holds after either endpoint deletion, including when one side becomes empty. Consequently the mixed difference is zero.

Thus a necessary condition for a nonzero coordinate is

$$
E(w)=E(S).
$$

The vector attached to one word is supported on one block of coordinates indexed by this exact graph. Blocks have disjoint coordinates, so their ranks add. On either budget the graph has at most $s$ edges. A single directed walk visits all edges, hence at most $s+1$ distinct vertices occur. The rank for a fixed set of $a$ active letters is independent of the ambient alphabet and of the chosen letters. Summing over their choices proves the formula, including coefficientwise monotonicity.

### Computation

Enumerate walk supports over at most $s+1$ vertices, identifying relabelings. For one graph enumerate all admissible $S$ with that exact support. Use the disjoint scalar automata of [Section 5](locality.md#5-computing-the-entire-sequence-without-a-product) for all subsets needed by the inclusion-exclusion coordinates. Project the column space to these coordinates. The argument above automatically kills all words of a different support. Multiply each rank by the number of labeled copies and sum. Alternatively compute the full ranks for alphabets of sizes 1 through $s+1$ and invert the binomial transform.

For the runtime bound, dictionary spellings have total length at most $2s$. On the small alphabet this gives $2^{O(s\log(s+1))}$ possibilities, including word delimiters. The scalar automata store two lists each of $O(L)$ bounded increments and letters, with $L\le s+1$. Their disjoint total has the same bound. The tail computation and stabilization time are polynomial in this total. Exact elimination can retain original independent columns with bounded integer entries and use polynomial bit complexity. Counting relabelings by brute force also fits. Evaluating a polynomial with the resulting integer coefficients gives the stated bit bound.

For decisions use [the score-span identity](saturation.md) in its large-alphabet regimes and its one-word or bigram alternatives. All remaining alphabets have at most $s+1$ letters and can use the direct projection algorithm. The full-score polynomial is not claimed to apply unchanged to choices on those small alphabets.

## 2. Two leading terms

Write $(m)_a=m(m-1)\cdots(m-a+1)$. For $K\le s$ the top degree is $s+1$, with leading term $(m)_{s+1}$. For every $K\ge s+1$ the degree is exactly $s$. In the entry-budget case the leading term is

$$
\left(\frac1k+2(k-1)+\binom{k}{3}\right)(m)_s.
$$

For the spelling budget it is $(m)_s$. These leading terms hold also for the eventual ranks. Lower-degree coefficients can keep changing well beyond $s+1$.

### All letters distinct

A walk using $s+1$ letters and at most $s$ edges must be a simple path. Its word has length $s+1$. The covering tokens saturate every adjacent-pair slot. For the entry budget they must be $k$ words of length $L$ meeting consecutively at a single shared endpoint, in the spelling case a single token of length $B$. Every token is indispensable for covering all cuts, so $J_S=h_S$.

More generally, with $a$ occurrences forming such a chain and no others, optimal segmentation chooses $\lceil a/2\rceil$ alternating occurrences. Deleting an endpoint removes the end occurrence. The mixed difference is $(-1)^{a+1}(L-1)$, with the single-occurrence case interpreted directly. Hence each labeled simple path contributes one dimension until its length is included in the free table, and none thereafter.

### One fewer letter and long tests

Take a nonzero coordinate with $s$ letters and $|w|>K\ge s+1$. A letter repeats. The connected walk support contains a directed cycle, including a possible loop or two opposite edges. Therefore there are at least $s$ distinct directed pairs. Equality is forced. All token slots are full and no directed pair occurs twice across or within tokens. In the spelling case this forces a single length-$B$ word. In the entry case it forces $k$ length-$L$ words.

Every cut is covered by exactly one occurrence. Two different occurrences crossing the same cut would assign its directed pair two token slots, or agree in token and offset and hence be the very same occurrence. It follows that all occurrences are the successive length-$L$ chunks of stride $L-1$ starting at the first letter. This uniquely determines $S$ from $w$. All members occur and removing any leaves an uncovered cut. The nonzero chain difference just computed is a vector on one coordinate.

Regard each token as an edge between its first and last letters. The chunks form a walk using all $k$ edges. There are more than $k$ chunks, so some edge repeats and the endpoint graph contains a directed cycle. Thus it has at most $k$ endpoint letters. Together with at most $k(L-2)$ private interior letters this can reach $s$ letters only with equality. All interior letters are private, and the endpoint graph has exactly $k$ vertices and $k$ edges.

A connected directed unicyclic graph traversable by a single walk has a directed cycle, an optional chain entering it and an optional chain leaving it. Indeed each edge off the cycle is a bridge that can be traversed at most once. Conversely any such graph admits arbitrarily long covering walks by taking extra laps. Assigning the private interiors and spelling such walks gives the required nonzero singleton coordinates. No unintended occurrence can start elsewhere, since a first adjacent pair occurs at just its designated slot in the chunk description.

There are three cases for the count relative to $(m)_s$.

* A bare cycle gives $1/k$ because its starting token is arbitrary.
* With one nonempty chain, choose the cycle length from 1 through $k-1$ and the direction of the chain. This gives $2(k-1)$.
* With both chains nonempty and cycle length $c$, choose their lengths in $k-c-1$ ways and the relative attachment in $c$ ways. The incoming chain anchors the cycle. Summing gives $\binom{k}{3}$.

The spelling case uses the same argument for a single token. Its endpoints coincide and the other letters occur once.

## 3. A late change that a length cap misses

With two extra words of length at most four, the binary alphabet has a rank drop at $K=14$. On the directed graph with pairs 00, 01 and 10, the rank from words longer than fourteen is 55. Adding the two words 00010000100001 and 10000100001000 raises it to 57. Each word exceeds the entire eight-letter spelling of any allowed pair of tokens. The degree argument controls the number of active letters, not the last relevant word length.

The [algorithm](../checks/support.py) and [audit](../checks/support_check.py) calculate 15 pairs of leading coefficients, compare 498 evaluations against the [single-token](borders.md) and [bigram](bigrams.md) formulas and cross-check 108 whole-menu ranks. The [tables](../evidence/support_check.json) use the last listed entry forever after each coefficient sequence stabilizes.
