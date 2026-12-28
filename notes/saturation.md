# When asking for a winner retains every score

Given two histories of complete rows, suppose that **every possible common continuation by rows** yields the same set of optimal vocabularies. Can the histories have different savings under some fixed vocabulary?

In the following regimes they cannot. The decision itself can be tiny, yet preserving all its future versions determines every current score. The statement concerns exact optimal segmentation with free letters, as in [the row model](locality.md).

## 1. The two regimes

Use an alphabet of $m$ letters. All words, including repetitions, are admissible subject to the stated bounds.

* **Entry budget.** Up to $k\ge2$ extra words, of lengths 2 through $L\ge3$. Assume $m\ge(k-1)(L-1)+2$.
* **Spelling budget.** Extra words of length at least two with total length at most $B\ge4$. Assume $m\ge B$.

**Theorem.** In either regime, the following tests for two complete row histories are equivalent.

1. Every fixed vocabulary has the same total savings.
2. Every common continuation gives the same maximum savings.
3. Every common continuation gives the same set of maximizing vocabularies.
4. Every common continuation gives the same chosen vocabulary under a fixed priority rule.

For every free window $K$, the ranks for full scores, best value, any maximizing vocabulary and all ties in [Theorem 1](locality.md) agree. The memory lower bound even permits arbitrary tie breaking. The equivalence of individual histories in item 4 assumes the specified priority rule.

The alphabet hypotheses are sufficient. The binary example with $k=L=3$ in the [rank table](locality.md#6-a-checkable-instance) shows that dropping all size conditions can change the answer.

## 2. A span identity on actual strings

View $g_D$ as a rational-valued function of a single row. We prove that **differences between maximal dictionary scores span every dictionary score** as functions. By finite-dimensional duality, it suffices to take an arbitrary linear functional $\ell$ on their joint span, assume $\ell(g_D)=c$ for all maximal dictionaries, and show that it vanishes everywhere.

Scores add across groups of words on disjoint alphabets. Their occurrence intervals cannot share positions, so their optimal disjoint selections can be combined. Write $g_t$ for the score with just the extra word $t$. A second elementary identity uses three distinct letters.

$$
g_{\{ab,bc\}}=g_{ab}+g_{bc}-\tfrac12 g_{abc}.
$$

The only possible conflict between occurrences is the shared b in abc. Each such conflict is isolated and costs one. Occurrences of abc cannot overlap and each saves two.

### Entry budget

Compare sets of $k$ distinct loops, words of the form aa. The common functional value forces every single loop to have the same value $\lambda$ by exchanging one loop. There are at least $k+1$ letters. Also $c=k\lambda$.

For a single word $t$, choose a letter x it uses. Compare $t$ with xx, in both cases padding by the same $k-1$ loops outside $t$. This gives $\ell(g_t)=\lambda$. More generally split any dictionary of fewer than $k$ words into connected components under sharing a letter. A connected component of $r$ words uses at most $r(L-1)+1$ letters. The size condition leaves $k-r$ letters for disjoint padding because $r\le k-1$. Hence this component has value $r\lambda$. Add the components.

Applying the identity above now gives $2\lambda=2\lambda-\lambda/2$, so $\lambda=0$ and all evaluations vanish.

### Spelling budget

Let $k=\lfloor B/2\rfloor$. Sets of $k$ distinct loops are maximal, so again $c=k\lambda$. Every dictionary of spelling length $s$ can be padded to a maximal one with $\lfloor(B-s)/2\rfloor$ disjoint fresh loops. Hence

$$
\ell(g_D)=\left(k-\lfloor(B-s)/2\rfloor\right)\lambda .
$$

For ab, bc and their two-word dictionary the coefficients are 1, 1 and 2. The coefficient for abc is positive. The same identity forces $\lambda=0$.

In either regime the span identity survives restriction to any inputs and application of any linear map, in particular the endpoint difference followed by restriction to lengths greater than $K$. This proves the asserted rank equalities.

## 3. From scores to future decisions

Equality of all scores is sufficient by additivity across rows. Conversely, if two profiles differ, some maximal score differs and some pair of maximal scores has different relative gaps, by the span identity.

For the value, append enough copies of rows spelling the entries of a differing maximal dictionary to make it strictly best on both histories. The two values differ. For the decision tests use the finite list of rows containing every dictionary entry and every row of either history. Write $x,y$ for the two row-count vectors on this list. Every maximal dictionary has a strictly positive exposing point by small perturbation. A nonmaximal dictionary loses strictly to a maximal extension at every positive point since a missing word is itself among the rows.

Take a positive integral count vector $w$ where maximizers with different slopes on $x-y$ tie, as in the [separation argument](locality.md#4-why-the-same-order-of-memory-is-necessary). Choose $T$ large enough that $Tw-x$ and $Tw-y$ are nonnegative. These two possible common continuations compare the center $Tw$ to the two outer points $Tw\pm(x-y)$. Their outer winner sets are disjoint by the midpoint argument. Consequently at least one comparison changes the winner set, and at least one changes a prescribed priority choice. This proves the equivalence.

## 4. Where one dimension can be saved

With just one extra word and at least two letters, all singleton score functions are independent by evaluating the candidate words in order of length. The evaluation matrix is triangular with nonzero diagonal. At $K=0,1$ their differences cost exactly one dimension less. At $K\ge2$ a word ab with distinct letters has zero tail, so the differences recover the entire tail span.

For $L=2$, $k\ge1$ and $m\ge k+1$, the loop padding argument through the identity step gives $\ell(g_D)=|D|\lambda$. There is exactly one independent functional annihilating maximal differences before any length-two counts are provided. Summing evaluations over the two-letter inputs gives $|D|$. The maximum value has full rank since a functional vanishing on maximal scores has $\lambda=0$. At $K\ge2$, ab again has zero tail, forcing $\lambda=0$ there. The [bigram formula](bigrams.md) computes the remaining dimensions.

[The constructive decoder](../checks/saturation.py) recovers scores from differences against one reference maximal vocabulary. The [audit](../checks/saturation_check.py) uses a restricted oracle and checks against direct segmentation. See [records](../evidence/saturation_check.json) and [the alphabet-size formula](support.md).
