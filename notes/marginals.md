# How much of the input must a dictionary optimizer see?

Two statistics with no row identifiers behave differently under the same change of prices. A joint count can refer to distant positions. A factor count refers to consecutive letters of a realized row. We derive the exact cutoff for each. The proofs concern the information available to an algorithm, even one with unlimited computation.

## 1. Model and results

There is a finite ordered universe of labels. A row is a subset emitted in that order. Labels can recur across rows but only once in a row. The input is a finite multiset of rows, possibly including the empty row. Each active label occurs in at least one row. Use the induced alphabet of active labels throughout. It can be recovered by counting singletons.

A dictionary consists of distinct, nonempty, increasing words over this alphabet. Reading a word emits it whole. A parse concatenates reads to make a single row. For each dictionary the answer is infeasible if any row has no parse. Otherwise the answer is the sum over rows of row length minus the minimum number of reads. Call the function giving this answer for every permitted dictionary the **profile**. A dictionary may contain unused words. When optimizing, we can always discard such nonsingletons. For more on these conventions see [pricing and complexity](budget.md).

The budget $B\ge2$ is integral. The cost of each nonsingleton is its length. Omitting a singleton pays a credit $\rho\in[0,1]$. At zero credit keep all singletons by convention. At positive credit the choice is part of the dictionary. Charge the exact amount without rounding.

|Input statistic available up to a cutoff|Smallest sufficient cutoff in the worst case|
|---|---|
|Counts of conjunctions of presence and absence on arbitrary labels, given a promise of maximum possible immediate outdegree at most $d\ge1$|$q=2+(B-1)(d-1)$|
|Counts of all contiguous nonempty factors, with no boundary markers|$T=\lfloor B+2\rho\rfloor$|

**Theorem 1.** Each cutoff is sharp for each of three tasks separately. These are answering the profile, computing the optimal gain, and returning any optimal dictionary. The last task allows arbitrary tie breaking. The lower bounds can use distinct rows. There is no bound on their number in this statement. The degree in the first row is on the original labels, before any block compression.

**Theorem 2.** For at most $M\ge2$ rows, counting multiplicities, the sharp cutoff for the joint-count **profile** is $\min(q,1+\lfloor\log_2 M\rfloor)$. This also upper bounds the two optimization tasks. The sparse lower bound below concerns the profile.

These are restrictions on the kind of query, not bounds on storage in bits. Giving the same row identifiers across queries would make one-coordinate projections sufficient. The promise on $d$ supplies a bound, not the graph itself. If $d=0$, all rows have length at most one and the optimization is trivial. The formulas allow the universe to grow.

## 2. Joint counts suffice

For a label $x$, let $S(x)$ consist of labels immediately following $x$ in some row. Recover it in increasing order. When considering $y>x$, ask for rows containing both and excluding the successors already discovered. A positive count certifies the edge. In a row with an intervening label, the first label after $x$ would have been discovered earlier. Stop as soon as $d$ successors are found. This uses at most $d+1\le q$ labels. See also the [earlier support result](width.md).

**Path query.** To count a specified consecutive path $x_1,\ldots,x_\ell$, $\ell\ge2$, first check each edge exists. Require both endpoints. At each step $x\to y$, exclude the members of $S(x)$ earlier than $y$. When $y$ is not the largest successor, also require $y$. Each step costs at most $d-1$ extra literals. In the latter case a later successor saves a slot. In the former case, when $y$ is largest, a successor must exist because the last endpoint is present. Induction from the left forces exactly this path. We may replace either endpoint test by a test for another label known to imply it. The resulting query counts the path **together with** the replacement tests. Thus its width is at most

$$
2+(\ell-1)(d-1).
$$

[Width.lean](../lean/Width.lean) proves the existence of such a conjunction given a covering list of possible successors, including endpoint replacement. It does not formalize the dictionary argument below.

**Forced words.** Let $m_x$ count occurrences of $x$ in the dictionary. Reject a missing active label. Put $C=\{x:m_x\ge2\}$ and let $U$ be the set of omitted singletons. The charge is

$$
\sum_x(m_x-1)+(1-\rho)|U|.
$$

In particular $|C|\le B$. A label stored once forces its unique entry whenever present. Call such a label an anchor. For each entry with anchors, choose one representative $a$. Use single and pair counts to check the following conditions.

1. Whenever $a$ is present, every letter of its word is present. No other label strictly inside the span is present with $a$.
2. Every other anchor of the word occurs just as often as $a$. By the first condition, this gives equivalence.
3. Representatives of different words sharing a letter never co-occur.

Failure implies infeasibility. Success fixes a set of disjoint forced intervals in every row. Their total read count is the sum of representative frequencies.

**What remains.** Count occurrences of each increasing nonempty word $w$ on $C$ that are contiguous in the original row and entirely outside forced intervals. For a singleton, subtract from its frequency the representative frequencies of forced words covering it. For longer $w$, a forced interval touching the occurrence has its representative outside it. A representative to the left forces coverage of the first letter and one to the right forces coverage of the last. This follows from contiguity and the fact that no letter of $w$ is an anchor.

List all representatives on the left whose words contain the first letter, and symmetrically on the right. Events on each list are pairwise disjoint by condition 3. From the unmodified path count subtract its intersections with each listed event. Add back its intersections with each left and right pair. Each intersection is a path query replacing the respective endpoints. No wider query is needed.

Write $r(w)$ for this residual factor count, zero for nonincreasing strings. The count of entire nonempty uncovered runs equal to $w$ is

$$
r(w)-\sum_{a\in C}r(aw)-\sum_{b\in C}r(wb)+\sum_{a,b\in C}r(awb).
$$

Each run with positive count must parse using only words on $C$. Test this by the ordinary segmentation recurrence and charge its minimum cost times the count. No read can cross a forced interval. Together with the forced reads this computes the profile. There are at most $2^B-1$ nonempty run candidates, so evaluating one supplied dictionary takes $2^{O(B)}$ times a polynomial number of queries and arithmetic operations. Searching over dictionaries is a separate problem.

**Sparse refinement.** One can also recover the entire row multiset with queries of width $1+\lfloor\log_2 M\rfloor$. Among the remaining rows find a varying coordinate and condition on its less frequent nonempty side. Repeat until every untested coordinate is constant on this group. A probe costs the number of previous splits plus one. Each split at least halves the mass. The final group consists of copies of one known row. Subtract them from all later answers and repeat. This is the familiar minimum-volume phenomenon for $[t]$-trades. See [Ghorbani, Kamali, Khosrovshahi and Krotov](https://arxiv.org/abs/1810.02296). The extra point here is to attain that obstruction with a degree promise and a specific dictionary decision.

## 3. Joint counts are necessary

Choose $2\le s\le q$. Build a target $u=x_1\cdots x_B$. The all-zero setting of $s$ bits emits exactly $u$. Each position depends on at most one bit. Alternatives and blockers below are fresh labels in the indicated order.

* The first bit chooses $x_1$ or an alternative. The last bit retains or omits $x_B$.
* Spread $s-2$ more bits among the $B-1$ gaps, at most $d-1$ per gap. In a gap ending at an internal $x_i$, zero bits means $x_i$ is fixed. With $t>0$ bits, insert $t-1$ optional blockers, then choose between $x_i$ and an alternative using the last bit of the gap.
* In the final gap all its bits control optional blockers, followed by the separate last bit for $x_B$.

Every internal handoff has a mandatory label, possibly one of two alternatives. The possible successors of a label are confined to the remaining blockers before the next handoff and the choices at that handoff. For an internal gap with $t>0$ the bound is $t-1+2\le d$. The last gap contributes at most $t+1\le d$. An absent final endpoint has no successor.

Split the rows by parity. Each side has $2^{s-1}$ distinct rows. Any query of width below $s$ misses an entire bit group. Flipping that bit preserves its answer pattern and pairs the two sides. Only the even side contains the target as a contiguous factor, exactly once. The dictionary of all singletons and $u$ distinguishes them at cost $B$. Taking $s=q$ gives the profile lower bound, and taking $s=\min(q,1+\lfloor\log_2 M\rfloor)$ gives Theorem 2.

## 4. Ordinary factor counts suffice

Here the oracle returns aggregate frequencies of consecutive substrings. There are no row identifiers and no explicit boundary symbols. The combinatorics is related to [k-abelian equivalence](https://www.sciencedirect.com/science/article/pii/S0304397516302468). We need a cutoff for a whole family of parse objectives on multiple rows.

Use the same $C$ as in Section 2. Split single-copy labels into singleton entries $Z$ and anchors $A$ in nonsingleton entries. A member of $Z$ separates independent parses. Every member of $A$ has its singleton omitted. Consequently

$$
|C|+(1-\rho)|A|\le B.
$$

Consider each gap of labels of $C$ between consecutive anchors or separators, allowing the row ends as separators. Keep the anchor on each side when present. Include empty gaps incident to anchors. A gap with no anchor and no letters costs nothing and need not be counted.

To count a specified framed gap, query the concatenation of its given parts. When a side has no anchor, exclude all one-letter extensions from $C\cup A$ on that side. If both sides are unframed, add back the two-sided extensions. For instance the count for a nonempty unframed string $w$ is

$$
m(w)-\sum_{x\in C\cup A}m(xw)-\sum_{y\in C\cup A}m(wy)
+\sum_{x,y\in C\cup A}m(xwy).
$$

Skip impossible strings by checking strict increase. Every nontrivial query uses at most $|C|$ copied labels and $h\le2$ distinct anchors. Its length is at most $|C|+h\le B+\rho h\le B+2\rho$. This includes extensions.

Count each forced word once per occurrence of its first anchor, and each separator once per occurrence. For each positive-mass gap perform the following parse check.

* If the left anchor has a next anchor inside its own word, the right anchor must be that next anchor, with the exact prescribed intervening string. Check the reverse requirement from the right. These tests also detect a missing required anchor at a boundary.
* Otherwise the left word forces a prefix of the gap and the right word forces a suffix. An absent anchor forces the empty string. Check both strings and reject any overlap. The remaining interior must parse with entries wholly in $C$. Add its minimum reads times the gap count.

These local tests glue along forced anchors. Each chain of prescribed anchors starts and ends in its correct order, consumes exactly its entry, and cannot overlap another chain. The free interiors are disjoint. This proves sufficiency, again with at most $2^{O(B)}$ times polynomial work per dictionary.

With free letters, the profile actually determines every factor count of lengths $2,\ldots,B$. Testing just one purchased word $w$ gives exactly $(|w|-1)m(w)$ since it occurs at most once per row. Conversely those counts suffice for the gain profile. Singleton-only gaps cancel from the gain, or one can use the [interval expansion](interaction.md). Recovering absolute reads also needs the total input length. Thus in this case two inputs on the same active alphabet have the same profile exactly when these counts agree. For positive credit a cutoff theorem alone does not identify the minimal quotient.

## 5. Factor counts are necessary

Let $u=a w b$ have $T$ distinct ordered letters. Compare the two pairs of rows

$$
\{awb,w\}\qquad\text{and}\qquad\{aw,wb\}.
$$

All factors shorter than $T$ have identical counts. An occurrence missing an endpoint cancels by inclusion and exclusion. The dictionary containing $u$ and all interior singletons, omitting both endpoints for positive credit, costs $T-2\rho\le B$. Keep all singletons when $\rho=0$. On the left the gain is $T-1$. On the right the dictionary is infeasible at positive credit and gains zero at zero credit.

For a concrete boundary, take $B=2$ and $\rho=1$. The rows $(abcd,bc)$ and $(abc,bcd)$ agree through trigrams. The dictionary $[abcd],[b],[c]$ reads the first pair and cannot read the second. Its excess storage is two.

The order premise matters. If letters may repeat, for any proposed finite cutoff choose $m$ large enough that $2m-2$ exceeds it. Compare unary rows of lengths $(2m,2m-2)$ and $(2m-1,2m-1)$. Their counts agree through the cutoff. The fixed dictionary $[a],[aa]$ saves one more read on the first input, even with free letters and budget two.

## 6. Force an optimizer to distinguish the inputs

Testing a bad dictionary might reveal something irrelevant to optimization. The next construction makes the information indispensable for an optimal decision. It uses fresh labels earlier than all original labels. Each fresh label $p$ occurs only in the two rows $p$ and $p z$ for a specified nonempty string $z$. Different pairs always have different prefixes. This preserves distinctness, and each fresh label has outdegree one.

**Protect a singleton.** Add $B+1$ such pairs with $z=x$. Omitting $x$ would require all $B+1$ words $px$. Each $p$ also has to be stored on its own. Hence $\sum_x(m_x-1)>B$. This forbids the omission regardless of credit.

**Assign weight without repeated rows.** To emphasize a target $u$, add $P$ fresh pairs with $z=u$. Let $H$ bound the total length on either input before adding any such heavy pairs and put $P=H+B+1$. At most $B$ heavy rows can use an entry containing a prefix together with another letter, since each such prefix is duplicated. Each affected row saves at most one more than the upper bound $|u|-2$ for a row lacking an exact payload read.

**Length-$B$ targets.** For the joint lower bound use the parity pair with $s=q$. For the factor bound when $T=B$ use the pair from Section 5. Protect every original singleton. For the value task, make only $u$ heavy. Without purchasing $u$ the total gain is at most $P(B-2)+B+H<P(B-1)$. Purchasing $u$ spends the budget and gives gains $(P+1)(B-1)$ and $P(B-1)$.

For the task of returning an optimizer, take a disjoint ordered copy with target $v$ and reverse the two sides in that copy. Make both targets heavy and protect all original labels. There is still at most one empty row on either side. Without buying either full word, the sum of gains on a pair of heavy payloads, ignoring fresh prefixes, is at most $B-2$. Indeed one nonsingleton of length below $B$ saves at most $B-2$. With two or more, their total length is at most $B$ and each can be used at most once across a payload pair since the alphabets are disjoint. For exceptional prefixes use the following more precise accounting. The gain of a prefix entry of length $j$ is $j-1$. Ignoring its prefix leaves a substring of the payload. For each pair the total charge of entries used there is still at most $B$, and each is used at most once. Gain above $B-2$ requires a single entry of length $B$ involving a fresh prefix. There are at most $B$ such exceptions in total. Thus $P(B-2)+B+H$ still bounds the total. Buying a whole target is necessary, and only the target on the winning arm is optimal. The optimal dictionaries are disjoint across the two sides, in the sense that there is no common optimizer.

**Length-$T$ targets with $T>B$.** Use a single pair from Section 5, protect the interior letters, and make $u$ heavy. Its purchase demands omission of both endpoints, since $T-B>\rho$ in this case. No other singleton can be dropped. The remaining slack $B+2\rho-T$ is strictly less than one. On the first input this gives gain $(P+1)(T-1)$. The second input cannot make the purchase feasibly. Every solution omitting the full word has gain at most $P(T-2)+B+H<P(T-1)$. This one pair separates both the optimum values and the optimizers.

All added rows are common to both inputs, so none repair the missing statistics. This completes Theorem 1. If only the profile matters, the unpadded examples are much smaller. The larger instances isolate a logical step from scoring a candidate to making a choice.

## 7. What the checks establish

* [Joint evaluator](../checks/marginals.py) and [records](../evidence/marginals.json) compare its answer with direct segmentation for 78,030 combinations, check 172 pairs of parity classes by erasing each bit group in turn and run 180 sparse reconstructions. The ordered universes have at most four labels for the dictionary sweep. The four-label case uses seeded samples.
* [Factor evaluator](../checks/factors.py) and [records](../evidence/factors.json) compare both oracles with the same exact row recurrence on 78,030 common inputs at five credit rates. There are 18,159 feasible answers. The script checks 78 cutoff witnesses, 32 repetition examples and the heavy constructions. The credit draw changes which singletons are required compared with the first sweep.
* The optional [integer program](../checks/flip_mip.py) recomputes optimization over every observed substring for 72 small instances, including both sides and several prices. See [the run record](../evidence/flip_mip.json). This is a numerical cross-check of optima and decoded solutions. It does not certify that no other optimizer ties. The strict bounds in Section 6 address that issue.

A remaining question is whether a much smaller number of distinct rows already forces the optimization lower bounds. Another is to characterize the actual profile quotient for positive credit. For example, adjoining a singleton row for every label makes all omissions infeasible. The two sides of Section 5 then have the same profile when $T>B$, although their length-$T$ counts still differ.
