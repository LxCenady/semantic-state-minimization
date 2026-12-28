# When can the updater see the side information?

Ask for the last 100 bits of a stream in order. Give the decoder the exact counts of all substrings of lengths 1 through 100, including overlapping occurrences. If the updater can consult the same table on every step, **one additional bit** suffices. If only the decoder can consult it, **100 additional bits** are necessary for unbounded streams. Both bounds are exact. The table can be enormous and is excluded from both costs.

## 1. Minimal sufficient state

For a fixed deterministic response $f$, associate to a history $u$ the function $z\mapsto f(uz)$ on all future inputs, including the empty one. Two histories are equivalent when these functions agree. This is the familiar residual construction. The machine can update the equivalence class on receiving a symbol. Every exact deterministic implementation refines the classes. Related terminology includes [sufficient information states](https://arxiv.org/abs/2212.00523) and [minimal sufficient state](https://arxiv.org/abs/2303.14281). This construction alone makes no originality claim.

Suppose a free statistic $H$ is updatable from itself and the next input. If it is available throughout, the smallest number of private labels equals the **maximum number of response classes in a single fiber of $H$**, for finite counts. Necessity follows by continuing two equal-statistic histories with the same word. For sufficiency number the response classes separately inside each fiber. The old label and statistic identify the response class. Both it and the statistic have well-defined successors, so the new label is determined.

When only the decoder sees $H$, a private update must work across different fibers without knowing which fiber it is in. The preceding count remains a lower bound. It can miss almost the entire memory cost.

## 2. A periodic sampling problem

Fix an alphabet of size $b\ge2$ with a default symbol 0. Positions are numbered from one. Fix a period $p\ge1$ and a set $R$ of residues modulo $p$. At every time return, for each labeled residue $r\in R$, the last symbol at a position of that residue, or 0 if none. There is no free clock. When provided, $H_K$ is the table of all overlapping substring counts through length $K\ge1$. Put $j=K-1$.

**Theorem.** For nonempty $R$ the exact number of private states without a table is $p b^{|R|}$. With either kind of table access it is 1 for $j\ge p$. For $0\le j<p$ it is

$$
M_{\rm online}=b^{\max_{t\in\mathbb Z_p}|\{r\in R:(t-r)\bmod p\ge j\}|},
\qquad
M_{\rm end}=\min_{d\mid p}d\,b^{(p/d)|R\bmod d|}.
$$

All residues use least nonnegative representatives. The empty-output problem uses one state. Counts are for exact answers at every prefix with no length limit. Finite hard instances exist, though the construction below can have exponential length in $p$.

Without a table, store the phase and the last selected symbols. All combinations are reachable. Different vectors give different answers now. For equal vectors and different phases, pick any selected residue. Its two next update times differ. At the earlier time choose a symbol changing that coordinate. This distinguishes the phases.

The table gives length by summing unigram counts. For a string $v$ of length between 1 and $j$, the number

$$
H_K(v)-\sum_a H_K(va)
$$

is the indicator that $v$ is the current suffix. Thus the most recent $\min(j,n)$ symbols of a length-$n$ history are known and the table can be updated from itself. Online, store exactly the selected symbols with ages at least $j$, using default zeros when necessary. Before updating, the full response is recoverable, and so are the locations to repack after the next symbol. For $j\ge p$ the whole answer is free.

For readout-only access choose a divisor $d$ of $p$. Keep phase modulo $d$ and, in each class of $R\bmod d$, a queue of the last $p/d$ arrivals to that class. At decoding, the true length from the table addresses the correct member of each queue. The queues include default zeros. This proves every stated upper bound.

## 3. A common family of equal-table tests

Work with $j<p$. Let $V$ be any nonempty family of words of length $p$. Form $W_v$ by concatenating the blocks $0^j u$ for all $u\in V$ in some order ending with $u=v$. Prepend a fixed number of zeros to make the common length a multiple of $p$.

For any fixed earlier history $y$, the tables of $yW_v0^j$ agree for all $v$. After the leading zeros and the first spacer, each block $u0^j$ starts with the same preceding suffix of length $j$ and hence adds the same counts regardless of its order.

If $u,v$ last differ in position $i\in\{1,\ldots,p\}$, append just

$$
h=\max(0,j-(p-i))
$$

zeros instead. The two tables still agree. Their suffixes of length $j$ now agree, so completing the padding would add identical counts, and these can be subtracted. The differing symbol has age $\max(j,p-i)<p$, still the last in its residue.

For the online lower bound choose the initial phase of $y$ giving the maximum in the formula. Vary only the positions of the final $p$-block corresponding to the older selected symbols, with all other symbols fixed. No extra padding is necessary to equalize the tables. All the responses differ on a common fiber.

## 4. What an updater without the table must remember

For each reachable private state $q$ let $S_q$ be its set of possible phases. Choose a state with $|S_q|$ maximum and write $S=S_q$. Reading any fixed word of length $n$ maps that state to one with phase set **exactly** $S+n$. Containment follows by following the word from every possible phase, and equality by maximality. This step uses the missing table access.

Let $d$ be the number of distinct translates of $S$. Its stabilizer is the subgroup of multiples of $d$ modulo $p$, of size $p/d$. Every translate occurs as a maximum-size phase set. Fix one such translate $T$ and a state realizing it. Use the preceding family $V$ varying the symbols at all positions in $R-T$ modulo $p$.

All words $W_v$ lead from that state to states with the same phase set $T$. For any two words of the family choose their last differing position $i$. Some $t\in T$ gives $t+i\in R$. Use a history $y$ reaching the chosen state in phase $t$. The test in Section 3 gives the same table and different required answers after a common padding. Hence the two states immediately following $W_v$ must be distinct. The choice of $y$ may depend on the pair. The successors of the private state do not.

This forces $b^{|R-T|}$ states for each translate. Since $T$ contains a whole coset of the stabilizer, $|R-T|\ge(p/d)|R\bmod d|$. Summing over translates proves the lower bound for the divisor selected by the machine, hence also for the minimum.

## 5. Consequences and checks

When $R$ is all residues, the table's length rotates the labeled answer into the ordered last $p$ symbols and conversely. At $K=p$ the two costs are $b$ and $b^p$, giving the opening example. This rotation argument uses the free length. Without it, a sliding window and a labeled phase vector are distinct tasks.

At $p=b=2$, $R=\{0\}$ and $K=2$, both divisors give four optimal readout-only states. The last-two-symbol code and the phase-plus-sample code induce different partitions. Thus even when the output is deterministic, a minimum private state under this access restriction need not have a canonical partition.

[Code](../checks/sampling.py) implements both updates. The [audit](../checks/sampling_check.py) compares the responses directly on 741 parameter settings, checks 4,110 pairs in the equal-table family and exhausts all private transition tables of up to three states in three binary cases. The [record](../evidence/sampling_check.json) includes the first failing lengths. The table premise differs from giving the history back for replay.
