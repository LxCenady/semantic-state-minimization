# The exact price of restarting a vocabulary experiment

Two resources can diverge even with a single extra word of length at most three. One is the number of answers obtained from a vocabulary optimizer. The other is the amount of text that has to be supplied before the answers can distinguish the possibilities.

In the family below, seven yes/no answers always suffice. If all seven tests can start from the same original history, the exact minimum total appended length is 105. One continuous stream requires 1,905. Even seeing all ties after every letter cannot do better in length.

## 1. An exact formula

Take letters a, b and $r\ge3$ distinct further letters $c_i$. Use the full menu of zero or one extra word of length 2 or 3, with free singletons. Write $t_i=abc_i$. Choose unknown bits $x_1,\ldots,x_r$. The original text has two terminated rows per bit.

|Bit|First row|Second row|
|---|---|---|
|0|ab|$bc_i$|
|1|$abc_i$|b|

All possibilities have identical $H_2$, the same number of rows and the same length. Under one-word dictionaries the only varying scores are the $t_i$, worth $2x_i$. The pair ab always scores $r$.

A session starts at the original row boundary. Append arbitrary text, optionally choosing it adaptively. At any time one may observe the entire set of maximizing dictionaries, counting an unfinished row as it stands. A fresh session discards the appended text and retains what the experimenter learned. Charge total appended letters across sessions. Charging for row separators as well leaves the optimum unchanged, since the construction appends none.

**Theorem 1.** For $s\ge1$ sessions write $k=sq+u$, $0\le u<s$, and put

$$
B_s(k)=3(r-2)\big((s-u)(2^q-1)+u(2^{q+1}-1)\big).
$$

To identify all the bits, the optimum worst-case cost is $B_s(r)$. In fact a budget $B$ permits exposing at most $k_*=\max\{0\le k\le r:B_s(k)\le B\}$ independent bits, and the optimum worst-case probability of exact recovery of the vector is $2^{k_*-r}$ with a hard budget, allowing randomization. Even the single task of reporting the number of length-three rows in the original history with worst-case success strictly above $1/2$ requires $B_s(r)$.

One session costs $3(r-2)(2^r-1)$. With $r$ sessions the cost is $3r(r-2)$. Both optima can be achieved with exactly $r$ binary questions of the form “is this dictionary among the winners?” No adaptive choices of input are required by the construction.

## 2. Lower bound against arbitrary probes

In a session let $n_i$ count occurrences of $t_i$ in the appended text so far. The trigrams cannot overlap one another. They all start with ab, whose occurrences are themselves disjoint. The total score of ab is therefore at least $r+\sum_j n_j$. The total score of $t_i$ is $2(n_i+x_i)$.

Call coordinate $i$ exposed as soon as it passes the necessary test

$$
2n_i+2\ \ge\ r+\sum_j n_j .
$$

Before this, even the value one for the original bit cannot let $t_i$ tie ab. All other scores are independent of this bit. Neither the winner set nor the maximum score can reveal it.

List the newly exposed coordinates of a session in order, breaking simultaneous exposures arbitrarily. Write $a_i$ for the count of the $i$-th such coordinate when it is first exposed. Counts never decrease. The inequality gives

$$
a_i\ge r-2+\sum_{j<i}a_j.
$$

Thus exposing $k$ new coordinates within a session costs at least $(r-2)(2^k-1)$ disjoint trigrams. For multiple sessions, summing these convex costs is minimized by group sizes differing by at most one. Each trigram takes three letters. This proves the budget bound on each transcript, including adaptive tests.

Fix the random choices of the experimenter and put the uniform distribution on the original bits. At a leaf, conditional on all exposed bits, the unexposed bits are still uniform. Flipping any subset of them preserves the whole transcript by induction, including all adaptive appends. This bounds the average probability of recovering the full vector by $2^{k_*-r}$. If any bit remains unexposed then even the sum of all bits cannot be predicted with probability above one half. Pair assignments differing in a single unexposed bit. These bounds hold after averaging over random choices and therefore also bound worst-case success.

## 3. An attaining experiment

Split any $k$ designated coordinates into $s$ balanced groups. Within each group use a single ongoing row. For the next index $i$, let $S$ be the number of trigrams already appended in this session. Append

$$
a_i=r-2+S
$$

copies of $t_i$ and ask if $t_i$ wins. The score of ab is now $r+S+a_i=2a_i+2$. The score of $t_i$ is $2a_i+2x_i$.

Check the entire competing vocabulary. The other occurring pairs are $bc_j$ and $c_j a$, with scores at most $1+a_i$. The other triples are earlier or later $t_j$ and the rotations $bc_j a$ and $c_j ab$. The rotations occur at most $a_i$ times each, and the earlier copy counts are smaller. No competitor beats ab. The answer gives exactly the requested bit, by a tie when it is one. Guess any remaining bits independently and uniformly to attain the probability stated in Theorem 1.

If the interface instead returns one arbitrary winner, the same lower bound holds. Using $a_i=r-1+S$ gives opposite strict preferences, at the cost of substituting $r-1$ for $r-2$ in the construction. The exact formula above is for observing ties.

## 4. Even over a binary alphabet

There are binary versions with a growing length cap $L$, one optional extra word and every word of length 2 through $L$ available. The following bound separates a single stream from independent experiments. It does not assert an exact optimum in this version.

**Theorem 2.** For all sufficiently large $L$ there is a known family of $r=\Theta(2^L/L)$ binary words and $2^r$ initial histories with identical $H_{L-1}$. One session requires at least $\exp(\Omega(2^L/L))$ appended letters to identify the history, even with the full winner set. With $r$ independent starts, $r$ yes/no tests and total appended length polynomial in $r,L$ suffice.

### Marked words

Use a nonoverlapping code, a standard construction related to [Blackburn's study of non-overlapping codes](https://arxiv.org/abs/1303.1026). Set $d=\lceil\log_2 L\rceil+2$. Consider words

$$
0^d1\,v\,1,\qquad |v|=L-d-2,
$$

where $v$ contains no run of $d$ zeros and contains at least $\lfloor L/16\rfloor$ disjoint copies of 01. For a uniform middle string the forbidden run has probability at most $L2^{-d}\le1/4$. The count of 01 on disjoint two-letter trials has expectation $(1+o(1))L/8$ and variance $O(L)$. Chebyshev's inequality gives the desired lower bound with probability tending to one. Thus a constant fraction of possible middles qualify. A suffix of length at most $d$ ends in 1. A longer proper suffix cannot begin with the unique marker. No occurrence overlaps any other code occurrence, including another copy of the same word.

### Encoding and length lower bound

For each codeword $t$ use $(t,\text{interior of }t)$ for one and the two rows formed by dropping the final and initial letter respectively for zero. These have identical statistics through $L-1$. No shorter single-token score distinguishes the alternatives. A nonzero endpoint difference for a single word would require an occurrence at each endpoint, hence a nonempty proper border of $t$. The only differing vocabulary is the one containing $t$ itself, with gain $L-1$ on the one alternative.

Write $D=\lfloor L/16\rfloor$. The fixed anchor 01 earns at least $D(r+\sum_j n_j)$, counting the $n_j$ appended code occurrences. For the original rows, equality of short counts lets us count on the one alternatives. For the appended text use nonoverlap. The necessary test for visibility of the next bit becomes

$$
(L-1)(n_i+1)\ge D(r+\sum_j n_j).
$$

With $S$ the sum of the earlier first-exposure counts this forces $n_i\ge c(r+S)$ for an absolute $c>0$ and large enough $L,r$. Iteration gives the claimed exponential lower bound. The same hidden-bit argument applies to hard-budget randomized recovery above one half.

### Independent starts

Use the anchor 01 again. Its original score $A$ is known. For each $t_i$ append $T=N+1$ separate copies of $t_i$, where $N$ bounds the original length. Put $b=L-1-g_{01}(t_i)\ge1$. Also append $bT+1-A$ separate copies of 01. Only 01 can benefit from the latter rows. On the copies of $t_i$ the token $t_i$ beats every other token by at least $T$ in total. Its final lead over 01 is $(L-1)x_i-1$. The winner therefore reveals the bit. Each test costs $O(LN)$ letters and $N=O(rL)$.

## 5. Checks and interpretation

[Sessions.lean](../lean/Sessions.lean) checks the growth recurrence, the lower bound from the exposure inequalities, the attaining recurrence and the balancing step. It does not formalize the string or transcript arguments. See the [axiom report](../evidence/Sessions-check.txt). The [independent finite search](../checks/session_check.py) grants the experimenter the ability to increment arbitrary occurrence counts and tests the lower bound through $r=5$. The full-menu checks cover all histories and every session count for $3\le r\le7$. The [record](../evidence/session_check.json) also checks finite binary marker families with a shorter marker chosen for those examples.

The distinction between restarting and learning from a single trace is well established in [automata learning](https://proceedings.mlr.press/v57/groz16.html). Here the transition and scoring rules are known. The unknown is the previous data, and a single observation can report every tie. The cost explosion is in continuation **length**, even though the [number of questions](elicitation.md) can stay small. All inputs here are synthetic.
