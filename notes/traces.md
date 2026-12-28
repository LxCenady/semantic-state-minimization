# Finite certificates, small diagonals and ordinary domination

This note supplements the [asymptotic bound](diagonal.md). It uses only deterministic selection and provides a witness when a table is too short. The finite inequality is weaker asymptotically but has no hidden constants.

## 1. A bound with an explicit algorithm

Take $m$ collections of disjoint sets of size at least two, called columns of cells. Each column has total weight at least $p\ge1$, with a cell of size $b$ contributing weight $b-1$. If

$$
 m>p-1+12p^2 2^p ,
$$

one can find cells from distinct columns whose union size minus the number selected is at least $p$, in polynomial time in the explicit input size. Apply this to the non-singleton classes of $n+p$ purported skirting rows over $[n]$ with $m=n$ to get a word agreeing with every row somewhere.

Use the greedy procedure of [Section 3](diagonal.md#3-concentrating-the-information-on-a-small-set), stopping immediately on reaching the required surplus. If unsuccessful, write $D_i$ for the successive fresh sets and $h_i$ for their sizes. Then $2\le h_i\le p$ and $s=\sum_i(h_i-1)\le p-1$. Every unused cell has a nonempty trace $A$ on $T=\bigcup_i D_i$, at most one tip outside $T$ and the suffix constraints

$$
 \left|A\cap\bigcup_{j\ge i}D_j\right|\le h_i .
$$

Give the empty set weight $w(0)=3$ and a nonempty set of size $t$ weight $w(t)=1/t$. These counting weights are separate from the cell weights. The sum over **all** sets satisfying the suffix constraints is at most $3\cdot 2^s$.

To prove this, process the fresh sets from last to first. For a current tail of size $t$, adding $j$ elements from the next group of size $h$ is allowed only if $t+j\le h$. If $t>0$ then

$$
 \binom hj \frac{t}{t+j}\le \binom{h-1}j,
$$

since $t\le h-j$. Thus the sum of the new counting weights is at most $2^{h-1}w(t)$. For $t=0$ it is at most $3+2^h-1\le3\cdot2^{h-1}$ as $h\ge2$. Iteration proves the bound. [Traces.lean](../lean/Traces.lean) checks this recurrence, using natural weights scaled by any common denominator $L$ satisfying the stated equations, for instance $p!$. The argument to the mass function lists group sizes in reverse greedy order. [Axiom reports](../evidence/Traces-check.txt) cover the counting step, not the whole selection theorem.

## 2. Replacing cells without reusing columns

The following economical reservation rule is for one target column. The two-column comparison in the asymptotic proof uses a separate rule. For each distinct trace $A$ of size $a$, reserve columns among the unused ones as follows.

* For the cell $A$ with no tip, when $a\ge2$, reserve up to $\lceil p/(a-1)\rceil$ different columns containing it, all if fewer.
* For cells with a tip let $K=\lceil p/a\rceil$. If at least $p+K$ different tips occur, reserve one column for each of $p+K$ tips. These columns are distinct because the trace is nonempty.
* Otherwise, for each tip reserve up to $K$ distinct columns containing the exact cell, all if fewer.

There are at most $8p^2/a$ reserved columns per trace. Indeed $1\le a\le p$, the first cost is at most $4p/a$, and the tipped cost is at most $(p+K)K\le4p^2/a$. Thus the total number of columns, including the greedy columns, is at most $p-1+8p^2\cdot 3\cdot 2^{p-1}$ unless some unused column is unreserved.

In an unreserved column order the cells by decreasing weight and stop as soon as their sum reaches $p$. There are at most $p$ selected cells. A cell of weight $b$ in position $j$ satisfies $(j-1)b<p$, hence $j\le\lceil p/b\rceil$. Replace these cells in this order while keeping them disjoint, using a new column each time. For a cell with no tip or with few alternative tips there are at least $j$ columns with the exact cell since the target was unreserved. In the many-tip case the $p+K$ distinct column-tip pairs avoid at most $K-1$ used columns and at most $p-1$ forbidden tips of other cells, including those still to be processed. This proves the assertion. The selection algorithm never needs to enumerate all possible traces.

[diagonal.py](../checks/diagonal.py) implements this procedure on explicit skirting tables. A return of “bound” means only that the finite inequality was satisfied. The test does not decide every such instance.

## 3. Small values

The values from the proof and the [finite search](../checks/diagonal_check.py) are

|$n$|2|3|4|5|6|7|8|9|10|
|---|---|---|---|---|---|---|---|---|---|
|$f(n,n)$|4|5|7|8|10|11|12|13|14|

Excess one is impossible, since any repeated letter already gives a certificate. Trim each column to its required total weight. A single cell of size $p+1$ suffices by itself. For excess two, the remaining possibility is two disjoint pairs. Every pair from another column must intersect both, so it uses the same four vertices. Only three different perfect matchings on them are possible, and no two columns may repeat one.

For excess three, a column must consist of a triple and a pair, or of three pairs. If a triple occurs, put such a column first. Otherwise use only the latter pattern. Normalize the first column by permuting point labels. When adding a column, forbid any single new cell whose union with a cell in an earlier column has size at least five, or whose union with two cells from distinct earlier columns has size at least six. Every test is necessary.

For each new cell try every subset of previously labeled points compatible with disjointness, filling the remaining slots with consecutive new labels. Order cells of equal size by increasing bit mask. This is exhaustive up to renaming. Place all equal-sized cells with only old points first in increasing order. Each remaining cell obtains a fresh highest bit larger than all earlier bits. Different cells of the same column cannot share fresh points. Repetition of columns is allowed. The numbers of surviving search paths by depth are as follows.

|First column|1|2|3|4|5|6|
|---|---|---|---|---|---|---|
|Triple and pair|1|36|270|456|36|0|
|Pairs only|1|694|930|744|0|0|

This excludes six or more columns, independently of the ground-set size. All upper bounds in the table use the binary construction except $n=5$. Here eight rows suffice.

~~~text
00000
01111
02222
10022
11100
22211
33333
44444
~~~

Direct enumeration gives respectively $344,1228,958,493,68,32,2$ words covered by exactly one through seven boxes. The sum is $3125$. The [record](../evidence/diagonal_check.json) also includes all words through $n=6$, the small column searches, 4,096 fresh-size sequences, both tip regimes and conditional bounds for larger values of $n$. The enumeration of every word and the search excluding shorter covers are different checks.

## 4. When ordinary and total domination coincide

The graph here joins two words exactly when they differ at every coordinate. Ordinary domination allows the selected vertices to cover themselves. Total domination requires a neighbor even for selected vertices.

Let all alphabet sizes be at least two. Suppose an ordinary dominating set $D$ has size $N=n+p$ with $p\ge0$ and put $L=\lceil\log(N+1)\rceil$, with logarithms base two. If

$$
 n\ge 2p+2L,
$$

then $D$ is already a total dominating set.

Indeed, otherwise some word agrees somewhere with every row of $D$. Every such blocker must itself be in $D$. We produce more than $N$ distinct blockers.

If some equality class has size at least $p+1+L$, select its letter and match the remaining rows individually. At least $L$ positions are free, giving at least $2^L>N$ blockers. Otherwise every class has size at most $p+L$. Starting from a blocker, use the assignment argument of [Section 2](diagonal.md#2-turning-the-problem-into-a-selection-from-partitions) to select $r\le p$ columns meeting at least $p+r$ rows. Take the empty selection when $p=0$. Pad the list of unmatched rows with distinct already covered rows to length $n-r$. This is possible since the original list has at most $n-r$ elements and there are $N$ rows in all.

Process the unused columns in a fixed order. At each of the first $L$ positions there are at least $n-r-L+1\ge p+L+1$ listed rows left, so two different letters occur. Branch on two letters and remove one matched row in each branch. Match the rest individually. Distinct branches give distinct words, again a contradiction.

For $q=n$ the binary construction gives an upper bound $n+O(\log n)$. A smaller ordinary dominating set of size below $n$ could be padded to size $n$, which cannot totally dominate. Thus both minima are equal for all sufficiently large $n$. The argument is independent of the sharp asymptotic lower bound.
