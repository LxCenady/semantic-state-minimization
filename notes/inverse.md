# Which window savings can a finite controller realize?

Give the designer three pieces of data about the [short-count theorem](sideinfo.md).

* A finite sequence $a_j=r_j-r_{j+1}$ for $j\ge1$, continued by zeros. This is the number of dimensions lost when one more letter becomes visible in the free counts.
* An eventual number $s=r_\infty-h$ of dimensions whose counters scale as $1+N/K$.
* A number $h$ of dimensions whose counters still scale as $1+N$ in the theorem's range.

All inputs are nonnegative integers and the alphabet size $b\ge2$ is fixed. There is no bound on the number of output coordinates unless specified. The controller is complete, deterministic and strongly connected. We count its control states here, separately from the persistent states of an algorithm that solves its task.

## 1. A characterization and a minimum

**Theorem.** Such a profile exists precisely if

$$
a_j\le (b-1)^2 b^{j-1}\quad\text{for all }j.
$$

Compute the finite sequence $d_j$ backwards, starting with zeros beyond the last requested drop.

$$
d_j=\max\left(\left\lceil\frac{a_j}{b-1}\right\rceil,
                 \left\lceil\frac{d_{j+1}}b\right\rceil\right).
$$

Every controller requires at least

$$
L(s,h)=1+\sum_{j\ge1}d_j+\left\lceil\frac{s+h}{b-1}\right\rceil
$$

states. If $h=0$ this minimum is **exact**. In general $(h+1)L(s,0)$ states suffice, and there is a finite decision procedure for the true minimum. These claims hold for full scores, maximum score, any single winner and the set of winners. A score vector of length $r_1$ suffices for a nonzero profile. For winner queries use $r_1+1$ actions. A constant zero output covers the all-zero case.

For example, a binary controller whose only drop is four when going from triples to length four needs at least eight states and eight suffice. Even though the first two increases save no dimensions, the partitions must have split at those earlier levels to make the third drop possible. Conversely a single drop of one at $j=q-1$ needs exactly $q$ states. Thus the last useful window can really have length $q$.

## 2. Necessary conditions

Let $c_j$ denote the number of classes of $E_j$ in [the forward construction](sideinfo.md). Write $U_j$ for the span of $e_p-e_t$ for states in the same class. Its dimension is $q-c_j$. For letter $x$ let $T_x$ send $e_p$ to $e_{px}$. Then

$$
U_{j+1}=\sum_{x\in A}T_x U_j.
$$

The actual class increments $m_j=c_j-c_{j-1}$ equal $\dim(U_{j-1}/U_j)$. Each letter induces a map from $U_{j-1}/U_j$ to $U_j/U_{j+1}$, and the images together span the latter. Thus $m_{j+1}\le b m_j$. Also $m_1\le b-1$, since the images of the individual letters cover the state space by strong connectivity and each lies in one block.

The centered increments give $b$ maps on each difference space whose sum is zero. Therefore $r_j-r_{j+1}\le(b-1)m_j$ and $r_\infty\le(b-1)(q-c_\infty)$. Working backwards forces $m_j\ge d_j$. This proves the lower bound and the alphabet restriction. Conversely the alphabet restriction gives $d_1\le b-1$ by backwards induction. The sequence then satisfies exactly the branching constraints used below.

## 3. A minimum construction when $h=0$

Designate letter 0. Build a prefix-closed tree $T$ of words containing the empty root, with $d_j$ nodes at depth $j$, none beginning with 0. Choose any required children at each level. The inequalities on $d$ guarantee room. From node $u$ on letter $x$ go to the longest suffix of $ux$ that belongs to $T$. Prefix closure ensures this rule computes the longest suffix of the entire past. Long enough zero runs reach the root, and spelling a node from the root reaches that node.

Add $t=\lceil s/(b-1)\rceil$ extra copies of the root. On 0 cycle through the $t+1$ copies. Every other transition follows the tree rule after forgetting the copy index and enters a designated root copy when its target is the root. The machine is still strongly connected.

At level $j$ the blocks are indexed by nodes of depth at most $j$. Map a state to its longest tree suffix of length at most $j$, ignoring any root index. After any $j$ letters this image is fixed by those letters, so distinct images cannot be connected. Conversely, for a deeper node $u$, read its trailing $j$ letters both from the earlier prefix node of $u$ and from a root copy. This relates $u$ to its image, possibly at a different root copy. All root copies are related using $0^j$. This proves the block description.

The eventual blocks are singletons except for the root copies. Any directed pair cycle involving distinct states must therefore remain among distinct root copies. Only 0 permits this, and a full circuit visits all copies equally on both sides. Every weighting has $h=0$.

### Assign the increments

For each nonzero letter $x$ take the contrast $f_x(a)=[a=x]-[a=0]$. These have sum zero over letters. At depth $j$ choose any $a_j$ distinct pairs $(v,x)$ with $v$ a node at this depth. A coordinate on the edge leaving $p$ with letter $a$ earns

$$
[v\text{ is a suffix of the word at }p] f_x(a).
$$

It is already centered and becomes constant on each block at depth $j$. At depth $j-1$ compare the state $v$ with its shorter image. For a fixed nonzero letter, these tests isolate the selected coordinates at depth $j$, with zero entries at every shallower depth. For the eventual coordinates, choose $s$ distinct pairs of an extra root copy and a nonzero letter. Use that copy's indicator times the same contrast. Comparing it to the designated root isolates the chosen coordinate.

For $r_K$, take the eventual directions and all depth tests with $j\ge K$. They are block triangular with independent diagonal entries. Shallower coordinates have disappeared. Thus $r_K=s+\sum_{j\ge K}a_j$ as required.

## 4. Full-size counters and decisions

To add $h$ full-size dimensions, take the product with a phase advancing by one modulo $h+1$ on every letter. Coordinate $i$, for $0\le i<h$, earns one for a 1 read at phase $i$. Use phase $h$ as the reference. The tree with root copies admits a reset word. Long zeros reach the root copies, one nonzero letter coalesces them and a fixed continuation reaches the designated root. Prefix this reset by any number of zeros to set the final phase as desired. Thus the product is strongly connected.

A word of length $h+1$ with just one 1 has a periodic point on the old states after some number of repetitions. Start both copies there, one in phase $i$ and one in phase $h$, putting the 1 first. A suitable power gives a directed pair cycle differing only in the new coordinate $i$. These span $h$ dimensions and the old coordinates give zero on all such cycles. Every old same-past pair lifts to the product, and the old centered increments remain centered, so the projected old ranks are unchanged. This proves the stated upper bound.

For decisions, a bonus depending only on the current letter is free at every $K\ge1$ and contributes nothing to pair discrepancies. Add a zero reference action for choice. Give all actions distinct rational targets $\tau_i$ in $(0,1)$ and add a large common positive multiplier times

$$
2\tau_i[a=1]-\tau_i^2
$$

to action $i$ on every letter. At empirical frequency $\tau_i$, its bonus beats every other by a fixed positive amount per symbol. Scale to exceed all original per-symbol differences. A periodic input of this frequency gives a circulation exposing $i$ after taking a loop of its period on the machine. A sufficiently small positive perturbation keeps the strict gaps. Clear denominators jointly. All actions are now exposed. For value keep the original coordinates with bonuses. For choice the differences from the reference retain all the original dimensions. This also shows why merely asking for a winner need not save a single dimension.

## 5. Testing any specified transition graph

Give each edge a separate unit-vector increment. Compute the nested spaces

$$
D\ \subseteq\ V_\infty\ \subseteq\ \cdots\ \subseteq V_2\ \subseteq V_1
$$

of this universal profile. Every other weighting applies a linear map to all spaces simultaneously, because the potential normalization is linear. In the universal case $r_j=(b-1)(q-c_{j-1})$. The upper bound follows from centering. For equality use for each non-reference state within an $E_{j-1}$ block its indicator times each letter contrast. These are already centered and the comparisons to its reference state recover all the independent directions.

A transition graph realizes given $a_j,s,h$ exactly when each requested dimension is at most the corresponding successive dimension of this flag, including $h\le\dim D$ and $s\le\dim V_\infty-\dim D$. Choose a basis adapted to the flag. Keep the required number of basis elements at each step by a linear map sending them to different unit vectors and killing the rest. The map is rational and can be scaled to integers. The same decision construction applies.

One can therefore search all transition tables between the two size bounds without searching over weights. This is a finite algorithm with no polynomial time claim for the graph search. Over a binary alphabet $a_1=1,s=0,h=1$ requires four states even though $L(0,1)=3$. In a putative three-state graph the two letter images would partition the states into a singleton and a doubleton. Only the letter targeting the doubleton can keep a pair distinct on a cycle. A swap gives zero cycle discrepancy. An identity would leave one member unreachable from the singleton. Four suffice by the product construction.

[The construction](../checks/inverse.py) and [tests](../checks/inverse_check.py) include enumeration of all strongly connected binary tables through three states and prescribed profiles on two to four letters. See the [record](../evidence/inverse_check.json). The tree for finite memory is related to classical [definite automata](https://cris.huji.ac.il/en/publications/the-theory-of-definite-automata/). The dimension available to each factor length is also consistent with the known [relations among factor counts](https://arxiv.org/abs/1508.03166). The additional question here is simultaneous realization of the entire rank sequence and the cost of the controller doing so.
