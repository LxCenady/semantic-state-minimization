# One new word and all lengths of free counts

Consider a menu of single-token dictionaries. Each consists of all free letters plus one specified word $t$, of length between 2 and $L$. The menu may contain any finite selection of such words. A **border** of a word is a nonempty proper prefix that is also a suffix. A border permits two occurrences of a token to overlap.

**Theorem.** In the [row model](locality.md), the rank for all scores and the rank for the optimum savings are both

$$
\rho_K=\#\{t\mid t\text{ has a border or }|t|>K\}.
$$

The rank for any winner, or the winner set, is the same if at least one candidate is omitted by this count. Otherwise it is smaller by one for a nonempty candidate list. One can add the empty dictionary without changing the result.

In particular, every distinct self-overlapping candidate contributes a separate dimension even in the eventual tail. The statement concerns linear independence modulo all shorter counts at the level of endpoint differences. The streaming lower bound against arbitrary state representations follows from the separate packing argument of the row theorem.

## 1. Periodic probes

A single-token score is $(|t|-1)$ times the maximum number of disjoint occurrences of $t$. If $t$ has no border, its occurrences cannot overlap. Its mixed endpoint difference $h_t$ is zero except at the word $t$, where it equals $|t|-1$.

Suppose a linear combination of endpoint differences vanishes for all words longer than $K$. If a bordered token has nonzero coefficient, take one whose least period $p$ is smallest among such tokens. Write $v$ for its prefix of length $p$. This root is primitive, since a proper power would give a shorter period. Consider arbitrarily long prefixes $w$ of $vvvv\ldots$.

For $h_u(w)$ to be nonzero, the token $u$ must occur at both ends. If no occurrence meets one endpoint, deleting it has no effect with or without the other endpoint. Take $|w|\ge L$ and $|w|>K$. An unbordered candidate cannot contribute because $w$ has period $p<L$ and length greater than $p$. Among the remaining nonzero coefficients, only prefixes with least period $p$ can contribute. A longer prefix than $p$ has period at most $p$, and any shorter bordered word has least period less than $p$.

Every such $u$ starts exactly at offsets divisible by $p$, as long as it fits. Equality of its first $p$ letters at a different offset would give a nontrivial rotation fixing the primitive root. Fix $s\in\{0,\ldots,p-1\}$ and take $|w|=cp-s$. Only tokens $|u|=dp-s$ matter, and there is at most one per integer $d\ge2$. The number of occurrences is $c-d+1$, at step $p$. Selecting disjoint occurrences requires their indices to differ by at least $d$. Hence from $m$ successive occurrences one can take $\lceil m/d\rceil$. Deleting an endpoint loses just the corresponding extreme occurrence. Taking the mixed difference gives

$$
h_u(w)=(|u|-1)\big([d\mid c]-[d\mid c-1]\big).
$$

At $m=1$ both endpoint removals destroy the sole occurrence and the formula still holds.

The periodic functions in parentheses are linearly independent. Vanishing beyond any threshold implies vanishing everywhere by periodicity. At $c=2,3,\ldots$ one obtains triangular equations, since new indices $d>c$ contribute zero while $d=c$ contributes one. Thus every coefficient in this group vanishes. Choosing the residue of the initial token gives a contradiction. All bordered coefficients vanish. Testing each remaining long unbordered word on itself finishes the proof of independence. Taking coordinate differences gives precisely the stated winner ranks.

## 2. Finite tests and counting

No least common multiple needs to be expanded into test words. If $E$ advances $c$ by one, the product of $E^d-1$ over the group annihilates any combination of the periodic functions. Its constant term is nonzero. Vanishing on $\sum d$ consecutive arguments implies vanishing both forwards and backwards. This gives probes of length at most $\max(K+1,L)+O(L^2)$, with at most $O(L)$ probes per candidate on average over groups.

For the full alphabet of size $m$, let $u_j$ be the number of unbordered words of length $j$. Then

$$
u_j=m^j-\sum_{1\le i\le j/2}u_i m^{j-2i},
\qquad
\rho_K=\sum_{j=2}^L m^j-\sum_{j=2}^{\min(K,L)}u_j.
$$

This is the classical shortest-border count. The shortest border is itself unbordered and cannot overlap its other occurrence, since overlap would give a shorter border. Choose it at both ends and fill the middle freely. See [work on ranking bordered and unbordered words](https://www.sciencedirect.com/science/article/abs/pii/S0020019023000959). The issue here is how many independent score coordinates survive after providing factor counts.

[Code](../checks/borders.py) · [Checks](../checks/border_check.py) · [Recorded examples](../evidence/border_check.json). The checks include finite probes, rank computations on separate automata and 2,600 instances of the periodic difference identity.
