# Same recurrent head, different questions

A stream names one of 64 addresses or writes nothing. At every step halve the entire state, then add $1/2$ to the named coordinate if there is one. Start at zero. Allow absolute error $1/32$ after every prefix.

|Available reads|Minimum states|Bits|
|---|---:|---:|
|The total over all addresses|16|4|
|Sums for 4 disjoint nonempty groups|625|10|
|Sums for 16 such groups|83,521|17|
|Any individual address|17,850,625|25|

Only the future read interface changes. The update map, raw inputs and error budget are identical. These are worst-case information costs for approximating this module, not measured memory usage in software. The [audit](../checks/digit_check.py) runs all the query schedules on the same exogenous write stream as well as checking small instances exhaustively.

## 1. The model

Consider a state vector with update

$$
x'=\lambda x+\frac{1-\lambda}{b-1}a,\quad
0<\lambda\le1/b,\quad b\in\{2,3,\ldots\}.
$$

Each input symbol supplies a digit vector $a$. Let $P$ collect all allowed linear queries as rows. Require the set $D$ of distinct projected writes $Pa$ to lie in $\{0,\ldots,b-1\}^p$ and include the zero vector. All symbol sequences are allowed. Queries are nonmutating and may be chosen after observing the prefix. The example has $b=2$, $\lambda=1/2$ and each $a$ is zero or one-hot. A partition into $g$ nonempty groups gives $g+1$ different projected writes.

The common scalar transition and additive writes are a specialization of the scalar-identity recurrence in [state space duality and Mamba-2](https://arxiv.org/abs/2405.21060). Fixing these controls and discrete write options removes much of the freedom of an actual learned block. It isolates how the interface to a single head affects storage.

## 2. An exact memory law

**Theorem.** For $L\ge1$, if

$$
\lambda^L \ \le 2\epsilon\
< \frac{1-\lambda}{b-1}\frac{\lambda^{L-1}}{1-\lambda^L},
$$

the minimum number of persistent states is $|D|^L$. The interval includes $\epsilon=\lambda^L/2$. The lower bound allows arbitrary nonlinear encodings, and even a free clock. The upper bound is a rolling integer on the projected alphabet.

**Upper bound.** Keep the last $L$ projected digits with zero padding. The earlier projected state lies in $[0,1]^p$ by induction. Its present contribution lies in $[0,\lambda^L]^p$. Evaluate the retained digits and add the midpoint of that box.

**Lower bound.** For each length-$L$ word of projected digits choose one realizing block of input symbols and repeat that block $t$ times. Compare two different projected words. At their most recent differing digit, say age $j$, pick a differing coordinate. In that coordinate the separation from the last block alone, before the input scale, is at least

$$
\lambda^j-(b-1)\sum_{i=j+1}^{L-1}\lambda^i\ge\lambda^{L-1}.
$$

The last inequality follows from $(b-1)\lambda\le1-\lambda$ by telescoping. Repeating both blocks multiplies the difference by $1+\lambda^L+\cdots+\lambda^{(t-1)L}$. Choose a common finite $t$ large enough to exceed $2\epsilon$ after scaling. At $\epsilon=\lambda^L/2$, two copies already suffice. A decoder cannot use one state for the two histories, because the chosen coordinate would have to lie in disjoint error intervals. Every input used has length $tL$.

This repeated-block step matters at the precision boundary. Spacing equal to twice the allowed error alone does not exclude a common midpoint.

## 3. What controls the exponent?

For a fixed head and projected alphabet, monotonicity in the tolerance between successive exact scales gives

$$
\log_2 M(\epsilon)=\frac{\log |D|}{\log(1/\lambda)}\log_2(1/\epsilon)+O(1)
\quad\text{as }\epsilon\downarrow0 .
$$

This can be nonintegral even for a one-dimensional state. Binary writes at $\lambda=1/3$ give exponent $\log 2/\log 3$. A geometric explanation is that the reachable values are dense in a Cantor set. A dimension count on the entire interval misses the effect of the input alphabet. The [general observation theorem](observable.md) covers compact reachable sets, including those without interior.

For $\lambda=1/b$, the table in the introduction uses $L=4$. A 64-coordinate hidden state can thus require only four bits if the only question is the total. The aggregate recurrence can be run without maintaining separate addresses. Conversely, when reads can select an arbitrary address, access to the whole query family forces the code to distinguish all four-symbol histories in the packing argument. This does not assert lossless recovery of arbitrary real key–value pairs.

A different rule [overwrites](gated.md) selected entries and permits real values. That model has a different optimum even when the decay on untouched coordinates is identical. [Implementation](../checks/digits.py) · [record](../evidence/digit_check.json).
