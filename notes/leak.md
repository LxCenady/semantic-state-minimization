# The cost of maintaining one leaky cell per key

A deterministic learner receives real inputs $v\in[0,1]$. Each step updates one chosen coordinate and preserves the others exactly,

$$
x_i\gets(1-\eta_i)x_i+\eta_i v,\qquad 0<\eta_i\le1 .
$$

All cells start at zero. The state must support arbitrary individual reads to absolute error at most $\epsilon_i>0$ after every prefix. The decoder has only the private state and the query. The updater receives that state and the new input. The state machine is stationary, and neither storage of a free clock nor rereading the history is assumed.

This is the one-hot-key scalar-value restriction of the [delta rule](https://arxiv.org/abs/2406.06484). A 1% write fraction and an error tolerance of 0.001 require **49,901 states** for a single coordinate. A single snapshot costs 500 states. Both numbers are exact. The distinction persists under arbitrary encodings, even though this is a one-dimensional recurrence.

## 1. Exact count

For $0<\epsilon<1/2$ put

$$
n(\eta,\epsilon)=1+\left\lceil\frac{1-2\epsilon}{2\eta\epsilon}\right\rceil .
$$

Use $n=1$ at larger tolerances. The optimum number of states for $d$ addresses is exactly

$$
\boxed{\prod_{i=1}^d n(\eta_i,\epsilon_i)} .
$$

Thus the optimal number of bits is the ceiling of the log of the product. There is no obligation to round each field up to a whole number of bits separately. For a single cell the optimal worst-case error with $n$ states is $1/[2(1+\eta(n-1))]$.

The conclusion also holds if each step can use any individual write fraction **at least** $\eta_i$ including $\eta_i$ itself, supplied to the updater. Extra simultaneous writes are allowed as long as each individual write is still legal. If arbitrarily small positive fractions are allowed with the full range of values and $\epsilon_i<1/2$, no finite-state code works indefinitely.

### Upper bound

For one coordinate place $n$ centers equally spaced from $\epsilon$ to $1-\epsilon$ inclusive. Store the nearest center, starting at $\epsilon$. On each step update the center exactly and round to its nearest neighbor. For write fraction $a\ge\eta$, the distance of the updated center from this grid is at most $a\epsilon$. Inside the range this follows by half-spacing. Outside it follows from the extreme possible updated values $(1-a)\epsilon$ and $1-(1-a)\epsilon$. The previous error contracts to at most $(1-a)\epsilon$. Induction proves the claim. At tolerance at least $1/2$ the constant answer $1/2$ suffices. Combine the individual codes.

### Lower bound, including a finite input alphabet

Ignore coordinates of tolerance at least $1/2$. For a reachable machine state $s$ let $[c_i-r_i,c_i+r_i]$ be the closed interval hull of all possible true values of coordinate $i$ at $s$. The hull is inside $[0,1]$ and $r_i\le\epsilon_i$, since one query response must work for them all. Different coordinates can have entirely different witness histories.

When key $i$ is updated, its interval after the affine map lies inside its successor interval. Every other interval is contained in its successor interval. Write

$$
D_i(s,t)=r_i-|c_i-t| .
$$

This is the lesser signed depth of target $t$ from the two endpoints. It cannot decrease when an interval is enlarged.

Choose a target $t_i$ for each coordinate. Take a reachable state maximizing $\sum_i D_i(s,t_i)$. In a step changing only $i$ no other summand can decrease, so the depth in the **transported** interval for $i$ cannot strictly increase. Suppress subscripts and put $\lambda=1-\eta$.

* For target 0, input 0 multiplies the lower endpoint by $\lambda$. Maximality forces that endpoint to be zero. Hence $c\le\epsilon$.
* For target 1, input 1 analogously gives $c\ge1-\epsilon$.
* For $t\in(\epsilon,1-\epsilon)$, it forces $|c-t|\le\eta\epsilon$. Indeed if $c-t>\eta\epsilon$, input $v=t-\lambda\epsilon$ makes the transported center exceed $t$ by $\lambda(c-t-\eta\epsilon)$. The depth gain is
  $$
  \lambda r-\lambda(c-t-\eta\epsilon)-(r-(c-t))
  =\eta(c-t-\eta\epsilon)+\eta(\epsilon-r)>0.
  $$
  The opposite sign uses $v=t+\lambda\epsilon$.

Use 0 and 1 as targets and fit $n-2$ additional targets into $(\epsilon,1-\epsilon)$, spacing them strictly more than $2\eta\epsilon$ apart and more than $\eta\epsilon$ from the two ends of that open interval. For example take midpoints of $n-2$ equal subintervals when $n>2$. This is possible because $(n-2)2\eta\epsilon<1-2\epsilon$. All the resulting required center regions are disjoint.

A single state cannot maximize the sum for two different target tuples. This gives the full product bound. The proof used only two endpoint writes and two specific writes per interior target, at most $2n-2$ different real values per address. In particular the bound can be attained on a specially chosen finite alphabet. The argument does not assume independent encodings, uniform partitions, interval cells or a linear decoder.

### A fixed digital alphabet

If an alphabet contains 0 and 1 with maximum gap $h$, a related bound is

$$
n_{\rm digital}\ge
1+\left\lceil\frac{1-2\epsilon}{2\eta(\epsilon+h/2)}\right\rceil .
$$

To see this, at an interior target choose the real input that brings the transported center nearest to $t$. When the center can hit $t$, rounding to a legal input costs at most $\eta h/2$ in depth. When it cannot, an endpoint input moves it strictly closer by more than $\eta\epsilon$, because it is then beyond the target on the same side even after updating. The same target argument works with the enlarged radius $\eta(\epsilon+h/2)$. Products of these lower bounds are valid.

In the opening example, even 1,024 equally spaced input values force at least 33,519 states. Thus 16 bits are still necessary and sufficient, although the exact state count for that grid is not asserted. With only two input values the answer can differ substantially. For example at $\eta=1/2$ the optimal error is $1/(2n)$ on binary writes. The reachable values are dense in $[0,1]$ and the intervals of width $1/n$ map into one another under $x\mapsto(x+a)/2$ for $a=0,1$. At $n=4$ this means $1/8$ for binary values versus $1/5$ for the full interval.

## 2. Why the maintenance cost is separate

For a snapshot, all values are in the closure of the reachable set by repeated writing of a constant. A cover by intervals of diameter at most $2\epsilon$ gives the optimum $\lceil1/(2\epsilon)\rceil$. A one-time approximation also suffices for subsequent exact arithmetic with that initial error. In the finite-state streaming problem, every update has to land inside the same limited state space. The factor near $1/\eta$ is the price of this requirement.

If a separate, global decay also affects all nonselected keys, the argument allowing an individual update with other depths nondecreasing no longer works. See [addressed overwrites under decay](gated.md) for a change from a product to a polynomial in the number of keys. A more general [independent product argument](asynchronous.md) applies even when per-key answers have no geometry.

## 3. Relation to earlier work and evidence

This problem belongs to the older literature on finite-state approximation of dynamical systems. In particular [Tsumura, Section 4.1](https://www.jstage.jst.go.jp/article/sicejl/49/11/49_801/_pdf/-char/en#page=3) already considers a first-order linear system, derives a bit length on a specified one-step region and discusses the spacing $(1-|a|)$ times the admissible uncertainty width. Here the requirement covers **all reachable prefixes** starting from zero, and we count states including the two boundary cells before converting to bits. The claims of interest include the joint lower bound with a small explicit set of drives. [Finite-memory prediction under regret](https://arxiv.org/abs/1102.2836) measures a different loss. This comparison does not establish priority.

[Code](../checks/leak.py) constructs the grid and tests invariance of arbitrary collections of intervals by covering the real input interval at every source. For small finite alphabets the [audit](../checks/leak_check.py) additionally enumerates rooted reachable transition tables up to relabeling and optimizes the readout over all real answers. For each code state, the extreme true values solve the discounted max and min equations over incoming edges, including the initial value at the initial state. Following one optimal predecessor per state reaches the initial value or repeats a state. The code enumerates these reverse paths and cycles and verifies both equations exactly. The optimal decoder takes midpoints. The [record](../evidence/leak_check.json) includes 41,214 table and parameter combinations, 6,135 interval families from bounded meshes, 45 continuous-input invariance certificates and 6,750 sample steps. Finite checks complement the general lower-bound proof.
