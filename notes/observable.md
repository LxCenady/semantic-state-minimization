# A finite family of experiments for normalized recurrent memory

What information must a compressed memory preserve if the future inputs and queries obey a fixed protocol? For one class of recurrences a finite list of actual experiments separates every pair that can ever be separated. Under a uniform forgetting condition, the covering number of their joint answers also determines optimal streaming storage up to a constant factor in states. A box or polytope gives a computable rank formula. A restricted input alphabet can give a smaller exponent.

The hypotheses involve the **observable** part of a recurrence. Unread storage can persist forever. The external control is shared between the histories under comparison. An autoregressive stack where the next control is itself a function of the state being compressed needs a separate argument.

## 1. Affine updates and ratios

There are $P$ publicly known phases. Phase $p$ has admissible states in a nonempty compact set $X_p\subset\mathbb R^d$. Each permitted edge $e:p\to q$ gives a fixed affine map $T_e(x)=A_ex+b_e$ carrying $X_p$ into $X_q$. The choice is exogenous and allowed for all states in that phase. At a phase one may read any of finitely many ratios

$$
f(x)=\frac{u\bar x}{v\bar x},\qquad \bar x=(x,1)^\top,\qquad v\bar x>0 .
$$

A vector answer uses its scalar coordinates. The constant denominator includes linear and affine outputs. Zero-length paths are legal. An experiment chooses a finite legal path followed by one read. For an exact algorithm assume finite rational input tables. The existence statements also allow infinitely many edges. In that case an effective spanning procedure is an extra requirement.

One motivation is a fixed head whose inputs determine its gates, writes and queries. [Linear attention](https://arxiv.org/abs/2006.16236) stores numerator and mass statistics. [Mamba](https://arxiv.org/abs/2312.00752) and [Mamba-2](https://arxiv.org/abs/2405.21060) provide selective state transitions. [Gated delta updates](https://arxiv.org/abs/2412.06464) mix a state matrix by an input-defined transformation and add a write. Transition-dependent readouts can be pulled back one step to their source. These observations concern the recurrence conditional on its inputs, without a claim that every learned projection or normalization in a network has this form.

## 2. Finite test theorem

Let $H_e$ denote the homogeneous matrix satisfying $H_e\bar x=\overline{T_e x}$. A read is represented for comparisons by the skew matrix $B=u^\top v-v^\top u$. Its answers on $x$ and $y$ agree precisely when $\bar x^\top B\bar y=0$. Prepending an edge replaces $B$ by $H_e^\top B H_e$.

Start a separate basis at each phase. Scan the immediate reads at all phases, then extend independent tests backwards along every incoming edge, in breadth-first order. Keep the original experiment with each admitted matrix. Denote the vector of its retained answers at phase $p$ by $F_p$.

**Theorem 1.** Across all phases at most $P\binom{d+1}{2}$ tests are retained. If two inputs can be distinguished from a common phase, some retained experiment separates them, with length at most $P\binom{d+1}{2}-1$. The first separating experiment in breadth-first order has minimum length. For affine reads alone one can replace the binomial coefficient by $d$.

**Proof.** The separate spaces have the stated dimension bounds. A dependent matrix can be discarded because every prepending operation is linear on matrices. Induction by path length gives the span of all tests of length at most each cutoff. A plateau at all phases persists. A nonzero system starts with at least one dimension at length zero. A separating matrix cannot be a combination of matrices all vanishing on the same pair. In the affine case the constant cancels and only a row on the original difference is needed. The zero-observation case needs no tests.

For finite rational tables this is polynomial time using exact linear algebra. Generate actual pullback rows rather than repeatedly folding reduced combinations into the graph. Their bit lengths grow polynomially with the bounded word length and input coefficient sizes. This argument uses the standard linear-span method of [weighted automaton equivalence](https://arxiv.org/abs/1302.2818). A matrix basis counts tests. It need not count memory coordinates. See [probe lengths](probes.md) for sharp special cases.

## 3. Memory at nonzero tolerance

For each phase one may take $X_p$ to be the closure of the reachable states there, or supply every point of $X_p$ as a legal initialization. In the first case the edges must remain exogenous. Let $M(\epsilon)$ be the least number of private states in a stationary deterministic machine answering every read after every prefix to absolute error at most $\epsilon$. Charging the phase would change the count by at most a fixed factor. Define

$$
Z_p=F_p(X_p),\quad
D_p(x,y)=\|F_p(x)-F_p(y)\|_\infty,\quad
a_t=\sup_{p,\ f\text{ after }t\text{ edges}}\operatorname{osc}_{X_p} f .
$$

Here the oscillation is the largest difference on the indicated set. A supremum over no tests gives zero. Write $\mathcal N(Z,\epsilon)$ for the size of a smallest sup-norm net of radius $\epsilon$ with centers in $Z$.

**Theorem 2.** If $a_t\to0$, then

$$
M(\epsilon)=\Theta\!\left(\max_p\mathcal N(Z_p,\epsilon)\right).
$$

The constants may depend on the entire fixed system, including the conditioning of the tests. In this model uniform observable forgetting implies exponential decay in the signature distance. No decay rate needs to be assumed separately. Without forgetting the same covering formula holds for a single encoding followed by unrestricted computation on any requested future.

### A uniform comparison

For every experiment $f$ at phase $p$,

$$
|f(x)-f(y)|\le C\,\operatorname{osc}_{X_p} f\cdot D_p(x,y).
$$

Indeed, all the **unscaled** denominators after pullback lie between two common positive constants on their corresponding sets. They are immediate denominators evaluated in invariant compact state sets. For each experiment form the function $B_f(x,y)$ given by cross multiplication. It is the output difference times the two denominators. Its supremum norm is at most a fixed constant times the oscillation. In the finite-dimensional space of these functions restricted to $X_p^2$, select a basis from the retained tests. Coordinates in this fixed basis are bounded by a constant times supremum norm, by equivalence of norms. Every basis function evaluated at $(x,y)$ is bounded by another constant times $D_p(x,y)$. Divide back by the two denominators. The zero space gives the claim immediately. This proof works on thin reachable sets, even when the ambient skew matrices become dependent upon restriction.

### From uniform forgetting to a summable error

Let $B$ be the maximum retained length, zero when there are no tests. If $w:p\to q$ has length $t$, applying the comparison to the concatenated experiments gives

$$
D_q(T_w x,T_w y)\le C\max_{0\le j\le B} a_{t+j}\ D_p(x,y).
$$

Choose a fixed block length at which this factor is at most $1/2$. The bounded factors at shorter lengths cover the final remainder. Thus there are $C_0<\infty$ and $0<\theta<1$ such that every length-$t$ experiment changes by at most $C_0\theta^t D_p(x,y)$. For the last immediate read use the same uniform comparison. This step only requires loss of the initial condition in all permitted observations. It allows a hidden coordinate that remains unchanged and unread.

### Optimal finite codes

Two histories in one private state must agree to within $2\epsilon$ on all retained experiments. Their signatures give a cover of the reachable part, and finitely many closed balls cover its closure. This proves the lower bound at radius $2\epsilon$.

Choose a net of radius $\delta$ at each phase and one state representative per center. Encode by nearest signature. On a new event apply the exact transition to the representative, then encode again. Compare one final answer with the exact execution by inserting these rounding operations one at a time **in chronological order**, leaving the remaining suffix exact. A single insertion with $t$ remaining steps changes that answer by at most $C_0\theta^t\delta$. The sum is at most $C_0\delta/(1-\theta)$. This gives the upper bound with a constant multiple of $\epsilon$ as radius. For a single initial rounding just use the bounded oscillations in the comparison inequality.

In a fixed finite-dimensional sup space, changing a net radius by a constant factor changes the count by at most a constant factor. Subdivide each larger cube and choose one occupied point per smaller cube. This proves the stated formula. The net need not be efficiently available for an arbitrary compact reachable set.

## 4. A rank formula without constructing nets

Assume now that the sets above are full-dimensional compact polytopes, with all their points admissible or in the reachable closure. For a retained pair $u,v$ write $u_0,v_0$ for their first $d$ components. At $x$ take the rows

$$
(v\bar x)u_0-(u\bar x)v_0
$$

and let $r$ be the largest rank over phases and points. These rows are derivatives of the ratios up to nonzero scaling. Rank can be computed as generic rank since each minor is polynomial and the polytopes have interior. A deterministic, possibly exponential grid test evaluates the rows at points of $\{0,\ldots,d\}^d$ without dividing. A nonzero minor of degree at most $d$ cannot vanish everywhere on that grid.

**Corollary.** Under Theorem 2's forgetting hypothesis, optimal streaming storage in bits is

$$
r\log_2(1/\epsilon)+O(1).
$$

The same expression holds for single-encoding storage without forgetting. Here $r$ is the number of independent **future** response directions, potentially smaller than both the raw state dimension and the size of the separating list.

For the lower bound an interior point attains the maximum rank. Project onto the corresponding $r$ experiments and vary the witnessing $r$ input coordinates. The inverse function theorem gives an open box of possible projected answers.

For the upper bound the whole equivalence class of $x$ is the intersection of the polytope with the affine constraints given by annihilating the displayed rows on $y-x$. Choose a vertex of this intersection. If its smallest containing face of the original polytope had dimension greater than $r$, some nonzero direction in the face would annihilate the rows. Moving both ways slightly would contradict extremality. Hence every signature has a representative in the union of faces of dimension at most $r$. A mesh there has $O(\epsilon^{-r})$ points, and the finite signature is Lipschitz. In a box, repeatedly move along a free null direction to a new boundary coordinate. This is the construction in [the reference solver](../checks/observable.py).

Interior is substantive. In [the finite digit example](digits.md) a scalar recurrence can have exponent $\log 2/\log 3$ even with ambient rank one. Uniform forgetting is sufficient for the streaming assertion. It is not necessary, as identity updates show. It cannot simply be deleted either. Take $x\in[0,1]$ starting at zero with updates $x\mapsto(1-\eta)x+\eta$ for arbitrarily small $\eta>0$ and read $x$. Given any finite state count $M$, choose a constant $\eta$ so small that $x_M<1-2\epsilon$ for $\epsilon<1/2$. Two of the first $M+1$ states repeat, forcing a periodic answer subsequence while the true limit is 1. The answer at the earlier repeat cannot serve the limit. The snapshot cost remains finite.

## 5. Scope and checks

The approach builds on [observability reduction under constrained switching](https://www.sciencedirect.com/science/article/pii/S0005109816303259), [fading memory](https://stanford.edu/~boyd/papers/fading_volterra.html), [approximate symbolic models](https://arxiv.org/abs/0706.0246) and [finite-memory realization](https://www.jstage.jst.go.jp/article/sicejl/49/11/49_801/_pdf/-char/en). The finite list, the transfer to the reachable signature's covering number, and the polytope construction should be compared separately to these literatures. [Prediction Is Not a Sufficient Memory State](https://arxiv.org/abs/2610.13881) and [append-observational geometry](https://arxiv.org/abs/2611.38381) already address continuation-sensitive attention memory. Unbounded softmax mass and arbitrary full-network feedback are outside the compact controlled model.

The [audit](../checks/observable_check.py) compares shortest probes and equivalence against path enumeration on 48 small machines, including exact reductions to the box boundary. A four-coordinate example uses the read $(x_1+x_2)/(1+x_1+x_2+x_3)$, interchanges and halves the first two coordinates, halves the third, adds a half in one of those three coordinates and leaves the last untouched. Its generic rank is two. The immediate ratio is 3-Lipschitz in sup norm on the cube. Changing the first three coordinates by $1/(2N)$ before a suffix of length $t$ changes the answer by at most $3\cdot 2^{-t}/(2N)$. Thus grid rounding after exact class reduction costs at most $3/N$ overall. The [record](../evidence/observable_check.json) checks 900 steps. No experiment on learned weights or model quality is included.
