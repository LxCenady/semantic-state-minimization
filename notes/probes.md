# How long before two memories disagree?

In [the comparison model](observable.md), the dimension of a stored state, the number of tests sufficient to compare states and the length of a shortest separating experiment are distinct quantities. A common scalar transition makes the last of these small. Permitting channels to move before a normalized read can change the answer quadratically.

## 1. A phase bound for common scalar updates

Assume $P$ publicly known phases and any permitted transitions of the form $x\mapsto \alpha_e x+b_e$ with scalar $\alpha_e>0$. A read at a phase is a ratio of affine forms, with positive denominator on both runs. Any two distinguishable states at a common phase have a distinguishing experiment of length at most **$2P-1$**, independently of the state dimension and alphabet.

For a path $w$ write $T_w x=\alpha_w(x+c_w)$ and put $e_w=1/\alpha_w$. The product $D_w=(c_w,e_w-1)$ satisfies $D_{uv}=D_u+e_u D_v$. Divide the numerator and denominator of a read at the destination by $\alpha_w$. Each becomes its original affine form in $x$ plus a linear function of $D_w$. Cross-multiplying the answers on $x,y$ cancels the product of these two shifts. The difference test is an affine function of $D_w$.

Fix starting and ending phases. At each phase $p$ on a possible route choose a simple access path $l_p$ from the start and a simple exit path $r_p$ to the end. At the corresponding endpoint choose the empty path. Replacing $r_p$ by an edge $a:p\to q$ followed by $r_q$ changes the offset vector by $D_{ar_q}-D_{r_p}$. Up to the nonzero factor $e_{l_p}$, this is a difference of the two actual route vectors for $l_p a r_q$ and $l_p r_p$, of lengths at most $2P-1$. Telescoping along an arbitrary route, starting with the exit path from the start and successively replacing the unmatched tail, represents its vector in the affine hull of these short routes. Thus agreement there implies agreement on every route.

The bound is exact. Arrange $P$ phases in a bidirectional chain with identity steps along the chain. Read $x_1/x_2$ only at the initial end. At the far end allow a loop $x\mapsto x/2+(0,1)$. The states $(1,2)$ and $(2,4)$ first disagree after walking to the far end, looping once and returning. All denominators are positive. For one phase this says that current reads and all one-step reads suffice. If a read is tied to the **last input** rather than the current phase, pull it back through that last edge. This can add one actual input to the bound.

For freely chosen appends in standard positive-kernel attention, [Alvarez, Proposition 7](https://arxiv.org/pdf/2610.13881#page=7) already identifies both historical masses and numerators using two values at a single appended key. The scalar argument above allows restricted writes, phases and tests that may never identify either quantity separately. It concerns exact equality, with no uniform numerical condition number asserted.

## 2. A quadratic horizon with positive reads

Let $m,n\ge2$ be coprime. A state has $m+n$ real coordinates. In a first cyclic bank each position has mass one and value $1/2+u_i$, $|u_i|\le1/4$. In a second bank each position has mass $v_j\in[1/2,2]$ and value $1/2$. Read both banks by a single normalized weighted average. The positive weights are

$$
a_i=1/m+[i=0],\qquad b_j=1/n+[j=0].
$$

The answer is $1/2+(a\cdot u)/(2+b\cdot v)$. On every step rotate each bank one position toward index zero, retain fraction $g\in(0,1)$ of its rotated mass and write fresh mass $1-g$ of value $1/2$ at every position. Thus $u'=gP_m u$ and $v'=gP_n v+(1-g)\mathbf1$, with $(P_m u)_i=u_{(i+1)\bmod m}$. These updates preserve the stated box.

Both initial states use

$$
u_i=([i=m-1]-1/(2m))/4.
$$

The first has $v_j=1$ and the second $v_j=1+[j=n-1]-1/(2n)$. Write $G_t$ for the product of the first $t$ retention factors. The two centered read numerators are both $G_t[t\equiv-1\bmod m]/4$. The denominators are 4 and $4+G_t[t\equiv-1\bmod n]$. Hence every common experiment shorter than $mn-1$ has identical answers. A difference first appears at $mn-1$. This also works with a choice of common gates at each step.

Take constant $g=1-1/(2mn)$. At that time $G_t>1/2$, so the difference $G_t^2/(16(4+G_t))$ exceeds $1/320$. Choosing consecutive $m,n$ gives a quadratic horizon in $d=m+n$, matching the order in [the finite test theorem](observable.md). The constant gap uses a gate approaching one with dimension. At a fixed gate bounded away from one this particular gap decays.

There are no zero read weights or zero mass slots. Both initial states are admissible as supplied initializations. The example uses rotations and a prescribed family of fresh writes. It does not assert quadratic delay for an ordinary softmax head with arbitrary appended values, or for Mamba-2's scalar transition.

## 3. Evidence

[Instances](../checks/probes.py) include the chain and the two banks. [Checks](../checks/observable_check.py) find the shortest witness using the general linear solver, separately evaluate the exact rational evolution, and compare one allowed gate with two. For $m=8,n=9$ there are 17 memory coordinates and 80 independent comparison tests in the single-gate experiment. The first difference is at time 71. See [results](../evidence/observable_check.json).
