# How many bits can an addressed memory discard?

A scalar-value head has 64 addresses. On each step write one address with a value in $[0,1]$. After every step a client may request any address, with absolute error at most $1/32$.

* Overwrite the selected address and leave the rest untouched. The exact minimum is **256 bits**.
* Overwrite the selected address and halve the rest. The exact minimum is **32 bits**. The same count holds here with write strength 0.95.

The second specification permits forgetting. Its 32-bit implementation does not solve the first task. An [executable code](../checks/gated.py) identifies each persistent state with one integer. Computation, transition descriptions and transient workspace are separate resources.

## 1. A restricted attention recurrence

For one-hot keys and queries, take the scalar-value specialization of [Gated DeltaNet, Section 3 and Table 1](https://arxiv.org/pdf/2412.06464#page=4),

$$
S'= \alpha S(I-\beta kk^\top)+\beta v k^\top,\qquad o=S'q .
$$

The selected key is $k=e_i$. At that coordinate $x'_i=\gamma x_i+\beta v$ with $\gamma=\alpha(1-\beta)$. All others have $x'_j=\alpha x_j$. Query $q=e_j$ reads any coordinate from the persistent state. Here the gate and write strength are fixed. Allowing $\beta=1$ includes the full-overwrite endpoint. An ordinary [DeltaNet](https://arxiv.org/abs/2406.06484) has $\alpha=1$. These are mathematical restrictions on a head, not a model of how a trained network distributes its keys, values or queries.

Assume $d$ addresses initially zero. A step may write from one to $r\le d$ distinct addresses with individual values, using the same previous vector and one common decay. This gives a parallel extension at $r>1$. We require a deterministic state-only decoder after the write, before seeing the next input. All address choices are allowed and the sup error is at most $\epsilon>0$ for every prefix. The error concerns the head's state readout. No claim about task loss or random average-case accuracy follows. If the client can also request a convex combination of coordinates, the answers below are unchanged.

For $\alpha=\beta=1$, put $\Delta=2\epsilon$ and $M=\lceil1/\Delta\rceil$. The independent interval code occupies $M^d$ states. Conversely all $M^d$ vectors on the equally spaced grid including 0 and 1 are reachable, and any two differ by more than $\Delta$ somewhere when $M>1$. The optimum is one state when $M=1$. See [partial independent writes](leak.md) for the cost of $\beta<1$ with $\alpha=1$.

## 2. A counting theorem under common decay

Let $\alpha=1/b$ for an integer $b\ge2$, $0<\beta\le1$, and $m=M-1$. For a nonnegative integer vector $z$ write $z_{[j]}$ for its $j$th largest entry, **starting at zero**. Define

$$
\mathcal C(d,m,b,r)=
\{z\in\mathbb Z_{\ge0}^d\mid b^{\lfloor j/r\rfloor}z_{[j]}\le m\text{ for }0\le j<d\}.
$$

**Theorem 1.** The number of states $N$ satisfies

$$
|\mathcal C(d,\lceil\beta/\Delta\rceil-1,b,r)|
\ \le N\le\
|\mathcal C(d,m,b,r)|.
$$

In particular the formula on the right is exact whenever $\beta>m\Delta$, including all full overwrites. In this regime the same lower bound holds even if the input values are restricted to the $M$ equally spaced levels on the unit interval. The upper construction works for arbitrary values. The count is unchanged by also permitting a step with no writes and common decay.

### The online code

Take $h=\Delta(1-\gamma)$. A digit $z$ stores an interval $[zh,zh+\Delta]$ containing the actual coordinate. Decode at the midpoint, clipped at 1. Start at digit zero. A decayed digit becomes $\lfloor z/b\rfloor$. This is valid since the old upper endpoint after decay is at most

$$
\lfloor z/b\rfloor h + (1-1/b)h+\Delta/b
\le \lfloor z/b\rfloor h+\Delta.
$$

For a written coordinate put $s=\beta v+\gamma zh$. Its entire new interval is $[s,s+\gamma\Delta]$. Choose

$$
z'=\max(0,\lceil s/h\rceil-1).
$$

The slack $h$ covers all rounding. Moreover $\beta\le (1-\gamma)^2$ since $b\ge2$, and $Mh\ge1-\gamma$. Hence $s\le (1-\gamma)Mh+\gamma m h\le Mh$, so the new digit never exceeds $m$.

At most $r$ cells were last written at any one age. A digit of age $a$ is at most $\lfloor m/b^a\rfloor$. Sorting the age bounds proves membership in $\mathcal C$. The decoder does not need an age counter or a list of past keys.

### Reachable packing

Put $p=\lceil\beta/\Delta\rceil-1$. For $p\ge1$ take any $z\in\mathcal C(d,p,b,r)$. Assign its positive entries in descending order to ages $\lfloor j/r\rfloor$. Write each such key exactly once, oldest first, with value $v=b^a z_i/p$ at its assigned age $a$. This lies on the stated grid when $p=m$. At readout the true vector is $\beta z/p$. Distinct vectors differ by at least $\beta/p>\Delta$ somewhere. The case $p=0$ is immediate. This argument works against joint encoders of arbitrary form. With zero-valued padding at the beginning all witnesses can have the same length, even when a clock is free.

### Counting and implementing the states

The constraints are sorted-coordinate bounds of the type used for generalized [parking functions](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.AofA.2022.18). They arise here from the ages of writes. Put $p_j=\lfloor m/b^j\rfloor$ and stop at the first $L$ with $p_L=0$. Process the digit bands $(p_{j+1},p_j]$ in order. With $k$ higher-band keys already assigned, the number of completions is

$$
F(j,k)=\sum_{a=0}^{\min(d,r(j+1))-k}
\binom{d-k}{a}(p_j-p_{j+1})^a F(j+1,k+a),
\qquad F(L,k)=1 .
$$

The exact count is $F(0,0)$. There are at most $(L+1)(1+\min(d,rL))$ table entries. The code ranks and unranks a state by band sizes, combinatorial subset ranks on the remaining addresses, and base digits within each band. It touches at most $\min(d,rL)$ active addresses and uses arbitrary-size integers. The bit counts are information costs. Running this Python ranker inside a neural model is not a proposed speed optimization.

For $d=64,b=2,r=1,\epsilon=1/32$ the allowed positive digits in descending order are bounded by 15, 7, 3, 1 and then zero. By support size 0 through 4 the counts are 1, 960, 324,576, 44,622,144 and 2,145,664,752. The sum **2,190,612,433** is just above $2^{31}$. With two writes per step the count costs 57 bits. At fixed $b,M,r$ with $M>1$ the count is a polynomial of degree $rL$ in $d$, since that many active addresses are possible, and none more. This gives $rL\log_2 d+O(1)$ bits in the exact regime.

## 3. An arithmetic boundary for online coding

Full overwrites suffice to see the issue. Take $d=2,r=1,\beta=1$ and arbitrary fixed $0<\alpha<1$. After a write, the reachable set is exactly

$$
X=([0,1]\times[0,\alpha])\cup([0,\alpha]\times[0,1]).
$$

Every point is attained with two writes. For a snapshot the optimal count is

$$
N_{\rm snap}=2M M_1-M_1^2,\qquad M_1=\lceil\alpha/\Delta\rceil.
$$

Upper-bound by digit bins of width $\Delta$ starting at zero, assigning boundary points down. Lower-bound by using a spacing just above $\Delta$ small enough to fit $M$ levels up to 1 and $M_1$ up to $\alpha$, both including zero. Since future changes never increase the sup difference, the snapshot code can also answer all future queries if exact workspace after decoding is free.

**Theorem 2.** When $1/\alpha$ is an integer, Theorem 1 achieves the snapshot minimum online. For every other $\alpha$, the ratio of the optimal online count to the snapshot count has limit inferior strictly above one as $\Delta$ tends to zero. In particular $\alpha=2/3$ requires at least $1/\Delta^2$ online states, whereas $\Delta^2N_{\rm snap}\to8/9$.

**Proof.** For each reachable code state take the closed coordinate intervals spanned by all its true histories. Their product is a box of side lengths at most $\Delta$. Boxes may overlap and may contain unattainable pairs. The union covers $X$, and overwriting the second coordinate with $y'$ sends the entire first-coordinate interval multiplied by $\alpha$ into the successor's first interval. This last fact follows from actual histories and then taking interval hulls.

Let $Q$ be the minimum number of boxes met by a horizontal line at height in $(0,\alpha)$ and $T$ the analogous minimum for $(\alpha,1)$. Then $Q\Delta\ge1$, $T\Delta\ge\alpha$, and integrating over heights gives $N\Delta\ge\alpha Q+(1-\alpha)T$.

Fix two such minimizing lines. Assign every one of the $Q$ source boxes to a target box on the higher line by overwriting the second coordinate at its height. If a target receives $n$ boxes, their first intervals cover at most $\Delta\min(n,1/\alpha)$ in total union length. Their union must fit in one target interval after scaling. Summing over targets must cover the unit interval.

Write $1/\alpha=k+u$ with $k$ integral and $0<u<1$. For integral $n$, $\min(n,k+u)\le un+k(1-u)$. Consequently $1\le\Delta(uQ+k(1-u)T)$. Setting $x=\Delta Q-1$ and $y=\Delta T-\alpha$ gives $ux+k(1-u)y\ge\alpha u(1-u)$. Hence

$$
N\Delta^2\ge 2\alpha-\alpha^2+
\alpha u(1-u)\min\left(\frac{\alpha}{u},\frac{1-\alpha}{k(1-u)}\right).
$$

The last term is strictly positive. At $\alpha=2/3$ this yields $N\Delta^2\ge1$. For example eight snapshot labels suffice at $\Delta=1/3$, and at least nine are needed online. We do not claim the latter lower bound is attained. The argument uses the ability to overwrite with any real value and stationary state-only readout.

For any fixed $\alpha,\epsilon$ with $\Delta<1$ and full overwrites, let $L$ be the first integer with $\alpha^L\le\Delta$. The exponent in address count is still $rL$. Packing supports of $rL$ distinct recent writes of value 1 gives the lower bound. Storing the last $L$ steps with addresses and independently quantized original values gives the upper bound. Older values lie in $[0,\Delta]$. The arithmetic distinction concerns the exact count and the leading constant when precision varies.

## 4. Evidence and limits

The [audit](../checks/gated_check.py) compares enumerated vectors against reachable integer transitions, checks all ranks and packing witnesses in nine small cases and samples much larger codes without allocating an array per address. It also checks partial-write enclosures and exact rounding ties with rational arithmetic. The [record](../evidence/gated_check.json) separates those tests. Theorem 2 is a paper argument. These are synthetic head-level tests and make no empirical assertion about trained models.
