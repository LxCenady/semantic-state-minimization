# Theorem 9 · Addressed memory under common decay

[Paper v001](../papers/2026-12-28_v001_paper.pdf) · [Lean statement](../advanced/GatedExact.lean) · [Counting recurrence](../advanced/GatedCount.lean) · [64 addresses](../advanced/GatedExample.lean)

**SSM.Gated.Params.optimal** treats $d$ addresses, integral $b\ge2$, $\alpha=1/b$, $0<\beta\le1$, $\gamma=\alpha(1-\beta)$ and $\epsilon>0$. Write $\Delta=2\epsilon$, $m=\lceil1/\Delta\rceil-1$. Under $\beta>m\Delta$, the exact minimum number of reachable labels is

$$
\left|\{z\in\mathbb N^d\mid b^j z_{[j]}\le m\text{ for }0\le j<d\}\right|,
$$

where $z_{[j]}$ is the digit of rank $j$ in descending order. This holds for the full interval of inputs and every subset containing all $m+1$ levels $0,1/m,\dots,1$ when $m>0$. For $m=0$ the only required level is zero and the code uses one state. The implementation is valid on the full interval even without the strict strength inequality.

## Model and proof

- [GatedModel](../advanced/GatedModel.lean) uses the stationary joint code and legal histories of [AsyncHull](../advanced/AsyncHull.lean). A single input selects address $i$ and a scalar $v$. The selected coordinate becomes $\gamma x_i+\beta v$, every other coordinate becomes $\alpha x_j$. All coordinates start at zero. Correctness requires every individual read within $\epsilon$ at every finite history. The word representation stores the newest write first.
- [GatedShape](../advanced/GatedShape.lean) constructs a descending permutation and defines **Fits** by the displayed sorted inequalities. Equivalently, for every $j\ge0$, at most $j$ addresses satisfy $b^j z_i>m$. This characterization proves that replacing one digit by any value at most $m$ and dividing the others by $b$ with integer truncation preserves membership. Neither ages nor a sorting permutation are stored.
- [GatedIntervals](../advanced/GatedIntervals.lean) transports the intervals $[zh,zh+\Delta]$, with $h=\Delta(1-\gamma)$. For a write, $s=\beta v+\gamma zh$ gives the new digit $\max(0,\lceil s/h\rceil-1)$. The proof includes the bound $\beta\le(1-\gamma)^2$, the digit cap and the rounding cases. The reader takes a midpoint clipped at 1. [GatedExact](../advanced/GatedExact.lean) proves the invariant by induction on legal words. A cap making the transition total on arbitrary real arguments is redundant for legal inputs.
- [GatedPacking](../advanced/GatedPacking.lean) assigns each admissible vector a word of length $d$. Write keys once each, oldest first in reverse rank order, including zero digits. At age $j$ the input is $b^j z_{[j]}/m$, giving final value $\beta z_i/m$ at coordinate $i$ for $m>0$. At $m=0$ every digit is zero. Distinct vectors force distinct labels. This proves a snapshot lower bound allowing any encoding and a length-aware decoder, and a reachable-label lower bound for any joint online code with finitely many reachable labels. Applying it to the explicit quantizer proves that its entire stated memory is reachable.

## Counting

[GatedBands](../advanced/GatedBands.lean) proves the bijection behind the recurrence. At stage $j$ there are $k$ assigned digits and $d-k$ free addresses. For $p_j=\lfloor m/b^j\rfloor$ the next band consists of the digits in $(p_{j+1},p_j]$. Select $a$ free addresses and their digits, then complete the remaining vector. The inverse recovers the selected subset by thresholding.

**SSM.Gated.Bands.count_states** and **Scale.count_step** give the following recurrence with any $L$ such that $p_L=0$. The Lean definition tracks $L-j$ as a decreasing argument.

$$
F(L,k)=1,\qquad
F(j,k)=\sum_{a=0}^{\min(d,j+1)-k}
\binom{d-k}{a}(p_j-p_{j+1})^a F(j+1,k+a).
$$

**SSM.Gated.count64** evaluates this recurrence in the Lean kernel for $d=64$, $b=2$, $m=15$, $L=4$. The count is $2{,}190{,}612{,}433$, strictly above $2^{31}$ and at most $2^{32}$. **optimal64** proves optimality at $\epsilon=1/32$ for every $\beta>15/16$ under the stated cap, including $\beta=19/20$.

The proof concerns one selected key per step and exact real arithmetic. It does not certify the Python ranker, floating-point rounding or speed. Multiple simultaneous writes and the additional tasks in the longer notes are outside this statement.
