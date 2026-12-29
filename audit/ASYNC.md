# Theorem 8 · Exact joint count for independent writes

[Paper v001](../papers/2026-12-28_v001_paper.pdf) · [Lean statement](../advanced/AsyncExact.lean) · [Reproduction](RUN.md)

For any finite address type $I$ fix a rate $0<\eta_i\le1$ and tolerance $0<\epsilon_i<1/2$ per address. Define

$$
n_i=1+\left\lceil\frac{1-2\epsilon_i}{2\eta_i\epsilon_i}\right\rceil.
$$

**SSM.Async.optimal** exhibits a finite set $B_i\subseteq[0,1]$ with $|B_i|\le2n_i-2$ for each address. The same stationary quantizer works for every choice of legal inputs $B_i\subseteq A_i\subseteq[0,1]$. It has exactly $\prod_i n_i$ reachable states for each such choice. Every correct joint code with finitely many reachable states needs at least that many. The specializations **interval_optimum** and **finite_optimum** take $A_i=[0,1]$ and $A_i=B_i$, respectively.

## Quantifiers and implementation

[AsyncHull](../advanced/AsyncHull.lean) defines the true values, joint code and reachability. Each input is one pair $(i,v)$ with $v\in A_i$. Starting at zero, only the addressed value changes, by $x_i\gets(1-\eta_i)x_i+\eta_i v$. Lists store the newest write first, so adjoining an input at the head applies one transition to the previous run. **Code.Correct** tests every finite legal history, including the empty history, and every address. There is no horizon or free clock. The updater receives the whole private state and one input. The reader receives the whole private state and a query address.

The state type $S$ can have any representation. **Code.reached** consists of labels attained on legal histories. The lower bound assumes this set finite and uses its cardinality. The product representation appears only in the upper bound construction. The transitions are total functions on real inputs, with correctness required on legal histories alone. An implementation defined only on legal inputs can use its initial state as an arbitrary fallback outside its alphabet.

## Proof map

- [AsyncTargets](../advanced/AsyncTargets.lean) constructs targets $0,1$ and the midpoints of $n_i-2$ equal subdivisions of $(\epsilon_i,1-\epsilon_i)$. When $n_i=2$ the interior index type is empty. The legal test inputs are $0,1$ and $t\pm(1-\eta_i)\epsilon_i$ at each midpoint $t$. A finite set removes duplicates. **Cell.forced** and **Cell.unique** show that a hull whose signed depth cannot increase under these tests has a center compatible with at most one target.
- [AsyncHull](../advanced/AsyncHull.lean) forms the infimum and supremum of each coordinate over the histories reaching one label. A common answer bounds the diameter by $2\epsilon_i$. **Code.selected** transports the closed hull into the successor hull, including the case $\eta_i=1$. **Code.untouched** proves inclusion on every other coordinate. Extremal histories need not exist, and different coordinates may have different witnesses.
- [AsyncLower](../advanced/AsyncLower.lean) maximizes the sum of signed depths $\min(t_i-l_i,u_i-t_i)$ over reachable labels for each target tuple. No untouched depth can decrease. An improvement in the transported selected depth would therefore contradict maximality. **Code.lower** injects the tuples into the reachable labels.
- [AsyncGrid](../advanced/AsyncGrid.lean) chooses a nearest grid point after updating the stored center. The centers run from $\epsilon_i$ to $1-\epsilon_i$ inclusive. **Cell.nearest_error** bounds the rounding error by $\eta_i\epsilon_i$ even beyond those endpoints. **Cell.invariant** combines this with contraction of the previous error. Ties use a fixed choice.
- [AsyncExact](../advanced/AsyncExact.lean) proves accuracy by induction on the history and counts the product grid. Applying the lower bound to this same code gives equality on reachable states.

The theorem counts states in the exact real model. Choice of a nearest point is noncomputable in Lean. No rounding guarantee for floating-point arithmetic, runtime bound, snapshot optimum or claim for an arbitrary smaller alphabet is included. The proof uses no reset assumption or independent-product theorem for general tasks with set-valued answers.
