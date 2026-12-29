# Exponential row separation on one ordered alphabet

[Lean proof](../advanced/FaceExponential.lean) · [General minimum](FACE_MINIMAL.md)

For $1\le k<n$, order the $n$ letters from $0$ to $n-1$. The total query `SSM.FaceExponential.observeAt` takes nonnegative insertion counts $x$ with support $S$. It reports the tagged vector $x$ when $|S|\le k$. Otherwise it reports a different tag, the least letter $i$ in $S$ and its count $x_i$.

The following two exact minima concern partial rational tables on the same letters.

| What a single table must preserve | Minimum number of rows | Lean theorem |
|---|---:|---|
| All rational hidden spaces $H_S$ | $(k-1)\binom nk + n-k+1$ | `space_minimum` |
| Feasibility of every fixed rational map of every width | $n$ | `map_minimum` |

At $k=\lfloor n/2\rfloor$ and $n\ge6$, `exponential` proves that any table with the first property needs at least $2^n/4$ rows. The ratio of the minima is therefore at least $2^n/(4n)$. The proof uses the binomial sum and maximality of the middle coefficient. Both bounds concern row counts. The two representations have the same feasible fixed maps and thus the same optimal fixed width.

## From common continuations to face kernels

For $|S|\le k$ the present answer distinguishes every history supported in $S$. Hence $H_S=0$ by `sparse_hidden`. For $|S|>k$, `dense_hidden` proves

$$
H_S=\{v\in\mathbb Q^n:\operatorname{supp}(v)\subseteq S,\ v_{\min S}=0\}.
$$

For necessity, a common continuation adding one to every letter of $S$ makes both histories expose the count at $\min S$. Conversely, clear denominators of a proposed direction and pad a realizing pair to have support exactly $S$. After **any** common continuation over the whole alphabet, the new least letter either equals $\min S$ or was previously absent on both sides. Its counts agree in either case. This is `future_on_dense`.

For a feasible map $A$, apply the online kernel test to a vector $v\in\ker A$ on its own support. A nonzero vector on that support cannot vanish at its least letter. Thus every feasible map is injective, and every injective map suffices. A fully specified identity table preserves that property simultaneously for all widths and all maps. Conversely, every $m$-row competitor admits its own $m$-coordinate score map by filling blanks with zero. That map must be injective if the table preserves the feasible maps, forcing $m\ge n$. The comparison fixes $A$ and allows different finite controls and decoders.

## Exact count by domain

A final segment has the form $\{i,\ldots,n-1\}$. `per_face` computes the exact contribution of each face to the [row minimum](FACE_MINIMAL.md).

- Below level $k$ the face inherits its full dual from a larger face still at or below level $k$.
- At or above level $k$, every strict superset exposes only its least coordinate. The restriction is either zero or the coordinate at $\min S$. A final segment inherits zero. Every other such face inherits the coordinate line from the strictly larger final segment beginning at $\min S$.
- Thus every size-$k$ face contributes $k-1$ rows, and each final segment of size at least $k$ contributes one additional row. These contributions add on the unique final segment of size $k$.

There are $\binom nk$ faces of size $k$ and $n-k+1$ final segments of size at least $k$. `row_count` sums these contributions. The general minimum theorem supplies one table attaining them all.
