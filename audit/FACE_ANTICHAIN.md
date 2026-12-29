# Sharp worst-case row count for all face kernels

[Lean proof](../advanced/FaceAntichain.lean) · [Minimum for an individual query](FACE_MINIMAL.md) · [Separate exponential comparison](FACE_EXPONENTIAL.md)

Fix an alphabet of size $n$. Let $b(f)$ be the least number of rows of a partial rational table $P$ on that alphabet satisfying $H_S(\operatorname{readTable} P)=H_S(f)$ for **every** face $S$. The spaces are spans of differences of histories that agree on every common continuation over the full alphabet.

For $n\ge1$, the exact worst case over all total insertion-count queries is

$$
\max_{Y,\ f:\mathbb N^n\to Y} b(f)
= n\binom{n-1}{\lfloor(n-1)/2\rfloor}.
$$

The empty alphabet has maximum zero. In Lean, `SSM.FaceAntichain.worst_case` is an outer greatest-element theorem over achieved inner least row counts. It includes $n=0$ using natural-number subtraction.

## The upper bound

Take one order on the coordinates. Write $P(U)$ for the set of possible first nonzero coordinates of nonzero rows in the rational subspace $U$. To count these pivots, filter $U$ by requiring that all coefficients before position $t$ vanish. Evaluation at $t$ lowers the dimension by one exactly when $t\in P(U)$. Summing gives $|P(U)|=\dim U$ by `stage_step` and `pivots_count`.

For a face $S$, let $V_S$ denote the visible tests and $I_S$ the sum of all tests inherited by restriction from strict supersets. Both use the same ambient coordinates, extending functionals by zero outside $S$. As $I_S\subseteq V_S$, the [minimum number of rows with this exact domain](FACE_MINIMAL.md) is

$$
d_S=\dim V_S-\dim I_S=|P(V_S)\setminus P(I_S)|.
$$

Fix a letter $i$. Every face contributing a new pivot at $i$ contains $i$. If $S\subsetneq T$ both contributed it, a row witnessing pivot $i$ on $T$ would still have first nonzero coordinate $i$ when restricted to $S$. This would put $i$ in $P(I_S)$, a contradiction. Thus the contributing faces form an antichain. Deleting the common letter preserves incomparability and cardinality. Mathlib's `IsAntichain.sperner` bounds the resulting family by the middle layer on $n-1$ letters.

The proof uses just this implication from a larger face. An inherited pivot could also arise by cancellation in a sum of restricted rows. `charge` counts the actual pivot difference, `pivot_restrict` and `recover` justify deletion, and `budget_bound` sums the $n$ antichain bounds. `bounded_table` supplies a single table at or below this bound for any query.

## A query attaining the bound

Choose $k=1+\lfloor(n-1)/2\rfloor$ for $n\ge1$. The query `capped` returns the entire count vector when at most $k$ distinct letters have occurred. After that it returns a fixed absence symbol forever.

For $|S|\le k$, the present answer distinguishes all counts on $S$. On a larger face every rational direction supported there is hidden. Clear denominators, realize the difference and add one to both histories in every coordinate of $S$. Both histories and all their common extensions now have the absence answer. Thus exactly the $k$-element faces need new rows, with $k$ rows on each. The total is

$$
k\binom nk = n\binom{n-1}{k-1}.
$$

Theorems `below`, `above`, `new_iff`, `capped_count` and `sharp` establish this from the query semantics. The optimum concerns the number of partial rows. It imposes no corresponding lower bound on program size, online counter width or row counts when the table need only preserve feasible fixed maps.
