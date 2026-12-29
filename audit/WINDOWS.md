# Window reconstruction and the cut bound

These results in `SSM.Window` cover the shared averaging argument in §§3.3 and 4 of v001. They use `SSM.Exposed.hist` directly. For each nonempty pattern of length at most K, this table counts every starting position at which the remaining suffix starts with that pattern. The value is zero outside these lengths. The alphabet is finite.

## Exact identities

`WindowHistogram.lean` works in any additive commutative group. For a word score f define

    δ(v) = f(v) − f(tail(v))
    η(v) = δ(v) − δ(dropLast(v)).

With f(empty) = 0 a singleton contributes its entire score. The table function `layer` sums occurrence count times η for a single length. `table` adds the layers through a given length. On prepending one letter, `layer_cons` proves that the change at length j+1 is the difference of δ on the prefixes of lengths j+1 and j, truncated at the actual word length. Summing this identity gives `table_cons`. The theorem `full` recovers the exact score from the table when all lengths up to the word length are available.

`numerator` adds the truncated table functions for cutoffs 1 through K. The theorem `weights` gives precisely K+1−ℓ copies of the length-ℓ layer. It is the numerator of the paper's average, with no numerical rounding.

## Integer cut error

`WindowAverage.lean` assumes f has integer values, f(empty) = 0 and the uniform inequality

    |f(uv) − f(u) − f(v)| ≤ L

for every pair of words. `numerator_windows` identifies the numerator with the scores of windows of length at most K starting at every symbol, each truncated at the end, plus the scores of the prefixes of lengths 0 through K−1. These are the pieces of all K offsets of a periodic cut.

The proof compares the sum over starts with the scores of the suffixes obtained by dropping 0 through K−1 symbols. The discrepancy costs at most L for each start with more than K symbols remaining. Summing the errors at the initial splits costs at most L for each strictly interior split before K. For a word of length n and K positive these counts sum to max(n−1,0). Thus `average_error` proves

    |K f(x) − numerator(f,K,hist(K,x))| ≤ L max(n−1,0).

The estimate is uniform over K, including K greater than the length. It does not require independent cuts or random sampling.

## Persistent residue and readout

`WindowResidue.lean` uses exactly `Fin (floor(2E/K)+1)` as its residue alphabet for an integer error budget E on the numerator scale. For p the numerator, the greatest possible score is bounded above by floor((p+E)/K). Subtracting floor(2E/K) gives an inclusive lower bound. `exact_read` proves this for signed scores using integer division and the existing interval decoder in `Residues`. The update in `update_save` uses only the previous residue and an increment. The theorem `window_read` instantiates E = LN for every word of length at most N and every positive K.

`RowsData.lean` adds the corresponding estimates over rows, charging separators to the input length and retaining the unfinished row. The free statistic excludes every occurrence crossing a separator.

These lemmas verify the averaging and residue component. They do not by themselves show a simultaneous optimal basis of counters, construct the histogram-preserving lower-bound loops or prove the full asymptotic theorem. K = 0 requires a different readout and is excluded from the division bounds. All three window modules elaborate under Lean 4.19.0 with axiom reports limited to subsets of `propext`, `Classical.choice` and `Quot.sound`.
