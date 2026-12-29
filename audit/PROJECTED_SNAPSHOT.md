# Projected writes, snapshot labels and bit rounding

[ProjectedSnapshot](../advanced/ProjectedSnapshot.lean) and [ProjectedBits](../advanced/ProjectedBits.lean) extend the projected-write proof of Theorem 7. Both use the namespace `SSM.Digits`.

## What the encoder observes

Take any real vector space V, a raw write vector for each input, and a linear map P from V to the available scalar reads. The state starts at zero and follows the physical recurrence x′ = r x + s write(a). Inputs are arbitrary finite words. The newest symbol is at the front of each Lean list and an online update is a fold from the right. The distinct projected digits are a finite alphabet D with a surjective map from the raw input alphabet. The assumption `hits` identifies each projected increment with s times P applied to the raw write. The original `grid` definition verifies the separation and range conditions from the paper's integer grid, including r = 1/b.

`SnapshotSize` requires a single function from V to a finite label and a label-only read for each query. The input to that function is the present exact physical state. `OnlineSize` instead requires a fixed initial label and an update using just the new symbol and the previous label. Both definitions require correctness at every finite history, including initialization. Neither encoder receives a clock.

## Results

- `digits_unique` proves injectivity of the projected recurrence on words of each fixed length by the positive block gap. Appending older zero digits leaves the projected value unchanged. Padding unequal lengths to one common larger length gives `same_buffer` for every finite buffer size.
- `exact_snapshot_label` therefore recovers the very same zero-padded digit buffer as the online implementation, using only P(x). A representative word is selected nonconstructively from the fiber of P(x), and the proved uniqueness makes the resulting buffer independent of that choice. Unreachable arguments may receive an arbitrary default.
- `two_copies` proves separation strictly above r^L when each length-L word is repeated twice. This gives the witness stated at 2ε = r^L. General scales use the common finite repetition count of `Projected.packing` (declaration `SSM.Digits.packing`).
- `both_minima` gives both least label counts equal to |D|^L for positive L and r^L ≤ 2ε < s r^(L−1)/(1−r^L). The lower bound inherited from `snapshot_lower` even allows arbitrary encodings of whole histories with length available to the decoder.
- `integer_bit_rate` minimizes over all bit budgets k admitting a stationary online code with at most 2^k labels. For 0 < 2ε < r, set a = log |D| / log(1/r). The absolute discrepancy of the minimum integer bit cost from a log₂(1/ε) is strictly less than 1 + log₂ |D| + a. This includes a singleton alphabet. `rounding_bit` proves a ceiling overhead strictly below one bit.

The exact state count applies on the specified separated scales. No equality of optimal snapshot and online costs at arbitrary intermediate tolerances is asserted. The snapshot upper bound is an existence result for exact real inputs, without a complexity model for selecting the representative or a guarantee for rounded inputs.
