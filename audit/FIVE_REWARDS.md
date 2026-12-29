# Example 3, the ten-state machine and both ranks

The terminal Lean import is `FiveRewardsBits`. The declarations in `SSM.FiveRewards` refer to the five rewards in the original v001 text in `parts/counts.tex`. The binary alphabet is `Bool`, with true representing one. Coordinates are numbered from zero, word positions from one.

## Transducer and reward interpretation

`FiveRewards.lean` defines five suffix states (00, 01, 10, 11 with an even trailing run, 11 with an odd trailing run) paired with position parity. `cardinality` proves the state count is ten. For every ordered pair of states, `route_ok` proves that two zeros, a possible parity adjustment and a fixed word for the target suffix reach the target. Thus `connected` supplies exactly the strong-connectivity premise in the certificate theorem. `path_value` identifies every coordinate of the natural-valued sum, from every start on every word, with the rational path of `SSM.VectorDefect` for these integer edge rewards.

`FiveRewardsMeaning.lean` proves `suffix_state` and `parity`. Missing earlier symbols behave as zeros. The odd-run indicator agrees with the parity of the length of the initial all-one block of the reversed word. `reward_meaning` proves the following simultaneous identities for **every finite word**, including the empty one.

| Coordinate | Meaning |
| --- | --- |
| 0 | Number of ones |
| 1 | Number of prefixes ending in 11 |
| 2 | Number of prefixes ending in 101 |
| 3 | Greatest number of disjoint occurrences of 11 |
| 4 | Number of even-length prefixes ending in one |

Prefixes count endpoints separately, so overlaps are included in coordinates 1 and 2. For coordinate 3, `Packing` freely skips a letter or consumes an adjacent pair of ones. Every disjoint selection admits this decomposition by whether its last position is selected. `packing_upper` bounds every such parse, and `packing_attained` constructs one realizing the counter, preserving an unused final one when required. The maximum in `packing_max` is an `IsGreatest` statement.

## Exact rational ranks

`FiveRewardsSpace.lean` proves that the subspace of five-vectors with the first k coordinates zero has dimension 5 − k (natural subtraction). The inverse coordinate projection and the spanning argument are explicit.

In `FiveRewardsNormal.lean`, let l, t, u, p be indicators for ending with one, ending with 10, odd trailing run and odd current length. The potential and common outgoing sum are

    z = (0, l/2, t/2 + l/4, u/3, p/4)
    common = (1, 1/2, 1/4, 1/3, 1/2).

`anchored` and `normal` check the normalization equations. `any_normal` uses `Certificates.certificate_space` to prove that all normalized potentials give the same space. `block_end` propagates the common-past implications through the reflexive, symmetric and transitive closure used by `Past.Block`. At depth j ≥ 1 the last bits agree. At depth j ≥ 2 the ending-10 indicators agree as well.

`FiveRewardsResidual.lean` matches this upper bound with explicit generators. The positional and odd-run directions survive every depth, using a shared zero or one and induction on depth. The ending-10 direction survives depths zero and one. The remaining direction at depth zero is isolated by subtracting a multiple of the ending-10 direction. Therefore `space_V` identifies the entire subspace at depth j with the vectors whose first min(j+1,3) coordinates vanish. `residual_rank` uses the manuscript's depth K − 1.

`FiveRewardsCycles.lean` uses `VectorDefect.D`, the span of reward differences of all closed directed walks in the ordered-pair graph. Repeating a nonempty closed label twice gives a common past of length at least two. Consequently the first three coordinates have identical path sums. Equal pending bits force equal disjoint-pair counts. If the final pending bits differ, the common label has no zero and `carry` gives the exact balance between incoming and outgoing pending bits and the number of pairs taken. On a closed walk the two counts thus agree. The two states with suffix 10 and opposite position parity return to themselves on 10 and yield the fifth unit vector. This proves `space_D` and `hard_rank`.

`example_three` concludes, for every integer K ≥ 1,

| K | h | r(K) |
| --- | --- | --- |
| 1 | 1 | 4 |
| 2 | 1 | 3 |
| ≥ 3 | 1 | 2 |

## Bit cost at the integer square root

`FiveRewardsBits.lean` imports the rank result, the uniform state minimum from `TwoScaleOptimal` and the generic ceiling estimate `Digits.rounding_bit` from `ProjectedBits`. No projected-write hypothesis is used. `system_total` identifies the transducer with the integer-weight system in Theorem 2. `overlap_occurs` connects endpoint counting to the overlapping histogram for every nonempty pattern. `supplied` proves that the first three output coordinates are histogram entries at every K ≥ 3.

Let k = floor(sqrt N). `least_bits` gives the least fixed-length bit budget for a deterministic fold with no free data during updates and only H_k at readout. The same fold must work at every stopping time through N. The ten control states of the reward generator alone do not store the accumulated totals.

`example_bits` proves that there are constants C > 0 and N₀ such that for every N ≥ N₀ the absolute difference between this actual least bit cost and (3/2) log₂ N is at most C. Given the positive constants W, U, D from the uniform strict minimum theorem, the proof uses N₀ = max(W,3)². This ensures both k ≥ 3 and Wk ≤ N. The state scale (1+N)(1+N/k) lies between Nk and 10Nk. Meanwhile k² ≤ N < (k+1)² ≤ 4k², so the difference between log₂ k and half of log₂ N is at most one. The proved additive constant is 2 + (|log(10U)| + |log D|)/log 2, including integer rounding. The constants are existential, without a numerical estimate for a particular horizon.

All seven modules elaborate in Lean 4.19.0 with the supplied project dependencies. Their axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`.
