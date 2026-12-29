# Ordered snapshots and exact read-only codes

These modules prove two fixed-length state bounds under `SSM.OrderedWorkload`. The second construction includes repeated truth signatures, an exact count, a dynamic-programming recurrence and a bijection with a contiguous range of integers.

## What the decoder knows

A public sequence of keys is indexed by `Fin n`. Each private column is a monotone map from those indices into a linearly ordered value domain. Values may repeat. The domain, predicates, key sequence and its order are fixed before choosing a column. A query returns exactly the passing keys, in the public order. A decoder may know the whole query list. It receives one saved state and no extra data-dependent information. All finite query lists are allowed, with arbitrary repetitions. The column stays fixed throughout.

Both lower bounds range over **all** deterministic encoders and decoders in this model. They follow by choosing one representative for each reachable answer class, then proving the saved states of those representatives must be distinct. The upper bounds give exact readout. The bit results count fixed-length binary words, including the possibility of zero bits. Metadata for choosing a domain, a plan or a public key list is outside this cost. Queries that reveal values, mutate the column, add predicates or change the order require a separate analysis.

## Nested initial segments

`OrderedWorkloadThresholds.lean` defines `Tests.pass` by two laws. Passing is downward closed in the value and monotone in the query index. The constructor `cuts` admits strict and weak comparisons. Thresholds are nondecreasing. At the same threshold all strict tests precede weak tests. `cuts_endpoint` proves that equality passes exactly for the closed flag.

Number queries and rows from zero. The level of a value is the number of tests it fails. By `Tests.pass_iff`, query i passes exactly levels at most i. A sorted column gives a nondecreasing level word in 0 through m. Its boundary b[i] is the number of passing rows. The array b is nondecreasing in 0 through n. `Chain.dual_iff` identifies membership at row j with j < b[i], and `Chain.transpose` gives the inverse from boundaries to levels. `Tests.answer_output` proves that filtering the original values and projecting keys produces precisely the first b[i] keys. `answer_mem` identifies each passing key under injectivity. For the length argument even repeated key labels are harmless because the returned list preserves multiplicity.

`OrderedWorkload.lean` proves the following equivalences, without any band-reachability assumption.

- `Tests.same_iff_answers`, `same_iff_boundaries`, `same_iff_levels` and `same_iff_encode` equate agreement on every finite read transcript with equality of the answer function, boundaries, levels and integer code.
- `Tests.same_iff_adaptive` allows every deterministic reader that chooses the next query or stops as a function of its previous results. The quantifier ranges over every finite fuel bound.
- `Tests.read_encode` returns the exact ordered key list from the integer.

`Tests.Full` requires every level to occur somewhere in the **value domain**. A particular column may skip any number of levels. Under this assumption `levels_onto` and `boundaries_onto` prove reachability of every monotone word and boundary vector. `represents_iff` then says that a finite state type S suffices exactly when

    choose(n + m, m) ≤ card(S).

`fixed_bits_iff` gives the minimum bit count as the ceiling of the base-two logarithm of that binomial. Identical tests, extreme endpoints or gaps in a discrete domain can make `Full` false. In that case the nested code is still sound, and the more general signature theorem below gives the exact cost when supplied with an appropriate partition.

`OrderedWorkloadRank.lean` implements the bijection `Chain.colex`. For zero-based i the rank is

    Σ_i choose(b[i] + i, i + 1).

For m earlier entries, the block with last boundary t starts at choose(t + m, m + 1). Pascal's identity gives the width choose(t + m, m). The inverse picks the greatest feasible t by bounded search, subtracts that start and recursively decodes the earlier entries with bound t. `rank_lt`, `rank_injective` and `rank_unrank` prove the complete range and both inverse laws. This includes zero rows and zero queries.

## Arbitrary unary predicates constant on ordered bands

`OrderedWorkloadRuns.lean` introduces `Runs.Workload`. The private value maps monotonically and surjectively to one of r ordered bands. The actual predicate vector factors through that map. Let S be the list of the r signatures in band order. The signatures may repeat anywhere. The full model permits arbitrary columns satisfying the order, including columns with repeated values. A prior restriction can be imposed by selecting a restricted ordered domain and proving these hypotheses on it.

`Runs.Workload.same_iff_word` uses **injective public keys**. Two snapshots agree on all query lists exactly when their row-by-row truth-vector words agree. Each signature bit can be recovered by membership of its key in a singleton query answer. `Runs.Workload.word_iff` characterizes the attainable words w by

    length(w) = n   and   compress(w) is a subsequence of S.

Here compress retains one letter per maximal constant run. In particular an A, B, A sequence keeps both occurrences of A. The proof in `Runs.image_iff` first handles monotone sampling with replacement. A strictly increasing witness for the compressed word expands by repeating its chosen indices. Full band reachability then lifts those indices to actual sorted values.

### Counting and lower bound

For t positive let D(S,t) count **distinct words** of length t that are subsequences of S with unequal neighbors. Multiple embeddings contribute once. `OrderedWorkloadRunsCount.lean` uses a finite set of words, with `Runs.shapes` removing duplicates. For n positive, `Runs.reachable_card` proves

    imageCount(S,n) = Σ_{t=1}^r D(S,t) choose(n − 1, t − 1).

There is one empty word for n = 0. For a fixed reduced word of length t, deleting the first output position either shortens its first run or removes that run. The two cases are disjoint. The recurrence and base cases prove `Runs.fiber_card`. Grouping by the reduced word and then by its length yields the sum. `Runs.Workload.represents_iff` and `fixed_bits_iff` give the exact arbitrary-state and binary capacities with this count.

### Canonical embedding and dynamic program

`OrderedWorkloadRunsGreedy.lean` defines `Pick` by taking or skipping a position while advancing the absolute index. Its selected positions are strictly increasing. `greedy_iff` verifies the left-to-right scan. `unique_earliest` proves uniqueness of the **coordinatewise least** witness. Other embeddings can exist.

`OrderedWorkloadRunsDP.lean` verifies the counting identities used by the backward sweep in `ReducedWords`. Let T(s,k) count reduced subsequences of suffix s of length k, including the empty word at k = 0. Let R(a,s,k) exclude words starting with a. Let H(a,s,k) be zero if a is absent from s, otherwise R(a,z,k) where z is the suffix strictly after the first a in s. For every k ≥ 0,

    T(s,k+1)     = R(a,s,k+1) + H(a,s,k)
    T(a :: s,k+1) = R(a,s,k+1) + R(a,s,k).

`start_later` justifies using the first matching position. `after_step` proves that subtracting the shadow count cannot underflow. `after_sub` and `total_step` give the row update and the new totals. `pool_zero`, `row_zero` and `pool_nil` cover initialization. `pool_D` identifies positive-length totals with D. `pool_compress` proves that coalescing adjacent equal signatures in the pattern preserves every reduced-word set.

### Executable bijections

- `OrderedWorkloadRunsCodec.lean` proves `Runs.blockCodec` for reduced words of a specified length. The forbidden set contains the preceding symbol and the earlier candidates skipped at this step. A matched candidate resets the set to its own singleton. `split_allowed` and `split_size` justify the disjoint blocks. Rank adds whole skipped blocks, and unrank subtracts them in first-occurrence order.
- `OrderedWorkloadRunsEnds.lean` proves `Runs.Expansion.colex` for a fixed nonempty reduced word. Internal cuts p[i] are zero-based last positions of nonfinal runs, equivalently cumulative exclusive ends minus one. They are strictly increasing and below n − 1. Subtracting i yields a weak chain. `rank_formula` gives the sum of choose(p[i], i + 1). `restore_ends` proves exact restoration from the reduced word and cuts.
- `OrderedWorkloadRunsRank.lean` combines the two codes. For t runs, the global rank is the total size of shorter blocks plus the reduced-word rank times choose(n − 1, t − 1), plus the internal-cut rank. `offset_total` justifies stopping at min(n,r). `packing` verifies the greatest feasible block start and quotient/remainder split. `Runs.codec` is an executable bijection between attainable words and the contiguous range `Fin (imageCount S n)`. `reachable_compress` permits pattern coalescing. `Runs.Workload.encode_onto`, `same_iff_encode` and `read_encode` connect this code to actual filtering and projection of public keys.

## Verification boundary

Lean checks the mathematical algorithms and the stated equivalences. The executable Lean definitions prioritize transparency. For instance `row` uses a finite set of subsequences and the combination inverse uses bounded greatest search. The recurrence proves valid replacement of row sizes by backward counts. Neither memoization, binary search, Python execution, byte layout, Arrow scalar comparison, floating-point cell generation, runtime complexity nor end-to-end storage performance is certified by these declarations. A concrete backend must establish the band and factorization laws, key alignment and order on its actual input. The proofs give no compression guarantee for unmodeled metadata.

A separate comparison with the development copy of `scripts/state_codes.py` checked the indexing conventions. With S = [0,1,0,2,1] and n = 5, both implementations returned 76 states. The words [0,0,1,1,0] and [1,0,2,2,1] gave ranks 27 and 72 and decoded exactly. With n = 7 and m = 4, nested rank 239 decoded to [3,3,4,7] in both. These examples check interoperability only.

The three terminal imports `OrderedWorkload`, `OrderedWorkloadRunsGreedy` and `OrderedWorkloadRunsRank` include all ten modules. They were individually elaborated with Lean 4.19.0. The included axiom reports list only subsets of `propext`, `Classical.choice` and `Quot.sound`.
