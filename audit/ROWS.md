# Theorem 6, the full row profile

The terminal import `RowsScale` proves the **full profile** case for every finite alphabet and finite menu of unit-cost dictionaries with a fixed token-length bound. The names below are in `SSM.Rows`. For fixed menu d, let g be its vector of optimal token savings, η its endpoint difference, and ρ(K) the rational dimension of the span of η(w) for lengths greater than K.

For every N,K ≥ 0, define R = 1 + N/(K+1) using real division. There is a deterministic online controller with at most C₁ R^ρ(K) private configurations. Every exact encoder with a finite state alphabet S satisfies R^ρ(K) ≤ C₂ card(S). The constants are independent of N,K. The lower bound permits a history encoder and a decoder that also knows the length. It does not rely on a fixed placement of separators.

## Model

- `RowsData` uses chronological lists of `Option A`. Each letter and separator costs one. The free table sums `Exposed.hist` over rows, including the unfinished one and allowing empty rows. It omits all crossing occurrences. `serialized_cost`, `rows_serialize` and `pooled_serialize` include the trailing separator of constructed inputs. The scalar `pooled_error` and `pooled_read` extend the window estimates from [WINDOWS.md](WINDOWS.md).
- `RowsDictionary` writes L for maximum token length **minus one**. Every singleton is legal and all legal tokens have lengths in [1,L+1]. `parse_tokens` equates the inductive parses with token lists that concatenate to the row, with saving equal to row length minus token count. `optimal` and `defect` prove maximal saving and a cut error of at most L.
- `RowsIncrement` proves that the last token maximizes the increment. A candidate consisting of t followed by the new letter contributes the positive part of length(t) minus the loss from deleting the previous length(t) letters. Singletons guarantee the zero option. `RowsController` retains at most L suffix symbols and the score losses from removing each possible suffix of length at most L. These losses are bounded by 2L. The single-step increment is bounded by L via `Dictionary.inc_bound`. The proof that this finite summary determines its successor and increment gives a transition on reachable summaries. The choice of a representative for a summary is nonconstructive.

## Rank and independent directions

`RowsTail` proves that the difference between a pooled profile and its truncated endpoint sum lies in the tail space. In particular, profiles with identical free tables differ only in this space. For w = a v b the two row lists [a v b, v] and [a v, v b] have equal free tables when K < length(w). Each serialization costs exactly twice length(w), and the score difference is η(w).

`RowsRank` handles a finite rational column representation. Prepending each letter applies a linear map. The sum of these image spaces raises the minimum represented word length by one. The empty-word closure is generated within the ambient dimension q. `stable` bounds tail iteration by q and `tail_short` proves that lengths from K+1 through K+1+q suffice. This last theorem concerns the **span**, not a claim that every individual long word has an identical short output.

`RowsInteraction` instantiates this representation from the dictionaries. A second state ignores the first letter, and the difference of the final increments is η. The column machine is the disjoint union of the separate states. `Menu.rank` and `Menu.short` allow an arbitrary fixed linear projection, including reference differences. No time-complexity bound for implementing rational closure is claimed.

## Matching bounds

1. `RowsBasis.separating` (declaration `SSM.Rows.separating`) obtains exactly ρ coordinates separating the tail space. `independent_short` extracts ρ independent endpoint differences within the length bound. A nonzero interaction of savings must have length at least two, even for K = 0.
2. `RowsGrid` takes m copies per independent pair and varies how many use its left alternative. Every resulting input has the same length and table. Linear independence yields (m+1)^ρ distinct output vectors. `Pairs.lower` applies to all exact decoders with these free inputs.
3. `RowsOnline.Program.upper` is an actual fold over the stream. It retains all finite increment controls and one residue per selected coordinate. It resets controls on separators and never reads the table during updates. For positive K, the center is the exact weighted table numerator. At K = 0 the center is zero and the full bounded score is decoded. Existence of a decoder for the entire vector follows by constancy on reachable state/table pairs. This is a state bound with free readout workspace, not an efficient implementation claim.
4. `RowsProfile` specializes to the exact vector of dictionary savings embedded in rational coordinates. Its bounds use scale = 1 + floor(N/(K+1)). For b menu entries and q disjoint-union states, `RowsScale` converts to the real R above. Explicit constants are C₁ = card(Control) times (4(L+1))^b and C₂ = (4(b+1)(q+1))^b. `Menu.profile_upper`, `Menu.real_upper` and `Menu.real_lower` are the principal entry points.

## Other requested outputs and conversion to minimum token counts

`RowsOutputFinal` supplies the separate transfer for the other three objectives. `Menu.row_outputs` covers the maximum, any maximizing dictionary and the full winner set. It restricts coordinates to maximal dictionaries for the value and uses differences from a maximal reference for choices and ties. In these three lower bounds the private state respects the `Online` property. This includes ordinary deterministic folds and transitions supplied with the current length and pooled table. The lower bound for the entire profile works without this assumption.

`RowsTokens` and `RowsTokensBounds` add the following interfaces.

- `Dictionary.segments_iff` uses actual lists of legal tokens concatenating to a row. `least_tokens` proves attainment and minimality of the token count. `least_batch` proves the sum of row minima is the minimum total cost over independent segmentations, including empty rows. No dynamic programming recurrence is used as the definition of the optimum.
- `Menu.cost_identity` gives savings plus minimum cost equal to the number of letters for each dictionary. `wins_iff_cheapest` and `winners_iff_minimizers` preserve all ties. These identities hold even with no free counts.
- For K ≥ 1, `textLength_pooled` recovers the letter count by summing all pooled unigram entries. Separators count toward the horizon but do not contribute to this sum. `minimum_of_value` and `value_of_minimum` convert the numerical readouts using only this public quantity.
- `Menu.token_profile_upper` and `token_profile_lower` give both bounds for the vector of natural-number token counts. `Menu.token_outputs` gives both bounds for the minimum token count, any minimizing dictionary, and all minimizing dictionaries. Only the readout changes. State spaces, transitions, tail ranks, constants and online assumptions carry over from the respective savings results.

At K = 0 the numerical value in the manuscript means savings. These modules make no claim that the minimum numerical token cost is recoverable from savings and an empty histogram. The specific finite table for 299 dictionaries is outside the symbolic proofs. The modules listed here were elaborated with Lean 4.19.0. Axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`.
