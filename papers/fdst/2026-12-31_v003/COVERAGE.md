# FDST proof coverage · v003

The numbers below refer to the December 31 preprints. The [offline atlas](proof-map.html) follows the same statement groups. A named entry links to its declaration, including the exact hypotheses. [proofs.json](proofs.json) records the corresponding source hashes, import closure, lines and expected axiom reports.

- **Formal** means the mathematical conclusion in the stated model has a checked Lean counterpart. Paper proofs may use a different route.
- **Model** identifies a related formal result or a specialization. The last column says exactly which additional argument is given in prose.
- **Paper** marks a mathematical argument outside the selected Lean statements.

The three papers share a verification entry point. Their formal dependencies are mathematical modules and Mathlib. The 39 entry points are selected declarations, not a count of independent results.

## F1 · The Cost of Changing a Query

| Paper statement | Scope | Lean evidence | Interpretation |
|---|---|---|---|
| Proposition 1 | Model | [`necessary`](../../../lean/Core.lean#L19), [`sufficient`](../../../lean/Core.lean#L35) | The basic state factorization. Maximality follows by the induction given in the paper. |
| Equation 1 | Model | [`fixed_bits_iff`](../../../research/relative-growth/RelativeOrdinal.lean#L168) | Formal specialization to old and target residuals in a bounded count domain. The general finite-fibre counting argument is in the text. |
| Proposition 2 | Formal | [`ordinal_exact`](../../../research/relative-growth/RelativeOrdinal.lean#L95), [`ordinal_bound`](../../../research/relative-growth/RelativeOrdinal.lean#L115), [`update`](../../../research/relative-growth/RelativeOrdinal.lean#L144), [`exact`](../../../research/relative-growth/RelativeOrdinal.lean#L153) | A single injection within each old class over all cutoffs. The construction uses classical choice. |
| Theorem 3 | Formal | [`lower`](../../../research/relative-growth/RelativeLower.lean#L117), [`upper`](../../../research/relative-growth/RelativeUpper.lean#L129), [`relative_growth`](../../../research/relative-growth/RelativeGrowth.lean#L12) | Two-sided polynomial bounds for the maximum conditional class count. Bit width follows by taking logs and rounding. |
| Lemma 4 | Paper | — | The rounded straight-segment proof is on paper. The checked upper bound uses its own argument. |
| Section 5 | Formal | [`bounded_iff`](../../../research/relative-growth/RelativeGrowth.lean#L33), [`free_iff`](../../../research/relative-growth/RelativeGrowth.lean#L43), [`through`](../../../research/relative-growth/RelativeGrowth.lean#L61), [`triangle`](../../../research/relative-growth/RelativeGrowth.lean#L76) | Bounded cost, zero cost and composition. |
| Sections 5.1 and 6 | Paper | — | Presburger search and termination, undecidability for arbitrary total programs, and exact example counts are mathematical arguments. The optional program is an independent implementation. |
| Section 1 | Model | [`same_hidden`](../../../research/relative-growth/RelativeExample.lean#L46), [`zero_unshifted`](../../../research/relative-growth/RelativeExample.lean#L49), [`relative_one`](../../../research/relative-growth/RelativeExample.lean#L92) | The formal gate returns zero after closing. An appended arrival distinguishes an open zero from a closed state. The paper uses a distinct closed symbol and proves the exact count for N at least two. |

## F2 · Semantic Rank Compilation

| Paper statement | Scope | Lean evidence | Interpretation |
|---|---|---|---|
| Theorem 1 | Formal | [`uniform_criterion`](../../../advanced/OnlineCriterion.lean#L153), [`online_iff`](../../../advanced/OnlineCriterion.lean#L161), [`preserves_every_map`](../../../advanced/SemanticTable.lean#L157), [`width_iff_completion`](../../../advanced/SemanticTable.lean#L202) | All rational increment maps, including redundant rows, on actual words. See Section 3.3 for the change of presentation. |
| Lemma 3 | Model | [`policy_exists`](../../../advanced/FiniteLabels.lean#L111), [`label_update`](../../../advanced/FiniteLabels.lean#L25) | Uniform finite labels and update. The determinant and path argument in the paper is an alternative proof. |
| Section 3.3 | Paper | — | Proof that using a basis instead of a padded kernel map preserves the two ranks and each row-span test. No Lean claim for the separate row bound. |
| Theorem 2 | Formal | [`all_length_lower`](../../../advanced/AdaptiveTransfer.lean#L158), [`adaptive_compiler`](../../../advanced/AdaptiveTransfer.lean#L165), [`fixed_lower`](../../../advanced/FixedTransfer.lean#L46), [`fixed_attained`](../../../advanced/FixedTransfer.lean#L58) | All-length reachable-state bounds for the original function via the formal table. |
| Sections 4 and 5 | Model | [`intrinsic_degree`](../../../advanced/Distinguished.lean#L164), [`affine_realization`](../../../advanced/AffineRegisters.lean#L153) | Intrinsic degree and affine realization. The arithmetic update count in the paper assumes precomputed transforms. |
| Section 5.1 | Formal | [`separation`](../../../advanced/Priority.lean#L258) | For every positive number of priority levels the exponents are one and the number of levels. |
| Section 6 | Paper | — | The Presburger witness-oracle bound excludes the time spent inside each call and does not solve general rational minimum completion. |

## F3 · The Price of Reading Before the Address

| Paper statement | Scope | Lean evidence | Interpretation |
|---|---|---|---|
| Theorem 1 | Paper | — | The fixed-layout minimax converse and greedy covering rate are given on paper. |
| Lemma 2 | Model | [`lift_block`](../../../research/physical-access/lean/Slice.lean#L55), [`block_lower`](../../../research/physical-access/lean/Slice.lean#L166), [`schedule_lower`](../../../research/physical-access/lean/Slice.lean#L99) | Specialized slicing bounds for the hard family. The general minimax-distribution statement is on paper. |
| Theorem 3 | Formal | [`upper`](../../../research/physical-access/lean/Protocol83.lean#L41), [`lower`](../../../research/physical-access/lean/Protocol83.lean#L152), [`uniform_law`](../../../research/physical-access/lean/Law83.lean#L44) | Uniform relative error over K at least one. N and b both grow, with fixed rho strictly between zero and one. |
| Theorem 4 | Formal | [`tradeoff`](../../../research/physical-access/lean/Budget83.lean#L164), [`feasible_iff`](../../../research/physical-access/lean/Prefix83.lean#L112), [`minimum_bits`](../../../research/physical-access/lean/Prefix83.lean#L128) | Page budget between K and 2K, full product inputs, only the local address as header, b at most w and 2 K 2^d strictly below 2^b. |
| Section 7 | Paper | — | The byte values and packed layout illustrate the finite theorem. Word-operation costs are outside the bit-count proof. |

## Scope of the replay

The F1 and F2 arguments apply to total readouts on insertion counts over finite alphabets, with arbitrary continuation length. Their upper bounds use one state machine that must work at all lengths. The F3 statements use the installed-state protocols specified in that paper. No F3 bound is inferred from a rank bound for a count query.

The check in [replay.py](replay.py) builds a fresh import closure and checks selected transitive axiom reports. It covers 22, 18 and 18 source modules respectively, with 44 distinct modules across the three papers. The historical 259-module audit and the independent 25-module F3 audit have their own roots. They overlap the selection. Their counts should not be added to it.

See [the reader guide](README.md) for build instructions.
