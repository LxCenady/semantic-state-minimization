# Lean coverage of Memory Bounds for Future Queries on Data Streams

[Manuscript v001](../papers/2026-12-28_v001_paper.pdf) · [Reproduction](RUN.md) · [Unified Lean root](generated/ProofTree.lean) · [Build log](generated/unified-build.log)

**Partial formalization.** The most extensive checks cover closed covers, the two certificate identities, projected writes and partial rational tables. The two-scale substring theorem, the other recurrences, the general future-test theorem and the effective reductions still have open obligations. A successful build establishes the Lean statements below. Matching those statements to the paper requires a separate reading of the definitions and quantifiers.

## Claim by claim

“Checked” refers to the specified mathematical result, allowing the explicit conventions below. “Part” identifies a proved ingredient. “Open” means this tree supplies no paper-level proof of that result. Finite examples and numerical experiments are listed only as diagnostics.

| v001 statement | Status and Lean entry points | Scope and remaining work |
|---|---|---|
| Lemma 1, closed covers | **Checked** · [lemma1_closed_covers](../independent/ClosedCovers.lean), [continuation and common_answer](../independent/Continuations.lean) | Both directions preserve the label budget. Initial conditions, legal transitions, public phases, read-only indices and set-valued acceptable answers are explicit. A reachable read class must have a common answer. |
| Theorem 2, two memory scales | **Part** · [Past.cutoff](../lean/Past.lean), [residue and endpoint identities](../independent/Residues.lean), Lemma 4 below | Missing the overlapping histogram and cost model together, cut averaging with uniform widths, histograms preserved by the packing construction, the span inclusion and full rank algorithm with bit complexity. The distinct ranges for positive and zero cycle rank and the stronger lower-bound update oracle remain open. |
| Example 3, five rewards | **Open** · [finite checks](../checks/sideinfo_check.py) | Need the ten-state machine, its exact reward interpretation and its rank sequence for every window length. |
| Lemma 4, certificates | **Checked** · [normalize and certificate_space](../advanced/Certificates.lean), [bounded_iff_annihilates](../advanced/VectorDefect.lean) | For the paper's finite strongly connected automaton, take the past depth to be K−1. The second identity uses the span of closed directed walk rewards. See the conventions below. |
| Proposition 5, exposed actions | **Part** · [Separation](../lean/Separation.lean) | Local score separation does not supply the circulation quotient, exposure argument, overflow control or the common suffix with unchanged side information. Returning any winner, all winners and the value are separate obligations. |
| Theorem 6, row memory | **Part** · [endpoint_reconstruction](../independent/Residues.lean) | Missing segmentation semantics, tail ranks, uniform cut errors, independent witnesses, incomplete rows, K=0 savings and the output-specific bounds. |
| Theorem 7, projected writes | **Checked** · [grid, projection, optimal](../advanced/Projected.lean), [adjacent and bit_rate](../advanced/Scales.lean) | Exact deterministic state count at the stated scales and a uniform additive bound for the logarithm of the least state count. The lower bound allows a clock and arbitrary history encodings. The upper bound is an online fold. |
| Theorem 8, exact joint count | **Open** · [finite checks](../checks/async_check.py) | The interval hull, maximizing depth, finite separating alphabet, arbitrary joint encoders and matching online quantizer remain open. |
| Theorem 9, addressed common decay | **Open** · [finite checks](../checks/gated_check.py) | Need the sorted invariant, digit covers, packing, counting recurrence and the stated condition on the decay. |
| Proposition 10, snapshot versus online | **Open** | Need the reachable region, tight snapshot cover, online obstruction by the line-count inequality and strict asymptotic gap. Theorem 7 proves equality only for its particular model and scales. |
| Theorem 11, finite future tests | **Open** · [finite checks](../checks/observable_check.py) | Missing phase-indexed span closure, denominator control, oscillation and rounding estimates, nets, and the polytope and Jacobian arguments. |
| Theorem 12, two costs on one table | **Checked** · [optimal and unrestricted_growth](../advanced/Adaptive.lean), [fixed_growth, valid_rank and best_fixed](../advanced/Growth.lean), [all_fixed_lower](../advanced/Example13.lean) | The proofs give finite inequalities for every N. The fixed choice of matrix and finite control must work at every length. The unrestricted lower bound allows a new implementation at each horizon. |
| Example 13, rank separation | **Checked** · [separation](../advanced/Example13.lean) | The actual rational table has q=1, least completion rank 2 and displayed filling of rank 2. Theorem 12 gives the two state exponents. Converting state counts to rounded bits is elementary arithmetic outside this example's formal statement. |
| Proposition 14, effective equivalence | **Part** · [streaming_three_counters_iff_rational_root](../advanced/StreamingBridge.lean), [entry enumeration](../advanced/FixedMatrix.lean), [polynomial semantics](../advanced/RankThreePolynomial.lean) | For each table the specified polynomial has a rational root iff an all-length three-counter machine exists. The effective encoding, computability proof and forward Shitov construction with its prescribed identity block remain open. |
| Corollary 15, undecidability | **Open** | Requires effective reductions, a decision model and an external arithmetic theorem. The project imports no such theorem or extra axiom. |

## Where the quantifiers matter

### A private label and a public observation

In Lemma 1 the type of histories may retain the whole initial condition and legal word. No assumption of a unique label for a merged history is needed. A read cannot mutate the label. Only the decoder gets the index. The optional output allows a missing answer on an empty read class. On every admitted query the proof produces an actual acceptable answer.

A common continuation requires legal updates and matching public phases at every step. The final phase, index and query must also agree. The three two-element sets in §2 have pairwise overlap but empty common intersection, checked by `pairwise_insufficient`. If an updater is explicitly granted an index, it must enter the public phase. This extra input is not implicit in the read-only cover result.

### From an automaton to a certificate

The edge index is a pair in `Past.Block` and a letter. The two linear combinations in `certificate_space` share this index. Their columns are the transposes of the paper's rows B and Y. A maximum gap between two related potentials propagates along every letter. Strong connectivity lets the first endpoint reach a minimum, forcing the gap to vanish. This argument works without assuming that the ordered-pair graph is strongly connected. The normalization map is injective and hence surjective in finite dimension.

`bounded_iff_annihilates` takes integer vector rewards and an arbitrary rational row. It clears denominators, bounds the finite edge alphabet, invokes the [integer scalar result](../independent/CycleDefect.lean), and returns a bound uniform over both words. Here a cycle may revisit vertices. If cycles are defined to be simple, the equality of the two spans additionally needs the usual closed-walk decomposition. The graph algorithm and its running time are separate claims.

### Lower bounds and actual online updates

In Theorem 7 lists store the newest input first. Prepending is an update. The encoder uses `foldr` and a zero-padded length-L vector. `grid` takes distinct projected digits and `projection` transports the original linear recurrence through the read map. Surjectivity supplies a realizing raw symbol for every projected digit. A single finite repetition count separates the whole family of equal-length histories. In the 64-cell example, `actual_cells` identifies the one-hot dynamics and grouped reads, `grouped64` counts the states, and `bit_counts` checks the numerical thresholds. For $0<2ε<r$, where $r$ denotes the decay, `bit_rate` bounds the absolute difference between $\log_2 M$ and $a\log_2(1/ε)$ by $\log_2 |D|+a$, with $a=\log |D|/\log(1/r)$. Rounding up costs less than one further bit.

In Theorem 12 every word is legal. There is no free length or support input. Each blank makes a row infeasible as soon as its column occurs. Zero scores and infeasible rows have different answers. The entire profile is itself an exact online state, since a surviving score is incremented and an infeasible row stays infeasible. This gives exact optimality through each N before any growth estimate. The padded block rank is bounded below by each fully specified rectangle and attained by one such rectangle, including empty supports.

For an exponent $t$, the bounds take the form

$$
(N+1)^t \le (t+1)^t R(N),\qquad R(N) \le C(N+1)^t .
$$

Here $R(N)$ counts distinct states over **all words of length at most N**, including the empty word. For unrestricted updates, $t=q(P)$ and $R$ counts profiles. For a fixed rational matrix, $t$ is its actual rank and $R$ counts counter values together with finite labels. The constant is chosen before N. Independent columns give real words within the length budget. A factorization and integer intervals give the upper bound.

The [word bridge](../advanced/StreamingBridge.lean) uses a canonical word only for necessity. For sufficiency it constructs a finite support mask, a deterministic update and a decoder. `history_iff_online` shows that allowing the control label to be any function of history yields the same existence criterion. `valid_rank` prevents redundant rows from changing the exponent. The single all-length matrix and label alphabet are essential. `bounded_no_counters` builds a different finite controller for each horizon, storing the whole bounded word. `no_uniform_zero` rules out a common zero-counter implementation for Example 13.

### External premises

The manuscript cites Shitov, *How hard is the tensor rank?*, Theorem 7, Lemma 11 and Corollary 12, for the forward construction. It cites OpenAI and Bhargava–Burungale for the arithmetic premise about rational zeros. These references are recorded as external dependencies only. Neither a source citation nor a mathematical definition of a polynomial constitutes a formal proof of an effective reduction. No undecidability result is certified by this build.
