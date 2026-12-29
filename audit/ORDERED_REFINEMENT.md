# Exact conditional cost of inserting thresholds

The modules under `SSM.OrderedRefinement` condition on one fixed, already known vector of old prefix lengths. They quantify over all sorted columns compatible with that vector.

## Model and theorem

Fix n public key positions, g segments and old anchors

    0 = b[0] ≤ b[1] ≤ … ≤ b[g] = n.

In segment j there are m[j] inserted cuts before its right anchor. Let n[j] = b[j+1] − b[j]. A query names **only an inserted cut** and returns the ordered list of keys whose values pass it. The old vector, cell order and key list are available to the decoder. No other data-dependent information is supplied. There are no writes to the snapshot. The encoder can inspect the original column. The result does not derive additional answers from the old vector alone.

`Plan.conditional_states` proves the exact criterion for a finite extra label alphabet S,

    a label in S suffices  iff  card(S) ≥ ∏_j choose(n[j] + m[j], m[j]).

`Plan.fixed_bits_iff` gives the minimum fixed width as the ceiling of the base-two logarithm of this product, with a single rounding for the whole label. Empty segments and zero inserted cuts contribute factors of one. With no segments the endpoint laws force n = 0 and the empty product is one.

## Proof and algorithms

1. In `OrderedRefinement.lean`, `Plan.Cell` has a global lexicographic order on pairs (segment, slot). Its final slot in each segment is the old right anchor. The final anchor overall is the all-rows sentinel. `Plan.Extension` requires only global monotonicity and exact equality at the old anchors. `lower` and `upper` derive the local bounds. `decomposition` subtracts each left anchor to produce the dependent product of weak chains of lengths m[j] and bounds n[j]. The inverse adds the left anchors and restores each right anchor. Global monotonicity across segments follows from the order of the old answers.
2. In `OrderedRefinementRank.lean`, each piece uses `OrderedWorkload.Chain.colex`. The mixed-radix equivalence `mixed` packs the first digit as the most significant one. `mixed_step` proves that its contribution is its value times the product of all later radices. The inverse uses quotient and remainder by the suffix product. `Plan.codec`, `rank_formula` and `decode_formula` expose both executable directions on extensions.
3. In `OrderedRefinementCells.lean`, `Plan.Input` is an actual sorted column of cell labels with the prescribed old counts. `Plan.cells` proves a bijection to global extensions. Row i is assigned the first cell whose boundary strictly exceeds i. Existence follows from the final sentinel, monotonicity from the nested candidate sets, and `assign_le` proves exact membership at every cut. `inputCodec` composes this bijection with the integer code.
4. In `OrderedRefinementRead.lean`, `answer` filters the original rows and projects their public keys. `read_encode` proves exact recovery by taking a prefix, and `answer_mem` identifies a row by its key under injectivity. `same_iff` quantifies over all finite sequences of inserted reads. Singleton reads recover every inserted length. The old lengths are fixed, so any two different compatible cell columns must be distinguished. The lower bound therefore applies even when the decoder sees the entire future sequence. It needs no obligation to serve the old cuts. List length preserves the lower bound even if key labels repeat with multiplicity.
5. In `OrderedRefinementValues.lean`, `Plan.Model` connects an arbitrary linearly ordered domain to the cell model. It requires a monotone surjective classifier and exact agreement between the Boolean comparison and the cell order at every cut. `Model.Raw` fixes old counts computed using the original comparisons. `abstract_onto` chooses representatives to realize every compatible cell column. This proves `Model.represents_iff` and `Model.fixed_bits_iff` even for encoders that see more than cell labels. `Model.read_encode` checks raw-value filtering against the integer decoder.

## Limits and checks

A concrete use must certify the common cell order, actual comparison laws and nonempty cells. Duplicate or impossible cuts need to be coalesced or removed before using the product as an exact lower bound. Specific physical values need not be reconstructible. The cost is conditional on one old answer, with no charge for retained information or plan metadata. It is neither a bound for arbitrary updates nor a statement about prefix codes, distributional average length, independent rounding per segment or variable-length framing.

A Lean execution check used anchors [0,2,2,5] and added counts [2,1,1]. It gave 24 labels. Label 13 decoded into relative boundaries [[0,2],[0],[1]] and re-encoded to 13. The general proofs use no finite test bound. The terminal import `OrderedRefinementValues` includes all five modules in the order above. They elaborate with Lean 4.19.0 and the axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`.
