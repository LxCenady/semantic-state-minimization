# Row memory, decision outputs of Theorem 6

The entry point is `SSM.Rows.Menu.row_outputs` in `RowsOutputFinal.lean`.
It treats maximum savings, one arbitrary maximizing dictionary and the
entire set of maximizing indices. `Menu.projected_rank` instantiates the
finite disjoint-union rank formula for each projection. The full-profile
case is the separate result in `RowsProfile.lean` and `RowsScale.lean`.

## Statement and scope

For each finite nonempty indexed menu of dictionaries over a finite alphabet,
the bound holds at **every** pair of natural numbers N and K. The Lean
parameter L bounds the extra length beyond one symbol, so the paper's
token cap is L+1. Singletons are always legal. Duplicate indices and
dictionaries with no extra tokens are allowed. All claims use optimal
token savings, including the empty index K=0.

`Menu.Bounds` gives positive real constants U and D independent of N and
K. Put R = (1 + N/(K+1)) raised to the projected tail rank. A finite
state type of cardinality at most U R has a fixed initialization and a
symbol/separator update without table access. Its decoder sees the pooled
table. Every correct online state representation with arbitrary decoder
satisfies R ≤ D times its cardinality. The lower bound grants the decoder
and each update both length and current pooled table. `Rows.Online`
expresses the necessary congruence for deterministic updates, proved for
both explicit table-aided updates and ordinary folds. Correctness is at
every stopping time through N, with empty and unfinished rows counted.

## Proof connections

* `RowsOutputSystem` restricts the actual joint incremental controller
  to reachable states. A separator resets it. Its total weights coincide
  with the row savings on every stream. Serialized batches form rooted
  loops.
* `RowsOutputMaximal` proves that a missing token causes strict loss
  on that one-token row and that inclusion preserves savings. Hence
  inclusion-maximal indices are exactly exposed actions. The reverse
  direction uses one witness per inequivalent rival.
* `RowsOutputProgram` realizes maximal scores or differences from any
  fixed maximal reference. Exact integer sums agree with the rational
  projection defining the tail rank. `RowsOutputTasks` transfers the
  finite control and separation proofs of Proposition 5. Nonmaximal
  ties remain visible to the decoder. For a single choice the legal
  answer can vary with the history.
* `RowsOutputUpper` combines the projected residue program and the
  finite control. `RowsOutputBoundary` proves that equal pooled tables
  at serialized boundaries stay equal after every common suffix.
  No counts across separators are supplied. `RowsOutputGrid` doubles
  each equal-table history and charges for both copies and a common
  distinguishing suffix. `RowsOutputScale` absorbs the linear overhead
  uniformly, including small budgets and rank zero.

This argument uses a closed-loop separation construction in place of
the signed basis coefficients of the paper. All grid words and suffixes
are actual streams. The rank result is a mathematical finite-span formula,
independent of numerical tests. These files do not certify the reported
299-dictionary benchmark.

All nine modules were checked locally with Lean 4.19.0. A separate audit
of their 75 named declarations, including 46 theorems, found only
`propext`, `Classical.choice` and `Quot.sound` among the axioms used.
