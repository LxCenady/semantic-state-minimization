# Statement and evidence index · F4–F6 v001

[Preprints and replay instructions](README.md) · [Source checksums](SHA256SUMS)

**Lean** means a corresponding formal statement is proved under its displayed hypotheses. This label does not certify the typeset argument or the Python implementation. **Paper** marks an argument given in the PDF. **Enumeration** checks finite inputs. The proof scripts are independent of the example outputs.

## F4 · The Cost of a Cut Revealed After Encoding

| Paper statement | Evidence and scope |
|---|---|
| Theorem 1, one arbitrary cut | **Lean** · [Codes, optimal characterization and sharp_operational](../../../research/rank-communication/lean/E84Communication.lean) · [sharp_limit](../../../research/rank-communication/lean/E84Sharp.lean). The budget is any sequence of nonnegative integers satisfying both limiting conditions. |
| Constant and enclosure | **Lean** · [definition](../../../research/rank-communication/lean/E84Kappa.lean) · [quadrature](../../../research/rank-communication/lean/E84Quadrature.lean) · [kappa_precise](../../../research/rank-communication/lean/E84Precision.lean). The generator is checked for reproducibility. The kernel verifies the certificate. |
| Proposition 2 and the five-item comparison | **Lean** · [codes_iff](../../../research/rank-communication/lean/E84Communication.lean) · [Color.minimax and Color.relative](../../../research/rank-communication/lean/E84ColorOpt.lean) · [Glue.silent and Glue.five](../../../research/rank-communication/lean/E84Glue.lean). The ratio uses integer bits per item and one common rank-to-label map. **Enumeration** · [five.py](../../../research/rank-communication/five.py). |
| Lemma 3, block converse | **Lean** · [finite_converse](../../../research/rank-communication/lean/E84Finite.lean) · [asymptotic_converse](../../../research/rank-communication/lean/E84LowerLimit.lean). The text uses conditional densities. Lean uses a finite log-loss argument for the same bound. |
| Lemma 4, covering and the infimum | **Lean** · [offset law](../../../research/rank-communication/lean/E84Shape.lean) · [prefix bound](../../../research/rank-communication/lean/E84Prefix.lean) · [Shape.achievable](../../../research/rank-communication/lean/E84Achieve.lean) · [variational](../../../research/rank-communication/lean/E84Value.lean). Existence allows an unrestricted public table. |
| Proposition 5, sparse chain density | **Lean** · [finite bound](../../../research/rank-communication/lean/E84Density.lean) · [family supremum](../../../research/rank-communication/lean/E84Families.lean) · [band_lower](../../../research/rank-communication/lean/E84BandLimit.lean) · [Sparse.remainder](../../../research/rank-communication/lean/E84Strict.lean). The external chain-density paper is background. |
| Section 6, interval compiler | **Paper and enumeration** · the product-of-factorials recurrence and implementation are checked against exhaustive partitions on small inputs. Related Lean results cover [interval costs](../../../research/rank-communication/lean/E84Intervals.lean) and [path certificates](../../../research/rank-communication/lean/E84Bellman.lean). No claim that the Python implementation is formally verified. |

An ordered ranking, a set of selected names and a sequence of refinements are distinct outputs. The $0.6298$ limit is a one-query communication result.

## F5 · When One World Needs Several State Names

| Paper statement | Evidence and scope |
|---|---|
| Theorem 1 and world refinement | **Lean** · [FDRelation.cover_iff, fixed_iff, project_iff and lift](../../../research/state-machines/Cover.lean). Every world is installable. The encoder sees the current pair. |
| Equation (2), installation before future actions | **Lean** · [migration_iff and no_reply](../../../research/state-machines/Migration.lean) give feasibility at a prescribed message count. **Paper** · minimizing over feasible counts and rounding gives the bit formula. |
| Theorem 2 | **Lean** for $q=L=2$ and all $h=n+1$ · [lower bounds](../../../research/state-machines/Split.lean) · [matching constructions and Split.gap](../../../research/state-machines/Upper.lean). **Paper** for arbitrary integers $q\ge2,L,h\ge1$, pairwise distinguishability and the migration table. [Parameter checks](../../../research/state-machines/evidence/covers.json) cover selected finite sizes. |
| Theorem 3, fixed eight-state receiver | **Paper** · a reduction from graph three-colourability. **Enumeration** · [same decoder and independent oracle](../../../research/state-machines/template.py) · [one to five vertices](../../../research/state-machines/evidence/template.json). No Lean proof of NP-completeness is claimed. |
| Nine-position dial | **Lean** · [Dial.four, five, once_min and forever_min](../../../research/state-machines/Ring.lean). The second optimum requires fixed assignment at every tick. |
| Finite search | **Paper and executable tests** · [fixed assignments](../../../research/state-machines/fdsm.py) · [closed covers](../../../research/state-machines/covers.py) · [tests](../../../research/state-machines/test_fdsm.py). |

## F6 · The Amortized Cost of a Fixed State Name

| Paper statement | Evidence and scope |
|---|---|
| Batch rate and normalized gap | **Lean** · [batch_limit](../../../research/state-machines/amortized/BatchLimit.lean) · [bit_limit](../../../research/state-machines/amortized/Bits.lean) · [Sample, values and Gamma](../../../research/state-machines/amortized/Profile.lean). First take the batch limit, then the family limsup, then the supremum. |
| Theorem 1 | **Lean** · [theorem_A](../../../research/state-machines/amortized/Extremal.lean) · [uniform_order, zero_extra and sparse_estimate](../../../research/state-machines/amortized/Order.lean). The structured lower and upper bounds refer to the same extremum. |
| Proposition 2 | **Lean** · [below and above](../../../research/state-machines/amortized/Threshold.lean). These bound the lower and upper limits separately above the threshold. |
| Lower bound | **Lean** · [worlds](../../../research/state-machines/amortized/World.lean) · [symmetry](../../../research/state-machines/amortized/Symmetry.lean) · [probe](../../../research/state-machines/amortized/ProbeBound.lean) · [transcript](../../../research/state-machines/amortized/Transcript.lean) · [family](../../../research/state-machines/amortized/Family.lean). Uniform finite fibres implement the information inequalities. |
| Three readings, 34 actions, one bit per copy | **Lean** · [compact construction](../../../research/state-machines/amortized/Minimal.lean) · [one_bit_width](../../../research/state-machines/amortized/Bits.lean). The index in Lean is $n=h-1$. |
| Lemma 3 and rate upper bound | **Lean** · [finite priorities](../../../research/state-machines/amortized/Select.lean) · [tensor selection](../../../research/state-machines/amortized/Tensor.lean) · [compiler](../../../research/state-machines/amortized/Compile.lean) · [channel allocation](../../../research/state-machines/amortized/Share.lean) · [rate](../../../research/state-machines/amortized/Rate.lean). Constants may depend on the fixed specification. |
| Proposition 4 | **Lean** · [Cube.lower, upper and root_limit](../../../research/state-machines/amortized/Cube.lean). The base $3/2$ belongs to the Boolean-face selection problem. |
| Open questions | The exact positive-gap function, a universal leading constant for sparse allowances and convergence for all fixed exponents above one remain undetermined by these bounds. |

### Supplementary one-copy result

The library includes a separate robustness result for F5's binary family. Add a single action permuting the $N=8^h$ root words and fixing the other worlds. Draw this permutation uniformly once and hold it fixed. Four history names remain necessary and sufficient for every permutation. For any fixed $\varepsilon>0$, the fraction of permutations satisfying all of

$$
(1/3-\varepsilon)N\le N_F,\qquad 42N_F\le20N+1341,\qquad
\lceil\log_2 N_F\rceil=3h-1
$$

tends to one. See the [construction](../../../research/state-machines/amortized/StarMachine.lean), [counting bound](../../../research/state-machines/amortized/Sieve.lean), [theorem_C](../../../research/state-machines/amortized/Probability.lean) and [printed statements](../../../research/state-machines/amortized/evidence/statements.txt). This result has no batching premise and plays no role in Theorem 1 of F6.

## Audit units

| Library | Build scope | Recorded evidence |
|---|---|---|
| F4 | 77 object modules and a separate auditor | [Build manifest](../../../research/rank-communication/results/lean.json) · [axiom union and selected entries](../../../research/rank-communication/results/axioms.txt) |
| F5 | Six local modules with three shared prerequisites | [21 selected axiom reports](../../../research/state-machines/evidence/axioms.txt) |
| F6 | 36 extension modules and one closure file | [327 named declarations](../../../research/state-machines/amortized/evidence/inventory.tsv) · [axiom reports](../../../research/state-machines/amortized/evidence/axioms.txt) |

The reported dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. Lean checks statements encoded in the sources. These heterogeneous counts do not define a percentage of formalization.
