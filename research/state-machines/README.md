# Future-determined state machines · F5 and F6

[F5](../../papers/fdst/2027-01-01_v001/F5-State-Machines.pdf) · [F6](../../papers/fdst/2027-01-01_v001/F6-Amortized-State.pdf) · [Proof index](../../papers/fdst/2027-01-01_v001/COVERAGE.md) · [Combined replay](../../papers/fdst/2027-01-01_v001/README.md)

Every world may be installed. A full source sees the world, the receiver state and the public action. At each step it selects one of the messages allowed by the budget. Only the receiver state determines the observation. All finite action sequences must work.

A fixed assignment gives every world one receiver name. With history-dependent assignment the name may depend on the path. A cell lists all worlds compatible with a name. A finite cover gives a correct implementation precisely when every cell has one readout and every cell-action pair admits a bounded list of successor cells covering its entire image.

## Finite synthesis

From the repository root, use Python 3.12 with assertions enabled.

```sh
Y=research/state-machines
python3 -B "$Y/fdsm.py" compile "$Y/flip.json" --reply-bits 1
out="$(mktemp -d)"
bash "$Y/replay.sh" "$out/examples"
python3 -B "$Y/check_amortization_v001.py" > "$out/finite.json"
cmp "$Y/amortized/evidence/finite.json" "$out/finite.json"
```

| Entry | What it checks |
|---|---|
| [fdsm.py](fdsm.py) · [tests](test_fdsm.py) | Finite partition refinement, state transfer, row capacities and fixed assignments. |
| [ring.py](ring.py) · [record](evidence/ring.json) | Four states for a single additional reading and five for persistent fixed assignment on the nine-position dial. |
| [covers.py](covers.py) · [record](evidence/covers.json) | Cover synthesis, successor choices, migration and explicit parameterized examples. |
| [template.py](template.py) · [record](evidence/template.json) | One eight-state receiver, simulation, functional search and an independent graph-colouring check. |
| [Finite amortization checks](check_amortization_v001.py) · [record](amortized/evidence/finite.json) | A finite symmetry inequality over 21,147 partitions and the restricted set of 40,320 priority orders on the three-dimensional cube. |

The executable searches have explicit size limits. Resource-limit failures leave optimality unknown. Neither a single-step answer test nor an enumeration of a restricted class of selectors settles the unrestricted asymptotic problem.

## Amortized storage

For a batch of size $m$ the actions are arbitrary vectors. Each step allows a single joint message with $q^m$ possible values. The [formal entry file](amortized/Closure.lean) brings together the batch limit, extremal bounds, threshold, cube problem and a separate one-copy experiment with an additional permutation. The [printed statements](amortized/evidence/statements.txt) fix the precise quantifiers. In Lean the rate is in nats. The bit limit divides by the natural logarithm of two. The normalized difference is independent of logarithm base.

The finite machine library uses [Core](../../lean/Core.lean) and two [ranking prerequisites](../rank-communication/lean/E84Projection.lean). The [base build](prove.sh) pins their hashes. The extension uses these six machine modules and a further 36 modules plus a closure file.

```sh
# With MATHLIB set and Lean 4.19.0 selected, choose either build.
out="$(mktemp -d)"
bash research/state-machines/prove.sh "$out/base"
bash research/state-machines/amortized/verify.sh "$out/both"
```

The second command rebuilds the base too. Compare the [21 selected base reports](evidence/axioms.txt) and the [327 extension reports](amortized/evidence/axioms.txt). The [extension inventory](amortized/evidence/inventory.tsv) lists the 176 theorems and lemmas alongside definitions, structures and abbreviations. The [combined replay](../../papers/fdst/2027-01-01_v001/replay.sh) checks the archived reports as well as the source inventory.
