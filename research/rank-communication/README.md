# A cut revealed after encoding · F4

[Preprint](../../papers/fdst/2027-01-01_v001/F4-Rank-Communication.pdf) · [Proof index](../../papers/fdst/2027-01-01_v001/COVERAGE.md) · [Source inventory](results/lean.json) · [Axiom audit](results/axioms.txt)

The item names are public. A source knows their distinct ranks. The receiver gets a fixed-width installation, then learns a quota, then receives one fixed-width reply. It must recover the selected names for every ranking and quota.

## A finite check

```sh
python3 -B research/rank-communication/five.py
```

The example enumerates 120 rankings, all 32 common binary label maps on five ranks, and six possible cuts. The [record](results/five.json) distinguishes four costs under a five-bit installation.

| Requirement | Extra bits |
|---|---:|
| Read the first two names as a set from the two-pair installation | 0 |
| Answer one arbitrary cut announced before the message | 1 |
| Send a supplement before disconnection and answer any cut later | 2 |
| Answer one announced cut with the best common one-bit-per-rank labelling | 2 |

The interval compiler returns a witness partition for a given installation budget and permitted cuts. It jointly encodes block membership. Its minimum is over these partitions. The sharp limit in the paper permits all installations, potentially with very large shared tables.

## Lean replay

From the repository root with Lean 4.19.0 and compiled Mathlib v4.19.0, use an absolute path to the Mathlib checkout and a new output directory.

```sh
out="$(mktemp -d)"
JOBS=2 bash research/rank-communication/prove.sh "$out/rank"
```

The [driver](verify_lean.py) checks the source graph, regenerates the [precision certificate](lean/E84Precision.lean) with [integer arithmetic](precision.py), builds each module and runs the [auditor](lean/Audit.lean). The shell wrapper compares both records. The historical module prefix `E84` is retained for stable proof identifiers and source hashes. The two original header comments describe the development before publication. All project dependencies of [E84All](lean/E84All.lean) are included.

The 77 proof modules contain 7,343 source lines and 791 syntactically counted theorem or lemma declarations. The elaborated environment has 1,760 safe project constants, including generated declarations. The auditor takes the union of their transitive axiom dependencies and separately prints 62 selected reports. The module and declaration counts use different units. The audit checks proof dependencies, not the running time of the encoders.
