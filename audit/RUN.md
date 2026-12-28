# Reproducing the extended Lean audit

[Coverage by paper statement](PAPER_COVERAGE.md) · [Source declarations](generated/dependency_tree.json) · [Graphviz](generated/dependency_tree.dot) · [Project kernel graph](generated/kernel_graph.json)

The reference manuscript is [v001](../papers/2026-12-28_v001_paper.pdf) at commit `ae00290a0bdff54d27d565989c3aeadb01e4899f`. Its SHA-256 is `7cf9e733ba8c97296dd33d2a45fcd462a748449a76b735d30ec7b58ad3eaf734`.

## Runs

Run from the repository root on Linux with Python 3.12 and Lean 4.19.0. The replay used Python 3.12.3 and Lean release `6caaee842e94` on x86-64 Linux. The toolchain file selects the Lean version under elan. A direct installation can instead put the Lean bin directory on PATH. For a custom binary, set `LEAN` and use its matching Lake.

```sh
python3 -B verify.py --lean-only
python3 -B verify.py --python-only
python3 -B independent/build_tree.py
```

The first two commands reproduce the [15 original modules and 80 report lines](generated/upstream-lean.log) and [43 default synthetic checks](generated/upstream-python.log). Original link validation covers 49 root and notes documents. Optional MIP and ISL suites are outside this run. The third command adds the standard-library proofs and emits a [21-module run](generated/standard-build.log) under `independent/build-std/`.

For the full tree use a separate Mathlib v4.19.0 checkout with the dependencies from its manifest. The following commands use a sibling directory. The cache command needs network access when dependencies are missing.

```sh
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
test "$(git -C ../mathlib4 rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b || exit 1
(cd ../mathlib4 && lake exe cache get)
python3 -B independent/build_tree.py --mathlib-dir ../mathlib4 --check-export
```

This replay used release archives of the same Mathlib commit and pinned package revisions, with local Lake paths and 2,784 cached modules. The cache download skipped the web widget release. No theorem sources were edited in the dependencies. The builder checks the toolchain file. Check the Mathlib revision separately. Exact comparisons include the Lean version string and generated names, so another platform or library revision can produce different bytes.

Without `--check-export`, results are written only to `independent/build/`. Each run compiles project modules in dependency order into a fresh temporary directory. The final step compiles [ProofTree.lean](generated/ProofTree.lean) against those objects. It exports the direct dependencies from elaborated types and values and checks transitive axioms with `Lean.collectAxioms`. Compiler warnings, unexpected axioms, duplicate declarations, cycles in the explicit graph and source-module mismatches fail the run. The comparison option also verifies the generated Lean root and all three graph files against the published copies.

## What was checked

| Stage | Modules | Indexed declarations | Theorems and lemmas | Reachable project constants | Exported project constants |
|---|---:|---:|---:|---:|---:|
| Independent overlay as received | 24 | 340 | 190 | 691 | 1,428 |
| Current standard library tree | 21 | 282 | 159 | 619 | 1,245 |
| [Current Mathlib tree](generated/unified-build.log) | 32 | 452 | 259 | 873 | 1,863 |

The 24-module run combined the 15 original modules with nine independent modules by Ely. The received archive had SHA-256 `9e866fb1b73f9af8c3aede0626f12f23e0bb5365714e25ca80bacc3b5029c55c`. Before any extensions, the two upstream logs, generated root and all three dependency graphs matched the supplied artifacts byte for byte. Subsequent work added continuations, certificates, vector defects, projected writes, scales, growth, adaptive profiles and the exact table example. The current tree contains 124 original theorem declarations, 66 from the independent overlay and 69 further ones. These are implementation-level counts. Several lemmas may serve a single manuscript statement.

The source index follows this repository's top-level declaration style. Entries include source files, line numbers, kinds and direct references among named declarations. It is a formatting-sensitive index. New declaration forms require updating the scanner. A direct edge may be absent when the reference goes through a generated helper. The larger graph records all project-origin constants, including constructors, recursors and generated helpers. External constants are named at the boundary. Their complete graphs are outside this export.

The allowlist for the reachable project closure is `propext`, `Classical.choice` and `Quot.sound`. The field `reachable_from_source` distinguishes that closure from other constants, which can include code-generation internals. Only the former is covered by the allowlist claim. The dependency export describes the imported Lean environment. It does not reimplement the kernel, verify the source index as a parser, or determine whether a formal proposition matches the paper. See the [semantic audit](PAPER_COVERAGE.md) for that assessment.
