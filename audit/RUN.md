# Reproducing the extended Lean audit

[Coverage by paper statement](PAPER_COVERAGE.md) · [Query extension](SEMANTIC_RANK.md) · [Compiler and limits](CONSTRUCTION.md) · [Literature audit](PRIOR_ART.md) · [Source declarations](generated/dependency_tree.json) · [Graphviz](generated/dependency_tree.dot) · [Project kernel graph](generated/kernel_graph.json) · [Lean 规模与逐项入口](PROOF_SCALE.md) · [中文图册](generated/theory-atlas-zh.pdf)

The reference manuscript is [v001](../papers/2026-12-28_v001_paper.pdf) at commit `ae00290a0bdff54d27d565989c3aeadb01e4899f`. Its SHA-256 is `7cf9e733ba8c97296dd33d2a45fcd462a748449a76b735d30ec7b58ad3eaf734`.

## Runs

Run from the repository root on Linux with Python 3.12 and Lean 4.19.0. The replay used Python 3.12.3 and Lean release `6caaee842e94` on x86-64 Linux. The toolchain file selects the Lean version under elan. A direct installation can instead put the Lean bin directory on PATH. For a custom binary, set `LEAN` and use its matching Lake.

```sh
python3 -B verify.py --lean-only
python3 -B verify.py --python-only
python3 -B independent/build_tree.py
```

The first command reproduces the [15 original modules and 80 report lines](generated/upstream-lean.log). The current default Python suite has **47 checks**. The [default log](generated/local-verifier.log) and [separate optional logs](generated/optional-checks.log) record the 79-document baseline. The verifier now includes the migration extension page and its source graph. Its [43-check predecessor](generated/upstream-python.log) is retained as historical evidence. The four additions exercise [map transfer](../evidence/map_check.json), [spectrum and one-bit queries](../evidence/map_spectrum_check.json), [ordered ranks](../evidence/ordered_check.json) and [two-scale ranks](../evidence/two_scale_compute.json). The default verifier checks links in the notes and audit pages and checks the proof ledger against the stored exports. The optional MIP, affine and [count compiler](CONSTRUCTION.md) suites use separate environments. The third command builds the [21-module standard-library tree](generated/standard-build.log) under `independent/build-std/`.

For the full tree use a separate Mathlib v4.19.0 checkout with the dependencies from its manifest. The following commands use a sibling directory. The cache command needs network access when dependencies are missing.

```sh
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
test "$(git -C ../mathlib4 rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b || exit 1
(cd ../mathlib4 && lake exe cache get)
python3 -B independent/build_tree.py --mathlib-dir ../mathlib4 --check-export
```

The reference build used a separate Mathlib v4.19.0 tree with pinned dependencies, local Lake paths and a populated module cache. The initial cache used for the earlier 67 modules may lack later imports, including convex geometry and calculus. Fill missing dependencies from the matching checkout. The builder checks the toolchain file. Check the Mathlib revision separately. Exact comparisons include the Lean version string and generated names, so another platform or library revision can produce different bytes.

Without `--check-export`, results are written only to `independent/build/`. Each run compiles project modules in dependency order into a fresh temporary directory. The final step compiles [ProofTree.lean](generated/ProofTree.lean) against those objects. It exports the direct dependencies from elaborated types and values and checks transitive axioms with `Lean.collectAxioms`. Compiler warnings, unexpected axioms, duplicate declarations, cycles in the explicit graph and source-module mismatches fail the run. The comparison option also verifies the generated Lean root and all three graph files against the published copies.

### Migration extension

The [relative growth supplement](../research/relative-growth/README.md) preserves the published 252-module tree and uses a temporary combined build. The [combined ledger](../research/relative-growth/verification.json) records 259 modules, 3,358 declarations, 2,076 theorems or lemmas, and 5,244 reachable project constants. The default verifier checks the 259 source files, root and declaration DAG against the ledger. It recompiles only the original 15 standalone modules. Use the second command below to recompile all 259 and compare the kernel graph as well.

```sh
python3 -B research/relative-growth/graph.py
python3 -B research/relative-growth/recheck.py --mathlib-dir ../mathlib4
.venv-isl/bin/python -B research/relative-growth/relative_degree.py | cmp - research/relative-growth/examples.json
```

The [combined log](../research/relative-growth/unified.log) records the kernel pass. The calculations with ISL test the executable fragment and have a separate scope.

### Optional Boolean and ordered replay

With [islpy installed](CONSTRUCTION.md), run the Python audits and the same clean Lean build with an additional cross-language comparison.

```sh
.venv-isl/bin/python -B verify.py --counts-only
.venv-isl/bin/python -B independent/build_tree.py --mathlib-dir ../mathlib4 --check-export --check-boolean --check-ordered
```

The [combined replay](generated/unified-build.log) compares both one-bit definitions against Python on 7,646 output bits and compares the Lean ordered dictionaries with an independent enumeration over 10,300 books. See [Boolean counters](../evidence/boolean_check.json) and [ordered counters](../evidence/ordered_check.json). Use just `--check-ordered` with the Mathlib build for ordered replay without islpy. That replay compiles a standalone driver outside the library root. These finite comparisons complement the [Boolean representation](BOOLEAN.md) and [ordered coding proofs](ORDERED_CONDITIONAL.md). The [previous Boolean run](generated/boolean-replay.log) records the 67-module stage.

### Source size and proof paths

~~~sh
python3 -B independent/proof_metrics.py --check
python3 -B independent/proof_metrics.py --build independent/build --out audit/generated --check
python3 -B independent/recount.py
~~~

The first command uses the stored graphs. The second uses the newly compiled ones. Both compare the [Chinese guide](PROOF_SCALE.md), [machine-readable semantic index](generated/semantic_index.json), [per-module CSV](generated/lean_modules.csv) and [result-level Graphviz file](generated/semantic_map.dot). Each proof module has a normalized UTF-8 digest. Comment counting handles nested Lean block comments, end-of-line comments and quoted strings. The catalog excludes the generated import root, the ordered replay driver, external libraries and other languages. See the guide for the exact counts.

The third command is an [independent scan](../independent/recount.py) using the same curated roots. It propagates a bit for each of the 24 groups over the exported graph to a fixed point, checks every entry of the 15-by-15 sharing matrix, verifies every depicted witness path, and independently counts lines and explicit theorems. The [cross-check record](generated/ledger-crosscheck.json) has 86 paper roots and 45 extension roots. Four of the latter are equivalence objects, each a definition containing a map and its proof obligations. They are excluded from the theorem count. The independent check uses the same exports, so it is a consistency test of the analysis, without a second proof kernel.

To regenerate the [five-page atlas](generated/theory-atlas-zh.pdf) and previews, use Python with ReportLab and pypdfium2 and a font with Chinese coverage. In an environment with the default Windows fonts, run `python -B independent/render_atlas.py --preview`. Elsewhere specify `--body`, `--bold` and `--mono` with local TrueType font paths. Font metrics can change layout. Rendering is separate from the logical audit.

The mapping from v001 to 86 theorem entries is curated. Along with the extra [integer-budget proof](../advanced/TableBits.lean), the final selection includes the explicit cardinality check on the ten-state machine. The earlier 81-entry selection traced 998 theorems across 149 modules. The revised entry set traces 1,008 across 150 modules. Reachability starts at each entry and uses every direct reference in the type or proof term, through project-generated helpers. The graph between result groups is a projection of these paths. Page 1 of the atlas shows the motivating questions. Page 2 shows measured sharing. Module line counts include entire files that contain any reached project declaration.

## What was checked

| Stage | Modules | Indexed declarations | Theorems and lemmas | Reachable project constants | Exported project constants |
|---|---:|---:|---:|---:|---:|
| Independent overlay as received | 24 | 340 | 190 | 691 | 1,428 |
| Current standard library tree | 21 | 282 | 159 | 619 | 1,245 |
| Mathlib tree at `16c6f55` | 32 | 452 | 259 | 873 | 1,863 |
| First count-query extension | 44 | 644 | 388 | 1,119 | 2,356 |
| Effective reductions and count synthesis | 58 | 859 | 495 | 1,389 | 3,069 |
| [Boolean representation](generated/intermediate-build-67.log) | 67 | 1,020 | 617 | 1,611 | 3,608 |
| [First main proof build](generated/intermediate-build-221.log) | 221 | 2,950 | 1,809 | 4,617 | 10,826 |
| [Extended results and ordered codes](generated/intermediate-build-251.log) | 251 | 3,262 | 2,012 | 5,106 | 12,125 |
| [Current build including integer budgets](generated/unified-build.log) | **252** | **3,275** | **2,020** | **5,120** | **12,139** |

The 24-module run combined the 15 original modules with nine independent modules by Ely. The received archive had SHA-256 `9e866fb1b73f9af8c3aede0626f12f23e0bb5365714e25ca80bacc3b5029c55c`. Before any extensions, the two upstream logs, generated root and all three dependency graphs matched the supplied artifacts byte for byte. Subsequent work added continuations, certificates, vector defects, projected writes, scales, growth, adaptive profiles and the exact table example. The 32-module tree contains 124 original theorem declarations, 66 from the independent overlay and 69 further ones through `16c6f55`. The [extension to total count queries](SEMANTIC_RANK.md) adds 129 theorems and lemmas across 12 modules. The next stage added 65 theorems in nine reduction modules and 42 in the synthesis work, including five new modules. The [Boolean representation](BOOLEAN.md) adds 122 theorems and lemmas across nine modules. These are implementation-level counts. Several lemmas may serve a single manuscript statement.

The source index follows this repository's top-level declaration style. Entries include source files, line numbers, kinds and direct references among named declarations. It is a formatting-sensitive index. New declaration forms require updating the scanner. A direct edge may be absent when the reference goes through a generated helper. The larger graph records all project-origin constants, including constructors, recursors and generated helpers. External constants are named at the boundary. Their complete graphs are outside this export.

The allowlist for the reachable project closure is `propext`, `Classical.choice` and `Quot.sound`. The field `reachable_from_source` distinguishes that closure from other constants, which can include code-generation internals. Only the former is covered by the allowlist claim. The dependency export describes the imported Lean environment. It does not reimplement the kernel, verify the source index as a parser, or determine whether a formal proposition matches the paper. See the [semantic audit](PAPER_COVERAGE.md) for that assessment.
