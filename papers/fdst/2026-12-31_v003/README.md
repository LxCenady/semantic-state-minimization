# Future-Defined State Theory · v003

**GPT6.3-Astra and Li Quanxi · 31 December 2026 · preprints for independent review**

GPT6.3-Astra is credited as the AI contributor.

State sufficiency is relative to a promise about operations. Two histories are equivalent when every permitted continuation produces the same observable answers. F1 asks how much uncertainty survives a change of promise. F2 characterizes the fixed and adaptive summaries that can meet a promise. F3 prices a separate constraint on the order of access. Each paper defines its own model and can be read independently.

| Paper | Text | Main result |
|---|---|---|
| F1 · The Cost of Changing a Query | [PDF](F1-Relative-State.pdf) · [TeX](F1-Relative-State.tex) | Theorem 3 gives the growth exponent of the largest target ambiguity in an old class, using translated coordinate faces. |
| F2 · Semantic Rank Compilation | [PDF](F2-Semantic-Rank.pdf) · [TeX](F2-Semantic-Rank.tex) | Theorems 1 and 2 preserve each fixed rational map and identify two distinct state-growth exponents. |
| F3 · The Price of Reading Before the Address | [PDF](F3-Physical-Access.pdf) · [TeX](F3-Physical-Access.tex) | Theorems 3 and 4 give a uniform asymptotic law and a separate finite optimum under an aggregate page budget. |

[Statement-by-statement coverage](COVERAGE.md) · [Machine-readable proof map](proofs.json) · [BibTeX](citations.bib) · [Standalone access proofs](../../../research/physical-access/README.md)

The series uses Semantic State Minimization as a starting point. Future-Defined Data Management is an engineering application of these ideas. No training corpus, server, device or engineering repository is required for the mathematical results.

## Proof atlas

[Interactive proof atlas](proof-map.html) · [Static preview](proof-map.svg)

Open the HTML file locally. It works offline and includes the 39 selected statement excerpts. Pick a result to follow its references or search by declaration name. The full index includes historical declaration names and references. Links to the older sources outside the bundle point to a fixed Git revision.

The explorer counts paths in the graph of direct references between named project declarations. The verification table below counts compiled source modules. The two measures answer different questions.

## First checks

Run the following from the top of the repository or the extracted review bundle. The finite examples use only the Python standard library. They test the introductory examples without proving the general statements.

```sh
P=papers/fdst/2026-12-31_v003
python3 -B "$P/examples.py"
python3 -B "$P/replay.py" --sources-only
```

The source check validates the selected digests, source locations and import dependencies. It does not invoke the Lean kernel.

## Lean replay

Use Python 3.12, Lean 4.19.0 and the matching Lake. The root `lean-toolchain` selects Lean under elan. A direct installation can put the Lean bin directory on PATH. For an existing compiled Mathlib v4.19.0 tree, set `MATHLIB` to its absolute path and skip preparation. Otherwise, start in the repository or review bundle root with the matching Lean toolchain installed.

```sh
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
MATHLIB="$(cd ../mathlib4 && pwd)"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b || exit 1
(cd "$MATHLIB" && lake exe cache get)
```

Replay the three papers together, or select a single paper with `--paper F1`, `--paper F2` or `--paper F3`.

```sh
P=papers/fdst/2026-12-31_v003
python3 -B "$P/replay.py" --mathlib-dir "$MATHLIB"
```

The checker copies only the selected modules into a new temporary directory. It compiles them in dependency order, imports a joint root and compares the transitive axioms for every selected entry against the proof map. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Use `--work DIR` for a different scratch parent and `--lean PATH` for a particular executable. The verifier uses the installed Mathlib build. The external library revision can be pinned by the checkout step above.

| Run | Project modules | Selected statements |
|---|---:|---:|
| F1 | 22 | 17 |
| F2 | 18 | 13 |
| F3 | 18 | 9 |
| Combined | 44 | 39 |

A separate command checks the full F3 package, including seven additional modules outside the selected proof closure.

```sh
python3 -B research/physical-access/verify.py --mathlib-dir "$MATHLIB"
```

The original 259-module SSM audit is larger than the F1/F2 selection. To reproduce it, use the [full repository at the archived revision](https://github.com/LxCenady/future-defined-state-theory/tree/51e4db317c366d6182e910fe6e456442994544df/research/relative-growth) and its `recheck.py`. The same revision contains the optional ISL programs for F1 and F2. The current proof map identifies the results with handwritten proofs or changes of representation.

## Rebuilding the manuscripts

Each manuscript is one standalone pdfLaTeX source with inline figures and bibliography. Use TeX Live with Latin Modern vector fonts, the AMS packages, geometry, TikZ and hyperref. This builds in empty temporary directories with shell escape disabled, then writes the three PDFs to a separate location. Font and TeX versions can affect the encoded files.

```sh
P=papers/fdst/2026-12-31_v003
python3 -B "$P/build.py" --out /tmp/fdst-papers
```

## Review archives

To create a source and manuscript bundle, run `python3 -B "$P/bundle.py" --out /tmp/fdst-review`. Add `--f3-only` for the standalone access proof package. The command uses an explicit inventory and refuses to replace an existing archive. After extraction, change to the top-level directory and run `sha256sum -c SHA256SUMS`. The checksums detect accidental changes. The archive contains the generated atlas. The complete historical source tree, atlas generators, earlier manuscript and optional ISL programs are available separately in the full repository.

## Revision and citation

F1 spells out the joint rank computation and distinguishes the all-length code from the Presburger procedure. F2 proves the redundancy reduction connecting the displayed table to the formal table, and compares the result with index coding and cost register automata. F3 separates the classical product-cover step from the protocol-specific bound on missed pages. Its formal sources can be verified on their own.

Cite the authors, individual title, FDST paper number, version and date. The manuscripts have not been peer reviewed. The mathematical work, code and exposition involved substantial AI assistance. The code and Lean proofs use MIT. Documentation and verification records use CC BY 4.0. No new license for the paper text is assigned by this release.
