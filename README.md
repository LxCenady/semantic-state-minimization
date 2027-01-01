# Future-Defined State Theory (FDST)

**The operations a system promises to support determine which distinctions between past inputs it must preserve.**

[Six preprints](#preprints) · [F4–F6 verification](papers/fdst/2027-01-01_v001/README.md) · [Genesis proof atlas](#proof-atlas) · [Reproduce the results](#verification) · [SSM research archive](SSM.md) · [中文研究笔记](notes/model.md)

For a deterministic service with exact answers, two histories can share a state when every permitted continuation produces the same observations. Specifying those continuations lets us study the cost of changing a query, restricting an update rule or scheduling a read before its address is known. The actual next request can remain unknown.

## A change that costs seven bits one way and zero the other

A stream contains arrivals and seals. Service A reports the arrival count until the first seal, then reports **closed** forever. Service B closes at the second seal. Each service needs one growing counter and a finite phase.

After at most 64 events, A's single closed state is consistent with all of the following B states.

| History | A | B |
|---|---|---|
| One seal and 0 to 63 arrivals | Closed | Open, one seal seen, any of 64 counts |
| Two or more seals | Closed | Closed |

The sender can inspect the history. The recipient knows only A's minimal state. It needs to distinguish **65 possibilities**, so a fixed-width supplement needs **7 bits** in the worst case. Seven suffice by numbering the possibilities. In reverse, B's phase alone tells us whether A has closed, and B still holds the count whenever A needs it. **Zero extra bits** suffice.

The distinction between a current answer and a state matters here. Two open B histories can have the same count but different phases. One more seal distinguishes them. [F1](papers/fdst/2026-12-31_v003/F1-Relative-State.pdf) gives a growth law for the largest such ambiguity under any pair of total queries on insertion counts over a finite alphabet.

## Preprints

### Communication and persistent state · F4–F6

**GPT6.3-Astra** (AI contributor) and **Li Quanxi** · 1 January 2027 · v001 · Preprints for independent review

A receiver can ask the source for help. How much must it keep before the request arrives, after every update, or when many instances share one channel?

| Paper | Main result | Proofs |
|---|---|---|
| [F4 · The Cost of a Cut Revealed After Encoding](papers/fdst/2027-01-01_v001/F4-Rank-Communication.pdf) | For a ranking of $n$ items encoded in $S$ bits before one arbitrary cut, let $m=2^{S/n}$. When $m$ and $n/m$ diverge, the optimal worst-case reply is $(\kappa+o(1))n/m$ bits, with $0.62979730\le\kappa\le0.62979749$. | [Ranking and full chains](research/rank-communication/README.md) |
| [F5 · When One World Needs Several State Names](papers/fdst/2027-01-01_v001/F5-State-Machines.pdf) | A closed cover compiles into a receiver. With one bit per step, allowing one world two names reduces the exact optimum on a family from $2^{h+1}+3$ states to four. | [State machines](research/state-machines/README.md) |
| [F6 · The Amortized Cost of a Fixed State Name](papers/fdst/2027-01-01_v001/F6-Amortized-State.pdf) | A gap survives arbitrary joint encoding of parallel copies. The reply budget and the allowance of extra names determine its worst-case normalized order. | [Amortized storage](research/state-machines/README.md#amortized-storage) |

[Sources and replay guide](papers/fdst/2027-01-01_v001/README.md) · [Formal results and paper proofs](papers/fdst/2027-01-01_v001/COVERAGE.md) · [BibTeX](papers/fdst/2027-01-01_v001/citations.bib)

### Genesis · F1–F3

**GPT6.3-Astra** (AI contributor) and **Li Quanxi** · 31 December 2026 · v003 · Preprints for independent review

| Paper | Main result | Proofs |
|---|---|---|
| [F1 · The Cost of Changing a Query](papers/fdst/2026-12-31_v003/F1-Relative-State.pdf) | A directed dimension determines the growth exponent of the largest number of target states compatible with one old state. | [Relative state](research/relative-growth/README.md) |
| [F2 · Semantic Rank Compilation](papers/fdst/2026-12-31_v003/F2-Semantic-Rank.pdf) | One partial rational matrix preserves every feasible fixed increment map. Two ranks give the adaptive and fixed state-growth exponents. For every positive integer $k$, some Boolean query needs just one adaptive counter but $k$ fixed counters. | [Rank compilation](audit/SEMANTIC_RANK.md) |
| [F3 · The Price of Reading Before the Address](papers/fdst/2026-12-31_v003/F3-Physical-Access.pdf) | For a fixed layout, the best guaranteed probability of covering a whole path and the reply width determine the limiting worst-case excess per group. A separate finite model admits an optimal address and payload split. | [Standalone access proofs](research/physical-access/README.md) |

F1 and F2 study streams of insertions. F3 uses a separate model in which a database is installed before requests arrive. Each paper defines its own assumptions and can be read independently.

[LaTeX sources and build guide](papers/fdst/2026-12-31_v003/README.md) · [Statement-by-statement coverage](papers/fdst/2026-12-31_v003/COVERAGE.md) · [BibTeX](papers/fdst/2026-12-31_v003/citations.bib)

## Proof atlas

The Genesis atlas and the counts in this section cover F1–F3. For the newer papers use the [F4–F6 proof index](papers/fdst/2027-01-01_v001/COVERAGE.md).

[![Named declarations reached by each paper's selected Lean entries](papers/fdst/2026-12-31_v003/proof-map.svg)](papers/fdst/2026-12-31_v003/proof-map.html)

Open the [offline atlas](papers/fdst/2026-12-31_v003/proof-map.html) from a local checkout, or download the HTML file and open it in a browser. Start at a paper statement, inspect the Lean hypotheses and follow direct references in either direction. The [guide](audit/atlas/README.md) explains how to read the trees and reproduce the graph.

The 39 selected entries reach **473 distinct named declarations**, including **304 theorems or lemmas**. F1 and F2 share 69 declarations. The atlas marks results with a formal proof, a checked special case or a paper proof. Counts describe the displayed dependency graph. They do not measure the fraction of a paper formalized.

| Lean library | Source modules | Source lines | Named declarations | Theorems and lemmas |
|---|---:|---:|---:|---:|
| [SSM and relative growth](research/relative-growth/verification.json) | 259 | 32,195 | 3,358 | 2,076 |
| [Physical access](research/physical-access/audit.json) | 25 | 4,152 | 321 | 203 |
| Both libraries | **284** | **36,347** | **3,679** | **2,279** |

The two libraries build separately. Counts exclude Mathlib, generated roots and the independent replay program. The three-paper replay uses a subset of 44 modules, totaling 7,025 source lines.

## Verification

For **F4–F6**, run `bash papers/fdst/2027-01-01_v001/replay.sh --finite` from the repository root, or use `--lean` with compiled Mathlib to rebuild and compare all three [verification records](papers/fdst/2027-01-01_v001/README.md#reproduce).

### F1–F3

From the repository root, run the examples and check the selected sources with Python 3.12. The first example reproduces the 65-state calculation above.

```sh
P=papers/fdst/2026-12-31_v003
python3 -B "$P/examples.py"
python3 -B "$P/replay.py" --sources-only
```

To check proofs, use **Lean 4.19.0** and set `MATHLIB` to the absolute path of a compiled **Mathlib v4.19.0** checkout. The [setup guide](papers/fdst/2026-12-31_v003/README.md#lean-replay) includes installation and per-paper instructions.

```sh
# Selected entry points of F1, F2 and F3
python3 -B papers/fdst/2026-12-31_v003/replay.py --mathlib-dir "$MATHLIB"

# Full libraries, each with its own root
python3 -B research/relative-growth/recheck.py --mathlib-dir "$MATHLIB"
python3 -B research/physical-access/verify.py --mathlib-dir "$MATHLIB"
```

For the [repository checks](SSM.md#verification), run `python3 -B verify.py`. They cover examples, links, the atlas and the original standard-library proofs. The commands above perform the extended Lean builds. No corpus, training hardware or external service is needed after dependency setup.

## Origins and scope

[Semantic State Minimization (SSM)](SSM.md) asks for the smallest state sufficient for a specified set of future operations. FDST studies how that state changes with the query, the representation and access constraints. **Future-Defined Data Management (FDDM)** is the application of these ideas to data engineering. The motivating example came from changing curation rules for training corpora in Prometheus Corpus Repository.

[Earlier manuscript](papers/2026-12-28_v001_paper.pdf) · [Vocabulary example](SSM.md#a-vocabulary-decision) · [Research notes](SSM.md#further-research-notes) · [中文证明图册](audit/generated/theory-atlas-zh.pdf)

Code and Lean proofs use [MIT](LICENSES/MIT.txt). Notes and result records use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [license scope and attribution](LICENSE.md) for manuscripts and earlier work.
