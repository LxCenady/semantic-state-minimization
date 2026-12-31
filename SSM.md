# Semantic State Minimization

[Future-Defined State Theory](README.md) · [Original manuscript](papers/2026-12-28_v001_paper.pdf) · [Vocabulary example](#a-vocabulary-decision) · [Research notes](#further-research-notes) · [Verification](#verification)

This guide collects the earlier work on the minimum memory needed for future observations. The historical manuscript covers deterministic streams, finite automata and recurrent memories. The subsequent relative-growth extension and the FDST preprints have their own verification records.

## From corpus updates to memory bounds

The study of state sufficiency grew out of **Prometheus Corpus Repository (PCR)**, a system for versioning training data curation rules separately from the underlying documents.

Suppose a document's quality score changes from 2 to 3. A filter with a threshold of 4 still excludes it. The compiler can reuse the current output. Can it also forget the correction?

If the only future operation is to read that output, yes. If the threshold can later fall to 3, the two scores lead to different answers. If an editor can withdraw an annotation layer, even the score hidden underneath an override can matter. The cost of forgetting depends on what the system may be asked to do and what it can still read elsewhere.

This repository studies that question for deterministic streaming algorithms, finite automata and recurrent memories. The proofs and executable examples here use mathematical models and synthetic inputs. PCR provides the motivation.

## Missing information after a rule change

Suppose a stream records data events as counts. One rule reports the count of events of type $x$ until the first seal $y$, then reports zero forever. A new rule waits for the second seal. At exactly one seal, the old state has deliberately forgotten $x$. The new rule needs it. With at most $N$ events, that single old state can hide $N$ distinct answers. The calculation here fixes the seal count at one. The [F1 example](papers/fdst/2026-12-31_v003/F1-Relative-State.pdf) also includes a fully closed target state and uses a distinct closed symbol. In the reverse direction the old rule can always be recovered for free.

The [relative growth theorem](research/relative-growth/README.md) quantifies this asymmetry for **any two total queries on nonnegative count vectors with insertions**. A state means the answer function on *every* common future extension. Count the largest number $M_N(f,g)$ of distinct target states inside one old state, over histories of length at most $N$.

- The exact worst-case fixed-width supplement is $\lceil\log_2 M_N(f,g)\rceil$ bits. One [online numbering](research/relative-growth/RelativeOrdinal.lean) works for all cutoffs, with the old state available.
- [Relative growth](research/relative-growth/RelativeGrowth.lean) gives $M_N(f,g)=\Theta((N+1)^{d(f,g)})$. The integer degree measures how many independent directions the old rule hides and the new one distinguishes, including after a shared prefix. The [seal example](research/relative-growth/RelativeExample.lean) shows why the prefix matters.
- A zero degree means *bounded* extra information. To need no extra information, old future equivalence must imply new future equivalence. The [bridges](research/relative-growth/RelativeBridge.lean) recover the from-scratch degree and fixed-map feasibility as special cases.

The general numbering uses classical choice. The [executable example](research/relative-growth/relative_degree.py) computes the degree and tests zero cost on a Presburger fragment. Its algorithm has a separate written argument. The supplement measures information conditional on shared state, excluding its cost, authentication, storage traffic and runtime.

## A vocabulary decision

Imagine keeping all within-row substring counts through length four, then discarding the text. We can add one two-letter token to a vocabulary of single letters. The goal is to use as few tokens as possible, without crossing row boundaries.

| Original rows | Count of `a` | `aa` | `aaa` | `aaaa` | Disjoint `aa` tokens |
|---|---:|---:|---:|---:|---:|
| `aaaaa` and `aaa` | 8 | 6 | 4 | 2 | 3 |
| `aaaa` and `aaaa` | 8 | 6 | 4 | 2 | 4 |

Both histories favour `aa`. The counts allow overlap, while a segmentation can use each letter only once.

Now start with **two copies** of each pair of rows and append the same seven rows of `bb` to each history. The first history saves six tokens with `aa` and seven with `bb`. The second saves eight with `aa` and seven with `bb`. The stored counts still agree, yet the optimal choices are now opposite.

The [row theorem](notes/locality.md) turns this example into a quantitative result. For a fixed finite menu of dictionaries, it computes how many extra bits a one-pass algorithm needs, up to an additive constant, to choose an optimal dictionary after any append. [Reproduce the example and rank calculations](checks/locality_check.py) · [Recorded results](evidence/locality_check.json)

<details>
<summary>Run the example with Python from the repository root</summary>

```sh
python3 -B - <<'PY'
import sys
sys.path.insert(0, "checks")
from locality import gain, statistic

first = ["aaaaa", "aaa"] * 2
second = ["aaaa", "aaaa"] * 2
for suffix in ([], ["bb"] * 7):
    assert statistic(first + suffix, 4) == statistic(second + suffix, 4)
    for rows in (first, second):
        savings = {t: sum(gain(row, [t]) for row in rows + suffix)
                   for t in ("aa", "ab", "ba", "bb")}
        print(max(savings, key=savings.get), savings)
PY
```

The first two winners are both `aa`. After the append the winners are `bb` and `aa`, respectively.

</details>

## Research questions

1. **Semantics.** Which histories can share a state? For exact deterministic answers with no side information, two histories are equivalent when every legal continuation gives the same observations, including legality. With ties or bounded error, a shared state needs a common acceptable answer for each query.
2. **Information.** How many states are necessary? A family of histories requiring pairwise incompatible future answers gives a lower bound. With an external index, the separating queries must account for what the index reveals.
3. **Algorithms.** Can we attain the bound? An online encoding must support its next update from the information it retained. Maintaining the code under repeated updates can require more states than encoding a single snapshot.

The [initial model](notes/model.md) and [formal definitions](lean/Core.lean) cover exact observations. Section 2 of the [original manuscript](papers/2026-12-28_v001_paper.pdf) explains how to handle sets of acceptable answers.

## Earlier manuscript

**[Memory Bounds for Future Queries on Data Streams](papers/2026-12-28_v001_paper.pdf)** · v001 · 28 December 2026 · 20 pages · Working draft

| Sections | Question | Result |
|---|---|---|
| 3–4 | What remains unknown when an index supplies all short substring counts? | [Two memory scales](notes/sideinfo.md) and a [separate formula for vocabulary selection](notes/locality.md). |
| 5–7 | How much memory do approximate reads require? | [Exact counts for specified recurrences](notes/digits.md), a [gap between snapshot and online storage](notes/gated.md), and [finite tests for normalized reads](notes/observable.md). |
| 8 | What if the same rational counters must work at every length? | [Minimum completion rank](notes/fixed.md) gives the counter count. The paper argues an effective equivalence with rational polynomial feasibility. The [effective reductions](advanced/EffectiveReductions.lean) now cover both directions on finite codes. The arithmetic premise for undecidability remains external. |

### Computing a memory bound from a transition table

Fix a complete, strongly connected deterministic automaton that adds an integer vector on each transition. At readout, supply all overlapping substring counts through length $K$ for free. For input lengths up to $N$, the optimal **additional** memory in bits is

$$
h\log_2(1+N)+(r_K-h)\log_2(1+N/K)+O(1).
$$

The first $h$ directions can vary on the scale of the whole stream. Another $r_K-h$ vary on the scale of the number of length-$K$ blocks. The [rank algorithm](checks/filtration.py) computes both ranks in polynomial time from the automaton without enumerating those blocks. For a machine with $q$ states, the ranks stabilize by $K=q$.

The bound holds for $1\le K\le N/C$ with a machine-dependent constant $C$, and for all positive $N,K$ if $h=0$. The cost of producing the index is excluded. The [proof](notes/sideinfo.md) covers score profiles, the maximum, one winner and all ties. The [rank checks](evidence/sideinfo_check.json) compare the algorithm with explicit context expansion. [Past.lean](lean/Past.lean) formalizes the partition cutoff.

### Changing only the permitted reads

Start with 64 zeroes. At each step halve every cell, then optionally add one half to one address. Require absolute error at most $1/32$ after every update.

| Allowed query | Minimum states | Bits |
|---|---:|---:|
| Total over all cells | 16 | 4 |
| Sum for any one of four fixed groups | 625 | 10 |
| Any single cell | 17,850,625 | 25 |

The update rule and input alphabet stay fixed. The [proof](notes/digits.md) and [checks](evidence/digit_check.json) concern this particular recurrence. Estimates for trained language models would require additional assumptions.

## Count-query compiler

The [count-query extension](audit/SEMANTIC_RANK.md) starts from a function on insertion counts. The [compiler](audit/CONSTRUCTION.md) accepts a total Presburger query, emits a standalone program, and can test a proposed rational counter matrix. The [selector construction](audit/BOOLEAN.md) adds letters to preserve both exponents and, with a shared selector, the original table profile on ordinary histories.

[Which counters transfer to another query?](audit/MAP_CORE.md) Two tasks may admit exactly the same fixed rational maps while their best unrestricted state counts grow at different rates. [One-bit queries](audit/MAP_BINARY.md) on the original n letters realize every exponent from 1 to n in a single class of maps. The optimum row counts for [preserving every face](audit/FACE_ANTICHAIN.md) and for [preserving the admissible maps](audit/MAP_CAPPED.md) can also differ. See the [literature audit](audit/PRIOR_ART.md) for prior results and the scope of these comparisons.

[Ordered workloads](audit/ORDERED_WORKLOAD.md) ask how many answer strings remain possible once the order is known. [Refinement](audit/ORDERED_REFINEMENT.md) conditions on an old answer. [Conditional dictionaries](audit/ORDERED_CONDITIONAL.md) encode, decode and convert ranks with repeated cells and arbitrary prior answers in the specified model.

## Further research notes

The notes include extensions and conjectures beyond v001. The links below group them by the question they address.

<details>
<summary><strong>Streaming, tokenization and limits on future operations</strong></summary>

- [Short distinguishing inputs](notes/short.md), [inverse design of memory curves](notes/inverse.md) and [when the updater can see the index](notes/sampling.md).
- Vocabulary selection with [one extra word](notes/borders.md), [bigrams](notes/bigrams.md) or [a varying alphabet](notes/support.md). A [single decision](notes/saturation.md) can sometimes require as much memory as all scores.
- [Recovering information through binary queries](notes/elicitation.md) and [the cost of restarting a session](notes/sessions.md).
- [Memory with a deadline](notes/affine.md), [possible growth curves](notes/profiles.md) and [separation of growth exponents](notes/moments.md). See the [symbolic compiler](checks/affine.py), [inverse construction](checks/horizons.py), [round-trip audit](evidence/affine_check.json) and [cutoff proof](lean/Cutoffs.lean).

</details>

<details>
<summary><strong>Recurrent memory and future tests</strong></summary>

- [Independently updated cells](notes/leak.md) and the [product rule for separate memories](notes/asynchronous.md).
- [Shared decay](notes/gated.md) and an [explicit encoder](checks/gated.py) for addressed writes.
- [Finite families of experiments](notes/observable.md) and [how long it takes to distinguish two states](notes/probes.md).

</details>

<details>
<summary><strong>Fixed counters, feasibility and composition</strong></summary>

- [Streaming decisions](notes/memory.md) with options that can disappear, an [update compiler](checks/ranks.py) and [finite checks](evidence/rank_check.json).
- [Fixed summaries](notes/fixed.md), [two product operations](notes/products.md), [growth under repetition](notes/powers.md), [nested domains](notes/chains.md) and [block certificates](notes/amplify.md).
- The [two-counter construction](notes/positive.md) is a stronger claim under separate review. Its [finite checks](evidence/positive_check.json) exercise examples. The three-counter argument in v001 is independent of this construction. See also [structured products](notes/periods.md) and [external dependencies](notes/reading.md).
- [Cartesian reuse](notes/diagonal.md), [dimension bounds](notes/dimension.md#4-revisiting-the-diagonal) and [small certificates](notes/traces.md).

</details>

<details>
<summary><strong>Physical layout and dictionary optimization</strong></summary>

These notes trace the original storage problem. A dictionary entry must be read whole. Which blocks should stay together, and when can one extra copy save a read?

- [中文研究导读](notes/findings.md) · [online monitoring](notes/monitor.md) · [incompatible choices](notes/conflicts.md) · [shared costs](notes/planning.md).
- [Block projection](notes/copies.md) and its [Lean proof](lean/Projection.lean), [implicit layouts](notes/implicit-layout.md), [the first useful copy](notes/threshold.md) and a [solver](checks/synthesis.py).
- [How much evidence determines a layout?](notes/learning.md) See also [copies](notes/learning-copies.md), [repeated labels](notes/repetitions.md), [joint support](notes/width.md) and [Width.lean](lean/Width.lean).
- [Budget complexity](notes/budget.md), [sufficient input statistics](notes/marginals.md) and [interaction order in the objective](notes/interaction.md). The [correction in the Chinese notes](notes/findings.md) records the withdrawal of an earlier running-time claim based on ETH.

</details>

## Open questions

- When the substring window approaches the full input length, how does the remaining memory cost fall to zero?
- Can we check the forgetting condition for broader classes of recurrent systems directly from their update rules?
- When two sites have different local copies of a corpus, how much information must they exchange to preserve the same future queries?

## Verification

For the three FDST preprints, use the [release-specific verification guide](papers/fdst/2026-12-31_v003/README.md#lean-replay). The FDST proof map selects 39 entries across 44 modules. The independent [F3 audit](research/physical-access/README.md) covers 25 modules, including additional finite results. Those counts overlap. The following instructions cover the historical SSM tree.

### Historical SSM tree

Start with the [claim-by-claim Lean coverage](audit/PAPER_COVERAGE.md), [reproduction guide](audit/RUN.md) and [proof map](audit/PROOF_SCALE.md). The [unified root](audit/generated/ProofTree.lean) imports 252 project modules with 31,330 source lines and 2,020 explicit theorems. The 86 selected entry points for the 15 numbered results in v001 reach 1,008 distinct theorems. [The module ledger](audit/generated/lean_modules.csv) separates physical lines, code, comments, blanks and report commands. Generated roots, the standalone replay and Mathlib are recorded separately or excluded.

The [two-scale statement](audit/TWO_SCALE.md) includes the stronger lower-bound model. The [finite algorithm](audit/TWO_SCALE_COMPUTE.md) has checked rank and operand bounds. Its runtime interpretation uses a separate cost argument. The [three-counter reduction](advanced/EffectiveReductions.lean) is unconditional. Corollary 15 retains its arithmetic hypothesis. The Lean proofs concern the mathematical models. Cross-language replay checks only the cases it exercises.

The [migration extension](research/relative-growth/README.md) adds seven modules to that frozen audit. A separate [combined build](research/relative-growth/verification.json) checks 259 modules, 32,195 source lines, 3,358 explicit declarations and 2,076 theorems or lemmas. The 5,244 reachable project constants use only the three allowed standard axioms. The [declaration graph](research/relative-growth/graph.py) can be reassembled without downloading Mathlib. The original manuscript and its coverage counts are unchanged.

The extended run uses Mathlib v4.19.0. The default checks below remain independent of Mathlib.

Use Python 3.12 and Lean 4.19.0 with its standard library. With elan installed, the [toolchain file](lean-toolchain) selects the version. Run from the repository root.

```sh
python3 -B verify.py
```

To reconstruct the 259-module source graph or recompile the combined proofs with a prepared [Mathlib checkout](audit/RUN.md), respectively, run

```sh
python3 -B research/relative-growth/graph.py --dump > /tmp/ssm-declarations.json
python3 -B research/relative-growth/recheck.py --mathlib-dir ../mathlib4
```

For a partial replay use `--python-only` or `--lean-only`. Set the environment variable `LEAN` to a specific executable if needed. The verifier compares JSON values and the exact Lean axiom reports with the files in [evidence](evidence/). It checks local Markdown links. It does not fetch training data or require a GPU.

For the optional, independent full-vocabulary integer-program audit use a separate environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-mip.txt
.venv/bin/python -B verify.py --mip-only
```

On Windows use `.venv\Scripts\python.exe` for that interpreter. The [MILP oracle](checks/budget_mip.py) gets only the rows, the pricing rule and the cap. It checks solver bounds and decodes the chosen dictionary again. The [reference run](evidence/budget_mip.json) contains 1,188 instances including both positive and negative cases. The solver is numerical. The general classification rests on the mathematical proofs.

An additional [72 full-vocabulary cases](evidence/flip_mip.json) audit the optimization lower bounds for both statistics. The default tests use only the Python standard library and Lean.

For symbolic state counts and the round-trip audit use a separate environment.

```sh
python3 -m venv .venv-isl
.venv-isl/bin/python -m pip install -r requirements-isl.txt
.venv-isl/bin/python -B verify.py --affine-only
.venv-isl/bin/python -B verify.py --counts-only
```

## Scope and attribution

Notes outside the mapped manuscript have their own proof scopes. In particular, [Budget.lean](lean/Budget.lean) checks the tight counting arguments in the reductions. It does not derive the string constructions or prove W[1] completeness. Methods, counterexamples, code and prose were developed with substantial AI assistance. Several claims remain candidates for independent checking. Reproduction reports and small counterexamples are welcome.

Cite a preprint by its title, version and authors using the [series citations](papers/fdst/2026-12-31_v003/citations.bib). For historical notes, use **LxCenady, Semantic State Minimization** with the note and Git revision. Source code and Lean proofs use [MIT](LICENSES/MIT.txt). Notes and result records use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [license scope](LICENSE.md).
