# Future Observations

[**Memory Bounds for Future Queries on Data Streams**](papers/2026-12-28_v001_paper.pdf) · Research manuscript · PDF · v001 · 28 December 2026

**Which distinctions must survive today so that every allowed future can still be served?**

Suppose a client can request `a` or `ab`. A dictionary storing `[a]` and `[b]` uses two positions. One additional position lets it store `[a]` and `[ab]` instead, reducing the second request to one read. Add a third request, `b`, and the same improvement costs two additional positions. The possible adjacency graph has stayed the same. The set of requests that can separate the endpoints has changed.

This repository studies future observations in streaming computation, recurrent memory and ordered dictionary optimization. It grew out of work on versioned training corpora. All examples and test instances here are synthetic.

[中文研究导读](notes/findings.md) · [Model and notation](notes/model.md) · [Exact budget classification](notes/budget.md) · [Verification](#verification)

## How many bits does a recurrent head need?

Halve every entry in a 64-address vector at each step, then optionally add one half at one address. With error at most 1/32, the same stream requires [four bits to read the total or 25 bits to read any address](notes/digits.md). These are optimal persistent state counts for a restricted deterministic model.

* [Independent writes](notes/leak.md) give a sharp maintenance cost for leaky scalar cells. A [product argument](notes/asynchronous.md) explains when joint encodings cannot improve the count.
* [Shared decay](notes/gated.md) changes the answer. With full overwrites and reciprocal-integer decay an [explicit ranker](checks/gated.py) achieves the snapshot optimum online. Other decay factors can force a gap.
* [Normalized reads](notes/observable.md) admit a finite family of future tests. Under uniform observable forgetting, the covering number of the reachable test answers gives the state count to within constant factors. The [shortest distinguishing experiment](notes/probes.md) can have quadratic length.

## What do short counts leave out?

Suppose a one-pass algorithm gets all short substring counts for free. How much **additional** memory does it need to answer a query exactly? For a strongly connected deterministic machine adding a vector on each transition, [the state theorem](notes/sideinfo.md) gives

$$
h\log_2(1+N)+(r_K-h)\log_2(1+N/K)+O(1)
$$

bits through length $N$ with counts of lengths through $K$. This holds for $K$ up to a machine-dependent positive fraction of $N$, and at all windows when $h=0$. It covers full scores, the best value, a single winner and every tie. The [algorithm](checks/filtration.py) finds all the ranks from the transition table. For $q$ states they stabilize by $K=q$. [Lean](lean/Past.lean) checks the partition cutoff.

* [Short probes](notes/short.md) give a smallest set of word pairs testing bounded-error representability for every assignment of transition weights.
* [Inverse design](notes/inverse.md) characterizes the possible rank sequences at a fixed alphabet size and gives the exact minimum controller size when $h=0$.
* [Access timing](notes/sampling.md) matters even for keeping the last 100 bits. With all substring counts through length 100, the updater needs one extra bit if it sees the table throughout and 100 if only the decoder sees it.

## Can a vocabulary be reselected after discarding the text?

The [row theorem](notes/locality.md) computes the extra memory exponent from mixed endpoint differences of optimal segmentation scores. It permits repeated letters, arbitrary appends, reselection and arbitrary tie breaking. For broad vocabulary families even a single decision can [force retention of all scores](notes/saturation.md). There are formulas for [one extra word](notes/borders.md), [bigram dictionaries](notes/bigrams.md) and [varying alphabet size](notes/support.md).

An [experiment with binary answers](notes/elicitation.md) recovers the relevant information. Restarting from the same original stream can reduce the appended text cost exponentially. One [exact example](notes/sessions.md) takes seven binary answers and 105 appended letters with resets or 1,905 letters in a single ongoing session.

## Memory with and without a deadline

How many states must a deterministic device already have used by step $N$ if it must answer every word through step $H$? [The state-count construction](notes/affine.md) treats integer-register programs with finite control, finitely many products of their linear updates and a prescribed Presburger readout. One bounded machine attains the minimum at every cutoff simultaneously. [Lean](lean/Cutoffs.lean) checks this argument.

* [Which curves are possible?](notes/profiles.md) The normalized leading curve is a rational mixture of simplex volumes. The converse constructs a binary-input program for every such mixture. Finite output imposes a strict restriction on the slopes.
* [Where do the exponents separate?](notes/moments.md) With a single common update matrix $I+L$, $L^2=0$, a family of examples realizes every rational pair $1\le\alpha\le\beta$ of bounded and unbounded state-growth exponents. For the binary language with successive zero runs of lengths $x,x,x^2$ followed by separators, the two counts grow linearly and quadratically.
* [The symbolic compiler](checks/affine.py) and [the inverse construction](checks/horizons.py) meet in a [round-trip audit](evidence/affine_check.json).

## Streaming decisions

For a fixed finite menu where each event adds rational scores or permanently removes actions, [the state theorem](notes/memory.md) derives the leading term of optimal memory from the event table. Its lower bound allows arbitrary tie breaking. [The compiler](checks/ranks.py) builds the corresponding update and readout rules. [The audit](evidence/rank_check.json) checks 70,385 streams on 1,548 menus.

The same partial matrix gives [the cost of fixed rational counters](notes/fixed.md). [Products](notes/products.md) distinguishes two ways of combining incomplete tables. For strict products [the growth theorem](notes/powers.md) classifies the fixed cost as constant, linear or exponential for every nonzero table. [Nested domains](notes/chains.md) give sharp examples. [Block certificates](notes/amplify.md) show how equality of the rates can coexist with a gap on every finite power, and how a graph on 18 vertices can separate even the rates. [The reading notes](notes/reading.md) identify external dependencies and prior formulations.

## Can a fixed plan drop one counter?

For [positive sparse tables](notes/positive.md) with only 1 and 2 specified and at most five observations per row and column, the adaptive exponent can be one and a three-counter plan can be supplied, yet deciding whether **two** fixed counters suffice is equivalent to solving polynomial systems over the rationals. The reduction uses a periodic array whose two-dimensional solutions must reproduce exact copies. The [end-to-end check](evidence/positive_check.json) compiles an equation, extends a known solution and reads it back after changing coordinates. The undecidability consequence uses the external arithmetic results linked in the note.

For a [strict product of connected factors](notes/periods.md) with positive entries and at least two inconsistent factors the same width-two question is polynomial-time solvable from the factors. Allow signs and this product decision is NP-complete. A [dimension lower bound](notes/dimension.md) explains how the same pattern can require either two or $n+1$ fixed coordinates, even when the fractional costs coincide and approach one.

## What can Cartesian reuse cost?

For a cycle of nonzero prescriptions with inconsistent alternating products, a Cartesian row group pays one coordinate exactly when it omits a letter in each position. With $n$ letters in $n$ positions, the [diagonal covering argument](notes/diagonal.md) gives a minimum of $n+\log_2 n+\tfrac12\log_2\log_2 n+O(1)$ groups. With identical gains of two a [non-Cartesian construction](notes/dimension.md#4-revisiting-the-diagonal) uses at most five linear coordinates. The same covering argument gives a sharp asymptotic capacity for skirting sets. [Finite certificates and small cases](notes/traces.md) include an eight-row cover beating the binary construction at $n=5$.

## Two meanings of a storage budget

A dictionary entry must be read whole. Consider minimizing the total number of reads over explicitly listed rows. Each row has its own boundaries. A letter can either be available for free or earn a storage credit when omitted.

|Budget parameter|Fixed-parameter algorithm|First W[1]-complete row cap|
|---|---|---|
|New word count, letters free|Row length at most 3|4|
|New spelling length, letters free|Row length at most 3|4|
|Spelling length with any fixed positive credit up to one per omitted letter|Row length at most 2|3|

The table refers to exact selection in the fixed-order model. Hard instances use a growing alphabet, distinct rows and no repeated letter within a row. Every substring is admissible. The [proofs and limitations](notes/budget.md) separate parameterized hardness from claims about the exponent of a running time.

## Two different interaction bounds

The **input statistic** must retain enough to score every permitted dictionary. On ordered rows without repeated labels, take an integer spelling budget $B\ge2$ and a credit $0\le\rho\le1$ for each omitted singleton. Ordinary contiguous factor counts through length $\lfloor B+2\rho\rfloor$ suffice. If each position has at most $d\ge1$ possible immediate successors, joint presence counts through order $2+(B-1)(d-1)$ suffice instead. [Both cutoffs are sharp](notes/marginals.md) even if the only task is to return any optimal dictionary.

The **objective** can be compiled into tables on selected entries. When letters are free and the equality pattern of the selected words is fixed, rows of length at most $L\ge2$ need at most $\lceil L/2\rceil$ entries per additive term, with examples attaining this bound. [The compiler and proof](notes/interaction.md) explain why pair tables suffice for four positions but can fail for five, and how to compute the exact bound for a given template.

## From semantics to physical choices

|Question|Result or construction|Evidence|
|---|---|---|
|Can a history be forgotten?|Future observations induce an equivalence relation. A control policy may still have to distinguish histories with the same set of possible outputs.|[Model](notes/model.md), [online example](notes/monitor.md), [Core](lean/Core.lean)|
|Can an optimal layout split a forced block?|A representative chosen from each block preserves every legal output while weakly reducing all copy counts and per-output reads.|[Projection argument](notes/copies.md), [Lean](lean/Projection.lean)|
|What is the first extra position worth?|A minimum over adjacent pairs gives the first useful budget. With implicit DFA input, the threshold decision changes from NL-complete at one to PSPACE-complete at two.|[Threshold](notes/threshold.md), [solver](checks/synthesis.py)|
|How much joint information is enough?|With known maximum outdegree at most d, joint supports through order d+1 determine the adjacency graph. Order d can fail.|[Boundaries](notes/width.md), [Lean](lean/Width.lean)|
|How much evidence preserves every choice?|Small samples for one layout and samples preserving all compatible dictionaries have different worst cases.|[Learning](notes/learning.md), [copies](notes/learning-copies.md), [relabeling](notes/repetitions.md)|

The initial semantical and combinatorial notes are in Chinese. New algorithm notes include English proofs. These are research notes with open questions and an explicit record of corrections, including the withdrawal of a time claim that used ETH. No peer review or priority claim is implied.

## Verification

Use Python 3.12 and Lean 4.19.0 with its standard library. With elan installed, the [toolchain file](lean-toolchain) selects the version. Run from the repository root.

```sh
python3 -B verify.py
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
```

## Scope and attribution

The Lean files formalize selected lemmas. In particular, [Budget.lean](lean/Budget.lean) checks the tight counting arguments in the reductions. It does not derive the string constructions or prove W[1] completeness. Methods, counterexamples, code and prose were developed with substantial AI assistance. Several claims remain candidates for independent checking. Reproduction reports and small counterexamples are welcome.

For citations, use **LxCenady, Future Observations**, with the specific note and Git revision. Source code and Lean proofs use [MIT](LICENSES/MIT.txt). Notes and result records use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [license scope](LICENSE.md).
