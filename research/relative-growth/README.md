# Relative growth of semantic state

[FDST F1 preprint](../../papers/fdst/2026-12-31_v003/F1-Relative-State.pdf) · [Statement-by-statement coverage](../../papers/fdst/2026-12-31_v003/COVERAGE.md)

Research extension to [semantic rank compilation](../../audit/SEMANTIC_RANK.md). This directory leaves the original 252-module audit intact. The seven modules use the namespace `SSM.Relative`. The accompanying program explores a computable fragment. It has a separate verification scope.

## What is counted

Fix a finite alphabet of size $n$ and two arbitrary total functions $f,g$ on $\mathbb N^n$. Inputs are insertions. Each query is read on the current count vector. Define the residual $[x]_f(z)=f(x+z)$ for **all** common extensions $z$. The old state exposed to both parties is exactly $[x]_f$. The supplement must recover $[x]_g$. The sender can inspect $x$. An arbitrary valid realization of $f$ might retain extra distinctions, in which case its actual migration cost could be smaller.

For $N\geq 0$ let

$$
F_N(s)=\{[x]_g:\|x\|_1\leq N,\ [x]_f=s\},
\qquad M_N(f,g)=\max_s |F_N(s)|.
$$

The cutoff limits old histories only. The receiver and updater can consult the old residual. No new clock or free source columns are given. All cardinalities count exact, deterministic labels. Transient work space, code description, addressing, provenance and physical data are outside the count.

## Exact cost at every cutoff

[RelativeOrdinal](RelativeOrdinal.lean) proves that a label set of size $k$ suffices exactly when $M_N\le k$. In each old class order target classes by the least mass of an intersection witness, using a fixed tie order on reachable target classes. Each ball sees an initial segment. The same natural-number ordinal works simultaneously for all $N$. The updater recovers a common representative from the pair of old state and ordinal. It appends the new counts to that representative and obtains the new ordinal. Both residual relations respect the extension. This construction proves a capacity bound. The definitions use classical choice. They give no efficiency guarantee.

## The exponent

Given a context $b$ and face $S$, write $f^b(u)=f(b+u)$ and set

$$
H_{f^b}(S)=\operatorname{span}_{\mathbb Q}\{u-v:u,v\in\mathbb N^S,\ [b+u]_f=[b+v]_f\}.
$$

Support restrictions apply only to the offsets $u,v$. All suffix letters are available. For the rank definition in [RelativeCore](RelativeCore.lean), project the old space through any map with kernel the target space. This is equivalent to the following dimension formula.

$$
d(f,g)=\max_{b,S}\left(\dim H_{f^b}(S)-
  \dim(H_{f^b}(S)\cap H_{g^b}(S))\right).
$$

[RelativeGrowth](RelativeGrowth.lean) proves that constants $C,D$ exist such that **for every** $N$,

$$
(N+1)^{d(f,g)}\leq D M_N(f,g),\qquad M_N(f,g)\leq C(N+1)^{d(f,g)}.
$$

* [Lower bound](RelativeLower.lean). In a maximizing slice choose genuine pairs of old-equivalent histories whose projected differences form a basis. Independently vary the multiplicity of one endpoint of each pair among $B$ copies while balancing with the other endpoint. All points are old-equivalent. Their target projections differ. Translating by the context gives $(B+1)^d$ distinct target states at mass $O(B+1)$.
* [Upper bound](RelativeUpper.lean). Use a sound capped-count and residue policy for the translated target. If all face coordinates are deep, the target distinctions within one source class can be separated by a linear probe into the local image dimension together with finite labels. A rational map of height $d$ takes at most $O((N+1)^d)$ values. If a coordinate is shallow, move its exact value into the context and recurse on a strictly smaller face. This finite descent uses no uniform bound on the number of contexts across input programs.
* [Composition](RelativeGrowth.lean). $M_N(f,h)\leq M_N(f,g)M_N(g,h)$ and $d(f,h)\leq d(f,g)+d(g,h)$. The degree is directed. Degree zero gives a bounded supplement. Zero bits at every cutoff requires inclusion of future relations.
* [Bridges](RelativeBridge.lean). With a constant old answer the exponent equals the original adaptive degree. For $f(x)=Ax$ with a fixed rational map $A$, the exponent is zero exactly when $A$ can implement $g$ with finite control. This says nothing about whether an existing controller already has the right label.
* [Counterexample](RelativeExample.lean). The two queries $x\,\mathbf1_{y<1}$ and $x\,\mathbf1_{y<2}$ have the same unshifted hidden spaces on all faces. The relative exponent in that order is one. Compare histories at $y=1$.

## Effective fragment

[relative_degree.py](relative_degree.py) calls the existing ISL-based count compiler to obtain both future relations from total Presburger graphs. The following termination and correctness argument for the extractor is a written argument. The executable and ISL are outside Lean.

1. Restrict contexts to coordinates outside $S$. Moving a nonnegative offset inside $S$ into the two witnesses preserves their difference. Conversely, translating a witness by the same offset preserves future equality.
2. For each face maintain actual pairs and their outside thresholds $c$. Each difference remains valid for all contexts $b\geq c$. The known span is a sound lower approximation.
3. Partition outside coordinates at the finitely many recorded thresholds. On each box the active span is fixed. Ask ISL for an equivalent pair agreeing off the face, with outside values in that box and difference outside the known span. The last test uses a basis of the rational annihilator with denominators cleared.
4. Each successful query adds a witness. An infinite sequence would contain an infinite componentwise nondecreasing subsequence of thresholds by Dickson's lemma. The corresponding differences would be linearly independent, impossible in dimension $n$. At termination the span is exact for every context.
5. Refine the two finite box decompositions jointly. The difference of the rank of the combined bases and that of the target basis is the local image dimension. Maximize over all resulting boxes and faces. Test $E_f\subseteq E_g$ separately for zero-bit migration.

With $n$ variables there are $2^n$ faces and the box count can be large. No polynomial complexity is claimed. For the named tests the program checks the ISL normal forms against independent descriptions of the future classes on all 231 count vectors of mass at most 20 per query. For example, equality of two counts has the same residual classes as their signed difference because a suffix can equalize either pair. The 100 ordered workload pairs, 1,000 directed triangles and 21,000 checks of their finite bounds are diagnostics. [Recorded output](examples.json).

## Reproduce

The [edge delta](dependencies.json) contains the 646 direct edges from the 83 appended declarations. The [graph checker](graph.py) joins it to the frozen source graph, checks all source hashes, recreates the root and verifies the exact combined declaration export. In the export, `advanced/Relative*.lean` refers to the temporary staging layout. The seven source files live here. Reconstructing the graph checks the archive. To check the proofs and kernel export, run the full rebuild.

~~~bash
python3 -B research/relative-growth/graph.py
python3 -B research/relative-growth/graph.py --dump > /tmp/ssm-declarations.json
~~~

Use the same Lean 4.19.0 and local Mathlib environment as the [base build](../../audit/RUN.md). The fresh build happens in a temporary source copy. The [ledger](verification.json) includes the extension source hashes, declaration list, allowed transitive axioms, and checksums of the combined root and two JSON exports. The [build log](unified.log) records the combined run. The baseline manifest is checked declaration for declaration. Source digests use Git LF line endings. The three generated export hashes compare exact bytes. Run from the theory repository root.

~~~bash
python3 -B research/relative-growth/recheck.py --mathlib-dir /path/to/mathlib4
# In the environment pinned by requirements-isl.txt
python3 -B research/relative-growth/relative_degree.py | cmp - research/relative-growth/examples.json
python3 -B research/relative-growth/relative_degree.py \
  '{ [x,y] -> [x] : y=0; [x,y] -> [0] : y>=1 }' \
  '{ [x,y] -> [x] : y<2; [x,y] -> [0] : y>=2 }'
~~~

This extension does not establish priority. Compare with [the prior-work assessment](../../audit/PRIOR_ART.md), in particular classical growth of commutative monoids, congruence decomposition, and counting in Presburger arithmetic. The model is independent of any particular storage backend.
