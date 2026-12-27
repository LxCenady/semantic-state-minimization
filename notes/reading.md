# Reading notes on tensor geometry, information and exact algorithms

These notes separate a result used as a theorem, a method worth transferring and a resemblance that does not supply a reduction. Links identify the external versions. Where the source is a preprint we report its statement. We have not independently verified the full external proofs or rebuilt the large external Lean projects.

## 1. Which tensor geometry?

The [OpenAI manuscript index](https://github.com/openai/math/blob/main/overview.tex) groups the Euclidean theory under 379 and arithmetic tensor geometry under 382. The two papers share an idea about a label copied to several places. They ask different questions.

### Euclidean geometry in the asymptotic spectrum of tensors

[November 24 manuscript](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), especially pp. 1–5, 25–27 and 84. Start with a tensor whose factors sit at sites in a real Hilbert space. Factors at one site can undergo a joint linear map. Different sites act separately. A spectral point is monotone under these local maps, multiplicative under tensor product and additive under direct sum. Taking a scaled logarithm gives a price that adds for independent tensor factors. For direct sums it is the underlying spectral point that adds.

A common $q$-valued label at sites $S$ means a single summation index shared by all sites. The corresponding tensor is $\sum_{j=1}^q\bigotimes_{s\in S}e_j$. Theorem 1.1 asserts the existence over any field of compatible prices with

$$
H(\Delta_S(q))=W(S)\log_2 q,
$$

where $W(S)$ is the normalized mean width of the convex hull, equal to length on a segment and half the perimeter in the plane. At the vertices of a unit equilateral triangle, one bit common to all three costs $3/2$. Three independent binary labels, one per edge, cost $3$. These are formal resource comparisons under local linear transformations. They do not predict network latency or how many backing files a storage service will open.

Two parts of the result are easy to conflate. Theorem 5.3 forces the shared-label formula once a Euclidean flat in the spectral space exists. Theorem 1.2 supplies flats of every finite dimension. In the proof of Theorem 5.3, moving a new copy inside the existing convex hull cannot raise the price, and discarding it cannot lower the original requirement. This first passes from finite sets to convex polytopes. Establishing the existence of the compatible spectral system takes much more of the paper.

Why not average ordinary matrix flattening ranks? The paper's square example, pp. 2–3, uses two cuts and two wires with ranks $(2,1)$ and $(1,2)$. Their geometric mean ranks are both $\sqrt2$. The direct sum has ranks $(3,3)$, whose geometric mean is $3$ rather than $2\sqrt2$. The averaging rule gets some individual prices right and fails composition. This distinction prompted the counterexample in [Products, Section 4](products.md).

[Bryant and Tupper](https://arxiv.org/abs/2612.34058) recast several statements using spectral diversities. That is a particularly useful language for separating a price on every finite set from prices known only on pairs. It does not identify our score tables with geometric tensors.

### Arithmetic tensor geometry

[December distribution, dated December 9 on its title page](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), pp. 1–4, 27 and 74. This paper asks how much of a wire-length lower bound survives two errors at once. The target $Y$ is a product of shared labels at planar sites, with price $w(Y)$ given by the sum of their half-perimeters times log alphabet sizes. In Corollary 1.2 the equation has the form

$$
Y^{\otimes n}=Z_n+G_n+L_n.
$$

Here $Z_n$ has dyadic entries with denominator bounded by $2^{b_n}$, the entries of $G_n$ are multiples of $2^{q_n}$, $b_n/q_n\to0$, and $\|L_n\|_F/\|Y^{\otimes n}\|_F\to0$. The divisible error can be very large in ordinary norm. The small norm error need not preserve a congruence. When $Z_n$ is a sum of subexponentially many local images of wire products, at least one product has weighted wire length at least $nw(Y)-o(n)$.

Theorem 8.1 bounds the loss in spectral price with separate contributions from the norm and congruence errors and an entropy term. It assumes a suitable modular spectral flat. The proof of Theorem 1.1 on p. 74 invokes the existence result of Theorem 5.8, then specializes that estimate to the plane. The passage from a bound on $Z_n$ to a bound on one summand uses the subexponential count. Dropping that condition, changing the metric of approximation or permitting joint maps across sites requires a new argument.

**What transfers.** Define the legal transformations, the rule for sharing an index and the two composition operations before naming an invariant. Ask separately how much identity can be extracted and what it costs to generate the target. In the [stream problem](memory.md) these questions produce $q(P)$ and $c(P)$ on a partial matrix. The exact identity follows by perturbing a single blank and by matrix factorization. There is no spatial embedding of events in its proof.

**What fails to transfer.** A blank in a score table represents a missing obligation. It need not be small in any norm, obey a congruence or remain correlated with another blank. The [nested-domain proof](chains.md) uses a formal parameter to discard unconstrained coefficients. It does not use the two-error theorem. In particular no Euclidean price, matrix multiplication exponent or accuracy guarantee for a statistical model follows from these stream results.

## 2. A closer external dependency

[OpenAI, Hilbert's tenth problem over the rational numbers, October 6, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf) concerns a polynomial with integer coefficients and an input-dependent number of variables. The exact consequence for us runs through [Shitov, Theorem 7 and Corollary 12](https://arxiv.org/pdf/1611.01559#page=4). His incomplete matrix enforces a rank-three identity. [The fixed-counter reduction](fixed.md) then turns one matrix into a menu. That is a logical dependency for the undecidability statement, independent of either tensor geometry manuscript.

This also explains why merely finding both dimensions equal to three on a few examples cannot establish a compiler for all inputs. The adaptive dimension can be certified by a finite search through explicitly known rectangles. The requirement that one choice of coordinates work everywhere is a simultaneous completion problem.

## 3. Which Anthropic result actually applies?

[Alman and Vassilevska Williams](https://arxiv.org/abs/2610.06783) give deterministic improvements for several weighted graph and integer problems. Their [methodology discussion](https://arxiv.org/pdf/2610.06783#page=63) credits Claude with discovering the core algorithm and distinguishes the subsequent work of the authors and formalization. The [Anthropic formalization guide](https://github.com/anthropics/formal-math/tree/main/3sum-apsp) separates five headline statements from the longer paper statements. In particular the headline clique statement concerns zero weight.

For our [short-row choice problem](interaction.md) the useful result is the **maximum** case of Corollary 39 of the paper. The input must be a complete multipartite graph with fixed part count, equal part sizes and polynomially bounded integer weights. The template reduction establishes each of these conditions. That is the reason to use that result. A resemblance between a segmentation recurrence and shortest paths would not suffice.

[The new unweighted clique result](https://arxiv.org/abs/2611.09764) is a different theorem. A better exponent for unweighted clique does not automatically preserve an objective on edges. Likewise the [OpenAI counting statement](https://github.com/openai/math/blob/main/lean/docs/378.md) and [Anthropic ETH statement](https://github.com/anthropics/formal-math/tree/main/eth) invalidate arguments based on the conventional positive exponential constant for fixed-width satisfiability. They do not imply FPT equals W[1]. Compare the parameter-specific equivalences in [On Problems Exactly as Hard as FPT = W[1]](https://arxiv.org/abs/2612.10657). This repository withdrew an earlier ETH-dependent time claim and uses no replacement fine-grained conjecture.

## 4. Other papers that shaped the experiments

* [Bastan, He, Pavan and Vinodchandran](https://arxiv.org/pdf/2611.15074#page=16) disclose the use of ChatGPT Astra. Section 3.4 and Appendix C discuss charging for total spelling length with singleton letters available. Bundling compatible occurrences and partitioning candidate suffixes are relevant precedents. A bicriteria bound permits changing the budget. Our sharp decision comparisons use the original cap and treat omitted-letter credit as a separate rule.
* [Baliga, Xie and Byju](https://arxiv.org/pdf/2611.07346#page=13) disclose Claude and GPT-6.2 Astra assistance. The approximation factor concerns savings, which need not convert to the same ratio on the number of reads. An overlap in which a middle pair interferes with two other pairs is already in their examples. Our [classification](budget.md) needs the eligibility and row-length restrictions at the same time. [Ion and collaborators](https://arxiv.org/pdf/2611.12348#page=17) are a useful comparison for parameterized selection and the scope of shared token types.
* [OpenAI's shortest common superstring manuscript](https://github.com/openai/math/tree/main/preprints/A-Polynomial-Time-2-Approximation-for-Shortest-Common-Superstring-September-24-2026) uses forced occurrence counts to lower-bound the size of an assembly. There the output contains each request as a substring. A store that must emit whole entries cannot assume free reads of an internal substring. The distinction changes even two-letter examples.
* The [OpenAI two-way automata statements](https://github.com/openai/math/blob/main/lean/docs/129.md) concern a head that can return to previously read input. The [single work-tape simulation](https://github.com/openai/math/blob/main/lean/docs/137.md) bounds simulation space in terms of time, with explicit head and initialization restrictions. [Wehar](https://arxiv.org/abs/2512.00297) give model-specific lower bounds for automaton intersection. These results motivate checking input access and encodings carefully. They do not supply a memory exponent for the insertion-only machine here.

## 5. Which references are closest to the main claim?

For deciding what to retain about **past** input to answer **future** queries, the most direct prior formulation in this reading is [vote compilation](https://ijcai.org/proceedings/2009/27), followed by [Xia and Conitzer](https://www.cs.cmu.edu/~conitzer/compilationAAAI10.pdf). For score differences and decision regions, compare [linear partial monitoring](https://jmlr.org/papers/v24/22-1248.html). For fixed linear summaries, compare [index coding](https://webee.technion.ac.il/people/zivby/papers/indexing/indexing.full.pdf). The appropriate novelty test is whether an earlier result derives the same leading memory coefficient for finite menus with permanent exclusions, with matching updates and a lower bound for arbitrary tie breaking. We have not established priority.

The [main argument](memory.md) is independent of the recent AI-generated conjecture resolutions.
