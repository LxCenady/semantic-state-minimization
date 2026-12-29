# Theorem 11. Effective selection of rational experiments

The executable entry is `SSM.FutureTests.Compute.Graph.select` in [FutureTestsComputeGraph](../advanced/FutureTestsComputeGraph.lean). [FutureTestsCompute](../advanced/FutureTestsCompute.lean) proves `Realizes.theorem_eleven` for the **actual output**. This closes the rational selection question previously left open in [the analytic audit](FUTURE_TESTS.md). The definitions of the real model, future experiments, online codes and optimal costs are unchanged.

## Inputs and outputs

A graph has $P$ phases, $d$ affine coordinates, a finite number of edges for every ordered pair of phases, and a finite number of reads at each phase. The input supplies rational homogeneous matrices, numerator rows and denominator rows. Index zero is the constant coordinate. Matrix entry $(j,i)$ gives output coordinate $j$ on input basis vector $i$. The graph may have parallel edges, repeated menu items, empty menus and cycles.

Each `Probe p` starts at phase $p$, lists legal edges and finishes with an actual menu index. The path may be empty. The optional `trace` view prints the source, target and local edge number of every step, then the terminal read number. The graph needs no set of real points as input.

`Realizes` relates the integer indices to actual edges and reads by surjections and requires exact agreement on basis coordinates. `represent` proves existence of this finite presentation whenever the given real model has finite edge types and rational homogeneous data. The semantic assumptions still include invariance, compactness, nonemptiness and positive denominators. The evaluator consumes explicit rational data. It does not extract rationals from real oracles or decide those semantic assumptions.

## Closure and termination

1. Compute the pulled numerator and denominator of a probe by repeated rational row multiplication. Keep the strict lower triangle of their skew product, of length $m=\binom{d+1}{2}$. [Select](../advanced/FutureTestsComputeSelect.lean) uses the exact [pivot algorithm](TWO_SCALE_COMPUTE.md) to retain an input probe precisely when it increases rank over the previously retained probes. The scan goes from right to left. `keep_spec` proves subset inclusion, rational span preservation and output length equal to rank.
2. Start with empty lists. In one simultaneous round at phase $p$ consider immediate reads, each outgoing edge prepended to every retained probe at its destination, and the previous list at $p$. Keep a basis of this list. Each round reads only the previous phase table. No enumeration of all words up to the horizon is required.
3. Run $Pm$ rounds. The result has at most $m$ probes per phase and every returned path has length strictly less than $Pm$. If $Pm=0$ the output is empty. The finite recursive schedules give termination independently of forgetting.
4. [Forms](../advanced/FutureTestsComputeForms.lean) verifies the interpretation of the actual paths and their rational coordinates. A rational span relation passes to the real triangular coordinates, and triangular restriction is injective on skew forms. Consequently every candidate lies in the real span of the retained probes.
5. [Closure](../advanced/FutureTestsComputeClosure.lean) proves that these ambient real spans increase. Their total dimension is bounded by $Pm$, so there is a stationary step at some index $n\le Pm$. This proves stability even if the program stops at that index without testing the next step. The stationary family contains all immediate forms and is closed under every legal pullback. The original least-space theorem identifies it with the span of all experiments. Every subsequent family has the same span. `Realizes.effective` proves the count, length, exact span and agreement of all future answers for arbitrary compact domains.

## Precision for the program output

Restriction to $X_p^2$ can introduce dependencies, even if the ambient forms are independent. `subset_basis` selects a subset of the returned probes **in the proof alone**. It is a basis of the restricted cross products. Its signature distance is bounded by that of the full output. [Precision](../advanced/FutureTestsComputePrecision.lean) bounds the reverse comparison by a fixed factor via the original oscillation estimate. Under forgetting the full output therefore has the exponential error estimate, and its own maximum internal covering number at radius $\epsilon$ is within constant factors of the least online state count for every $\epsilon>0$, uniformly over dense prescribed initializations.

[Jacobian](../advanced/FutureTestsComputeJacobian.lean) compares the Fréchet derivatives at every domain point when the domain has nonempty interior. Fixing the second argument of a cross product gives an affine function of the first. Any relation on the domain holds in a neighborhood of an interior point, so the affine derivatives agree everywhere. This proves equality of the derivative kernels with the restricted basis even at boundary evaluation points. For full-dimensional polytopes and $P>0$, the integer bit bound thus uses the maximum Jacobian rank of the **returned** signature. The theorem does not compute a net, locate this maximum, test forgetting or extract numerical constants.

## Replay

With these Lean 4.19 modules compiled and on `LEAN_PATH`, save the following as `Demo.lean` and run `lean Demo.lean`.

```lean
import FutureTestsCompute
open SSM.FutureTests.Compute

def demo : Graph 2 2 where
  edges p _ := if p = 0 then 1 else 0
  menus p := if p = 0 then 0 else 2
  matrix _ q _ i j :=
    if q = 1 then (if i = j then 1 else 0)
    else if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
  numerator _ j i := if i.val = 1 then (j.val + 1 : ℚ) / 3 else 0
  denominator _ j i := if i.val = 0 then (j.val + 1 : ℚ) / 3 else 0

#eval (demo.select 0).map Graph.Probe.trace
#eval (demo.select 1).map Graph.Probe.trace
```

The observed output was

```text
[([(0, 0, 0), (0, 1, 0)], 1), ([(0, 1, 0)], 1)]
[([], 1)]
```

On the unit square the self-loop sends $(x,y)$ to $(y,0)$. The edge to phase one is the identity. Phase zero has no immediate reads. Phase one has two differently scaled descriptions of $x$. The retained probes answer $(y,x)$ at phase zero and $x$ at phase one. Zero-based read index one survives the right-to-left scan. This replay checks the executable interface separately from the universal proofs.
