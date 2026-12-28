# When separate memories must pay the product of their state counts

There is a product argument for [independently addressed updates](leak.md) that works without any geometry. Even for approximate answers it can rule out savings from joint encodings. It also explains why one cannot simply multiply state counts in every task with a tolerance or a nonunique correct answer.

## 1. Model and theorem

A task assigns each word $w$ a nonempty set $A(w)$ of legal answers. A deterministic machine reads the word, starting at one fixed state. Its state alone specifies an answer in $A(w)$. It must work at every prefix. Denote the minimum number of states by $M(A)$ and assume this is finite. For a history $h$ write $A_h(w)=A(hw)$ and

$$
m(A)=\min_h M(A_h).
$$

A residual task can always start the original machine from its state after $h$, so $m(A)\le M(A)$. Consider the product of $d$ such tasks. An input names **one** component and appends one letter to its private history. Any interleaving is legal. The response must allow an independent legal answer to each task. Let $N$ be the minimal number of states of an arbitrary joint machine.

**Theorem.** With $M_i=M(A_i)$ and $m_i=m(A_i)$,

$$
\max_j M_j\prod_{i\ne j} m_i\ \le N\le\prod_i M_i .
$$

If all but at most one task have $m_i=M_i$, the product is exact. A sufficient condition is that from every history one can reset the response problem to its initial one, exactly or by a limiting process below.

### Proof

Discard unreachable joint states. Keep only edges labeled by inputs to the first component. The resulting graph has sink strongly connected components. Every vertex reaches such a component and each of these components is closed under every first-component letter. In any sink choose one reachable representative and a history reaching it. On first-component letters alone the sink implements the corresponding residual task. It has at least $m_1$ states.

The **set of sinks itself** implements the product of the remaining tasks. Fix one representative per sink. To initialize, follow first-component letters from the joint start into a sink and on to its representative. To simulate an input to another component, apply it to the current representative and again follow first-component letters to some sink representative. Make all choices fixed. Use that representative's answers for the remaining components.

Every simulated history is a legal interleaving with added letters on the first component only. The answers for all other components are therefore valid. There must be at least as many sinks as the minimum number of states required by the remaining product. Multiply, then iterate in any order leaving component $j$ to the end. Independent machines give the upper bound.

This is an argument about state counts, without a bound on time to compute the transitions. No common internal representation is assumed. For fixed deterministic answers the stronger full product conclusion holds even for transient tasks by taking distinguishing suffixes on just one component.

## 2. Reset in the limit

Suppose every reachable physical state admits a sequence of local continuations along which the physical state converges to the initial state. Suppose further that each finite future has a continuous true response and legality is closed under limits of true responses with the returned answer held fixed. A closed absolute-error ball has this property.

From any residual machine follow the resetting words. Some one of its finite states occurs along an infinite subsequence. Starting the residual machine from that state solves the original task. For each finite future the exact same machine answer is legal along that subsequence, hence at the limit. This proves $M(A_h)=M(A)$ for every $h$.

Repeated zero writes reset a leaky coordinate in this sense, including with a finite driving alphabet containing zero. Thus the per-coordinate counts multiply even when those counts have to be computed by other methods. With deterministic readouts the hypotheses allow the minimum tolerance problem to be studied on one key at a time. In contrast, [a shared decay](gated.md) with every write changes other coordinates, so the sink construction would silently change the other tasks.

## 3. Why both hypotheses matter

Here is a transient example with legal sets. A blank task initially accepts a special blank answer. Its first write gives a pair $(c,i)$ with $c\in\{0,1,2\}$ and $i\in\{0,1,2\}$. All later writes are ignored. The answer must be $(c,j)$ with $j\ne i$. Each color needs two different output labels to cover all three possible forbidden indices. Thus one task needs exactly seven states, including the blank.

For two tasks together, use a blank pair and 18 states remembering the exact first write while only one side has been written. Once both have been written, pick an index $j$ different from both forbidden indices and keep the two colors and that common index. This takes 27 more states. Hence 46 states suffice, strictly below $7^2=49$. No claim that 46 is optimal is needed.

The same example admits a geometric interpretation. Use three widely separated equilateral triangles of side 2, with the three possible true answers of each color at the vertices. Require Euclidean error at most 1. Midpoints cover their two endpoints and no point covers all three vertices. Use a blank point far from the triangles. A returned midpoint opposite vertex $j$ works at every vertex except $j$. The example therefore also occurs with deterministic true answers and bounded error.

An [executable check](../checks/async_check.py) explores all states and transitions of the counterexample, then constructs a joint code whose redundant labels depend on both histories and checks the sink reduction. The [record](../evidence/async_check.json) reports the actual graph sizes. This note concerns independent histories. The [earlier product problem](products.md) concerns partial matrices and fixed linear summaries.
