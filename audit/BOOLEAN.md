# A single bit can preserve a table's entire future test

[State model](SEMANTIC_RANK.md) · [Lean proof tree](RUN.md) · [Compiler](../checks/count_compile.py) · [Tests](../checks/boolean_check.py) · [Evidence](../evidence/boolean_check.json)

Let $P$ be an $m\times n$ partial rational matrix. Its row $i$ has a domain $D_i$ of specified columns. A blank forbids the corresponding letter. A specified zero allows it. On an insertion history with counts $x$, the profile $F_P(x)$ returns each feasible row's dot product and the symbol $\bot$ on every infeasible row. A row is feasible exactly when $\operatorname{supp}(x)\subseteq D_i$.

**Theorem.** With $r$ rows having a nonzero entry, one can construct a Boolean query $b_P$ on $n+r+1$ letters. Embed an original history by assigning zero to all extra counts. Then

$$
 F_P(x)=F_P(y)
 \quad\Longleftrightarrow\quad
 \forall z\in\mathbb N^{n+r+1},\
 b_P(\iota x+z)=b_P(\iota y+z).
$$

The unrestricted state growth exponent is the maximum rank of a fully specified rectangle of $P$. The fixed exponent is its least rational completion rank. At every width, restricting the feasible fixed counter matrices of the bit to their original columns recovers **exactly** the feasible matrices of the table. There is an explicit extension preserving the whole rational image space.

The left side is also future equivalence for the profile. An insertion either invalidates a row forever or adds a known coefficient to its score. The right side ranges over **all** suffixes, including probes on the new letters. With only original inputs the bit always reads false. The information is in the possible future answers.

## A comparison using a suffix

For every row $i$ with a nonzero entry, choose its first nonzero column $j_i$, put $p_i=P_{i j_i}$ and add a private marker $t_i$. Initially ignore the last, shared letter. The query returns true if some marker $t_i$ is present, the entire support lies in $D_i\cup\{t_i\}$, and

$$
 L_i(x)=\sum_{j\in D_i}P_{ij}x_j-p_i x_{t_i}>0.
$$

Two distinct markers force false forever. There is no tie ambiguity. Multiplying each row by a positive common denominator gives an integer test.

Fix a reference $y$ supported on this mask. Write $L_i(y)/p_i=u/d$ in lowest terms with $d>0$. The suffix

$$
 z_i(y)=(d-1)y+(1+\max(-u,0))e_{j_i}+(1+\max(u,0))e_{t_i}
$$

is nonnegative, activates the chosen row and satisfies $L_i(y+z_i(y))=0$. The **same** suffix works for every $x$ on the mask. Its answer on $x$ is precisely $[L_i(x)>L_i(y)]$. The reference may already contain the marker and the pivot may be negative. For example, on $(-2,1)$, $y=(0,1,0)$ gives $z=(2,1,1)$. The reference ties and $x=(0,2,0)$ wins.

The exact length of this witness is $(d-1)\|y\|_1+|u|+2$. Clearing denominators of the specified ratios $P_{ij}/p_i$ bounds $d$ by a row-dependent constant. This gives a linear length bound for fixed $P$, with no claim of a shortest witness or polynomial length in the bit size of $P$. The length estimate here is a direct calculation. Lean verifies the suffix, tie and universal comparison.

To distinguish feasibility itself, start with a feasible history, tie its score and append one letter of positive coefficient. Either the pivot or its marker has positive coefficient. The infeasible history cannot win with this marker. Conversely, equal feasibility and scores on all rows with nonzero entries protect ordinary histories against every suffix in this alphabet.

## Why the shared letter matters

The smaller encoding drops zero-only rows. For the one-row table $(0,\bot)$, the empty history returns a feasible zero and one occurrence of the second letter returns $\bot$. There are no markers. The smaller bit is constant, although the two original profiles differ. Both exponents are zero.

Add one selector $s$ with the following behavior.

- At count zero, run the smaller bit.
- At count $i+1$, with rows numbered from zero, return true exactly if no private marker occurs and the original letters lie in $D_i$.
- After count $m$, always return false.

This restores every status. The selector can ask for any row, including a zero-only or completely blank row. Any future feasibility test on an old prefix is the conjunction of the old feasibility and the suffix feasibility. This proves sufficiency as well as necessity. A finite controller can saturate the selector at $m+1$.

The [selector theorem](../advanced/Selector.lean) works for any Boolean count query and any finite list of support tests. A fixed matrix is feasible after extension exactly when deleting its selector column gives a feasible matrix. The selector column can be arbitrary. Every face containing it has rank zero, since sufficiently many selector events erase all future distinctions. On other faces a common padding aligns supports, preserving all rational hidden directions. This proves the exponent and fixed-map claims even when finite control can inspect the current counters.

## Why the two costs survive

For a set $S$ of allowed prefix letters (a face), let $H_S$ be the rational span of differences of future-equivalent counts supported in $S$. On every original face the smaller bit and the profile give exactly

$$
 H_S=\{v\in\mathbb Q^S:\ \forall i,\ S\subseteq D_i\Rightarrow P_i v=0\}.
$$

The comparison proves one direction. For the other, clear denominators, write the result as a difference of natural counts and add the same padding to both until their supports equal $S$. Every future extension then has the same feasible rows and the same scores. This argument also works for the marker masks using $L_i$. Each original face keeps its rank. A face containing a marker has rank one if covered by its mask and zero otherwise. A nonzero pivot already implies an original rank of at least one. The maximum is unchanged, including the case with no pivots.

For a feasible fixed map $A$ append $-A e_{j_i}$ for marker $t_i$ and zero for the selector. On the mask of row $i$, subtracting the marker count from the pivot coordinate turns a kernel test into the original row test. On ordinary coordinates the extension is exactly $A$. Conversely every feasible extension must pass all the original face tests after restriction. This uses the [all-length online criterion](../advanced/OnlineCriterion.lean), which quantifies over actual word streams and finite control.

For **any** total query on $n$ insertion counts, first take its semantic partial matrix, then the smaller bit. The resulting Boolean query uses at most $n+n2^n$ letters and preserves both exponents, all original face kernels and the fixed-map family under extension and restriction. This is an existence theorem. The semantic matrix uses a choice of projections. An arbitrary program computing the original function need not yield those projections effectively.

The full profile equivalence above starts from a **table**. It need not extend through the preceding compilation of an arbitrary query. For example unary parity and a constant query have the same rational hidden spaces. Their finite distinctions differ. Neither form asserts equal numbers of states on the expanded alphabet at each finite cutoff, equal cost of the finite controller, or an equal distinguishing horizon.

## Checked statements

| Lean module | Main result |
|---|---|
| [FaceTests](../advanced/FaceTests.lean) | `by_tests` gives a common kernel criterion. `block_rank` verifies every face on the table round trip. |
| [BooleanEncoding](../advanced/BooleanEncoding.lean) | Executable masks, pivots, bit, column extension, retraction and equality of images |
| [BooleanSeparation](../advanced/BooleanSeparation.lean) | `compare_score` and `bit_spec` give the suffix comparison and the hidden spaces. |
| [BooleanHistories](../advanced/BooleanHistories.lean) | `ordinary_future` characterizes precisely which rows survive. `lost_status` verifies the counterexample. |
| [BooleanTransfer](../advanced/BooleanTransfer.lean) | `all_maps` and `least_iff` cover every fixed map and rank threshold. |
| [BooleanRanks](../advanced/BooleanRanks.lean) | `base_rank`, `dead_rank`, `marked_rank` and `degree_eq` classify all faces. |
| [Selector](../advanced/Selector.lean) | `future`, `online` and `same_degree` add finitely many support tests. |
| [BooleanProfile](../advanced/BooleanProfile.lean) | `profile`, `full_future`, `full_degree`, `full_restrict`, `full_lift_iff` and `full_least` prove the full claim. |
| [BooleanRepresentation](../advanced/BooleanRepresentation.lean) | `representation` and `model_maps` cover arbitrary count queries. `sparse_bit_equiv` covers the interpreted sparse codes. |

For the fixed-width-three problem, Lean proves many-one equivalence with rational root existence for integer polynomials **on sparse table codes with the specified Boolean interpretation**. It also proves the reduction to dense codes. The undecidability corollary assumes a negative solution to the arithmetic problem. The general translation to and from arbitrary Presburger syntax remains a [written argument](CONSTRUCTION.md). The code-level theorems use a fixed interpretation of table codes, with no oracle for solving completion.

## Run it

Use the [ISL environment](CONSTRUCTION.md) from the repository root.

```sh
PYTHONPATH=checks .venv-isl/bin/python -B - <<'PY'
from count_compile import boolean_table, extend_map, Family
P = ((0, None),)
for full in (False, True):
    query, pivots = boolean_table(P, 2, preserve_profile=full)
    family = Family(query)
    print(query.n, family.q, family.threshold)
    family.fixed(extend_map((), pivots, preserve_profile=full))
PY
```

The two lines are `2 0 0` and `3 0 2`. The status costs finite memory and no unbounded counter. The smaller encoding needs at least one original column in the ISL implementation. The full version also handles zero columns.

The [symbolic tests](../checks/boolean_check.py) check 28 pairs of unbounded prefix relations across 15 specific tables. They also compare 400 face spaces, vary the selector column in 405 tests, and perform 5,012 program and word comparisons across four serialized backends. The [cross-language replay](RUN.md) checks 7,646 bits from the executable Lean definitions against exact fractions and the Python query output. These checks exercise the implementation. They do not verify ISL, the code generator or the Python runtime in Lean.
