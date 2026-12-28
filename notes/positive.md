# One adaptive counter, a supplied three-counter plan and the question of two

Let an input table have nonzero entries, with each blank a separate unconstrained value. Denote by $q$ the maximum rank of a fully prescribed rectangle and by $c$ the least rational completion rank. By [the stream theorem](memory.md) $q$ is the adaptive memory exponent for a score profile. By [the fixed-counter theorem](fixed.md) $c$ is the least number of rational linear counters with permanent definitions, even with unrestricted finite control.

**Claim.** Over the rationals, the following promise problem is polynomial-time many-one equivalent to deciding whether a finite system of integer polynomial equations has a rational solution.

* Every prescription is **1 or 2**. There are at most **five** per row and per column.
* Every fully prescribed rectangle has rank at most **one**, and $q=1$.
* A rational width-three factorization is supplied and $c\ge2$.
* Decide whether $c=2$.

This separates two design questions on the very same inputs. A single adaptive counter suffices for every table in the reduction. There is always an explicit construction with three fixed counters. Removing one of the three is as hard as the rational feasibility problem. The decision concerns all stream lengths. The number of states in the finite control can depend on the input table.

The equivalence is unconditional. Taking the negative solution to Hilbert's tenth problem over the rationals from the [October manuscript, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf) or the [December number-field preprint](https://arxiv.org/abs/2612.08971v2) as input makes the decision undecidable. No new arithmetic undecidability theorem is claimed here. The same reduction and proof of equivalence work over the reals with real feasibility in place of rational feasibility.

## 1. Relation to earlier reductions

[Shitov](https://arxiv.org/abs/1611.01559) gives a rank-three completion reduction. [Ganz, *Rank-Two Matrix Completion*, December 2026, Theorem A](https://hexagonmath.org/pdf/2612.06308#page=3) gives rank two with observations 0 and 1 and at most four per row or column. The paper is identified as AI-derived in its [catalog record](https://aixiv.online/abs/2612.09211). Its six-cycle construction is the basis for the starting problem. Section 6 includes the elementary gate identities used here so the rational reduction can be checked directly.

The additional task is to eliminate **all** prescribed zeros and **all** rank-two fully known rectangles while keeping bounded incidence and an explicit three-dimensional solution. We use a periodic array whose two-dimensional solutions must copy a vector exactly. A third coordinate permits every copy to vary separately. We give up the four-observation bound of the earlier construction.

In the rest of this note write a rank-two factorization as row vectors $u_i$ and column vectors $v_j$ with $u_i v_j=M_{ij}$ on prescriptions. The blank values may be arbitrary rational numbers. Positivity refers only to known entries.

## 2. Erasing prescribed zeros

Start with a binary rank-two instance. Delete each row or column with no incident one, since a zero vector satisfies it. Any remaining endpoint is nonzero in every solution. For the empty instance use a single one. To force a scalar at an old pair $(i,j)$, add two private rows and two private columns. Their intersection is an invertible prescribed block $B$. Prescribe the old row against the two new columns as $r$, and the two new rows against the old column as $c$. Rank two forces

$$
 u_i v_j=rB^{-1}c.
$$

Conversely any nonzero endpoints with that scalar extend. Let $y=B^{-1}c$. Choose an invertible matrix $L$ with $u_i L=r$ and $L y=v_j$. For a zero pairing use a basis starting with $y$ and a second vector evaluated to one by $r$, and the analogous basis starting with $v_j$ for $u_i$. For a nonzero pairing choose the second vector in the respective kernel. Map the first basis to the second. The new columns are $L$ and the new rows $BL^{-1}$.

Replace each old zero by

$$
 B=\begin{pmatrix}1&1\\1&2\end{pmatrix},\quad r=(2,1),\quad c=(2/3,2)^T .
$$

Here $rB^{-1}=(3,-1)$, so the forced value is zero. The single $2/3$ is itself replaced by a private copy of the construction with

$$
 B'=\begin{pmatrix}1&2\\2&1\end{pmatrix},\quad r'=(1,1),\quad c'=(1,1)^T .
$$

Thus a prescribed zero is replaced by 15 positive observations, all 1 or 2. Extensions use disjoint private indices. Call the resulting table $B_+$.

## 3. A table that forces exact copies

Let $m\ge1$. Use the same index set $\mathbb Z_4\times\mathbb Z_{4m}$ for rows and columns. At column $(a,b)$ put prescriptions in the four rows $(a+i,b+j)$, $i,j\in\{0,1\}$, with modular indices. Write $t=(a+b)\bmod4$ and use the entry

$$
 2^{\lfloor(t+i+j)/4\rfloor}.
$$

Call this table $T_m$. It is a scaling of the strict product $C_4(2)\otimes_s C_{4m}(2^m)$. Multiply original row $(a,b)$ by $2^{\lfloor(a+b)/4\rfloor}$ and column $(a,b)$ by its reciprocal. The wrap factors cancel exactly. All known rectangles have rank one as in the [cycle comparison](dimension.md). Horizontal and vertical gains are $2$ and $2^m$, so rank one is impossible.

A width-two solution assigns row $(a,b)$ the first unit vector if $t<2$ and the second otherwise. The column is $(1,1)^T$ if $t<2$ and $(2,1)^T$ otherwise. In particular all rows

$$
 R_j=(j\bmod4,j\bmod 4m),\qquad j=0,2,\ldots,4m-2,
$$

equal the first unit vector. Call these the ports. A change of basis can give all ports any one nonzero vector. Transpose the table for column ports.

**Rigidity lemma.** In every width-two solution of $T_m$ all $2m$ row ports are exactly equal, including their scale.

Use the [graph of proportionality classes and signed edge counts](periods.md#3-necessity-from-paths-in-a-graph). Let $a,b$ be the horizontal and vertical count vectors based at $(0,0)$. They are proportional by the commuting-square argument, and their gains are $2,2^m$. Hence $b=ma$. Indeed an integral relation between the vectors gives a relation between these two powers of two, which fixes their ratio. We have $\|a\|_1\ge4$.

Travel along the diagonal for $4m$ row steps, passing at step $j$ through the column indexed by $R_j$ from $R_j$ to $R_{j+1}$, now allowing odd $j$. Its count vector is $ma+b=2ma$ by expansion of each step and commutation. Its total number of edge traversals is $8m$. Thus

$$
 8m\ge2m\|a\|_1\ge8m.
$$

There is no cancellation of opposite uses of an edge. The nonzero integral circulation $a$ has length four on a simple bipartite graph, so it is one directed four-cycle. All diagonal steps must follow that oriented cycle. In two consecutive row steps the walk returns to the same row class with count vector $a$. The gain using representative labels is two.

The actual prescribed ratio at one step is one at even $j$ and two at odd $j$, so the gain using actual vectors over two steps is also two. Along any walk the difference between the actual and representative products is precisely the ratio of the final row scale to the initial one. That ratio is therefore one. This proves the lemma.

[Periods.lean](../lean/Periods.lean) verifies the ordered pair count invariant, proportionality minors and the no-cancellation implication. The graph construction and the argument turning the four-cycle into vector equality are mathematical arguments above. See [axiom reports](../evidence/Periods-check.txt).

## 4. The sparse output and its third coordinate

For each row of $B_+$ with $k$ prescriptions, take its own $T_{\lceil k/2\rceil}$. Assign a different row port to each incidence. For each column do the same with a transposed table. Initially all these private tables have disjoint row and column sets. For each prescription of $B_+$ put its value at the crossing of the two assigned ports. There are no other requirements between tables.

* A solution of $B_+$ extends by independent changes of basis in every private table, since each required port vector is nonzero. Conversely any width-two solution gives a solution of $B_+$ by the rigidity lemma.
* Every private row or column has degree four and receives at most one external observation. The external observations form a matching. Any four-cycle using an external edge would need a second external edge between the same two tables, since adjacent external edges are impossible. There is at most one edge between two tables. Thus every fully prescribed two-by-two rectangle has rank one. All prescriptions are nonzero, so every fully prescribed rectangle has rank one.
* Put the canonical solutions of all tables in the first two coordinates. On a private table for a row, give all its internal columns third coordinate zero. On a table for a column, give all its internal rows third coordinate zero. Give the column port at each external edge third coordinate one and the row port the required value minus the pairing in the first two coordinates. All these choices are independent and satisfy the external entries. Set unneeded coordinates to zero. This is a supplied width-three solution with small integer entries.
* The number of new indices and observations is linear in the original number of listed observations. The two-dimensional completion question for the output is equivalent to the starting problem. The reverse translation to polynomial equations uses two unknown coordinates per vector and one bilinear equation per observation.

This proves the promised equivalence using the prior binary reduction. The construction itself does not have to solve the equations. It always produces its width-three solution.

## 5. Decisions and strictly positive payoffs

The profile theorem already applies directly. For value queries give each row a private event of payoff one accepted only by that row. It is then the only surviving action on its enlarged domain. The new score column can be obtained by scaling any completed column prescribed in that row to value one there. Both ranks remain unchanged. Every event still has at most five accepting actions.

For deciding **any** maximizing action, make two actions per row, with identical domains enlarged by a private event. At ordinary positions with entry $a$ give them respective payoffs $1+a,1$. On their private event use $1,2$. Thus **all permitted payoffs belong to $\{1,2,3\}$**. Each action accepts at most six letters and each letter permits at most ten actions. At a support with no feasible action use the distinguished empty answer.

Subtract the common baseline of one on ordinary letters and two on private letters. The two actions now score the original row extended by $-1$ on its private event, and zero, respectively. On the full domain of that pair both are exposed on positive inputs. The ordinary entries favor the first action and the private marker can favor the second. On any smaller support all required differences lie in the span of the surviving extended rows. Exactly as in the [realization lemma](fixed.md), the private columns preserve $q$ and $c$ and all additional differences are linear combinations on their domains. Thus any maximizing choice and the winner set inherit the same gap. The choice lower bound permits arbitrary tie breaking.

The costs concern exact deterministic machines with unrestricted finite control. One adaptive counter means a counter whose definition can change with the control state. A fixed counter is a rational linear form in the counts whose coefficients do not depend on time or control state. This distinction is essential.


## 6. A self-contained binary starting reduction in characteristic zero

The arithmetic mechanism uses six-cycles of ones and zeros identifying projective directions, as in [Ganz, Sections 8–9](https://hexagonmath.org/pdf/2612.06308#page=29). Here are explicit gates for unrestricted variables over $\mathbb Q$ or $\mathbb R$. There is no small-degree requirement before Section 4.

Prescribe a two-by-two identity. After a basis change its two rows and columns are the standard bases. A finite scalar $x$ has a row $(x,1)$ and a column $(1,-x)^T$. Force each displayed one by an anchor pairing and prescribe their mutual pairing zero. Use the second anchor row and first anchor column for zero, the first row and second column for infinity, and a further one prescription to fix the scalar one. A fresh row occurrence of $x$ is constrained by a zero against its scalar column, and a fresh column occurrence by a zero against its scalar row. Each occurrence below is incident to a one, so the directions are exact. This works for infinity as well.

Take three row labels $a,b,c$ and three column labels $u,v,w$. Use fresh occurrences. Prescribe ones at $(a,u),(b,v),(c,w)$ and $(a,w),(b,u),(c,v)$. Let $[a,u]$ denote the reference pairing. For finite labels it is $a-u$, and with just one infinity it is one in these anchor conventions. The six occurrence scales exist precisely when all six pairings are nonzero and

$$
 [a,u][b,v][c,w]=[a,w][b,u][c,v].
$$

This follows by propagation around the cycle. Every cycle uses fresh occurrence indices even if scalar labels repeat.

* **Addition.** Rows $(x,\infty,y)$ and columns $(z,0,\infty)$ give $x=y+z$ with guard $y\ne0$. To remove the guard, impose $a=h+x$, $b=h+y$, $a=b+z$ with a fresh $h$. Choose $h$ outside $\{0,-y\}$ to extend any true equality. Every satisfying assignment implies the equality by subtraction.
* **Multiplication.** Rows $(1-x,\infty,1-y)$ and columns $(1-z,0,1)$ give $(z-x)(-y)=(-x)(1-y)$, hence $x=yz$. The guards reduce to $y\notin\{0,1\}$ and $z\ne0$ for a true product. Form the three complements by addition. For unrestricted inputs introduce $u,v$ and form $a=y+u$, $b=z+v$. Use the guarded gate for $ab,av,ub,uv$, then impose $x+av+ub=ab+uv$. One can choose $u,a$ outside $\{0,1\}$ and $v,b$ nonzero, avoiding only finitely many values. Conversely expansion forces $x=yz$.

Build integer constants by doubling and addition. Negative values and equality can be specified by rearranging an addition. A circuit for a polynomial system now gives a binary partial matrix of polynomial size, and a solution is equivalent to a rank-two completion. In particular the contribution of Sections 2–5 can be checked independently of any number-theoretic theorem and without relying on the full scope of the earlier rank-two preprint.

## 7. Replay

[arithmetic.py](../checks/arithmetic.py) generates the binary observations with or without a known solution. [positive.py](../checks/positive.py) eliminates zeros, makes the periodic copies, constructs the unconditional width-three factorization and can extend and project a supplied two-dimensional witness. [positive_check.py](../checks/positive_check.py) compares the guarded gates on 1,331 scalar triples, tests 6,400 endpoint assignments, checks the diagonal walks on five sizes and constructs both small positive and negative instances. [The record](../evidence/positive_check.json) includes the equation $x^2=1$ compiled symbolically, solved using the supplied witness $x=-1$, transformed by a change of basis and decoded. It also includes a negative instance from the three-by-three identity. Exhaustive small height checks concern the indicated height construction, not every rational factorization. No numerical completion search is used to certify infeasibility.
