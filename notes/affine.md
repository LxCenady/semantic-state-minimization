# Computing optimal state counts from future observations

A device reads a finite word and must give the prescribed answer whenever stopped. Suppose its designer knows the stream will end by time $H$. How many distinct states must the device already have used across **all** prefixes of length at most $N$, where $0\le N\le H$? What happens if it must also support every longer future?

For a vote with two sides and ties going to the first side, the answers are $\min(2N+1,H+1)$ and $2N+1$. For two counters with operations "increment the first" and "swap", revealing only the first counter, the first answer at $N=H\ge1$ is $H+1+(H-1)(H-2)/2$. The two machines have different growth degrees even though both expose just one number.

We give an effective construction for a class of integer-register programs. It returns optimal counts for both questions and state transitions that attain them. [The possible limiting curves](profiles.md) admit an inverse construction over a binary alphabet. [One change in the allowed updates](moments.md) allows arbitrary rational gaps between the two growth exponents.

## 1. Scope and terminology

Fix a finite alphabet, a total function $F$ from finite words to answers and a deterministic one-pass machine. Its state includes all persistent information. It receives no free clock. Answers and transitions can depend on the state, and transitions can also depend on the new symbol. In the bounded problem the design may depend on $H$. Let

* $M_H(N)$ be the least number of distinct states reached on the ball of words of length at most $N$, over machines correct through $H$.
* $U(N)$ be the analogous minimum over machines correct forever, which may use infinitely many states.

These are cumulative counts over words. They measure neither the number of states visited along one run nor the width of a layer with a free position index. Bits are the ceiling of the base-two logarithm. For Boolean output $M_H(H)$ is the classical **deterministic automaticity** of the language. See [Shallit and Breitbart](https://doi.org/10.1006/jcss.1996.0046) and [Glaister and Shallit](https://cs.uwaterloo.ca/~shallit/Papers/auto3.pdf). The bounded residual argument below uses the same idea as the dissimilarity sequence in [Câmpeanu, Sântean and Yu, Theorem 3](https://cs.smu.ca/~nic.santean/art/coverwia.pdf#page=8).

The input to the effective construction is a finite control with zero initial integer registers. Each control and letter specify a next control and a simultaneous update

$$
x\longmapsto A x+b
$$

with integral constants. Updates do not test registers. The products of the linear parts form a finite monoid. The output at each control is a total, single-valued Presburger relation on registers and answers, using integer addition, comparisons, constant coefficients, congruences and quantification. A finite alphabet of answers, one integer or a fixed tuple are all allowed. An invalid word must have a specified answer. Allowing a machine to choose arbitrarily among several acceptable answers would change the compatibility argument. See [finite menus](memory.md) for the separate tie-insensitive exponent theorem.

This includes signed permutations, resets and simultaneous copies with at most one signed source per destination, along with arbitrary translations. An additive menu can use a finite control for surviving actions, one total per action and a deterministic readout. It also includes examples where two permutations of the same events have different observations.

**Theorem.** The bivariate function $M_H(N)$ and the function $U(N)$ have effectively computable rational generating functions and are piecewise quasipolynomial. A single machine for each $H$ attains all its cutoffs simultaneously. One horizon-independent machine attains every $U(N)$. For a computable integer $d\ge0$,

$$
M_H(H)=\Theta((H+1)^d),\qquad U(H)=\Theta((H+1)^d).
$$

Both are eventually quasipolynomials. For $d>0$ both have positive rational leading coefficients independent of residue, and for $d=0$ both stabilize to the same constant. Finite control and $d$ integer coordinates of magnitude $O(H+1)$ suffice on prefixes through $H$ for the uniform machine. A transition of the packed machine may use Presburger case distinctions. The optimum compares all deterministic machines, including nonlinear ones.

## 2. The first horizon that forces a distinction

Order histories by length, then break ties consistently. A history $u$ covers $v$ at horizon $H$ when $|u|\le|v|$ and the answers at $uz$ and $vz$ agree for all $|z|\le H-|v|$. Keep $v$ if $|v|\le H$ and no earlier history covers it. Call retained histories names. Coverage is transitive in this direction. Every history within range has a covering name, and distinct names must reach distinct states in any correct machine. For two names the earlier one fails to cover the later one, so a common legal suffix distinguishes them.

Start in the empty name. From a name $u$ on symbol $c$, take any name covering $uc$. Use the answer at the stored name. At the boundary $|u|=H$ the transition can be arbitrary. After a history $v$ the stored name covers $v$, since extension by a common symbol preserves coverage and coverage composes. In particular its length is at most $|v|$. On an actual name $v$ the machine must store $v$ itself. A different covering name of the same length would be equivalent at that depth, and the later of the two would have been discarded.

Thus the same machine reaches precisely the names of length at most $N$ for **every** $N\le H$. [Cutoffs.lean](../lean/Cutoffs.lean) verifies the construction and lower bound, with five [axiom reports](../evidence/Cutoffs-check.txt). It assumes an injective length-respecting numbering of words. This part needs no assumptions on how $F$ is computed.

With all suffixes allowed the same argument gives the ordinary right congruence. Call the least representatives permanent names. Each finite-horizon name is permanent. For a permanent name $v$ put

$$
a(v)=|v|,\qquad
b(v)=|v|+\max_{u<v}\min\{|z|:F(uz)\ne F(vz)\},
$$

with empty maximum zero. All these minima exist and the predecessor set is finite. A name first becomes necessary exactly at $H=b(v)$. Indeed every earlier history is available by $a(v)$. Consequently

$$
\boxed{M_H(N)=\#\{v:a(v)\le N,\ b(v)\le H\},\qquad U(N)=\#\{v:a(v)\le N\}.}
$$

The multiset of pairs is intrinsic. Two finite differences in $N,H$ recover its multiplicities, with the convention $M_H(N)=M_H(H)$ when $N>H$. The identity of individual names may depend on the tie order. The construction does not require a bounded machine to recover forgotten distinctions if its horizon is later extended.

## 3. Computing the two times

Use reachable keys $(a,p,x)$ consisting of length, control and registers. Order them lexicographically, length first. Words that reach one key have identical future answers. Refining key order within coincident words has no effect on the counts.

**Reachability.** For each final control start a reverse walk with matrix $B=I$. Traversing an update $(A,b)$ backwards records weight $(1,Bb)$ and changes $B$ to $BA$. After a whole walk the sum is the length and translation, and $B$ is the total linear part. There are only finitely many augmented vertices. Sums of walk weights between two fixed vertices form an effective semilinear set. For example, eliminate states with union, Minkowski sum and star. For a linear set $c+P^*$ its additive star is $\{0\}\cup(c+(\{c\}\cup P)^*)$. The star of a union is the sum of stars. Negative translations cause no problem.

This is a specialization of finite-monoid affine reachability. See [Blondin, Haase, Mazowiecki and Raskin, Theorem 4.1](https://arxiv.org/pdf/1909.12386#page=11) and the related [affine Parikh automata model](https://doi.org/10.1051/ita/2012013).

**Distinguishability.** Run two control and register configurations on the same future letters. Their paired linear parts are block diagonal and still form a finite monoid. The walk construction gives a finite list of possible final controls and linear parts, each with a semilinear set of suffix lengths and translations. Existentially demand two different final answers, optionally limiting suffix length to $H-a(v)$. This is a Presburger test even for different initial controls. It would be unsound to choose one independent suffix per configuration.

**Counting and transitions.** Exclude keys covered by earlier reachable keys using that test. The remaining set of $(v,H)$ is Presburger, as are the permanent names and the graph of the least $H$ for each. Each ball is finite. Readout and normalization to the earliest covering key are Presburger as well. Composing one update with normalization gives a transition. For the uniform machine use all suffixes. The length parameter in a stored name is its shortest representative length, which can decrease on an update.

By [Woods, Theorem 1.10](https://www2.oberlin.edu/faculty/kwoods/research/Presburger_full.pdf#page=3), the asserted counts are piecewise quasipolynomial with rational generating functions. Signed coordinates can be separated into orthants. Here is a direct way to get the degrees, the leading terms and the two-variable series.

## 4. From a definable set to a memory bound

Decompose the graph of $(v,b(v))$ into finitely many disjoint sets $c+\sum_{i=1}^k\mathbb N p_i$ with linearly independent integral periods in each. See the semisimple decomposition in [Dao et al., Theorem 2.10](https://www2.oberlin.edu/faculty/kwoods/research/Presburger_multigraded.pdf#page=12). Existence and decidability of Presburger equivalence suffice for effectiveness by enumeration. More efficient decompositions may be preferable.

Write $A_i,B_i$ for the coordinates of $p_i$ in $a,b$. Then $B_i\ge A_i>0$. A zero $A_i$ would give infinitely many keys at one length or multiple times for one key. A negative $A_i$ or $B_i-A_i$ would eventually violate $0\le a\le b$. For this piece the series for pairs of times, retaining multiplicity, is

$$
\frac{X^{a(c)}Y^{b(c)}}{\prod_i(1-X^{A_i}Y^{B_i})}.
$$

Sum these terms and divide by $(1-X)(1-Y)$ for the cumulative counts on the full quadrant. To count $U(H)$ instead, replace all weights by $A_i$, use $a(c)$ as the base and sum cumulatively in one variable. For $M_H(H)$ use only $B_i$ and $b(c)$.

Take $d$ to be the largest $k$. A top-dimensional piece contributes

$$
\frac{H^d}{d!\prod_i A_i}+O(H^{d-1})
\quad\text{and}\quad
\frac{H^d}{d!\prod_i B_i}+O(H^{d-1})
$$

to $U(H)$ and $M_H(H)$ respectively. This follows by covering the simplex by unit cubes, with only a bounded-width boundary layer in error. Lower-dimensional pieces are of smaller order. A finite graph gives eventual equality. Each permanent name can be stored as a piece index and at most $d$ period coefficients, each at most its reach length. Decode, apply the prescribed transition, normalize, and recover the unique coefficients. All these graphs are Presburger. Thus one gets $d\log_2 H+O(1)$ persistent bits without any bound on compilation cost. No polynomial description-size guarantee is implied.

The proof after Section 2 also applies to any effective Presburger presentation with finite length fibers, length-respecting key order, definable deterministic updates and a definable common-suffix disagreement test including a suffix-length bound. A finite matrix monoid is one sufficient way to get these hypotheses.

## 5. Reproducible checks

[affine.py](../checks/affine.py) uses integer-set operations in islpy. It constructs reachability, common-suffix disagreement, representatives, first horizons and transition relations. Its degree routine projects away the horizon and measures the maximum dimension of the projected recession cones of nonempty pieces of the permanent names. For each lifted rational polyhedron with an integer point the projected integral recession directions span the projected recession space. Taking their nonnegative combinations gives the lower bound. A bounded polytope plus the cone gives the upper bound. Taking a dimension of the hull of the entire union could overcount.

[affine_check.py](../checks/affine_check.py) compares 495 cutoff counts against full residual trees on 11 machines, with 24,887 prefix occurrences. On 36 small cases it also checks against all binary Boolean machines with up to three states, reporting a lower bound of four if none suffice. It checks the relational simulation for both semantics symbolically at all horizons and verifies nesting by reconstruction from the first horizon. [Recorded results](../evidence/affine_check.json) use islpy 2026.2.2. The symbolic inclusions certify correctness relative to the supplied machine. They do not formalize Presburger elimination in Lean. The program keeps explicit representative keys. The packing and disjoint-series construction above are mathematical algorithms. The reference implementation has a reverse graph size guard and targets small examples.

For the vote, the permanent names have integer margins. At positive margin $j$ the two times are $(j,2j)$, and at negative margin $-j$ they are $(j,2j-1)$. The root has $(0,0)$. For the swap machine the shortest length for visible count $x$ and hidden count $y$ is $a=x+y+\mathbf 1_{y>0}$. If $y=0$ the visible count alone separates the key from earlier ones. Otherwise one additional swap is necessary and sufficient to distinguish it from $(x,0)$ and all earlier keys. These formulas explain the initial examples.
