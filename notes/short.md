# A small set of words testing all transition weights

Fix the transition graph and $K$. A scalar weighting is **local up to bounded error** if a function of the counts $H_K$ approximates its sum uniformly over all words with error bounded independently of length. The [state theorem](sideinfo.md) gives an algebraic test. Here we bound the size of a set of actual inputs testing that property, simultaneously for **all** weightings of the graph.

**Theorem.** On a strongly connected complete machine with $q$ states and $b$ letters, put $j=K-1$ and let $c_j$ be the number of same-past blocks. One can construct exactly $(q-c_j)(b-1)$ pairs of words, each word of length at most

$$
j+2q^2(3j+2q-1)+q-1.
$$

Each pair consists of two loops from the initial state, with identical first and last $j$ letters and identical $H_K$. A weighting is local up to bounded error if and only if its scores agree on all test pairs. Fewer pairs cannot suffice for a test of this form. The algorithm takes polynomial time in the transition table and $K$ when writing the words explicitly.

A discrepancy of one unit already suffices for rejection. Concatenating the two alternatives independently produces words with the same counts and arbitrarily large score differences. This test concerns uniform bounded error, a weaker requirement than exact recovery from the counts alone.

## 1. Signed circuits on actual pairs

Consider **ordered** pairs sharing some past of length $j$, without taking the equivalence closure. They form a set $P$. The image of a pair under any letter is in $P$. Include each labeled transition with reward $w(p,a)-w(t,a)$. Traverse edges in either direction, negating the reward on a reverse step.

**Lemma.** The span of rewards of signed circuits is $V_K$ of the state theorem. Directed cycles alone may give a strictly smaller span $D$.

A scalar direction with a state potential making the corrected rewards local has zero sum on every signed circuit. For the converse fix a scalar weighting with zero sum on every signed circuit. Integrating in the undirected graph gives a potential $\Delta$ on ordered pairs satisfying

$$
\Delta(p,t)-\Delta(pa,ta)=w(p,a)-w(t,a).
$$

Take its skew part by subtracting the swapped potential and dividing by two. This leaves the equations unchanged. The issue is that an arbitrary skew potential on pairs need not be a difference of individual state potentials.

## 2. Descent to a state potential

For triples in a common image $Q_s=\{ps:p\in Q\}$ with $|s|=j$, define

$$
T(p,t,r)=\Delta(p,t)+\Delta(t,r)-\Delta(p,r).
$$

This is alternating and is preserved by every simultaneous letter, since the three reward differences telescope. The conclusion holds for arbitrary simultaneous words by iteration.

Choose a word $v$ of length at least $j$ with image $S=Q_v$ of minimum size over all words. One may append letters to a minimum-image word without reducing its size. All pairs and triples of $S$ are therefore in the domains above. On $S$ identify $x,y$ when $T(x,u,z)=T(y,u,z)$ for all $u,z\in S$. By alternation $T$ descends in all three arguments to these classes. Fix a set $R$ of representatives, one for each class.

For a fixed $Q_s$ and letter $a$, both maps

$$
\phi(p)=pv,\qquad \psi(p)=pav
$$

take $Q_s$ **onto** $S$. Their images are subsets of $S$ of at least its size by minimality. Both preserve $T$. The induced equivalence relations on $Q_s$ are identical. Indeed, $\phi(p)$ and $\phi(t)$ are identified exactly when the two first-argument slices of $T$ on $Q_s$ agree, by surjectivity. The same statement holds for $\psi$. Thus the assignment $[\phi(p)]\mapsto[\psi(p)]$ is a permutation of the classes of $S$ preserving the descended $T$.

Consequently

$$
J(p,t)=\frac1{|R|}\sum_{x\in R} T(pv,tv,x)
$$

satisfies $J(p,t)=J(pa,ta)$ on every actual pair. The use of distinct classes matters. A permutation of classes need not preserve their multiplicities.

Let $b(y)$ be the average of $\Delta(y,x)$ over $x\in R$. Expanding the sum gives $J(p,t)=\Delta(pv,tv)+b(tv)-b(pv)$. Telescoping along $v$ now gives

$$
\Delta(p,t)-J(p,t)=f(p)-f(t),\qquad f(p)=F_p(v)+b(pv).
$$

The left side still solves the original equations because $J$ is invariant. Hence the corrected rewards are equal on all actual pairs, and by transitivity on the entire blocks. The state-potential test proves the lemma by taking annihilators. Finding the auxiliary word $v$ is unnecessary in the algorithm.

## 3. From the graph to the tests

Give every transition its own unit weight. For these universal edge coordinates the dimension of $V_K$ is $(q-c_j)(b-1)$ by the [inverse calculation](inverse.md). Fundamental signed circuits of a spanning forest have at most $q^2$ edges and coefficients of magnitude one. Choose a basis among their reward vectors.

Each signed circuit has zero incidence on ordered pairs. Mapping a vertex $(p,t)$ to $e_p-e_t$ shows the corresponding relation on the state equations has zero boundary too. Apply the two-loop insertion construction in [Section 5](sideinfo.md#5-matching-lower-bound-with-real-words). Every circuit edge is already an actual pair, so no chain expansion is needed. Each edge uses two loops per side, each of length at most $(q-1+j)+1+(2j+q-1)$. Include $j$ letters to the lifted root and at most $q-1$ letters back to the initial state. This proves the length bound.

Each tested equality is a single linear constraint on transition weights. The local space has codimension $(q-c_j)(b-1)$, as established by the universal calculation. This proves minimality of the number of equality tests.

[short.py](../checks/short.py) constructs the probes using the transition graph alone when given unit edge coordinates. With general vector weights it selects a basis after applying the weights. [The recorded checks](../evidence/sideinfo_check.json) include 2,288 pairs for universal binary tables and 938 for seeded vector-valued machines. They verify short counts, the exact predicted discrepancy and the length bound directly.
