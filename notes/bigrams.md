# Counting the missing statistics for bigram vocabularies

Use up to $k$ extra words of length two over $m$ letters in the [segmentation model](locality.md). Write $(m)_a=m(m-1)\cdots(m-a+1)$, zero for $a>m$. The full score rank can be computed from $k,m,K$ without enumerating the $\sum_{i\le k}\binom{m^2}{i}$ vocabularies.

## 1. Which coordinates actually occur?

For a word $w$ of length at least two let $S(w)$ be its set of distinct bigrams. Its mixed endpoint difference is

$$
h_D(w)=(-1)^{|w|}[S(w)\subseteq D].
$$

If some bigram is absent from $D$, an optimal segmentation splits at that cut. No contribution can link both endpoints. Otherwise every subinterval of length $j$ has savings $\lfloor j/2\rfloor$. Taking its second difference proves the identity.

The vectors with coordinates $[S\subseteq D]$ for different attainable nonempty sets $S$ of size at most $k$ are independent. Restrict the dictionary columns to those same sets and order by size. This is a triangular matrix with diagonal ones. Consequently $\rho_K$ counts distinct edge sets $S$ of size at most $k$ that occur as the support of a directed walk spelling a word **longer** than $K$.

Discard unused letters. A graph admits a walk covering its entire edge set if and only if its strongly connected components form a directed path in the condensation, with exactly one edge between each successive pair and no other external edges. A walk cannot return to a component it has left. Conversely inside a component one can cover all edges from any prescribed entry and then reach any required exit. This is the familiar graph perspective on [strings with prescribed sets of short substrings](https://ir.cwi.nl/pub/31869/31869.pdf).

If there is any directed cycle, including a loop, one can repeat it and meet every finite length threshold. Otherwise an edge-covering walk is a simple path of $e$ edges spelling $e+1$ letters. Write $Z(m,k)$ for the number of eligible cyclic sets with at most $k$ edges. We have proved

$$
\boxed{\rho_K=Z(m,k)+\sum_{e=\max(1,K)}^k (m)_{e+1}.}
$$

This is a full-score formula for every $m,k$. When $k\ge1$ and $m\ge k+1$, the value has the same rank. Choice and all winners have rank $\rho_K-[K\le1]$ by the [span calculation](saturation.md#4-where-one-dimension-can-be-saved).

## 2. A recurrence using only the edge budget

The following polynomials count graphs on $n$ specified labels, allowing loops and marking edges by $x$. All calculations may be truncated after $x^k$ and $n=k+1$. Write $S_n$ for strongly connected graphs. Write $C_n$ for assemblies of disjoint strong components with sign $(-1)$ per component. Set $C_0=1$.

Every nonempty graph has a source component. Inclusion-exclusion marking an arbitrary set of source components gives total zero. On $j$ marked labels the signed factor is $C_j$. All edges ending outside these labels are unrestricted, giving $n(n-j)$ possible edges. Separating the component of one fixed label in $C_n$ then yields

$$
C_n=-\sum_{j=0}^{n-1}\binom nj C_j(1+x)^{n(n-j)},\qquad
S_n=-C_n-\sum_{j=1}^{n-1}\binom{n-1}{j-1}S_j C_{n-j}.
$$

This is a standard source-component argument related to [enumerating strong digraphs](https://arxiv.org/abs/1909.01550).

Let $W_n$ count the eligible graphs, including the singleton graph with no edges for the recurrence. Let $B_n$ count them with one vertex in the first component marked. Split off the first component of size $j$ and choose the tail and head of the connecting edge.

$$
W_n=S_n+x\sum_{j=1}^{n-1}\binom nj j S_j B_{n-j},
\qquad
B_n=nS_n+x\sum_{j=1}^{n-1}\binom nj j^2 S_j B_{n-j}.
$$

The acyclic term on $n$ active letters is $n! x^{n-1}$. Subtract this term, sum coefficients through degree $k$, then multiply by $\binom mn$ and sum over $1\le n\le\min(m,k+1)$ to get $Z(m,k)$. The cost with ordinary polynomial multiplication is $O(k^4)$ arithmetic operations, plus the binomial factors on $m$. The bound is polynomial in the numerical budget $k$ and the bit length of $m$.

## 3. Two entries

For $k=2$ the cyclic cases are a loop, a directed two-cycle, and a loop with one entering or leaving edge. This gives

$$
\rho_K=m+\tfrac52(m)_2+[K\le1]\,(m)_2+[K\le2]\,(m)_3 .
$$

|Alphabet|No free counts|Bigrams supplied|Trigrams or longer supplied|
|---:|---:|---:|---:|
|4|70|58|34|
|26|17,901|17,251|1,651|
|256|16,809,856|16,744,576|163,456|

These are growth exponents for fixed alphabets and unbounded input length. They are not estimates of actual bytes for those alphabets. [The program](../checks/bigrams.py) also computes sparse feature contributions. [Checks](../checks/bigram_check.py) compare the recurrence with direct walks, compare small cases with automata and separately test the endpoint formula. See the [record](../evidence/bigram_check.json).
