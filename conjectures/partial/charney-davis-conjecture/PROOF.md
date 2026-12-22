# The Charney–Davis inequality for flag 5-spheres

The [Charney–Davis conjecture](https://www.proofatlas.ai/open-problems/#problem-charney-davis-conjecture) asserts that $(-1)^kh_L(-1)\ge0$ for every flag triangulation $L$ of a $(2k-1)$-sphere. This folder treats the first open case $k=3$.

For a flag $5$-sphere $L$ write $`h_L(t)=\sum_{i=0}^3\gamma_i(L)\,t^i(1+t)^{6-2i}`$. Then $(-1)^3h_L(-1)=\gamma_3(L)=h_3-2h_2+2h_1-2h_0$, which is a linear function of the face numbers of $L$. The case $k=2$, $\gamma_2\ge0$ for flag $3$-spheres, is the theorem of Davis and Okun.

**Proved.**

1. Doubling identity. Let $S\subset L$ be an induced $4$-sphere that splits $L=B\cup_SB'$ into two $5$-balls, and let $D(B)=B\cup_SB$ be the double. Then $D(B)$ and $D(B')$ are flag $5$-spheres and

   $`\displaystyle \gamma_3(D(B))+\gamma_3(D(B'))=2\gamma_3(L).`$
2. Edge moves. Subdividing an edge $e$ of a flag $5$-sphere raises $\gamma_3$ by $\gamma_2(\mathop{\mathrm{lk}}e)\ge0$. Contracting an edge $e$ keeps the sphere flag exactly when $e$ lies in no induced $4$-cycle, and then lowers $\gamma_3$ by $\gamma_2(\mathop{\mathrm{lk}}e)$.

**Open.** $\gamma_3(L)\ge0$ for every flag $5$-sphere $L$.

## Proof

**Step 1. The doubling identity.** Face numbers are additive over the decomposition: $f(L)=f(B)+f(B')-f(S)$ and $f(D(B))=2f(B)-f(S)$, $f(D(B'))=2f(B')-f(S)$. Hence $f(D(B))+f(D(B'))=2f(L)$. All three complexes are $5$-spheres, and $\gamma_3$ is the same linear function of the face numbers for each of them, which gives the identity. Since $S$ is induced, a clique of $D(B)$ lies in one copy of $B$, so $D(B)$ is flag.

**Step 2. Edge moves.** For an edge subdivision $L'$ of a flag sphere $L$ one has $`h_{L'}(t)=h_L(t)+t\,h_{\mathop{\mathrm{lk}}e}(t)`$, so $`\gamma(L')=\gamma(L)+t\,\gamma(\mathop{\mathrm{lk}}e)`$. The link of an edge in a flag $5$-sphere is a flag $3$-sphere, so the change of $\gamma_3$ is $\gamma_2(\mathop{\mathrm{lk}}e)$, which is nonnegative by Davis–Okun. Edge contraction is the inverse move; by the criterion of Lutz and Nevo it preserves flagness exactly when $e$ lies in no induced $4$-cycle.

**Remark.** If some flag $5$-sphere had $\gamma_3<0$, then in any splitting along an induced $4$-sphere one of the two doubles would have $\gamma_3<0$ as well. A descent proof would contract edges with $\gamma_2(\mathop{\mathrm{lk}}e)>0$; the experiments below show that this is blocked by induced $4$-cycles.

## Experiments

The programs in [experiments](experiments/) search flag $5$-spheres given by adjacency bitmasks. Each starts from known spheres and applies flag edge subdivisions and contractions, which preserve the PL type, and computes $f$, $h$ and $\gamma$ by clique enumeration. They check Dehn–Sommerville symmetry and that every $4$-face lies in exactly two facets.

| File | Content |
|---|---|
| [doubling.c](experiments/doubling.c) | Random moves from the boundary of the $6$-dimensional cross-polytope and joins of three cycles, up to $32$ vertices, with a search for doublings |
| [contraction.c](experiments/contraction.c) | Alternating subdivision and contraction cycles up to $64$ vertices, starting from the join of two icosahedra, $\gamma=(1,12,36,0)$ |
| [ball_doubling.c](experiments/ball_doubling.c) | Splittings along induced $4$-spheres of joins of two flag $2$-spheres and their subdivisions |

Observations from these searches:

* About $18{,}000$ spheres with at most $32$ vertices and $1{,}200$ subdivision–contraction cycles up to $64$ vertices gave minimum $\gamma_3=0$.
* Of $1{,}190$ spheres with $\gamma_3=0$, $988$ had an edge with $\gamma_2(\mathop{\mathrm{lk}}e)>0$, up to $17$, but in every case all such edges lay in induced $4$-cycles, so no flag contraction could lower $\gamma_3$.
* $5{,}848$ splittings along induced $4$-spheres ($1{,}830$ of them with $\gamma_3(L)=0$) gave no double with $\gamma_3<0$. When $\gamma_3(L)=0$ both doubles had $\gamma_3=0$, as the identity forces once both are nonnegative.

These are searches over small random families, not evidence for all spheres.
