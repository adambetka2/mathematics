# Adjacency rank, Randić index and spectral radius

[Duhamel and Cazenave](https://www.lamsade.dauphine.fr/~cazenave/papers/SpectralGraphTheoryConjectureGeneration.pdf) generated conjectures in spectral graph theory by machine; [Cazenave's status paper](https://arxiv.org/abs/2611.03879) and the [author archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip) list them. The 13 rows below and the 18 controls further down were marked open (`ouverte`) in the archive index whose hash is pinned in [check.py](experiments/check.py). The 13 rows share one proof.

**Theorem.** Let $G$ be a connected simple graph with $n\ge2$ vertices, adjacency matrix $A$, degrees $d_i$, real rank $r=\mathop{\mathrm{rank}}A$, largest adjacency eigenvalue $\rho$, $x=\sqrt\rho$, and Randić index
```math
R=\sum_{ij\in E}\frac1{\sqrt{d_id_j}} .
```
Put $T=\sum_i d_i$ and $W=\sum_{i\to j}\sqrt{d_id_j}$, the sum over ordered adjacent pairs. Then
```math
r\le R\Big(1+\sqrt{W/T}\Big)\le R(1+x),
```
and $r$ is at most each of the following, where logarithms are natural.

| Corpus ID | Upper bound for $r$ |
|---|---|
| 200454 | $R(1+x)$ |
| 160534 | $2Rx$ |
| 201641 | $R(2+x)$ |
| 201661 | $`R\,2^x`$ |
| 34473 | $`R\,2^\rho`$ |
| 160526 | $2^{R+x}$ |
| 234593 | $(2R)^x$ |
| 235128 | $`x\,2^R`$ |
| 160551 | $2^{R+\log\rho}$ |
| 160544 | $2R^x$ |
| 253880 | $(1+x)^R$ |
| 245156 | $2^{\rho\sqrt R}$ |
| 234048 | $(2+R)^x$ |

## Proof

**Step 1. A matching from the rank.** $A$ has a nonzero $r\times r$ minor. Expanding its determinant gives a permutation whose $r$ entries are all nonzero. So there are injective maps $`u,v\colon\{1,\dots,r\}\to V`$ with $u_k$ adjacent to $v_k$ for every $k$. (`exists_det_ne_zero_submatrix_of_rank`, `exists_directed_matching_of_adjRank`)

**Step 2. A global budget.** Let $w_{ij}=\sqrt{d_id_j}$, $s=\sqrt{W/T}$, $c=s(1+s)$, and
```math
F(w)=\Big(w^{-1/2}-\frac{w^{1/2}}{c}\Big)^2=\frac1w+\frac{w}{c^2}-\frac2c\ \ge0 .
```
Summing over ordered adjacent pairs gives the exact identity $\sum_{i\to j}F(w_{ij})=2R+W/c^2-2T/c$. Since $F\ge0$, the sum over the $r$ matched pairs of Step 1 is at most the same quantity.

**Step 3. The cost of one pair.** For $s,w>0$,
```math
F(w)+\frac{(s^2+2s)\,w}{c^2}=\frac2{1+s}+\frac{(w-s)^2}{s^2w}.
```
(`channel_identity`)

**Step 4. Conclusion of the rank bound.** On the matching, $w_{u_kv_k}\le(d_{u_k}+d_{v_k})/2$, and by injectivity $\sum_k w_{u_kv_k}\le T$. Sum Step 3 over the matching and use Step 2:
```math
\frac{2r}{1+s}\le 2R+\frac{W}{c^2}-\frac{2T}{c}+\frac{(s^2+2s)T}{c^2}=2R,
```
because $W=s^2T$. Hence $r\le R(1+s)$. (`budget_implication`, `adjRank_le_randicIndex_mul_one_add_sqrt_rayleigh`)

**Step 5. Rayleigh quotient.** $W/T$ is the Rayleigh quotient of $A$ at the vector $(\sqrt{d_i})_i$, so $W/T\le\rho$. This gives row 200454. (`directedGeomDegSum_le_spectralRadius_mul_lapTrace`, `corpus_200454`)

**Step 6. The first seven rows.** We have $R\ge\sqrt{n-1}\ge1$ by the Bollobás–Erdős bound ([Cazenave, Corollary 5](https://arxiv.org/pdf/2611.03879)), $\rho\ge1$, and $2^y\ge1+y$ for $y\ge1$. Then rows 160534 to 234593 follow from row 200454 by $x\ge1$, $2+x\ge1+x$, $2^x\ge1+x$, $\rho\ge x$, $2^R\ge R$ and $R\ge1$. (`randicIndex_ge_sqrt_order_sub_one`, `one_le_randicIndex`, `one_le_spectralRadius`, `one_add_le_two_rpow`, `corpus_160534` to `corpus_234593`)

**Step 7. The last six rows.** For $n=2$ the graph is $K_2$ with $(r,R,\rho)=(2,1,1)$. For $n=3$ it is a path with $(r,R)=(2,\sqrt2)$ and $\rho\ge\sqrt2$, or a triangle with $(r,R)=(3,3/2)$ and $\rho\ge2$. These cases are checked directly. (`connected_card_three_cases`)

For $n\ge4$ the graph contains a path on four vertices or a claw, so $\rho\ge144/89$ and $x\ge19/15$. Also $R\ge\sqrt3$. (`spectralRadius_ge_144_div_89`, `nineteen_div_fifteen_le_sqrt_spectralRadius`, `sqrt_three_le_randicIndex`) With $a=\log2$, each row then reduces to a one-variable inequality combined with row 200454:

* 235128 and 160551: $2^R\ge e a R>1.88R$, so $2^R/R>1+1/x$; and $2^{\log\rho}=x^{2a}\ge x$. (`const_mul_le_two_rpow`)
* 160544 and 253880: $\log R\ge\frac12\log3>\frac12$, so $R^{x-1}\ge1+(x-1)/2$; and $(1+x)^{R-1}\ge R$ for $R\ge\sqrt3$, $x\ge19/15$. (`case_B2_scalar`)
* 245156: $2^{\rho\sqrt R}=\exp(a x^2 t)$ with $t=\sqrt R$, and $\exp(ax^2t)\ge(e a x^2t/2)^2$, which beats $t^2(1+x)$.
* 234048: $(2+R)^x\ge R(1+x)$ for $R\ge1$, $x\ge19/15$. (`case_D_scalar`)

$\qquad\blacksquare$ (`corpus_235128`, `corpus_160551`, `corpus_160544`, `corpus_253880`, `corpus_245156`, `corpus_234048`)

**Remark.** The matching in Step 1 can be replaced by any set of vertex-disjoint oriented cycles, including two-cycles along one edge: these also use each vertex at most once as a source and once as a target. Along a cycle the degree, $w$ and $1/w$ channels have products $g^k$, $g^k$, $g^{-k}$ with $g$ the geometric mean of the degrees, so each channel is a change of frame of a constant channel. [Trace.lean](lean/Trace.lean) checks the cyclic trace bound behind this view and the same budget arithmetic. The scalar proof above does not need it.

## Controls

Eighteen further rows of the corpus are proved with ordinary spectral estimates. Here $L$ is the Laplacian, $\mu\ge\nu$ its two largest eigenvalues, $\Delta$ the maximum degree, and $T=\mathop{\mathrm{tr}}L=2m$.

| ID | Inequality | ID | Inequality |
|---|---|---|---|
| 79107 | $R\le\rho^{r/2}$ | 18224 | $n-1\le\rho^r$ |
| 465723 | $R\le\rho^{2\log r}$ | 127429 | $\nu\le\rho^r$ |
| 465030 | $R\le\rho^{r^{\log2}}$ | 127243 | $\nu\le r^\rho$ |
| 465563 | $R\le\rho^{\sqrt{2r}}$ | 634812 | $n-1\le(r+1)^\rho$ |
| 438821 | $R\le r^{\rho^{\log2}}$ | 636141 | $n-1\le\mu^{\sqrt r}$ |
| 442149 | $R\le r^{\rho\log2}$ | 638684 | $n-1\le\mu^{r/2}$ |
| 468264 | $R\le r^{\sqrt T/2}$ | 633353 | $n-1\le r^{\mu/2}$ |
| 443648 | $R\le r^{T^{1/4}}$ | 504714 | $R\le(\mu/2)^r$ |
| 495459 | $R\le T^{\sqrt r/2}$ | | |
| 508536 | $R\le T^{r/4}$ | | |

The basic chain is $2R=\mathop{\mathrm{tr}}(AD^{-1/2}AD^{-1/2})\le\sum|\lambda_i(A)|\le\sqrt{rT}\le r\rho$, since $D^{-1/2}AD^{-1/2}$ has spectrum in $[-1,1]$. (`two_mul_randicIndex_le_sum_abs_eigenvalues`, `sum_abs_adj_eigenvalues_le_sqrt_rank_mul_trace`, `two_mul_randicIndex_le_rank_mul_spectralRadius`) Also $2R\le n$, $r\ge2$, and the Laplacian of a connected graph has rank $n-1$. (`two_mul_randicIndex_le_order`, `adjRank_ge_two`, `lapMatrix_rank_eq`)

For rows with $\rho<2$ the graph is a tree, the spectrum is symmetric and $r$ is even. For $r=4$ Perron simplicity and integrality of the characteristic polynomial give $\rho^2\ge n/2$; for $r\ge6$, $\rho^2\ge3$. For odd $r$ the graph is not a tree, so $\rho\ge2$; for $r=3$ the eigenvalues sum to zero, which gives $R\le\rho$. (`isAcyclic_of_spectralRadius_lt_two`, `even_adjRank_of_isTree`, `perron_simple`, `half_order_le_sq_spectralRadius_of_tree_rank_four`, `three_le_sq_spectralRadius_of_tree_ge_six`, `two_le_spectralRadius_of_odd_adjRank`, `randicIndex_le_spectralRadius_of_rank_three`) The rest is one-variable calculus. (`corpus_79107` to `corpus_508536`)

For the Laplacian rows: $r=2$ forces a complete bipartite graph; $n\le r\Delta$ since $r$ independent rows meet every column; $\mu\ge\Delta+1$; and for $r\le3$ the graph is complete multipartite with $\mu=n$. (`complete_bipartite_of_adjRank_two`, `order_le_adjRank_mul_maxDeg`, `maxDeg_add_one_le_lapMaxEig`, `order_le_lapMaxEig_of_adjRank_le_three`, `half_lapTrace_le_spectralRadius_rpow_adjRank`, `corpus_18224` to `corpus_504714`)

## Numerical check

[check.py](experiments/check.py) downloads the archive (or reads a local copy), checks the pinned hash and the open status of all 31 rows, parses their formulas, and tests them on all 995 connected graphs of orders 2 to 7 in the NetworkX atlas, together with the matching bound and the budget identity. It is a regression test only.

## Lean

| File | Content |
|---|---|
| [Defs.lean](lean/SpectralGraphs/Defs.lean) | Rank, spectral radius, Randić index, Laplacian quantities; Rayleigh bounds and the trace chain |
| [BollobasErdos.lean](lean/SpectralGraphs/BollobasErdos.lean) | $R\ge\sqrt{n-1}$, graphs of order three, $\rho\ge144/89$ for $n\ge4$ |
| [CycleBound.lean](lean/SpectralGraphs/CycleBound.lean) | Matching from the rank and $r\le R(1+\sqrt{W/T})\le R(1+x)$ |
| [Primary.lean](lean/SpectralGraphs/Primary.lean) | The 13 rows of the theorem |
| [ControlsSpectral.lean](lean/SpectralGraphs/ControlsSpectral.lean) | Perron simplicity, trees, and control rows 79107 to 508536 |
| [ControlsLaplacian.lean](lean/SpectralGraphs/ControlsLaplacian.lean) | Laplacian estimates and control rows 18224 to 504714 |
| [Audit.lean](lean/SpectralGraphs/Audit.lean) | All 31 statements in Mathlib terms, with axiom reports |
| [SpectralGraphs.lean](lean/SpectralGraphs.lean) | Library root |
| [Trace.lean](lean/Trace.lean) | Cyclic trace bound and budget arithmetic, using the gauge tensor module of the Yang–Mills library |
