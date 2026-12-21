# Does Gauge Tensor Geometry help on external conjectures?

20 December 2026 · Research notes, not peer reviewed

**Result.** One cycle bound proves 13 different inequalities in the Duhamel–Cazenave corpus. They are machine-generated conjectures. They share a proof and are not 13 independent discoveries. Another 18 inequalities serve as controls. The source and search audit is below.

**GTG test.** The main proof uses a closed-loop tensor contraction, a frame change on each cycle, and a shared quadratic budget. The cycles are forced by the graph. The three scalar channels have exactly the same geometric mean after inverting one of them. This is the useful structural fact. The proof works in dimension one. In particular, if “60–80% GTG” means that distinctive non-Abelian or multi-leg GTG results must do most of the indispensable work, **none passes**. A scalar elimination below demonstrates why. The matrix extension shows exactly what survives arbitrary changes of frame. No claim about Yang–Mills dynamics follows.

## Statements

Let G be any simple connected undirected graph of order n ≥ 2. Write A for adjacency, dᵢ for degrees, r for real adjacency rank, ρ for the spectral radius, x = √ρ and R = ∑_{ij in E} 1/√(dᵢdⱼ) over unordered edges. Natural logarithms are used. Every row asserts r ≤ the displayed expression.

| Corpus ID | Upper bound | Proof |
|---|---|---|
| 200454 | R(1+x) | cycle theorem |
| 160534 | 2Rx | x ≥ 1 |
| 201641 | R(2+x) | addition |
| 201661 | R 2ˣ | 2ˣ ≥ 1+x |
| 34473 | R 2^ρ | ρ ≥ x |
| 160526 | 2^(R+x) | 2^R ≥ R |
| 234593 | (2R)^x | R ≥ 1 |
| 235128 | x 2^R | A below |
| 160551 | 2^(R+log ρ) | A |
| 160544 | 2 R^x | B |
| 253880 | (1+x)^R | B |
| 245156 | 2^(ρ√R) | C |
| 234048 | (2+R)^x | D |

The source also lists equivalent rearrangements, e.g. 201651 and 234591 for 160534. They are not counted.

## Cycle theorem

Sum over **oriented** edges below. Put

$$
w_{ij}=\sqrt{d_i d_j},\quad T=\sum_i d_i,\quad W=\sum_{i\to j}w_{ij},
\quad q=W/T,\quad s=\sqrt q,\quad c=s(1+s),\quad b=(s^2+2s)/c^2.
$$

A collection of vertex-disjoint oriented cycles, including returns along one edge, covers at most **R(1+√q)** vertices. This is stronger than the claimed rank estimate since q is the Rayleigh quotient of the vector of square roots of degrees, hence q ≤ ρ. A real symmetric rank-r matrix has a nonzero principal minor of order r, since their sum is the product of its nonzero eigenvalues. A nonzero determinant term supplies r covered vertices. The same proof applies to any Hermitian matrix supported on these edges.

### Global budget

The two edge amplitudes are the reciprocal square root and the square root of w, the latter scaled by 1/c. Their mismatch is

$$
F(w)=(w^{-1/2}-w^{1/2}/c)^2.
$$

Expanding gives an exact identity

$$
\sum_{i\to j} F(w_{ij}) + b\sum_i d_i
=2R+W/c^2-2T/c+bT=2R.
$$

Assign each selected cycle its own edges and vertices. Disjointness prevents double spending. A two-cycle spends opposite orientations. The remaining terms are nonnegative.

### Closed contraction

For a cycle C of length k let g be the geometric mean of its vertex degrees. The three channels on successive legs are

$$
a_i=d_i,\qquad a_i=w_{i,i+1},\qquad a_i=1/w_{i,i+1}.
$$

Their products are respectively g^k, g^k and g^(-k), because each endpoint occurs twice. For any one channel let h be g, g or 1/g respectively. Choose frames t₁=1 and tᵢ₊₁=tᵢ h/aᵢ. The product identity is exactly the condition tₖ₊₁=t₁. Thus the channel is the gauge transform of the constant channel h.

For the matrix version replace each constant leg by hP for a common rank-one orthogonal projector P, and use arbitrary invertible frames Gᵢ. The trace of the closed product of Mᵢ=Gᵢ(hP)Gᵢ₊₁⁻¹ is h^k by [cyclic gauge invariance](../../ym/lean/ym_mass_gap/quantum_rigidity/gauge_tensor_geometry.lean#L144). The [GTG injective norm estimate](../../ym/lean/ym_mass_gap/quantum_rigidity/gauge_tensor_geometry.lean#L238) gives

$$
h^k\le\prod_i\|M_i\|_F\le (k^{-1}\sum_i\|M_i\|_F)^k.
$$

The balanced frames attain equality. Taking Gᵢ=tᵢ I recovers the actual graph amplitudes. Applying the estimate to each channel with its positive coefficient gives

$$
\sum_C(F(w_{i,i+1})+b d_i)
\ge k(1/g+g/c^2-2/c+bg)
= k\left(\frac2{1+s}+\frac{(g-s)^2}{s^2g}\right).
$$

Here the sum on the left runs along that one cycle. This also explains the scale choice. With any c and b=(2c−q)/c² the budget still holds. The minimum over g of the per-leg cost is 2(√(1+2c−q)−1)/c. Matching its minimizing g to √q gives c=s(1+s). Summing the displayed lower bound proves the theorem, retaining an explicit surplus for cycles of off-optimal geometric mean.

For a connected graph, equality in the rank bound requires all vertices covered since b>0. Every unused oriented edge then has w=c. Every covered cycle has constant degrees s by equality in the degree channel. Thus all edges have w=s<c, forcing no unused edges. Every degree is one, so equality holds precisely on K₂.

### Removal test

Delete the tensor machinery. On selected arrows, ∑w ≤ ∑dᵢ by endpoint AM–GM. Therefore the budget pays for F(w)+bw per arrow. Direct square completion gives

$$F(w)+bw=2/(1+s)+(w-s)^2/(s^2 w).$$

This proves the same rank bound. In fact it holds for any partial matching of rows to columns since the sums of source and target degrees are each at most T. This also bounds arbitrary block adjacency rank divided by block size, by expanding a nonzero minor and giving each matched block entry weight 1/(block size). The row and column capacities are then at most one. Holonomy is unnecessary. The cycle proof provides a useful route to the estimate but the scalar proof is shorter.

## Finishing the inequalities

Use R ≥ √(n−1) by Bollobás–Erdős ([Cazenave, Corollary 5](https://arxiv.org/pdf/2611.03879)). Also 2^x ≥ 1+x for x≥1 by convexity and the derivative at 1. This proves the first seven rows. For the last six, K₂ and the two connected graphs of order three can be checked directly with (r,R,ρ) equal to (2,1,1), (2,√2,√2), (3,3/2,2). For n≥4 a spanning tree contains a four-vertex path or claw. Thus ρ≥(1+√5)/2 and x>1.27 by the Rayleigh principle. Write a=log 2.

* **A.** The minimum of 2^t/t for t>0 is ea>1.88. Hence 2^R/R > 1+1/x. Also 2^(log ρ)=x^(2a)≥x.
* **B.** Since log R ≥ (log 3)/2 > 1/2, we have R^(x−1) ≥ 1+(x−1)/2. For the other row, log R/(R−1) decreases on R>1 and at √3 it is less than 0.76, below log(2.27). Hence (1+x)^(R−1)≥R.
* **C.** Minimize exp(a x²t)/t² at t=2/(a x²), with t=√R. The minimum is (ea x²/2)². At x=1.27 it exceeds 2.30 and its ratio to 1+x increases thereafter.
* **D.** For fixed t=R≥1, (2+t)^x/(1+x) increases in x≥1. At x=1.27 the minimum of (2+t)^x/[t(1+x)] over t>0 occurs at t=2/(x−1). Its value exceeds 1.02, equivalently (200/27)^27 (127/100)^127 > (1.02·2.27)^100, an integer comparison after clearing denominators.

## Provenance and reproducibility

* [Duhamel and Cazenave's generation paper](https://www.lamsade.dauphine.fr/~cazenave/papers/SpectralGraphTheoryConjectureGeneration.pdf) and [Cazenave's status paper](https://arxiv.org/abs/2611.03879) define the corpus. These are drawn from the full [author archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip), **not** the paper's shortlist of 42. The downloaded index has 6,935 rows marked `ouverte`. Its SHA-256 is pinned in [check.py](check.py). All 31 rows had that status on download. The archive is mutable.
* I searched the literature by corpus name, item numbers, rank, Randić, matching and spectral radius. Related bounds include [matching lower bounds](https://arxiv.org/abs/2402.12884), the [fractional matching manuscript](https://github.com/deepujain/randic-matching-conjecture/blob/main/manuscript.tex) and [the adjacency rank clause of 6(iv)](https://nist.al/projects/conjecture-lab/). A bound involving only rank and R does not automatically settle 200454, which also involves ρ. I found no explicit earlier solution of the selected primary items. This is a search result, not a certificate of priority. In particular older general theorems may imply some formulas.
* GitHub searches used the corpus names, paper number, IDs and Randić. I also searched the checked-out text of [andyst-dev](https://github.com/andyst-dev/conjecture-hunting/tree/e7bac065dbb8967c787eab51a97093b84ec91ee2), [RuchirS-spec](https://github.com/RuchirS-spec/-spectral-corpus-refutations/tree/4169894a5ab38bcd846529352521b606b01ac2bd), [Bakeas](https://github.com/Bakeas/spectral-corpus-counterexamples/tree/7fbdc399c0257ad1309bb5b99c06fcab7d34f6b2), [Fuad](https://github.com/farfuad/cazenave-spectral-refutations/tree/9d97ecb1a38d99908d850c346f2c7c3eb9f4f205), [Sappal](https://github.com/gurarmaan123/cazenave-counterexamples/tree/d0cf7148554d5433664623b2dc64d63943173f41) and [257-1807](https://github.com/257-1807/laplacian-trace-ranks/tree/747da4894860b2cc73eb43a26b5537f66da25834). For example 124806 is already solved despite its archive status, and is excluded.
* [Controls](controls.md) give 18 ordinary spectral proofs. The original [Lean file](trace.lean) checks gauge transport of the product bound, the grouped trace bound, the local square identity and the final budget implication.
* A complete end-to-end Lean 4 formalization on Mathlib `SimpleGraph V` (zero `sorry`, zero custom axioms; every theorem verified to depend only on `[propext, Classical.choice, Quot.sound]`) lives under `lean/spectral_graphs/`:
  * [defs.lean](lean/spectral_graphs/defs.lean): Mathlib-grounded definitions (`adjRank`, `spectralRadius`, `randicIndex`, `lapTrace`, `lapMaxEig`, `lapSecondEig`, `maxDeg`), Rayleigh quotient and Courant–Fischer bounds, `ρ = max_k |λ_k(A)|`, Laplacian rank `rank(L) = n - 1`, and the master trace chain `2R ≤ ∑ |λ_k(A)| ≤ √(rT) ≤ rρ`.
  * [bollobas_erdos.lean](lean/spectral_graphs/bollobas_erdos.lean): Full proof of the Bollobás–Erdős lower bound `R ≥ √(n - 1)`, classification of connected graphs of order 3, and `ρ ≥ 144/89 > 1.27²` for `n ≥ 4`.
  * [cycle_bound.lean](lean/spectral_graphs/cycle_bound.lean): Nonzero `r × r` submatrix / directed matching extraction from `rank(A) = r`, global mismatch budget, and end-to-end proof of `r ≤ R(1 + √(W/T)) ≤ R(1 + √ρ)` (Corpus ID `200454`).
  * [primary.lean](lean/spectral_graphs/primary.lean): End-to-end proofs of all 13 primary corpus inequalities (`200454`, `160534`, `201641`, `201661`, `34473`, `160526`, `234593`, `235128`, `160551`, `160544`, `253880`, `245156`, `234048`).
  * [controls_spectral.lean](lean/spectral_graphs/controls_spectral.lean): Perron simplicity (`λ₁(A) < ρ`), acyclicity for `ρ < 2`, bipartite spectral symmetry and even rank for trees, integer characteristic-polynomial integrality for `r = 4`, and end-to-end proofs of control rows 1–10 (`79107`, `465723`, `465030`, `465563`, `438821`, `442149`, `468264`, `443648`, `495459`, `508536`).
  * [controls_laplacian.lean](lean/spectral_graphs/controls_laplacian.lean): Complete bipartite characterization for `r = 2`, `n ≤ r Δ`, `Δ + 1 ≤ μ`, complete multipartite `n ≤ μ` for `r ≤ 3`, and end-to-end proofs of control rows 11–18 (`18224`, `127429`, `127243`, `634812`, `636141`, `638684`, `633353`, `504714`).
  * [audit.lean](lean/spectral_graphs/audit.lean): Expanded Mathlib-primitive restatements and `#print axioms` checks for all 31 corpus inequalities and key structural theorems.

From the repository root, with the GTG module built, NumPy and NetworkX installed, run

```sh
lake env lean results/duhamel-cazenave-spectral-graphs/trace.lean
uv run python results/duhamel-cazenave-spectral-graphs/check.py
```

The Python check also accepts a local copy of the ZIP as its first argument. It parses the source prefix formulas and tests all 995 connected graph atlas representatives of orders 2–7. It checks the stronger matching bound and the energy accounting independently. The numerical checks are regression tests only.
