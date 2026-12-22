# Pólya's inequality for Dirichlet eigenvalues

Pólya's conjecture asks whether every bounded open $\Omega\subset\mathbb R^d$ satisfies
```math
N(\Lambda;\Omega)\le(2\pi)^{-d}\omega_d|\Omega|\Lambda^{d/2}\quad(\Lambda\ge0),\qquad\text{equivalently}\qquad \lambda_k(\Omega)\ge(2\pi)^2\Big(\frac{k}{\omega_d|\Omega|}\Big)^{2/d}\quad(k\ge1),
```
where $\lambda_k$ are the Dirichlet eigenvalues of $-\Delta$, $N$ is their counting function and $\omega_d=\pi^{d/2}/\Gamma(d/2+1)$. Pólya (1961) proved it for tiling domains; Filonov, Levitin, Polterovich and Sher (2023) proved it for balls. This folder formalizes the box case, Pólya's tiling argument and the Berezin–Li–Yau inequality.

**Proved.**

1. Boxes. For $\Omega=\prod_i(0,L_i)$ and the box spectrum $\lambda_m=\pi^2\sum_i\big((m_i+1)/L_i\big)^2$, $m\in\mathbb N^d$, Pólya's inequality holds in counting and in eigenvalue form. Moreover $N(\Lambda;\Omega)\big/\big((2\pi)^{-d}\omega_d|\Omega|\Lambda^{d/2}\big)\to1$, so for every $C>(2\pi)^2$ some eigenvalue of the unit cube satisfies $\lambda_k<C(k/\omega_d)^{2/d}$.
2. Tiling domains. Let $N$ be any counting function that is invariant under Euclidean isometries, monotone under inclusion of open sets, additive over disjoint open sets, and equal to the box count on boxes. Then Pólya's inequality holds for every open $\Omega$ of finite positive measure whose disjoint isometric copies fill large cubes with density tending to $1$. This includes every bounded open $\Omega$ whose disjoint isometric images cover $\mathbb R^d$ up to measure zero, every bounded open fundamental domain of a lattice, every parallelepiped, and finite disjoint unions of such tiles.
3. Berezin–Li–Yau. Let $\Omega$ be measurable with $0<|\Omega|<\infty$, and let $\varphi_1,\dots,\varphi_k$ be orthonormal in $L^2(\mathbb R^d)$, supported in $\Omega$, with energies $`\lambda_j=\int|\xi|^2|\hat\varphi_j(\xi)|^2\,d\xi`$. Then

   $`\displaystyle \sum_{j=1}^k\lambda_j\ge\frac d{d+2}(2\pi)^2k\Big(\frac k{\omega_d|\Omega|}\Big)^{2/d},\qquad \lambda_k\ge\frac d{d+2}(2\pi)^2\Big(\frac k{\omega_d|\Omega|}\Big)^{2/d}\ \text{if }\lambda_1\le\dots\le\lambda_k .`$

   For bounded open $\Omega$ the Plancherel normalization of $\hat\varphi_j$ is derived rather than assumed.

**Open.** Pólya's conjecture for domains that do not tile. The Dirichlet Laplacian is not constructed in Lean: the box spectrum is given by its formula, item 2 is stated for any counting function with the listed properties, and item 3 applies to any orthonormal family with the given energies, Dirichlet eigenfunctions included.

## Proof

**Step 1. Orthants.** The $2^d$ coordinate reflections cut the ball into congruent orthants up to a null set, so $|B(0,R)\cap\mathbb R^d_{>0}|=2^{-d}\omega_dR^d$. (`two_pow_mul_volume_ball_inter_posOrthant`, `volume_ball_inter_posOrthant_toReal`)

**Step 2. Box upper bound.** A mode $m$ with $\lambda_m\le\Lambda$ gives the open cell $\prod_i(m_i/L_i,(m_i+1)/L_i)$ of volume $1/\prod_iL_i$. These cells are disjoint and lie in $B(0,\sqrt\Lambda/\pi)\cap\mathbb R^d_{>0}$, so
```math
N(\Lambda;\Omega)\le\prod_iL_i\cdot2^{-d}\omega_d\Big(\frac{\sqrt\Lambda}\pi\Big)^d=(2\pi)^{-d}\omega_d|\Omega|\Lambda^{d/2}.
```
The eigenvalue form follows by inverting this monotone relation. (`polya_box_counting`, `polya_eigenvalue_of_counting`, `polya_box_eigenvalue`)

**Step 3. Box lower bound and sharpness.** The half-open cells of the modes below $\Lambda$ cover the orthant ball of radius $\sqrt\Lambda/\pi-\big(\sum_iL_i^{-2}\big)^{1/2}$. Together with Step 2 this gives the Weyl limit, and hence the sharpness of $(2\pi)^2$ on the unit cube. (`boxCount_lower_bound`, `polya_box_sharp_weyl_asymptotic`, `polya_constant_is_sharp`)

**Step 4. Pólya's tiling argument.** If $m(R)$ disjoint isometric copies of $\Omega$ lie in $(0,R)^d$, then by invariance, additivity and monotonicity
```math
m(R)\,N(\Lambda;\Omega)\le N(\Lambda;(0,R)^d)\le(2\pi)^{-d}\omega_dR^d\Lambda^{d/2}.
```
Multiply by $|\Omega|/R^d$ and let $R\to\infty$, using $m(R)|\Omega|/R^d\to1$. (`polya_tiling_counting`, `polya_tiling_eigenvalue`)

**Step 5. Exact tilings.** Isometries preserve Lebesgue measure. If $\Omega\subseteq\overline B(0,D)$ and its disjoint isometric images cover $\mathbb R^d$ up to a null set, every image meeting $(2D,R-2D)^d$ lies in $(0,R)^d$; comparing volumes gives $(1-4D/R)^d\le m(R)|\Omega|/R^d\le1$. Lattice translates, parallelepipeds $A((0,1)^d)$ and boxes are special cases, and the bound passes to finite disjoint unions. (`isometryEquiv_measurePreserving`, `exactTiling_tilesEuclideanSpace`, `polya_exact_tiling`, `lattice_fundamental_domain_tiles`, `polya_lattice_tiling`, `openParallelepiped_tilesEuclideanSpace`, `polya_parallelepiped`, `openBox_tilesEuclideanSpace`, `polya_disjoint_union`, `polya_finite_congruent_union`)

**Step 6. Layer cake.** $`\int_{B(0,R)}|\xi|^2\,d\xi=\int_0^{R^2}\omega_d\big(R^d-t^{d/2}\big)\,dt=\frac d{d+2}\omega_dR^{d+2}`$. (`integral_norm_sq_ball`)

**Step 7. Bathtub.** If $0\le f\le M$ and $\int f=K$, let $g=M\mathbf 1_{B(0,R)}$ with $\int g=K$. Then $(|\xi|^2-R^2)(f-g)\ge0$ pointwise, so
```math
\int|\xi|^2f\ge\int|\xi|^2g=\frac d{d+2}K\Big(\frac K{M\omega_d}\Big)^{2/d}.
```
(`bathtub_radial_sq_lower`)

**Step 8. Bessel.** Testing orthonormality against $\mathbf 1_\Omega(x)e^{i\langle\xi,x\rangle}$ gives $\sum_j|\hat\varphi_j(\xi)|^2\le(2\pi)^{-d}|\Omega|$ for every $\xi$. (`sum_fourier_sq_le_vol`)

**Step 9. Conclusion.** Apply Step 7 to $f=\sum_j|\hat\varphi_j|^2$ with $M=(2\pi)^{-d}|\Omega|$ from Step 8 and $K=k$ from Plancherel. The $k$-th bound follows since $\lambda_k$ is at least the average. For $\varphi\in L^1\cap L^2$ the classical Fourier integral agrees almost everywhere with the $L^2$ Fourier transform, which gives Plancherel. $\qquad\blacksquare$ (`berezin_li_yau_sum_lower`, `berezin_li_yau_kth_lower`, `berezin_li_yau_bounded_open`, `plancherel_fourierNorm`, `berezin_li_yau_of_orthonormal`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/PolyaEigenvalues/Statement.lean) | $\omega_d$, the Weyl term, box spectra, and the counting, spectrum and eigenfamily interfaces |
| [BoxPolya.lean](lean/PolyaEigenvalues/BoxPolya.lean) | Orthant volumes, Pólya for boxes, the Weyl limit and sharpness |
| [TilingPolya.lean](lean/PolyaEigenvalues/TilingPolya.lean) | Pólya's tiling argument and its applications |
| [BerezinLiYau.lean](lean/PolyaEigenvalues/BerezinLiYau.lean) | Layer cake, bathtub, Bessel, Plancherel and the Berezin–Li–Yau inequality |
| [PolyaEigenvalues.lean](lean/PolyaEigenvalues.lean) | Library root |
| [Audit.lean](lean/PolyaEigenvalues/Audit.lean) | The main statements in full, with axiom reports |
