# Pólya's Conjecture for Dirichlet Eigenvalues (ProofAtlas Open Problem #295)

**Target Problem (`problem.polya-s-conjecture-for-dirichlet-eigenvalues`, Pólya 1954 / 1961 — OPEN in general):**
Let $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) be a bounded open domain with Lebesgue measure $|\Omega| > 0$, and let $0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \cdots$ denote the Dirichlet eigenvalues of the Laplacian $-\Delta$ on $\Omega$ (counted with multiplicity), with counting function $N(\Lambda; \Omega) = \#\{k \ge 1 : \lambda_k(\Omega) \le \Lambda\}$. Does the universal Weyl lower bound
$$\lambda_k(\Omega) \ge (2\pi)^2 \left(\frac{k}{\omega_d |\Omega|}\right)^{2/d} \qquad \Longleftrightarrow \qquad N(\Lambda; \Omega) \le (2\pi)^{-d} \omega_d |\Omega| \Lambda^{d/2}$$
hold for every bounded open domain $\Omega \subset \mathbb{R}^d$ and every $k \ge 1$ (equivalently $\Lambda \ge 0$), where $\omega_d = \pi^{d/2}/\Gamma(d/2 + 1)$ is the volume of the unit Euclidean ball in $\mathbb{R}^d$?

### Status Summary
The general conjecture for arbitrary non-tiling domains remains open (recent breakthroughs include Filonov–Levitin–Polterovich–Sher 2023 for disks and balls, and subsequent product domains). This package provides a self-contained, 100% formally verified Lean 4 formalization of the major unconditional pillars of the theory:
1. **Unconditional Pólya's Conjecture for all $d$-dimensional rectangular boxes (orthotopes)** $\Omega = \prod_{i=1}^d (0, L_i)$ in every dimension $d \ge 1$, in both counting and ordered-eigenvalue forms, via exact $2^d$-fold orthant reflection symmetry,
2. **Exact Weyl's Asymptotic Law and Sharpness of the Constant $(2\pi)^2$** on rectangular boxes ($\lim_{\Lambda \to \infty} N(\Lambda; \Omega) / \big((2\pi)^{-d}\omega_d|\Omega|\Lambda^{d/2}\big) = 1$, proving no constant $C > (2\pi)^2$ can hold universally even on the unit cube $(0, 1)^d$),
3. **Pólya's 1961 Tiling Domain Theorem**, together with an unconditional density-$1$ cube-packing theorem (`m(R) |Ω| / R^d → 1`) for **arbitrary exact Euclidean isometry tilings** (rotations, reflections, glide reflections, and translations), **every bounded open fundamental domain of any full-rank lattice $\Gamma = A(\mathbb{Z}^d)$** ($A \in \mathrm{GL}_d(\mathbb{R})$), **every parallelepiped $A((0,1)^d)$**, **every rectangular box**, and **every finite disjoint union of tiling domains**, and
4. **The Universal Berezin–Li–Yau Theorem (Berezin 1972; Li–Yau 1983)** for **arbitrary finite-measure measurable (in particular, arbitrary nonempty bounded open) domains $\Omega \subset \mathbb{R}^d$** with **no tiling, convexity, connectivity, or boundary-regularity assumptions**, establishing
   $$\sum_{j=1}^k \lambda_j \ge \frac{d}{d + 2}\,(2\pi)^2\,k\left(\frac{k}{\omega_d |\Omega|}\right)^{2/d}, \qquad \lambda_k \ge \frac{d}{d + 2}\,(2\pi)^2\left(\frac{k}{\omega_d |\Omega|}\right)^{2/d},$$
   including an unconditional derivation of **Plancherel's theorem** for the unitary Fourier transform on $L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ directly from Mathlib's $L^2$ Fourier isometry (`berezin_li_yau_of_orthonormal`).

---

## Formally Verified Theorems (Lean 4)

All results are proved unconditionally under `-DwarningAsError=true` with zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Module | Main Exported Theorems | Mathematical Statement |
| --- | --- | --- |
| `statement.lean` | `omega_d`, `omega_d_eq_gamma`, `omega_d_pos`, `omega_d_one`, `omega_d_two`, `omega_d_three`, `volume_ball_eq_omega_d`, `weylConst`, `weylCount`, `polya_eigenvalue_of_counting`, `polya_counting_of_eigenvalue`, `openBox`, `volume_openBox`, `boxEigval`, `boxModesBelow_finite`, `boxCount`, `boxEigvalOrdered`, `boxEigvalOrdered_spec`, `boxEigvalOrdered_mono`, `DirichletCountingSystem`, `DirichletSpectrum`, `fourierNorm`, `DirichletEigenfamily` | Unit ball volume $\omega_d = \pi^{d/2}/\Gamma(d/2+1)$ and positivity; algebraic equivalence of counting and eigenvalue forms; exact finiteness and rank characterization of ordered box Dirichlet eigenvalues $\lambda_{k+1} = \inf\{\Lambda : N(\Lambda) \ge k + 1\}$; abstract Dirichlet counting and Fourier eigenfunction interfaces. |
| `box_polya.lean` | `two_pow_mul_volume_ball_inter_posOrthant`, `volume_ball_inter_posOrthant_toReal`, **`polya_box_counting`**, **`polya_box_eigenvalue`**, `boxCount_lower_bound`, **`polya_box_sharp_weyl_asymptotic`**, **`polya_constant_is_sharp`** | Exact $2^d$-fold orthant volume identity; unconditional Pólya counting and eigenvalue bounds for all $d$-dimensional rectangular boxes; geometric covering lower bound; exact Weyl law $N(\Lambda; \Omega)/\text{weylCount} \to 1$; exact sharpness of $(2\pi)^2$ on $(0,1)^d$. |
| `tiling_polya.lean` | `isometryEquiv_measurePreserving`, **`polya_tiling_counting`**, **`polya_tiling_eigenvalue`**, **`exactTiling_tilesEuclideanSpace`**, **`polya_exact_tiling`**, `lattice_fundamental_domain_tiles`, **`polya_lattice_tiling`**, `openParallelepiped_tilesEuclideanSpace`, **`polya_parallelepiped`**, `openBox_tilesEuclideanSpace`, **`polya_disjoint_union`**, `polya_finite_congruent_union` | Measure preservation of Euclidean isometries (via polarization); Pólya's 1961 cube-packing proof; unconditional density-$1$ cube packing for arbitrary congruent tilings and lattice fundamental domains; parallelepipeds with exact volume $|\det A|$; rectangular boxes; finite disjoint unions. |
| `berezin_li_yau.lean` | **`integral_norm_sq_ball`**, **`bathtub_radial_sq_lower`**, **`sum_fourier_sq_le_vol`**, **`berezin_li_yau_sum_lower`**, `berezin_li_yau_average_lower`, **`berezin_li_yau_kth_lower`**, **`berezin_li_yau_bounded_open`**, `lpFourier_ae_eq_fourier`, **`plancherel_fourierNorm`**, `DirichletEigenfamily.ofOrthonormal`, **`berezin_li_yau_of_orthonormal`** | Layer-cake evaluation $\int_{B(0,R)} \|\xi\|^2\,d\xi = \frac{d}{d+2}\omega_d R^{d+2}$; unconditional Bathtub Principle; Fourier–Bessel pointwise bound $\sum_{j=1}^k |\widehat{\varphi}_j(\xi)|^2 \le (2\pi)^{-d}|\Omega|$; universal Berezin–Li–Yau eigenvalue-sum and $k$-th eigenvalue bounds for arbitrary bounded measurable/open domains; unconditional Plancherel derivation from Mathlib's $L^2$ Fourier isometry. |
| `audit.lean` | Public signature assertions & `#print axioms` | Verifies the clean public types of the main theorems and prints the axiom dependencies of every exported theorem (strictly `[propext, Classical.choice, Quot.sound]`). |

---

## Proof Architecture Highlights

### 1. Orthant Symmetry, Box Pólya, and Weyl Sharpness (`box_polya.lean`)
- Each sign pattern $\varepsilon \in \{\text{true}, \text{false}\}^d$ defines a linear isometry reflection on $\mathbb{R}^d$, partitioning $B(0, R)$ (up to the union of the $d$ coordinate hyperplanes of Lebesgue measure zero) into $2^d$ congruent orthants, giving the exact identity
  $$\operatorname{vol}\big(B(0, R) \cap \mathbb{R}_{>0}^d\big) = 2^{-d}\,\omega_d\,R^d.$$
- For any rectangular box $\prod_{i=1}^d (0, L_i)$, each mode $m \in \mathbb{N}^d$ with $\pi^2 \sum_i ((m_i + 1)/L_i)^2 \le \Lambda$ yields an open frequency cell $\prod_i (m_i/L_i, (m_i+1)/L_i)$ of volume $(\prod_i L_i)^{-1}$. These cells are pairwise disjoint and lie strictly inside $B(0, \sqrt{\Lambda}/\pi) \cap \mathbb{R}_{>0}^d$, yielding Pólya's counting inequality immediately.
- Conversely, the half-open cells $\prod_i [m_i/L_i, (m_i+1)/L_i)$ for modes below $\Lambda$ cover the shrunken positive-orthant ball of radius $\sqrt{\Lambda}/\pi - \sqrt{\sum_i L_i^{-2}}$, squeezing $N(\Lambda; \Omega)/\text{weylCount} \to 1$ and proving that no constant $C > (2\pi)^2$ can hold universally even on $(0, 1)^d$.

### 2. Pólya's 1961 Tiling Proof and Arbitrary Congruent Tilings (`tiling_polya.lean`)
- For any bounded open domain $\Omega \subset \mathbb{R}^d$ (say $\Omega \subseteq \overline{B}(0, D)$) admitting a family of pairwise-disjoint Euclidean-congruent copies $\{f_n(\Omega)\}$ covering $\mathbb{R}^d$ up to measure zero, every copy intersecting the inner cube $(2D, R - 2D)^d$ lies entirely inside $(0, R)^d$.
- Comparing volumes gives $(1 - 4D/R)^d \le m(R)|\Omega|/R^d \le 1$, proving `m(R) |Ω| / R^d → 1` unconditionally without requiring translation invariance or countability assumptions.
- Domain monotonicity, isometry invariance, and disjoint-union additivity yield $m(R)\,N(\Lambda; \Omega) \le N(\Lambda; (0, R)^d) \le (2\pi)^{-d}\omega_d R^d \Lambda^{d/2}$; multiplying by $|\Omega|/R^d$ and sending $R \to \infty$ completes Pólya's proof.

### 3. Universal Berezin–Li–Yau Inequality via Layer Cake, Bathtub Principle, and Bessel's Inequality (`berezin_li_yau.lean`)
- **Layer Cake (`integral_norm_sq_ball`):** Applying `Integrable.integral_eq_integral_Ioc_meas_le` to $\|\xi\|^2$ on $B(0, R)$ reduces the $d$-dimensional integral directly to a 1-dimensional power integral:
  $$\int_{B(0, R)} \|\xi\|^2\,d\xi = \int_0^{R^2} \omega_d \big(R^d - t^{d/2}\big)\,dt = \frac{d}{d + 2}\,\omega_d\,R^{d + 2}.$$
- **Bathtub Principle (`bathtub_radial_sq_lower`):** For $0 \le f \le M$ a.e. with $\int f = K$ and $g = M \cdot \mathbf{1}_{B(0, R)}$ chosen with $\int g = K$, the pointwise inequality $(\|\xi\|^2 - R^2)(f(\xi) - g(\xi)) \ge 0$ integrates directly to $\int \|\xi\|^2 f \ge \int \|\xi\|^2 g = \frac{d}{d+2} K \big(\frac{K}{M\omega_d}\big)^{2/d}$.
- **Fourier–Bessel Bound (`sum_fourier_sq_le_vol`):** Expanding $0 \le \int_{\mathbb{R}^d} |e_\xi(x) - \sum_{j=1}^k c_j \varphi_j(x)|^2\,dx$ for $e_\xi(x) = \mathbf{1}_\Omega(x) e^{i\langle \xi, x\rangle}$ yields $\sum_{j=1}^k |\widehat{\varphi}_j(\xi)|^2 \le (2\pi)^{-d}|\Omega|$ for every $\xi \in \mathbb{R}^d$.
- **Plancherel Derivation (`plancherel_fourierNorm` & `berezin_li_yau_of_orthonormal`):** For $\varphi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, testing against compactly supported smooth functions via `Lp.fourier_toTemperedDistribution_eq` and Fubini identifies the $L^2$ Fourier transform with the classical Fourier integral a.e.; rescaling $\xi \mapsto (2\pi)^{-1}\xi$ derives $\int |\widehat{\varphi}(\xi)|^2\,d\xi = \int |\varphi(x)|^2\,dx$ unconditionally.

---

## Literature References

- **G. Pólya (1954):** *Mathematics and Plausible Reasoning, Vol. II*, Princeton University Press (conjecture formulated).
- **G. Pólya (1961):** *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) 11, 419–433.
- **F. A. Berezin (1972):** *Covariant and contravariant symbols of operators*, Izv. Akad. Nauk SSSR Ser. Mat. 36, 1134–1167.
- **P. Li and S.-T. Yau (1983):** *On the Schrödinger equation and the eigenvalue problem*, Comm. Math. Phys. 88(3), 309–318.
- **N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher (2023):** *Pólya's conjecture for Euclidean balls*, Invent. Math. 234, 129–169.
