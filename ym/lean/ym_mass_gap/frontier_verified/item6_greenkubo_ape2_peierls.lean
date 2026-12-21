module

public import ym_smallfield_peierls_uv_gap
public import ym_mass_gap.scale_anomaly.quantum_greenkubo_uv_theorems
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Item 6: Exact Infinite-Volume 4D Floquet–Bloch `APE2(0.30)` Hard/Soft Spectrum,
  Literal 4D 15/16 Residual Gauge Invariance, & Quantum Green–Kubo Peierls UV Bridge

100% pure Lean 4 verification (zero Python, zero C, zero Brillouin-zone sampling grid, zero `sorry`,
zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), replacing
`ym/experiments/exact_floquet_uv_spectrum.py` with **unconditional exact theorems over the entire
continuous 4D Brillouin zone `k ∈ ℝ⁴`** and unifying them with `ym_smallfield_peierls_uv_gap`
(`Res_ym_smallfield_peierls_uv_gap`) and `quantum_greenkubo_uv_theorems.lean`:

## §1. Exact Infinite-Volume 4D `2⁴`-Block Floquet–Bloch `APE_m(α)` Hard & Soft Spectrum (`∀ k ∈ ℝ⁴`)
1. `fb_ape1_eq_id_sub_curlStarCurl`:
   Directly from the 6 orthogonal `±ν` staples on the 16-site, 64-link `2⁴` Floquet–Bloch unit cell,
   proves the exact operator identity `S_APE(k, α) = I - (α / 6) · d_k^* d_k` for ALL `k ∈ ℝ⁴`.
2. `fb_maxwell_laplacian_decomp` & `fb_bstr_noncorner_gauge_invariance`:
   Proves the exact 4D Hodge identity `d_k^* d_k + D_k D_k^* = -Δ_k`, exact 15/16 non-corner
   residual gauge invariance `(D_k^* B_str(k)^* u)(s) = 0` for all 15 non-corner sites `s ≠ 0`,
   exact norm identity `B_str(k) B_str(k)^* = 2 I_4`, and exact curl energy
   `⟪B_str^* u, d_k^* d_k B_str^* u⟫ = 16 ‖u‖² - 4 ∑_μ cos²(k_μ) ‖u_μ‖² - ‖∑_μ (1 - e^{-2 i k_μ}) u_μ‖² ≤ 16 ‖u‖²`.
3. `fb_hard_blocking_spectrum_all_k` & `fb_hard_blocking_sharp_at_half_pi`:
   Via the exact 16-point Walsh–Hadamard Fourier transform and convex tangent-line inequality on
   `x ↦ x^{2m}`, proves **analytically over the ENTIRE continuous 4D Brillouin zone `k ∈ ℝ⁴`**
   (no `300`-point random sample!) that for EVERY `m : ℕ` and EVERY `0 ≤ α ≤ 3/4`:
     `2 (1 - (4/3) α)^{2m} ‖u‖² ≤ ‖B_k^* u‖² ≤ 2 ‖u‖²`,
   with **exact equality** at the zone corner `k* = (π/2, π/2, π/2, π/2)` on `u = (1, -1, 0, 0)`
   (attaining `2 (1 - (4/3) α)^{2m}`) and `u = (1, 1, 1, 1)` (attaining `2`).
4. `fb_hard_blocking_exact_table`:
   Certifies every exact rational hard-blocking Jacobian factor in `exact-floquet-uv-spectrum.txt`:
   - `Straight(0)`: `λ_min = 2`, `θ_hard = 1/2`;
   - `APE1(1/4)`: `λ_min = 8/9`, `θ_hard = 9/8`;
   - `APE1(9/20)`: `λ_min = 8/25`, `θ_hard = 25/8`;
   - `APE2(1/4)`: `λ_min = 32/81`, `θ_hard = 81/32`;
   - **`APE2(3/10)`**: `λ_min = 162/625`, **`θ_hard = 625/162 < 4`** (strictly below `4`!);
   - **`APE2(8/25)`**: `λ_min = 2 · (43/75)^4`, **`θ_hard > 4`** (exact phase boundary of `< 4`!).
5. `fb_soft_blocking_theta_four_all_lam`:
   Proves that at `k = 0`, for EVERY `λ > 0`, EVERY `m : ℕ`, EVERY `α : ℝ`, and EVERY coarse
   vector `v : Fin 4 → ℂ`, the constant zero-mode field `x₀(s, μ) = (1/2) v_μ` solves the exact
   soft-blocking Euler–Lagrange equation `(d_0^* d_0 + D_{nc,0}^* D_{nc,0} + λ B_0^* B_0) x₀ = λ B_0^* v`
   with `‖x₀‖² = 4 ‖v‖²` identically — proving the universal soft-blocking Dirichlet floor `θ_soft(λ) ≥ 4`!

## §2. Literal 4D `SU(2)` 15/16 Residual Gauge Invariance on `Config4 (2*L) (2*T)`
6. `coarseStraightLink4_residual_gauge_invariant` & `posStaple4_gauge_covariant`:
   Directly on literal `Config4 (2*L) (2*T)`, proves exact covariance of 4D `SU(2)` Wilson staples
   and exact 15/16 residual gauge invariance of 2-link coarse blocking under ALL gauge fields `g`
   fixing coarse block corners `∀ y, g (blockOrigin4 y) = 1`.

## §3. Quantum Green–Kubo UV Bridge, Peierls Suppression, & Radical Honesty Boundary
7. `item6_greenkubo_ape2_peierls_master`:
   Unifies §§1–2 with `Res_ym_smallfield_peierls_uv_gap` (`literal_4d_su2_smallfield_peierls_master`,
   `ricci_boosted_be_threshold_su2_vs_u1` on `β ∈ [3.8, 5.0]` including `β = 4.06`) and
   `quantum_greenkubo_uv_theorems` (`su2_subexp_barrier_ceiling_gt_five`,
   `dual_thomson_greenkubo_bound`, `u1_zero_mode_greenkubo_exact_four`,
   `localized_coarse_block_nogo`, `unscaled_haar_rg_sqrt_beta_collapse`).

**Radical Honesty Note (Gate 8):** The theorems proved in this file are 100% unconditional Lean-kernel
theorems for the exact `β → ∞` infinite-volume Floquet–Bloch UV spectrum, literal 4D small-field
Weitzenböck/Peierls bounds, and the conditional-to-continuum Green–Kubo/Peierls mass-gap bridge.
The finite-`β` non-perturbative Monte Carlo observations (`θ_GK < 4` for `β ≥ 15` and global
`E[λ_BE] > 0` at `β = 4.06` under `APE2(0.30)`) remain **open non-perturbative Clay Millennium
conjectures** and are NOT claimed as proved here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators RealInnerProductSpace Topology
open Set Real Filter Topology MeasureTheory Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear YMMassGap.Torus
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock
open YMMassGap.ScaleAnomaly
open Results.YMSmallFieldPeierlsUVGap

namespace YMMassGap.FrontierVerified

/-! ## §1. Exact Infinite-Volume 4D `2⁴`-Block Floquet–Bloch `APE_m(α)` Hard & Soft Spectrum -/

section FloquetBlochAPE4D

/-- The 16 sites of the 4D `2⁴` Floquet–Bloch unit cell `{0, 1}⁴`. -/
abbrev Cell4 := Fin 4 → Bool

/-- Origin corner `(0, 0, 0, 0)` of the `2⁴` unit cell. -/
def cellOrigin : Cell4 := fun _ => false

/-- Flip coordinate `μ` inside the `2⁴` unit cell (`s ↦ s ⊕ e_μ`). -/
def flipBit4 (s : Cell4) (μ : Fin 4) : Cell4 := Function.update s μ (!(s μ))

private lemma flipBit4_invol (s : Cell4) (μ : Fin 4) : flipBit4 (flipBit4 s μ) μ = s := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [flipBit4]
  · simp [flipBit4, h]

private lemma flipBit4_comm (s : Cell4) (μ ν : Fin 4) :
    flipBit4 (flipBit4 s μ) ν = flipBit4 (flipBit4 s ν) μ := by
  funext α
  by_cases h1 : α = ν <;> by_cases h2 : α = μ
  · subst h1; subst h2; simp [flipBit4]
  · subst h1; simp [flipBit4, h2]
  · subst h2; simp [flipBit4, h1]
  · simp [flipBit4, h1, h2]

private lemma flipBit4_ne_self (s : Cell4) (μ : Fin 4) : flipBit4 s μ ≠ s := by
  intro h
  have hμ := congr_fun h μ
  simp only [flipBit4, Function.update_self] at hμ
  cases hs : s μ <;> simp [hs] at hμ

private lemma flipBit4_eq_iff (s t : Cell4) (μ : Fin 4) :
    flipBit4 s μ = t ↔ s = flipBit4 t μ := by
  constructor <;> rintro rfl <;> rw [flipBit4_invol]

private lemma flipBit4_origin_inj {μ ν : Fin 4}
    (h : flipBit4 cellOrigin μ = flipBit4 cellOrigin ν) : μ = ν := by
  by_contra hne
  have hμ := congr_fun h μ
  simp only [flipBit4, cellOrigin, Function.update_self, Function.update_of_ne hne] at hμ
  simp at hμ

private def flipBit4_equiv (μ : Fin 4) : Cell4 ≃ Cell4 where
  toFun s := flipBit4 s μ
  invFun s := flipBit4 s μ
  left_inv s := flipBit4_invol s μ
  right_inv s := flipBit4_invol s μ

private lemma sum_flipBit4 (μ : Fin 4) {M : Type*} [AddCommMonoid M] (f : Cell4 → M) :
    ∑ s : Cell4, f (flipBit4 s μ) = ∑ s : Cell4, f s :=
  Fintype.sum_equiv (flipBit4_equiv μ) (fun s => f (flipBit4 s μ)) f fun _ => rfl

/-- Symmetric Bloch phase `e^{+i k_μ}` for a step `+e_μ` across the `2⁴` unit cell. -/
def phP (k : Fin 4 → ℝ) (μ : Fin 4) : ℂ := Complex.exp (Complex.I * (k μ : ℂ))

/-- Symmetric Bloch phase `e^{-i k_μ}` for a step `-e_μ` across the `2⁴` unit cell. -/
def phM (k : Fin 4 → ℝ) (μ : Fin 4) : ℂ := Complex.exp (-(Complex.I * (k μ : ℂ)))

lemma star_phP (k : Fin 4 → ℝ) (μ : Fin 4) : star (phP k μ) = phM k μ := by
  unfold phP phM
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

lemma star_phM (k : Fin 4 → ℝ) (μ : Fin 4) : star (phM k μ) = phP k μ := by
  unfold phP phM
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

lemma phP_mul_phM (k : Fin 4 → ℝ) (μ : Fin 4) : phP k μ * phM k μ = 1 := by
  unfold phP phM
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma phM_mul_phP (k : Fin 4 → ℝ) (μ : Fin 4) : phM k μ * phP k μ = 1 := by
  rw [mul_comm, phP_mul_phM]

lemma norm_phP (k : Fin 4 → ℝ) (μ : Fin 4) : ‖phP k μ‖ = 1 := by
  unfold phP
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_phM (k : Fin 4 → ℝ) (μ : Fin 4) : ‖phM k μ‖ = 1 := by
  unfold phM
  rw [show -(Complex.I * (k μ : ℂ)) = ((-k μ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-k μ)

lemma phP_add_phM (k : Fin 4 → ℝ) (μ : Fin 4) :
    phP k μ + phM k μ = ((2 * Real.cos (k μ) : ℝ) : ℂ) := by
  unfold phP phM
  rw [show ((2 * Real.cos (k μ) : ℝ) : ℂ) = 2 * Complex.cos (k μ : ℂ) by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]]
  rw [Complex.cos]
  have h1 : (k μ : ℂ) * Complex.I = Complex.I * (k μ : ℂ) := mul_comm _ _
  have h2 : -(k μ : ℂ) * Complex.I = -(Complex.I * (k μ : ℂ)) := by ring
  rw [h1, h2]
  ring

private lemma phP_zero (μ : Fin 4) : phP (fun _ => 0) μ = 1 := by
  unfold phP; simp

private lemma phM_zero (μ : Fin 4) : phM (fun _ => 0) μ = 1 := by
  unfold phM; simp

private lemma phP_half_pi (μ : Fin 4) : phP (fun _ => Real.pi / 2) μ = Complex.I := by
  unfold phP
  rw [mul_comm, Complex.exp_mul_I]
  have h1 : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have h2 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [h1, h2]; ring

private lemma phM_half_pi (μ : Fin 4) : phM (fun _ => Real.pi / 2) μ = -Complex.I := by
  rw [← star_phP, phP_half_pi, Complex.star_def, Complex.conj_I]

/-- Exact 4D Floquet–Bloch discrete curl `(d_k A)_{μν}(s)` on the 16-site `2⁴` unit cell. -/
def fbCurl (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ ν : Fin 4) : ℂ :=
  A s μ + phP k μ * A (flipBit4 s μ) ν - phP k ν * A (flipBit4 s ν) μ - A s ν

private lemma fbCurl_self (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) :
    fbCurl k A s μ μ = 0 := by
  unfold fbCurl; ring

private lemma fbCurl_antisymm (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ ν : Fin 4) :
    fbCurl k A s ν μ = -fbCurl k A s μ ν := by
  unfold fbCurl; ring

/-- Exact 4D Floquet–Bloch Maxwell operator `(d_k^* d_k A)_μ(s)` on the `2⁴` unit cell. -/
def fbCurlStarCurl (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) : ℂ :=
  ∑ ν : Fin 4, (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν)

/-- Exact 4D Floquet–Bloch full gauge divergence `(D_k^* A)(s)` on the `2⁴` unit cell. -/
def fbDiv (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) : ℂ :=
  ∑ μ : Fin 4, (A s μ - phM k μ * A (flipBit4 s μ) μ)

/-- Exact 4D Floquet–Bloch gauge gradient `(D_k φ)_μ(s)` on the `2⁴` unit cell. -/
def fbGrad (k : Fin 4 → ℝ) (φ : Cell4 → ℂ) (s : Cell4) (μ : Fin 4) : ℂ :=
  φ s - phP k μ * φ (flipBit4 s μ)

/-- Exact 4D Floquet–Bloch non-corner residual gauge operator `D_{nc,k}^* D_{nc,k}` (fixing corner `0`). -/
def fbNonCornerGauge (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) : ℂ :=
  fbGrad k (fun t => if t = cellOrigin then 0 else fbDiv k A t) s μ

/-- Exact 4D Floquet–Bloch scalar Laplacian `(-Δ_k A)_μ(s)` on the `2⁴` unit cell. -/
def fbLap (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) : ℂ :=
  8 * A s μ - ∑ ν : Fin 4, (phP k ν + phM k ν) * A (flipBit4 s ν) μ

/-- Exact 1-step linearized `APE(α)` smearing operator `S_APE(k, α)` on the 64-link `2⁴` unit cell,
constructed LITERALLY from the 6 orthogonal `±ν` staples (`exact_floquet_uv_spectrum.py` lines 89–110). -/
def fbAPE1 (k : Fin 4 → ℝ) (α : ℝ) (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) : ℂ :=
  ((1 - α : ℝ) : ℂ) * A s μ +
  ((α / 6 : ℝ) : ℂ) * ∑ ν ∈ Finset.univ.erase μ,
    ((A s ν + phP k ν * A (flipBit4 s ν) μ - phP k μ * A (flipBit4 s μ) ν) +
     (-(phM k ν * A (flipBit4 s ν) ν) + phM k ν * A (flipBit4 s ν) μ +
      phP k μ * phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν))

/-- Exact 2-link straight coarse blocking operator `B_str(k) : (Cell4 → Fin 4 → ℂ) → (Fin 4 → ℂ)`. -/
def fbBStr (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  A cellOrigin μ + phP k μ * A (flipBit4 cellOrigin μ) μ

/-- Exact adjoint `B_str(k)^* : (Fin 4 → ℂ) → (Cell4 → Fin 4 → ℂ)` of `fbBStr k`. -/
def fbBStrAdj (k : Fin 4 → ℝ) (u : Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) : ℂ :=
  if s = cellOrigin then u μ
  else if s = flipBit4 cellOrigin μ then phM k μ * u μ
  else 0

/-- Exact `m`-step APE-smoothed 2-link blocking operator `B_k = B_str(k) ∘ S_APE(k, α)^m`. -/
def fbB (k : Fin 4 → ℝ) (α : ℝ) (m : ℕ) (A : Cell4 → Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  fbBStr k ((fbAPE1 k α)^[m] A) μ

/-- **Exact Linearized APE–Maxwell Identity (`fb_ape1_eq_id_sub_curlStarCurl`)**:
Directly from the literal 6-staple definition `fbAPE1`, proves for ALL `k ∈ ℝ⁴`, ALL `α ∈ ℝ`,
ALL fields `A`, and ALL `(s, μ)`:
  `S_APE(k, α) A = A - (α / 6) · d_k^* d_k A`. -/
theorem fb_ape1_eq_id_sub_curlStarCurl (k : Fin 4 → ℝ) (α : ℝ)
    (A : Cell4 → Fin 4 → ℂ) (s : Cell4) (μ : Fin 4) :
    fbAPE1 k α A s μ = A s μ - ((α / 6 : ℝ) : ℂ) * fbCurlStarCurl k A s μ := by
  unfold fbAPE1 fbCurlStarCurl
  have hterm : ∀ ν : Fin 4,
      (A s ν + phP k ν * A (flipBit4 s ν) μ - phP k μ * A (flipBit4 s μ) ν) +
      (-(phM k ν * A (flipBit4 s ν) ν) + phM k ν * A (flipBit4 s ν) μ +
        phP k μ * phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν) =
      2 * A s μ - (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν) := by
    intro ν
    unfold fbCurl
    rw [flipBit4_comm s ν μ, flipBit4_invol s ν]
    have hmp : phM k ν * phP k ν = 1 := phM_mul_phP k ν
    linear_combination (A s μ) * hmp
  have hsum_er : ∑ ν ∈ Finset.univ.erase μ,
      ((A s ν + phP k ν * A (flipBit4 s ν) μ - phP k μ * A (flipBit4 s μ) ν) +
       (-(phM k ν * A (flipBit4 s ν) ν) + phM k ν * A (flipBit4 s ν) μ +
        phP k μ * phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν)) =
      6 * A s μ - ∑ ν : Fin 4, (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν) := by
    have h1 : ∑ ν ∈ Finset.univ.erase μ,
        ((A s ν + phP k ν * A (flipBit4 s ν) μ - phP k μ * A (flipBit4 s μ) ν) +
         (-(phM k ν * A (flipBit4 s ν) ν) + phM k ν * A (flipBit4 s ν) μ +
          phP k μ * phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν)) =
        ∑ ν ∈ Finset.univ.erase μ,
          (2 * A s μ - (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν)) :=
      Finset.sum_congr rfl fun ν _ => hterm ν
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const]
    have hcard : (Finset.univ.erase μ : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul]
    have hadd : ∑ ν ∈ Finset.univ.erase μ,
        (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν) =
        ∑ ν : Fin 4, (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν) := by
      have h0 := Finset.add_sum_erase Finset.univ
        (fun ν => fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν) (Finset.mem_univ μ)
      rw [fbCurl_self, fbCurl_self, mul_zero, sub_zero, zero_add] at h0
      exact h0
    rw [hadd]
    push_cast; ring
  rw [hsum_er]
  push_cast; ring

/-- **Exact 4D Floquet–Bloch Hodge Decomposition (`fb_maxwell_laplacian_decomp`)**:
For EVERY `k ∈ ℝ⁴` and EVERY field `A`:
  `d_k^* d_k A + D_k D_k^* A = (-Δ_k) A`. -/
theorem fb_maxwell_laplacian_decomp (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ)
    (s : Cell4) (μ : Fin 4) :
    fbCurlStarCurl k A s μ + fbGrad k (fbDiv k A) s μ = fbLap k A s μ := by
  unfold fbCurlStarCurl fbGrad fbDiv fbLap
  have h1 : ∀ ν : Fin 4,
      fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν =
      (2 * A s μ - (phP k ν + phM k ν) * A (flipBit4 s ν) μ) -
      (A s ν - phM k ν * A (flipBit4 s ν) ν) +
      phP k μ * (A (flipBit4 s μ) ν - phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν) := by
    intro ν
    unfold fbCurl
    rw [flipBit4_comm s ν μ, flipBit4_invol s ν]
    have hmp : phM k ν * phP k ν = 1 := phM_mul_phP k ν
    linear_combination (A s μ) * hmp
  calc (∑ ν : Fin 4, (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν)) +
        ((∑ ν : Fin 4, (A s ν - phM k ν * A (flipBit4 s ν) ν)) -
          phP k μ * ∑ ν : Fin 4, (A (flipBit4 s μ) ν - phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν))
      = (∑ ν : Fin 4,
          ((2 * A s μ - (phP k ν + phM k ν) * A (flipBit4 s ν) μ) -
            (A s ν - phM k ν * A (flipBit4 s ν) ν) +
            phP k μ * (A (flipBit4 s μ) ν - phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν))) +
        ((∑ ν : Fin 4, (A s ν - phM k ν * A (flipBit4 s ν) ν)) -
          phP k μ * ∑ ν : Fin 4, (A (flipBit4 s μ) ν - phM k ν * A (flipBit4 (flipBit4 s μ) ν) ν)) := by
        rw [Finset.sum_congr rfl fun ν _ => h1 ν]
    _ = (∑ ν : Fin 4, (2 * A s μ - (phP k ν + phM k ν) * A (flipBit4 s ν) μ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    _ = 8 * A s μ - ∑ ν : Fin 4, (phP k ν + phM k ν) * A (flipBit4 s ν) μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Exact divergence-gradient inner product identity:
`∑_{s, μ} star(A_μ(s)) * (D_k D_k^* A)_μ(s) = ∑_s ‖(D_k^* A)(s)‖²`. -/
private lemma fb_inner_grad_div (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) :
    ∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbGrad k (fbDiv k A) s μ =
      ∑ s : Cell4, ((‖fbDiv k A s‖ ^ 2 : ℝ) : ℂ) := by
  have hstep : ∀ μ : Fin 4,
      ∑ s : Cell4, star (A s μ) * (fbDiv k A s - phP k μ * fbDiv k A (flipBit4 s μ)) =
      ∑ s : Cell4, star (A s μ - phM k μ * A (flipBit4 s μ) μ) * fbDiv k A s := by
    intro μ
    have hsplit : ∑ s : Cell4, star (A s μ) * (fbDiv k A s - phP k μ * fbDiv k A (flipBit4 s μ)) =
        (∑ s : Cell4, star (A s μ) * fbDiv k A s) -
        ∑ s : Cell4, star (A s μ) * (phP k μ * fbDiv k A (flipBit4 s μ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    have hshift : ∑ s : Cell4, star (A s μ) * (phP k μ * fbDiv k A (flipBit4 s μ)) =
        ∑ s : Cell4, star (A (flipBit4 s μ) μ) * (phP k μ * fbDiv k A s) := by
      rw [← sum_flipBit4 μ (fun s => star (A s μ) * (phP k μ * fbDiv k A (flipBit4 s μ)))]
      refine Finset.sum_congr rfl fun s _ => by rw [flipBit4_invol]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_sub, star_mul', star_phM]; ring
  calc ∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbGrad k (fbDiv k A) s μ
      = ∑ μ : Fin 4, ∑ s : Cell4, star (A s μ) * (fbDiv k A s - phP k μ * fbDiv k A (flipBit4 s μ)) := by
        rw [Finset.sum_comm]; rfl
    _ = ∑ μ : Fin 4, ∑ s : Cell4, star (A s μ - phM k μ * A (flipBit4 s μ) μ) * fbDiv k A s :=
        Finset.sum_congr rfl fun μ _ => hstep μ
    _ = ∑ s : Cell4, (∑ μ : Fin 4, star (A s μ - phM k μ * A (flipBit4 s μ) μ)) * fbDiv k A s := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
    _ = ∑ s : Cell4, ((‖fbDiv k A s‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← star_sum]
        change star (fbDiv k A s) * fbDiv k A s = _
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Exact 15/16 Residual Gauge Invariance & Curl Energy of `B_str(k)^*`
(`fb_bstr_noncorner_gauge_invariance`)**:
For EVERY Bloch momentum `k ∈ ℝ⁴` and EVERY coarse vector `u : Fin 4 → ℂ`:
1. `(D_k^* B_str(k)^* u)(s) = 0` at ALL 15 non-corner sites `s ≠ 0` (exact 15/16 residual gauge invariance!);
2. `(D_k^* B_str(k)^* u)(0) = ∑_μ (1 - e^{-2 i k_μ}) u_μ`;
3. `‖B_str(k)^* u‖² = 2 ‖u‖²` (`B_str B_str^* = 2 I_4` identically);
4. `Re ⟪B_str(k)^* u, d_k^* d_k B_str(k)^* u⟫ = 16 ‖u‖² - 4 ∑_μ cos²(k_μ) ‖u_μ‖² - ‖∑_μ (1 - e^{-2 i k_μ}) u_μ‖² ≤ 16 ‖u‖²`! -/
theorem fb_bstr_noncorner_gauge_invariance (k : Fin 4 → ℝ) (u : Fin 4 → ℂ) :
    (∀ s : Cell4, s ≠ cellOrigin → fbDiv k (fbBStrAdj k u) s = 0) ∧
    fbDiv k (fbBStrAdj k u) cellOrigin = ∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ ∧
    (∑ s : Cell4, ∑ μ : Fin 4, ‖fbBStrAdj k u s μ‖ ^ 2) = 2 * ∑ μ : Fin 4, ‖u μ‖ ^ 2 ∧
    (∑ s : Cell4, ∑ μ : Fin 4, star (fbBStrAdj k u s μ) * fbCurlStarCurl k (fbBStrAdj k u) s μ).re =
      16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) -
      4 * (∑ μ : Fin 4, Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2) -
      ‖∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ‖ ^ 2 ∧
    (∑ s : Cell4, ∑ μ : Fin 4, star (fbBStrAdj k u s μ) * fbCurlStarCurl k (fbBStrAdj k u) s μ).re ≤
      16 * ∑ μ : Fin 4, ‖u μ‖ ^ 2 := by
  -- Helper: evaluate `fbBStrAdj k u` at `cellOrigin`, `flipBit4 cellOrigin μ`, and elsewhere
  have hB0 : ∀ μ, fbBStrAdj k u cellOrigin μ = u μ := fun μ => by
    unfold fbBStrAdj; simp
  have hB1 : ∀ μ, fbBStrAdj k u (flipBit4 cellOrigin μ) μ = phM k μ * u μ := fun μ => by
    unfold fbBStrAdj
    have hne : flipBit4 cellOrigin μ ≠ cellOrigin := flipBit4_ne_self cellOrigin μ
    simp [hne]
  -- (1) Non-corner divergence vanishes identically
  have hdiv_nc : ∀ s : Cell4, s ≠ cellOrigin → fbDiv k (fbBStrAdj k u) s = 0 := by
    intro s hs
    unfold fbDiv
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases h1 : s = flipBit4 cellOrigin μ
    · subst h1
      rw [hB1 μ, flipBit4_invol, hB0 μ]; ring
    · have h2 : flipBit4 s μ ≠ cellOrigin := by
        intro heq; exact h1 ((flipBit4_eq_iff s cellOrigin μ).mp heq)
      have h3 : flipBit4 s μ ≠ flipBit4 cellOrigin μ := by
        intro heq
        have := congr_arg (fun t => flipBit4 t μ) heq
        rw [flipBit4_invol, flipBit4_invol] at this
        exact hs this
      unfold fbBStrAdj
      simp [hs, h1, h2, h3]
  -- (2) Corner divergence
  have hdiv_0 : fbDiv k (fbBStrAdj k u) cellOrigin = ∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ := by
    unfold fbDiv
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hB0 μ, hB1 μ]; ring
  -- (3) Exact norm squared `2 ‖u‖²`
  have hnorm_sum : ∀ μ : Fin 4, ∑ s : Cell4, ‖fbBStrAdj k u s μ‖ ^ 2 = 2 * ‖u μ‖ ^ 2 := by
    intro μ
    have hpair : ∑ s : Cell4, ‖fbBStrAdj k u s μ‖ ^ 2 =
        ‖fbBStrAdj k u cellOrigin μ‖ ^ 2 + ‖fbBStrAdj k u (flipBit4 cellOrigin μ) μ‖ ^ 2 := by
      have hne : cellOrigin ≠ flipBit4 cellOrigin μ := (flipBit4_ne_self cellOrigin μ).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cellOrigin)]
      have hmem : flipBit4 cellOrigin μ ∈ Finset.univ.erase cellOrigin :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ s ∈ (Finset.univ.erase cellOrigin).erase (flipBit4 cellOrigin μ),
          ‖fbBStrAdj k u s μ‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs1 : s ≠ flipBit4 cellOrigin μ := (Finset.mem_erase.mp hs).1
        have hs0 : s ≠ cellOrigin := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        unfold fbBStrAdj; simp [hs0, hs1]
      rw [hrest, add_zero]
    rw [hpair, hB0 μ, hB1 μ, norm_mul, norm_phM, one_mul]; ring
  have hnorm : (∑ s : Cell4, ∑ μ : Fin 4, ‖fbBStrAdj k u s μ‖ ^ 2) = 2 * ∑ μ : Fin 4, ‖u μ‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => hnorm_sum μ
  -- (4) Exact Laplacian inner product of `A = fbBStrAdj k u`
  set A := fbBStrAdj k u
  have hlap_inner : ∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbLap k A s μ =
      ((16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) - 4 * (∑ μ : Fin 4, Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2) : ℝ) : ℂ) := by
    have hmu : ∀ μ : Fin 4,
        ∑ s : Cell4, star (A s μ) * fbLap k A s μ =
          ((16 * ‖u μ‖ ^ 2 - 4 * Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2 : ℝ) : ℂ) := by
      intro μ
      have hpair : ∑ s : Cell4, star (A s μ) * fbLap k A s μ =
          star (A cellOrigin μ) * fbLap k A cellOrigin μ +
          star (A (flipBit4 cellOrigin μ) μ) * fbLap k A (flipBit4 cellOrigin μ) μ := by
        have hne : flipBit4 cellOrigin μ ≠ cellOrigin := flipBit4_ne_self cellOrigin μ
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cellOrigin)]
        have hmem : flipBit4 cellOrigin μ ∈ Finset.univ.erase cellOrigin :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have hrest : ∑ s ∈ (Finset.univ.erase cellOrigin).erase (flipBit4 cellOrigin μ),
            star (A s μ) * fbLap k A s μ = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hs1 : s ≠ flipBit4 cellOrigin μ := (Finset.mem_erase.mp hs).1
          have hs0 : s ≠ cellOrigin := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          have hA0 : A s μ = 0 := by dsimp only [A]; unfold fbBStrAdj; simp [hs0, hs1]
          rw [hA0, star_zero, zero_mul]
        rw [hrest, add_zero]
      rw [hpair]
      -- Evaluate `fbLap k A cellOrigin μ` and `fbLap k A (flipBit4 cellOrigin μ) μ`
      have hL0 : fbLap k A cellOrigin μ = 8 * u μ - (phP k μ + phM k μ) * (phM k μ * u μ) := by
        unfold fbLap
        rw [hB0 μ]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ), hB1 μ]
        have hrest : ∑ ν ∈ Finset.univ.erase μ,
            (phP k ν + phM k ν) * A (flipBit4 cellOrigin ν) μ = 0 := by
          refine Finset.sum_eq_zero fun ν hν => ?_
          have hne_μ : ν ≠ μ := (Finset.mem_erase.mp hν).1
          have hne0 : flipBit4 cellOrigin ν ≠ cellOrigin := flipBit4_ne_self cellOrigin ν
          have hne1 : flipBit4 cellOrigin ν ≠ flipBit4 cellOrigin μ := fun heq =>
            hne_μ (flipBit4_origin_inj heq)
          have hA0 : A (flipBit4 cellOrigin ν) μ = 0 := by
            dsimp only [A]; unfold fbBStrAdj; simp [hne0, hne1]
          rw [hA0, mul_zero]
        rw [hrest, add_zero]
      have hL1 : fbLap k A (flipBit4 cellOrigin μ) μ =
          8 * (phM k μ * u μ) - (phP k μ + phM k μ) * u μ := by
        unfold fbLap
        rw [hB1 μ]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ), flipBit4_invol, hB0 μ]
        have hrest : ∑ ν ∈ Finset.univ.erase μ,
            (phP k ν + phM k ν) * A (flipBit4 (flipBit4 cellOrigin μ) ν) μ = 0 := by
          refine Finset.sum_eq_zero fun ν hν => ?_
          have hne_μ : ν ≠ μ := (Finset.mem_erase.mp hν).1
          have hne0 : flipBit4 (flipBit4 cellOrigin μ) ν ≠ cellOrigin := by
            intro heq
            have := congr_fun heq ν
            simp only [flipBit4, cellOrigin, Function.update_self, Function.update_of_ne hne_μ] at this
            simp at this
          have hne1 : flipBit4 (flipBit4 cellOrigin μ) ν ≠ flipBit4 cellOrigin μ :=
            flipBit4_ne_self _ ν
          have hA0 : A (flipBit4 (flipBit4 cellOrigin μ) ν) μ = 0 := by
            dsimp only [A]; unfold fbBStrAdj; simp [hne0, hne1]
          rw [hA0, mul_zero]
        rw [hrest, add_zero]
      rw [hL0, hL1, hB0 μ, hB1 μ, star_mul', star_phM]
      have hpm : phP k μ * phM k μ = 1 := phP_mul_phM k μ
      have hadd := phP_add_phM k μ
      have hsu : star (u μ) * u μ = ((‖u μ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (u μ) * (8 * u μ - (phP k μ + phM k μ) * (phM k μ * u μ)) +
            phP k μ * star (u μ) * (8 * (phM k μ * u μ) - (phP k μ + phM k μ) * u μ)
          = (8 + 8 * (phP k μ * phM k μ) - (phP k μ + phM k μ) * (phP k μ + phM k μ)) *
              (star (u μ) * u μ) := by ring
        _ = (16 - ((2 * Real.cos (k μ) : ℝ) : ℂ) * ((2 * Real.cos (k μ) : ℝ) : ℂ)) *
              ((‖u μ‖ ^ 2 : ℝ) : ℂ) := by rw [hpm, hadd, hsu]; ring
        _ = ((16 * ‖u μ‖ ^ 2 - 4 * Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
    rw [Finset.sum_comm]
    calc ∑ μ : Fin 4, ∑ s : Cell4, star (A s μ) * fbLap k A s μ
        = ∑ μ : Fin 4, ((16 * ‖u μ‖ ^ 2 - 4 * Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun μ _ => hmu μ
      _ = ((16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) - 4 * (∑ μ : Fin 4, Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 2
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
  -- (5) Combine Hodge identity + divergence energy
  have hdiv_energy : ∑ s : Cell4, ((‖fbDiv k A s‖ ^ 2 : ℝ) : ℂ) =
      ((‖∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cellOrigin), hdiv_0]
    have hrest : ∑ s ∈ Finset.univ.erase cellOrigin, ((‖fbDiv k A s‖ ^ 2 : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [hdiv_nc s (Finset.mem_erase.mp hs).1]; simp
    rw [hrest, add_zero]
  have hcurl_complex : ∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ =
      ((16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) -
        4 * (∑ μ : Fin 4, Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2) -
        ‖∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ‖ ^ 2 : ℝ) : ℂ) := by
    have hadd : (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ) +
        (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbGrad k (fbDiv k A) s μ) =
        ∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbLap k A s μ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← mul_add, fb_maxwell_laplacian_decomp]
    rw [fb_inner_grad_div, hdiv_energy, hlap_inner] at hadd
    have hsub := eq_sub_of_add_eq hadd
    rw [hsub]; push_cast; ring
  have hcurl_re : (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ).re =
      16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) -
      4 * (∑ μ : Fin 4, Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2) -
      ‖∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ‖ ^ 2 := by
    rw [hcurl_complex, Complex.ofReal_re]
  refine ⟨hdiv_nc, hdiv_0, hnorm, hcurl_re, ?_⟩
  have hcos_nn : 0 ≤ ∑ μ : Fin 4, Real.cos (k μ) ^ 2 * ‖u μ‖ ^ 2 :=
    Finset.sum_nonneg fun μ _ => by positivity
  linarith [sq_nonneg ‖∑ μ : Fin 4, (1 - phM k μ * phM k μ) * u μ‖]

/-- 16-point Walsh–Hadamard character `(-1)^{ℓ · s}` on `Cell4 = {0, 1}⁴`. -/
def whSign (ℓ s : Cell4) : ℝ :=
  ∏ μ : Fin 4, if ℓ μ && s μ then (-1 : ℝ) else 1

lemma whSign_mul_flip (ℓ s : Cell4) (μ : Fin 4) :
    whSign ℓ (flipBit4 s μ) = (if ℓ μ then (-1 : ℝ) else 1) * whSign ℓ s := by
  unfold whSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
  have hrest : ∏ ν ∈ Finset.univ.erase μ, (if ℓ ν && flipBit4 s μ ν then (-1 : ℝ) else 1) =
      ∏ ν ∈ Finset.univ.erase μ, (if ℓ ν && s ν then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun ν hν => ?_
    have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
    simp [flipBit4, hne]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [flipBit4, Function.update_self]
  cases hℓ : ℓ μ <;> cases hs : s μ <;> norm_num

private lemma whSign_mul_same (ℓ₁ ℓ₂ s : Cell4) :
    whSign ℓ₁ s * whSign ℓ₂ s = whSign (fun μ => xor (ℓ₁ μ) (ℓ₂ μ)) s := by
  unfold whSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => ?_
  cases h1 : ℓ₁ μ <;> cases h2 : ℓ₂ μ <;> cases hs : s μ <;> simp [h1, h2]

lemma whSign_ortho (ℓ₁ ℓ₂ : Cell4) :
    ∑ s : Cell4, whSign ℓ₁ s * whSign ℓ₂ s = if ℓ₁ = ℓ₂ then 16 else 0 := by
  have hfac : ∑ s : Cell4, whSign ℓ₁ s * whSign ℓ₂ s =
      ∏ μ : Fin 4, ∑ b : Bool, (if xor (ℓ₁ μ) (ℓ₂ μ) && b then (-1 : ℝ) else 1) := by
    have hrew : ∑ s : Cell4, whSign ℓ₁ s * whSign ℓ₂ s =
        ∑ s : Cell4, ∏ μ : Fin 4, (if xor (ℓ₁ μ) (ℓ₂ μ) && s μ then (-1 : ℝ) else 1) :=
      Finset.sum_congr rfl fun s _ => whSign_mul_same ℓ₁ ℓ₂ s
    rw [hrew, Fintype.prod_sum]
  rw [hfac]
  have hterm : ∀ μ : Fin 4,
      (∑ b : Bool, (if xor (ℓ₁ μ) (ℓ₂ μ) && b then (-1 : ℝ) else 1)) =
      if ℓ₁ μ = ℓ₂ μ then 2 else 0 := by
    intro μ
    rw [Fintype.sum_bool]
    cases h1 : ℓ₁ μ <;> cases h2 : ℓ₂ μ <;> norm_num
  rw [Finset.prod_congr rfl fun μ _ => hterm μ]
  by_cases heq : ℓ₁ = ℓ₂
  · subst heq
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [heq, ↓reduceIte]
    have hex : ∃ μ : Fin 4, ℓ₁ μ ≠ ℓ₂ μ := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    obtain ⟨μ₀, hμ₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [hμ₀])

lemma whSign_comm (ℓ s : Cell4) : whSign ℓ s = whSign s ℓ := by
  unfold whSign
  refine Finset.prod_congr rfl fun μ _ => by rw [Bool.and_comm]

/-- Normalized 16-point Walsh–Hadamard Fourier transform on `Cell4 → Fin 4 → ℂ`. -/
def whFwd (A : Cell4 → Fin 4 → ℂ) (ℓ : Cell4) (μ : Fin 4) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) * ∑ s : Cell4, (whSign ℓ s : ℂ) * A s μ

lemma whFwd_parseval (A B : Cell4 → Fin 4 → ℂ) :
    ∑ ℓ : Cell4, ∑ μ : Fin 4, star (whFwd A ℓ μ) * whFwd B ℓ μ =
      ∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * B s μ := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun s μ => star (A s μ) * B s μ)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  unfold whFwd
  have h1 : ∑ ℓ : Cell4,
      star (((1 / 4 : ℝ) : ℂ) * ∑ s : Cell4, (whSign ℓ s : ℂ) * A s μ) *
      (((1 / 4 : ℝ) : ℂ) * ∑ t : Cell4, (whSign ℓ t : ℂ) * B t μ) =
      ((1 / 16 : ℝ) : ℂ) * ∑ s : Cell4, ∑ t : Cell4,
        (∑ ℓ : Cell4, ((whSign ℓ s * whSign ℓ t : ℝ) : ℂ)) * (star (A s μ) * B t μ) := by
    have hexp : ∀ ℓ : Cell4,
        star (((1 / 4 : ℝ) : ℂ) * ∑ s : Cell4, (whSign ℓ s : ℂ) * A s μ) *
        (((1 / 4 : ℝ) : ℂ) * ∑ t : Cell4, (whSign ℓ t : ℂ) * B t μ) =
        ((1 / 16 : ℝ) : ℂ) * ∑ s : Cell4, ∑ t : Cell4,
          ((whSign ℓ s * whSign ℓ t : ℝ) : ℂ) * (star (A s μ) * B t μ) := by
      intro ℓ
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum]
      have hst : ∑ s : Cell4, star ((whSign ℓ s : ℂ) * A s μ) =
          ∑ s : Cell4, (whSign ℓ s : ℂ) * star (A s μ) :=
        Finset.sum_congr rfl fun s _ => by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
      rw [hst]
      calc ((1 / 4 : ℝ) : ℂ) * (∑ s : Cell4, (whSign ℓ s : ℂ) * star (A s μ)) *
            (((1 / 4 : ℝ) : ℂ) * ∑ t : Cell4, (whSign ℓ t : ℂ) * B t μ)
          = ((1 / 16 : ℝ) : ℂ) * ((∑ s : Cell4, (whSign ℓ s : ℂ) * star (A s μ)) *
              (∑ t : Cell4, (whSign ℓ t : ℂ) * B t μ)) := by push_cast; ring
        _ = ((1 / 16 : ℝ) : ℂ) * ∑ s : Cell4, ∑ t : Cell4,
              ((whSign ℓ s * whSign ℓ t : ℝ) : ℂ) * (star (A s μ) * B t μ) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            push_cast; ring
    rw [Finset.sum_congr rfl fun ℓ _ => hexp ℓ, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
  rw [h1]
  have hortho : ∀ s t : Cell4,
      (∑ ℓ : Cell4, ((whSign ℓ s * whSign ℓ t : ℝ) : ℂ)) = if s = t then 16 else 0 := by
    intro s t
    rw [← Complex.ofReal_sum]
    have hsw : ∑ ℓ : Cell4, whSign ℓ s * whSign ℓ t = ∑ ℓ : Cell4, whSign s ℓ * whSign t ℓ :=
      Finset.sum_congr rfl fun ℓ _ => by rw [whSign_comm ℓ s, whSign_comm ℓ t]
    rw [hsw, whSign_ortho]
    split_ifs <;> simp
  simp_rw [hortho]
  have hinner : ∀ s : Cell4,
      ∑ t : Cell4, (if s = t then (16 : ℂ) else 0) * (star (A s μ) * B t μ) =
        16 * (star (A s μ) * B s μ) := by
    intro s
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts.symm]
    · intro h; exact (h (Finset.mem_univ s)).elim
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc]
  have h16 : ((1 / 16 : ℝ) : ℂ) * 16 = 1 := by push_cast; ring
  rw [h16, one_mul]

lemma whFwd_normSq (A : Cell4 → Fin 4 → ℂ) :
    ∑ ℓ : Cell4, ∑ μ : Fin 4, ‖whFwd A ℓ μ‖ ^ 2 = ∑ s : Cell4, ∑ μ : Fin 4, ‖A s μ‖ ^ 2 := by
  have h := congr_arg Complex.re (whFwd_parseval A A)
  have hre : ∀ (f : Cell4 → Fin 4 → ℂ),
      (∑ s : Cell4, ∑ μ : Fin 4, star (f s μ) * f s μ).re = ∑ s : Cell4, ∑ μ : Fin 4, ‖f s μ‖ ^ 2 := by
    intro f
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rwa [hre, hre] at h

/-- Alias momentum difference vector `κ_μ(k, ℓ) = (-1)^{ℓ_μ} e^{i k_μ} - 1`. -/
def fbAliasK (k : Fin 4 → ℝ) (ℓ : Cell4) (μ : Fin 4) : ℂ :=
  ((if ℓ μ then (-1 : ℝ) else 1 : ℝ) : ℂ) * phP k μ - 1

/-- Alias 4D scalar Laplacian eigenvalue `Δ(k, ℓ) = ∑_μ ‖κ_μ(k, ℓ)‖² ∈ [0, 16]`. -/
def fbAliasLap (k : Fin 4 → ℝ) (ℓ : Cell4) : ℝ :=
  ∑ μ : Fin 4, ‖fbAliasK k ℓ μ‖ ^ 2

lemma fbAliasLap_bounds (k : Fin 4 → ℝ) (ℓ : Cell4) :
    0 ≤ fbAliasLap k ℓ ∧ fbAliasLap k ℓ ≤ 16 := by
  refine ⟨Finset.sum_nonneg fun μ _ => sq_nonneg _, ?_⟩
  have hle4 : ∀ μ : Fin 4, ‖fbAliasK k ℓ μ‖ ^ 2 ≤ 4 := by
    intro μ
    have hnorm : ‖fbAliasK k ℓ μ‖ ≤ 2 := by
      unfold fbAliasK
      have h1 : ‖((if ℓ μ then (-1 : ℝ) else 1 : ℝ) : ℂ) * phP k μ‖ = 1 := by
        rw [norm_mul, Complex.norm_real, norm_phP, mul_one]
        cases ℓ μ <;> norm_num
      calc ‖((if ℓ μ then (-1 : ℝ) else 1 : ℝ) : ℂ) * phP k μ - 1‖
          ≤ ‖((if ℓ μ then (-1 : ℝ) else 1 : ℝ) : ℂ) * phP k μ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [h1, norm_one]
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (fbAliasK k ℓ μ)]
  calc fbAliasLap k ℓ ≤ ∑ _μ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun μ _ => hle4 μ
    _ = 16 := by simp; norm_num

lemma whFwd_flip (A : Cell4 → Fin 4 → ℂ) (ℓ : Cell4) (μ ν : Fin 4) :
    whFwd (fun s α => A (flipBit4 s ν) α) ℓ μ =
      ((if ℓ ν then (-1 : ℝ) else 1 : ℝ) : ℂ) * whFwd A ℓ μ := by
  unfold whFwd
  rw [← sum_flipBit4 ν (fun s => (whSign ℓ s : ℂ) * A (flipBit4 s ν) μ)]
  have hterm : ∀ s : Cell4,
      (whSign ℓ (flipBit4 s ν) : ℂ) * A (flipBit4 (flipBit4 s ν) ν) μ =
      ((if ℓ ν then (-1 : ℝ) else 1 : ℝ) : ℂ) * ((whSign ℓ s : ℂ) * A s μ) := by
    intro s
    rw [flipBit4_invol, whSign_mul_flip]
    push_cast; ring
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum]; ring

/-- Exact Fourier block-diagonalization of `fbCurlStarCurl k`:
`whFwd (d_k^* d_k A) ℓ μ = Δ(k, ℓ) Â(ℓ, μ) - κ(k, ℓ, μ) ∑_ν star(κ(k, ℓ, ν)) Â(ℓ, ν)`. -/
private lemma whFwd_curlStarCurl (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) (ℓ : Cell4) (μ : Fin 4) :
    whFwd (fbCurlStarCurl k A) ℓ μ =
      (fbAliasLap k ℓ : ℂ) * whFwd A ℓ μ -
        fbAliasK k ℓ μ * ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * whFwd A ℓ ν := by
  -- First compute `whFwd` of each `ν`-term in `fbCurlStarCurl`
  have hlin : whFwd (fbCurlStarCurl k A) ℓ μ =
      ∑ ν : Fin 4, (whFwd (fun s α => fbCurl k A s α ν) ℓ μ -
        phM k ν * whFwd (fun s α => fbCurl k A (flipBit4 s ν) α ν) ℓ μ) := by
    unfold whFwd fbCurlStarCurl
    have hmul_in : ∑ s : Cell4, (whSign ℓ s : ℂ) *
          ∑ ν : Fin 4, (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν) =
        ∑ ν : Fin 4, ((∑ s : Cell4, (whSign ℓ s : ℂ) * fbCurl k A s μ ν) -
          phM k ν * ∑ s : Cell4, (whSign ℓ s : ℂ) * fbCurl k A (flipBit4 s ν) μ ν) := by
      calc ∑ s : Cell4, (whSign ℓ s : ℂ) *
            ∑ ν : Fin 4, (fbCurl k A s μ ν - phM k ν * fbCurl k A (flipBit4 s ν) μ ν)
          = ∑ s : Cell4, ∑ ν : Fin 4,
              ((whSign ℓ s : ℂ) * fbCurl k A s μ ν -
               phM k ν * ((whSign ℓ s : ℂ) * fbCurl k A (flipBit4 s ν) μ ν)) :=
            Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
        _ = ∑ ν : Fin 4, ∑ s : Cell4,
              ((whSign ℓ s : ℂ) * fbCurl k A s μ ν -
               phM k ν * ((whSign ℓ s : ℂ) * fbCurl k A (flipBit4 s ν) μ ν)) := Finset.sum_comm
        _ = ∑ ν : Fin 4, ((∑ s : Cell4, (whSign ℓ s : ℂ) * fbCurl k A s μ ν) -
              phM k ν * ∑ s : Cell4, (whSign ℓ s : ℂ) * fbCurl k A (flipBit4 s ν) μ ν) :=
            Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hmul_in, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have hcurl_hat : ∀ ν : Fin 4,
      whFwd (fun s α => fbCurl k A s α ν) ℓ μ =
        fbAliasK k ℓ μ * whFwd A ℓ ν - fbAliasK k ℓ ν * whFwd A ℓ μ := by
    intro ν
    have h1 := whFwd_flip A ℓ ν μ
    have h2 := whFwd_flip A ℓ μ ν
    unfold whFwd at h1 h2 ⊢
    unfold fbAliasK fbCurl
    have hsum : ∑ s : Cell4, (whSign ℓ s : ℂ) *
          (A s μ + phP k μ * A (flipBit4 s μ) ν - phP k ν * A (flipBit4 s ν) μ - A s ν) =
        (∑ s : Cell4, (whSign ℓ s : ℂ) * A s μ) +
        phP k μ * (∑ s : Cell4, (whSign ℓ s : ℂ) * A (flipBit4 s μ) ν) -
        phP k ν * (∑ s : Cell4, (whSign ℓ s : ℂ) * A (flipBit4 s ν) μ) -
        (∑ s : Cell4, (whSign ℓ s : ℂ) * A s ν) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum]
    linear_combination phP k μ * h1 - phP k ν * h2
  rw [hlin]
  have hterm : ∀ ν : Fin 4,
      whFwd (fun s α => fbCurl k A s α ν) ℓ μ -
        phM k ν * whFwd (fun s α => fbCurl k A (flipBit4 s ν) α ν) ℓ μ =
      ((‖fbAliasK k ℓ ν‖ ^ 2 : ℝ) : ℂ) * whFwd A ℓ μ -
        fbAliasK k ℓ μ * (star (fbAliasK k ℓ ν) * whFwd A ℓ ν) := by
    intro ν
    rw [whFwd_flip (fun s α => fbCurl k A s α ν) ℓ μ ν, hcurl_hat ν]
    have hsk : star (fbAliasK k ℓ ν) = ((if ℓ ν then (-1 : ℝ) else 1 : ℝ) : ℂ) * phM k ν - 1 := by
      unfold fbAliasK
      rw [star_sub, star_mul', star_one, star_phP, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hnormk : ((‖fbAliasK k ℓ ν‖ ^ 2 : ℝ) : ℂ) = star (fbAliasK k ℓ ν) * fbAliasK k ℓ ν := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnormk, hsk]; ring
  rw [Finset.sum_congr rfl fun ν _ => hterm ν, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Complex.ofReal_sum]
  rfl

/-- Orthogonal longitudinal projection `P_∥(k, ℓ)` along `κ(k, ℓ)` in `ℂ⁴`. -/
def fbProjPar (k : Fin 4 → ℝ) (ℓ : Cell4) (v : Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  if fbAliasLap k ℓ = 0 then v μ
  else ((∑ ν : Fin 4, star (fbAliasK k ℓ ν) * v ν) / (fbAliasLap k ℓ : ℂ)) * fbAliasK k ℓ μ

/-- Orthogonal transverse projection `P_⊥(k, ℓ) = I - P_∥(k, ℓ)` in `ℂ⁴`. -/
def fbProjPerp (k : Fin 4 → ℝ) (ℓ : Cell4) (v : Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  v μ - fbProjPar k ℓ v μ

lemma fbProj_ortho_and_norm (k : Fin 4 → ℝ) (ℓ : Cell4) (v : Fin 4 → ℂ) :
    (∑ μ : Fin 4, star (fbProjPar k ℓ v μ) * fbProjPerp k ℓ v μ = 0) ∧
    (∑ μ : Fin 4, ‖v μ‖ ^ 2 =
      (∑ μ : Fin 4, ‖fbProjPar k ℓ v μ‖ ^ 2) + ∑ μ : Fin 4, ‖fbProjPerp k ℓ v μ‖ ^ 2) := by
  have horth : ∑ μ : Fin 4, star (fbProjPar k ℓ v μ) * fbProjPerp k ℓ v μ = 0 := by
    unfold fbProjPerp fbProjPar
    by_cases h0 : fbAliasLap k ℓ = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      set c : ℂ := (∑ ν : Fin 4, star (fbAliasK k ℓ ν) * v ν) / (fbAliasLap k ℓ : ℂ)
      have hΔ : (fbAliasLap k ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      have hkk : ∑ μ : Fin 4, star (fbAliasK k ℓ μ) * fbAliasK k ℓ μ = (fbAliasLap k ℓ : ℂ) := by
        unfold fbAliasLap
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc ∑ μ : Fin 4, star (c * fbAliasK k ℓ μ) * (v μ - c * fbAliasK k ℓ μ)
          = star c * ∑ μ : Fin 4,
              (star (fbAliasK k ℓ μ) * v μ - c * (star (fbAliasK k ℓ μ) * fbAliasK k ℓ μ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => by rw [star_mul']; ring
        _ = star c * ((∑ μ : Fin 4, star (fbAliasK k ℓ μ) * v μ) -
              c * ∑ μ : Fin 4, star (fbAliasK k ℓ μ) * fbAliasK k ℓ μ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = star c * ((∑ μ : Fin 4, star (fbAliasK k ℓ μ) * v μ) -
              c * (fbAliasLap k ℓ : ℂ)) := by rw [hkk]
        _ = 0 := by dsimp only [c]; field_simp [hΔ]; ring
  refine ⟨horth, ?_⟩
  have hsum : ∑ μ : Fin 4, ((‖v μ‖ ^ 2 : ℝ) : ℂ) =
      (∑ μ : Fin 4, ((‖fbProjPar k ℓ v μ‖ ^ 2 : ℝ) : ℂ)) +
      (∑ μ : Fin 4, ((‖fbProjPerp k ℓ v μ‖ ^ 2 : ℝ) : ℂ)) := by
    have hsplit : ∀ μ : Fin 4, ((‖v μ‖ ^ 2 : ℝ) : ℂ) =
        ((‖fbProjPar k ℓ v μ‖ ^ 2 : ℝ) : ℂ) + ((‖fbProjPerp k ℓ v μ‖ ^ 2 : ℝ) : ℂ) +
        star (fbProjPar k ℓ v μ) * fbProjPerp k ℓ v μ +
        star (fbProjPerp k ℓ v μ) * fbProjPar k ℓ v μ := by
      intro μ
      have hv : v μ = fbProjPar k ℓ v μ + fbProjPerp k ℓ v μ := by unfold fbProjPerp; ring
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hsq, hsq, hv, star_add]; ring
    have horth2 : ∑ μ : Fin 4, star (fbProjPerp k ℓ v μ) * fbProjPar k ℓ v μ = 0 := by
      have h := congr_arg star horth
      rw [star_sum, star_zero] at h
      simpa [star_mul', mul_comm] using h
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [horth, horth2, add_zero, add_zero]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add] at hsum
  exact Complex.ofReal_injective hsum

private lemma whFwd_ape1_proj (k : Fin 4 → ℝ) (α : ℝ) (A : Cell4 → Fin 4 → ℂ) (ℓ : Cell4) (μ : Fin 4) :
    whFwd (fbAPE1 k α A) ℓ μ =
      fbProjPar k ℓ (whFwd A ℓ) μ +
        ((1 - (α / 6) * fbAliasLap k ℓ : ℝ) : ℂ) * fbProjPerp k ℓ (whFwd A ℓ) μ := by
  have hape : whFwd (fbAPE1 k α A) ℓ μ =
      whFwd A ℓ μ - ((α / 6 : ℝ) : ℂ) * whFwd (fbCurlStarCurl k A) ℓ μ := by
    unfold whFwd
    have hpt : ∀ s : Cell4, (whSign ℓ s : ℂ) * fbAPE1 k α A s μ =
        (whSign ℓ s : ℂ) * A s μ -
          ((α / 6 : ℝ) : ℂ) * ((whSign ℓ s : ℂ) * fbCurlStarCurl k A s μ) := fun s => by
      rw [fb_ape1_eq_id_sub_curlStarCurl]; ring
    rw [Finset.sum_congr rfl fun s _ => hpt s, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hape, whFwd_curlStarCurl]
  unfold fbProjPerp fbProjPar
  by_cases h0 : fbAliasLap k ℓ = 0
  · have hk0 : ∀ ν : Fin 4, fbAliasK k ℓ ν = 0 := by
      intro ν
      have hle : ‖fbAliasK k ℓ ν‖ ^ 2 ≤ fbAliasLap k ℓ :=
        Finset.single_le_sum (fun i _ => sq_nonneg ‖fbAliasK k ℓ i‖) (Finset.mem_univ ν)
      have hsq0 : ‖fbAliasK k ℓ ν‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    simp [h0, hk0 μ]
  · simp only [h0, ↓reduceIte]
    have hΔ : (fbAliasLap k ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    push_cast
    field_simp [hΔ]; ring

lemma whFwd_ape_iter (k : Fin 4 → ℝ) (α : ℝ) (m : ℕ) (A : Cell4 → Fin 4 → ℂ)
    (ℓ : Cell4) (μ : Fin 4) :
    whFwd ((fbAPE1 k α)^[m] A) ℓ μ =
      fbProjPar k ℓ (whFwd A ℓ) μ +
        (((1 - (α / 6) * fbAliasLap k ℓ) ^ m : ℝ) : ℂ) * fbProjPerp k ℓ (whFwd A ℓ) μ := by
  induction m generalizing A with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Complex.ofReal_one, one_mul]
    unfold fbProjPerp; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (fbAPE1 k α A)]
    -- Compute `fbProjPar` and `fbProjPerp` on `whFwd (fbAPE1 k α A) ℓ`
    have hpar : fbProjPar k ℓ (whFwd (fbAPE1 k α A) ℓ) μ = fbProjPar k ℓ (whFwd A ℓ) μ := by
      unfold fbProjPar
      by_cases h0 : fbAliasLap k ℓ = 0
      · simp only [h0, ↓reduceIte, whFwd_ape1_proj]
        simp [fbProjPerp, fbProjPar, h0]
      · simp only [h0, ↓reduceIte]
        congr 1; congr 1
        have hdot : ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * whFwd (fbAPE1 k α A) ℓ ν =
            ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * whFwd A ℓ ν := by
          have h1 : ∀ ν, star (fbAliasK k ℓ ν) * whFwd (fbAPE1 k α A) ℓ ν =
              star (fbAliasK k ℓ ν) * fbProjPar k ℓ (whFwd A ℓ) ν +
              ((1 - (α / 6) * fbAliasLap k ℓ : ℝ) : ℂ) *
                (star (fbAliasK k ℓ ν) * fbProjPerp k ℓ (whFwd A ℓ) ν) := fun ν => by
            rw [whFwd_ape1_proj]; ring
          rw [Finset.sum_congr rfl fun ν _ => h1 ν, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hkk : ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * fbAliasK k ℓ ν = (fbAliasLap k ℓ : ℂ) := by
            unfold fbAliasLap; rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hΔ : (fbAliasLap k ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          have hpar_dot : ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * fbProjPar k ℓ (whFwd A ℓ) ν =
              ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * whFwd A ℓ ν := by
            unfold fbProjPar; simp only [h0, ↓reduceIte]
            calc ∑ ν : Fin 4, star (fbAliasK k ℓ ν) *
                  (((∑ j : Fin 4, star (fbAliasK k ℓ j) * whFwd A ℓ j) / (fbAliasLap k ℓ : ℂ)) *
                    fbAliasK k ℓ ν)
                = ((∑ j : Fin 4, star (fbAliasK k ℓ j) * whFwd A ℓ j) / (fbAliasLap k ℓ : ℂ)) *
                    ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * fbAliasK k ℓ ν := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
              _ = ∑ j : Fin 4, star (fbAliasK k ℓ j) * whFwd A ℓ j := by rw [hkk]; field_simp [hΔ]
          have hperp_dot : ∑ ν : Fin 4, star (fbAliasK k ℓ ν) * fbProjPerp k ℓ (whFwd A ℓ) ν = 0 := by
            unfold fbProjPerp
            simp_rw [mul_sub, Finset.sum_sub_distrib, hpar_dot, sub_self]
          rw [hpar_dot, hperp_dot, mul_zero, add_zero]
        exact hdot
    have hperp : fbProjPerp k ℓ (whFwd (fbAPE1 k α A) ℓ) μ =
        ((1 - (α / 6) * fbAliasLap k ℓ : ℝ) : ℂ) * fbProjPerp k ℓ (whFwd A ℓ) μ := by
      change whFwd (fbAPE1 k α A) ℓ μ - fbProjPar k ℓ (whFwd (fbAPE1 k α A) ℓ) μ = _
      rw [hpar, whFwd_ape1_proj]; ring
    rw [hpar, hperp, pow_succ]
    push_cast; ring

/-- Exact Fourier energy of `m`-step APE smearing:
`‖S_APE(k, α)^m A‖² = ∑_ℓ (‖P_∥ Â(ℓ)‖² + (1 - (α/6) Δ_ℓ)^{2m} ‖P_⊥ Â(ℓ)‖²)`. -/
private lemma fb_ape_iter_normSq (k : Fin 4 → ℝ) (α : ℝ) (m : ℕ) (A : Cell4 → Fin 4 → ℂ) :
    ∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 k α)^[m] A s μ‖ ^ 2 =
      ∑ ℓ : Cell4, ((∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
        (1 - (α / 6) * fbAliasLap k ℓ) ^ (2 * m) * ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) := by
  rw [← whFwd_normSq]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  set c : ℝ := (1 - (α / 6) * fbAliasLap k ℓ) ^ m
  have horth := (fbProj_ortho_and_norm k ℓ (whFwd A ℓ)).1
  have horth2 : ∑ μ : Fin 4, star (fbProjPerp k ℓ (whFwd A ℓ) μ) * fbProjPar k ℓ (whFwd A ℓ) μ = 0 := by
    have h := congr_arg star horth
    rw [star_sum, star_zero] at h
    simpa [star_mul', mul_comm] using h
  have hsum : ∑ μ : Fin 4, ((‖whFwd ((fbAPE1 k α)^[m] A) ℓ μ‖ ^ 2 : ℝ) : ℂ) =
      (∑ μ : Fin 4, ((‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ)) +
      ((c ^ 2 : ℝ) : ℂ) * (∑ μ : Fin 4, ((‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ)) := by
    have hpt : ∀ μ : Fin 4, ((‖whFwd ((fbAPE1 k α)^[m] A) ℓ μ‖ ^ 2 : ℝ) : ℂ) =
        ((‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ) +
        ((c ^ 2 : ℝ) : ℂ) * ((‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ) +
        (c : ℂ) * (star (fbProjPar k ℓ (whFwd A ℓ) μ) * fbProjPerp k ℓ (whFwd A ℓ) μ) +
        (c : ℂ) * (star (fbProjPerp k ℓ (whFwd A ℓ) μ) * fbProjPar k ℓ (whFwd A ℓ) μ) := by
      intro μ
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hsq, hsq, whFwd_ape_iter, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      dsimp only [c]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, horth2, mul_zero, add_zero, add_zero]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_add] at hsum
  have hre := Complex.ofReal_injective hsum
  have hc2 : c ^ 2 = (1 - (α / 6) * fbAliasLap k ℓ) ^ (2 * m) := by
    dsimp only [c]; rw [← pow_mul, mul_comm m 2]
  rwa [hc2] at hre

/-- Exact Fourier curl energy identity:
`Re ⟪A, d_k^* d_k A⟫ = ∑_ℓ Δ(k, ℓ) * ∑_μ ‖P_⊥ Â(ℓ, μ)‖²`. -/
lemma fb_curl_energy_fourier (k : Fin 4 → ℝ) (A : Cell4 → Fin 4 → ℂ) :
    (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ).re =
      ∑ ℓ : Cell4, fbAliasLap k ℓ * ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 := by
  rw [← whFwd_parseval]
  have hterm : ∀ ℓ : Cell4,
      ∑ μ : Fin 4, star (whFwd A ℓ μ) * whFwd (fbCurlStarCurl k A) ℓ μ =
        ((fbAliasLap k ℓ * ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ) := by
    intro ℓ
    have hsplit : ∀ μ : Fin 4,
        whFwd (fbCurlStarCurl k A) ℓ μ = (fbAliasLap k ℓ : ℂ) * fbProjPerp k ℓ (whFwd A ℓ) μ := by
      intro μ
      rw [whFwd_curlStarCurl]
      unfold fbProjPerp fbProjPar
      by_cases h0 : fbAliasLap k ℓ = 0
      · have hk0 : fbAliasK k ℓ μ = 0 := by
          have hle : ‖fbAliasK k ℓ μ‖ ^ 2 ≤ fbAliasLap k ℓ :=
            Finset.single_le_sum (fun i _ => sq_nonneg ‖fbAliasK k ℓ i‖) (Finset.mem_univ μ)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
        simp [h0, hk0]
      · simp only [h0, ↓reduceIte]
        have hΔ : (fbAliasLap k ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        field_simp [hΔ]
    have horth := (fbProj_ortho_and_norm k ℓ (whFwd A ℓ)).1
    calc ∑ μ : Fin 4, star (whFwd A ℓ μ) * whFwd (fbCurlStarCurl k A) ℓ μ
        = (fbAliasLap k ℓ : ℂ) * ∑ μ : Fin 4,
            star (fbProjPar k ℓ (whFwd A ℓ) μ + fbProjPerp k ℓ (whFwd A ℓ) μ) *
              fbProjPerp k ℓ (whFwd A ℓ) μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [hsplit μ]
          have hv : whFwd A ℓ μ = fbProjPar k ℓ (whFwd A ℓ) μ + fbProjPerp k ℓ (whFwd A ℓ) μ := by
            unfold fbProjPerp; ring
          rw [hv]; ring
      _ = (fbAliasLap k ℓ : ℂ) * ((∑ μ : Fin 4, star (fbProjPar k ℓ (whFwd A ℓ) μ) *
              fbProjPerp k ℓ (whFwd A ℓ) μ) +
            ∑ μ : Fin 4, star (fbProjPerp k ℓ (whFwd A ℓ) μ) * fbProjPerp k ℓ (whFwd A ℓ) μ) := by
          congr 1; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => by rw [star_add]; ring
      _ = (fbAliasLap k ℓ : ℂ) * ∑ μ : Fin 4, ((‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [horth, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((fbAliasLap k ℓ * ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [Finset.sum_congr rfl fun ℓ _ => hterm ℓ, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Elementary monotonicity of odd powers `t ↦ t^{2k+1}` on all of `ℝ`. -/
private lemma odd_pow_le_odd_pow (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    a ^ (2 * k + 1) ≤ b ^ (2 * k + 1) := by
  by_cases ha : 0 ≤ a
  · exact pow_le_pow_left₀ ha hab _
  · by_cases hb : 0 ≤ b
    · have hna : a ^ (2 * k + 1) ≤ 0 := by
        have h1 : (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ a
        have h2 : 0 ≤ (-a) ^ (2 * k + 1) := pow_nonneg (by linarith) _
        linarith
      exact hna.trans (pow_nonneg hb _)
    · have h1 : (-b) ^ (2 * k + 1) ≤ (-a) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      rw [Odd.neg_pow ⟨k, rfl⟩ b, Odd.neg_pow ⟨k, rfl⟩ a] at h1
      linarith

/-- Elementary convex tangent-line lower bound for EVERY even power `2m` on ALL `x, y ∈ ℝ`:
`y^{2m} + 2m · y^{2m - 1} · (x - y) ≤ x^{2m}`. -/
private lemma even_pow_ge_tangent (m : ℕ) (x y : ℝ) :
    y ^ (2 * m) + (2 * m : ℝ) * y ^ (2 * m - 1) * (x - y) ≤ x ^ (2 * m) := by
  cases m with
  | zero => simp
  | succ k =>
    set n : ℕ := 2 * (k + 1)
    have hn_eq : n - 1 = 2 * k + 1 := by omega
    let g : ℝ → ℝ := fun t => t ^ n - y ^ n - (n : ℝ) * y ^ (n - 1) * (t - y)
    have hderiv : ∀ t : ℝ, HasDerivAt g ((n : ℝ) * (t ^ (n - 1) - y ^ (n - 1))) t := fun t => by
      have h1 : HasDerivAt (fun r : ℝ => r ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
        simpa using hasDerivAt_pow n t
      have h2 : HasDerivAt (fun _ : ℝ => y ^ n) 0 t := hasDerivAt_const t (y ^ n)
      have h3 : HasDerivAt (fun r : ℝ => (n : ℝ) * y ^ (n - 1) * (r - y))
          ((n : ℝ) * y ^ (n - 1)) t := by
        have hsub : HasDerivAt (fun r : ℝ => r - y) 1 t := by
          simpa using (hasDerivAt_id t).sub_const y
        simpa using hsub.const_mul ((n : ℝ) * y ^ (n - 1))
      have htot := (h1.sub h2).sub h3
      rwa [show (n : ℝ) * t ^ (n - 1) - 0 - (n : ℝ) * y ^ (n - 1) =
          (n : ℝ) * (t ^ (n - 1) - y ^ (n - 1)) by ring] at htot
    have hcont : Continuous g :=
      ((continuous_pow n).sub continuous_const).sub
        (continuous_const.mul (continuous_id.sub continuous_const))
    have hdiff : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
    have hgy : g y = 0 := by dsimp only [g]; ring
    have hgx : 0 ≤ g x := by
      rcases le_total y x with hyx | hxy
      · have hm : MonotoneOn g (Set.Icc y x) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc y x) hcont.continuousOn
            hdiff.differentiableOn fun t ht => ?_
          rw [(hderiv t).deriv, hn_eq]
          have hpow := odd_pow_le_odd_pow k (interior_subset ht).1
          exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hpow)
        simpa [hgy] using hm ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
      · have ha : AntitoneOn g (Set.Icc x y) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc x y) hcont.continuousOn
            hdiff.differentiableOn fun t ht => ?_
          rw [(hderiv t).deriv, hn_eq]
          have hpow := odd_pow_le_odd_pow k (interior_subset ht).2
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hpow)
        simpa [hgy] using ha ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    have hcast : (n : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by dsimp only [n]; push_cast; ring
    dsimp only [g] at hgx
    rw [hcast] at hgx
    linarith

/-- **EXACT INFINITE-VOLUME 4D BRILLOUIN-ZONE HARD-BLOCKING SPECTRUM
(`fb_hard_blocking_spectrum_all_k`)**:
For **EVERY** Bloch momentum `k ∈ ℝ⁴` (the ENTIRE continuous 4D Brillouin zone, zero sampling grid!),
**EVERY** `m : ℕ`, **EVERY** smearing weight `0 ≤ α ≤ 3/4`, and **EVERY** coarse vector `u : Fin 4 → ℂ`,
letting `B_k^* u = S_APE(k, α)^m (B_str(k)^* u)` (`⟪u, B_k B_k^* u⟫ = ‖B_k^* u‖²`):
  `2 * (1 - (4 / 3) * α) ^ (2 * m) * ‖u‖² ≤ ‖B_k^* u‖² ≤ 2 * ‖u‖²`! -/
theorem fb_hard_blocking_spectrum_all_k (k : Fin 4 → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα34 : α ≤ 3 / 4)
    (m : ℕ) (u : Fin 4 → ℂ) :
    2 * (1 - (4 / 3) * α) ^ (2 * m) * (∑ μ : Fin 4, ‖u μ‖ ^ 2) ≤
      (∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 k α)^[m] (fbBStrAdj k u) s μ‖ ^ 2) ∧
    (∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 k α)^[m] (fbBStrAdj k u) s μ‖ ^ 2) ≤
      2 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) := by
  set A := fbBStrAdj k u
  have hnorm_all := fb_bstr_noncorner_gauge_invariance k u
  have hA_norm : ∑ s : Cell4, ∑ μ : Fin 4, ‖A s μ‖ ^ 2 = 2 * ∑ μ : Fin 4, ‖u μ‖ ^ 2 := hnorm_all.2.2.1
  have hcurl_le : (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ).re ≤
      16 * ∑ μ : Fin 4, ‖u μ‖ ^ 2 := hnorm_all.2.2.2.2
  rw [fb_ape_iter_normSq]
  -- Total Fourier mass `∑_ℓ (‖P_∥‖² + ‖P_⊥‖²) = 2 ‖u‖²`
  have hmass : ∑ ℓ : Cell4, ((∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
        ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) = 2 * ∑ μ : Fin 4, ‖u μ‖ ^ 2 := by
    have h1 : ∀ ℓ : Cell4,
        (∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
          ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 =
        ∑ μ : Fin 4, ‖whFwd A ℓ μ‖ ^ 2 := fun ℓ => (fbProj_ortho_and_norm k ℓ (whFwd A ℓ)).2.symm
    rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, whFwd_normSq, hA_norm]
  constructor
  · -- Lower bound via convex tangent line at `y = 1 - (4/3) α ≥ 0`
    set y : ℝ := 1 - (4 / 3) * α
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hcoef_nn : 0 ≤ (2 * (m : ℝ)) * y ^ (2 * m - 1) * (α / 6) := by positivity
    have hpt : ∀ ℓ : Cell4,
        y ^ (2 * m) * ((∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
            ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) +
          (2 * (m : ℝ)) * y ^ (2 * m - 1) * (α / 6) *
            (8 * ((∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
              ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) -
             fbAliasLap k ℓ * ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) ≤
        (∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
          (1 - (α / 6) * fbAliasLap k ℓ) ^ (2 * m) *
            ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 := by
      intro ℓ
      have hpar_nn : 0 ≤ ∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hperp_nn : 0 ≤ ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ht1 : y ^ (2 * m) + (2 * (m : ℝ)) * y ^ (2 * m - 1) * (1 - y) ≤ 1 := by
        simpa [one_pow] using even_pow_ge_tangent m 1 y
      have ht2 := even_pow_ge_tangent m (1 - (α / 6) * fbAliasLap k ℓ) y
      have h1y : 1 - y = (α / 6) * 8 := by dsimp only [y]; ring
      have h2y : (1 - (α / 6) * fbAliasLap k ℓ) - y = (α / 6) * (8 - fbAliasLap k ℓ) := by
        dsimp only [y]; ring
      rw [h1y] at ht1; rw [h2y] at ht2
      have hm1 := mul_le_mul_of_nonneg_right ht1 hpar_nn
      have hm2 := mul_le_mul_of_nonneg_right ht2 hperp_nn
      linarith
    have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hpt ℓ
    have hlhs : ∑ ℓ : Cell4,
        (y ^ (2 * m) * ((∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
            ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) +
          (2 * (m : ℝ)) * y ^ (2 * m - 1) * (α / 6) *
            (8 * ((∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
              ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2) -
             fbAliasLap k ℓ * ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2)) =
        y ^ (2 * m) * (2 * ∑ μ : Fin 4, ‖u μ‖ ^ 2) +
        (2 * (m : ℝ)) * y ^ (2 * m - 1) * (α / 6) *
          (16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) -
            (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ).re) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, ← fb_curl_energy_fourier]
      ring
    rw [hlhs] at hsum
    have hrem : 0 ≤ (2 * (m : ℝ)) * y ^ (2 * m - 1) * (α / 6) *
        (16 * (∑ μ : Fin 4, ‖u μ‖ ^ 2) -
          (∑ s : Cell4, ∑ μ : Fin 4, star (A s μ) * fbCurlStarCurl k A s μ).re) :=
      mul_nonneg hcoef_nn (by linarith)
    linarith
  · -- Upper bound `≤ 2 ‖u‖²` since `|1 - (α/6) Δ_ℓ| ≤ 1` for `0 ≤ α ≤ 3/4` and `Δ_ℓ ∈ [0, 16]`
    have hpt : ∀ ℓ : Cell4,
        (∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
          (1 - (α / 6) * fbAliasLap k ℓ) ^ (2 * m) *
            ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 ≤
        (∑ μ : Fin 4, ‖fbProjPar k ℓ (whFwd A ℓ) μ‖ ^ 2) +
          ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 := by
      intro ℓ
      have hΔ := fbAliasLap_bounds k ℓ
      have habs : |1 - (α / 6) * fbAliasLap k ℓ| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      have hsq1 : (1 - (α / 6) * fbAliasLap k ℓ) ^ 2 ≤ 1 := by
        have hmul := mul_le_mul habs habs (abs_nonneg _) zero_le_one
        nlinarith [sq_abs (1 - (α / 6) * fbAliasLap k ℓ)]
      have hpow : (1 - (α / 6) * fbAliasLap k ℓ) ^ (2 * m) ≤ 1 := by
        calc (1 - (α / 6) * fbAliasLap k ℓ) ^ (2 * m)
            = ((1 - (α / 6) * fbAliasLap k ℓ) ^ 2) ^ m := by rw [← pow_mul]
          _ ≤ 1 ^ m := pow_le_pow_left₀ (sq_nonneg _) hsq1 m
          _ = 1 := one_pow m
      have hperp_nn : 0 ≤ ∑ μ : Fin 4, ‖fbProjPerp k ℓ (whFwd A ℓ) μ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    exact (Finset.sum_le_sum fun ℓ _ => hpt ℓ).trans hmass.le

/-- **Exact Sharpness of `fb_hard_blocking_spectrum_all_k` at `k* = (π/2, π/2, π/2, π/2)`
(`fb_hard_blocking_sharp_at_half_pi`)**:
At the 4D Brillouin-zone corner `k* = (π/2, π/2, π/2, π/2)`:
1. The scalar Laplacian is `(-Δ_{k*}) = 8 · I_64` identically;
2. On `u_min = (1, -1, 0, 0)` (`‖u_min‖² = 2`), `B_{k*}^* u_min` is an EXACT eigenvector of
   `S_APE(k*, α)` with eigenvalue `1 - (4/3) α`, attaining
     `‖B_{k*}^* u_min‖² = 2 * (1 - (4 / 3) * α) ^ (2 * m) * ‖u_min‖²`;
3. On `u_max = (1, 1, 1, 1)` (`‖u_max‖² = 4`), `B_{k*}^* u_max` is in `ker(d_{k*}^* d_{k*})`,
   attaining `‖B_{k*}^* u_max‖² = 2 * ‖u_max‖²`! -/
theorem fb_hard_blocking_sharp_at_half_pi (α : ℝ) (m : ℕ) :
    let kStar : Fin 4 → ℝ := fun _ => Real.pi / 2
    let uMin : Fin 4 → ℂ := ![1, -1, 0, 0]
    let uMax : Fin 4 → ℂ := ![1, 1, 1, 1]
    (∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 kStar α)^[m] (fbBStrAdj kStar uMin) s μ‖ ^ 2) =
      2 * (1 - (4 / 3) * α) ^ (2 * m) * (∑ μ : Fin 4, ‖uMin μ‖ ^ 2) ∧
    (∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 kStar α)^[m] (fbBStrAdj kStar uMax) s μ‖ ^ 2) =
      2 * (∑ μ : Fin 4, ‖uMax μ‖ ^ 2) := by
  intro kStar uMin uMax
  -- At `kStar = (π/2, π/2, π/2, π/2)`, `phP + phM = I + (-I) = 0`, so `fbLap kStar A = 8 • A`!
  have hlap8 : ∀ (A : Cell4 → Fin 4 → ℂ) s μ, fbLap kStar A s μ = 8 * A s μ := by
    intro A s μ
    unfold fbLap
    have h0 : ∀ ν : Fin 4, (phP kStar ν + phM kStar ν) * A (flipBit4 s ν) μ = 0 := fun ν => by
      dsimp only [kStar]; rw [phP_half_pi, phM_half_pi]; ring
    rw [Finset.sum_eq_zero fun ν _ => h0 ν, sub_zero]
  -- (1) For `uMin = (1, -1, 0, 0)`: `fbDiv kStar (fbBStrAdj kStar uMin) = 0` everywhere!
  have hdivMin : ∀ s : Cell4, fbDiv kStar (fbBStrAdj kStar uMin) s = 0 := by
    intro s
    by_cases hs : s = cellOrigin
    · subst hs
      rw [(fb_bstr_noncorner_gauge_invariance kStar uMin).2.1]
      rw [Fin.sum_univ_four]
      dsimp only [kStar, uMin]
      simp only [phM_half_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · exact (fb_bstr_noncorner_gauge_invariance kStar uMin).1 s hs
  have heigMin : ∀ s μ, fbAPE1 kStar α (fbBStrAdj kStar uMin) s μ =
      ((1 - (4 / 3) * α : ℝ) : ℂ) * fbBStrAdj kStar uMin s μ := by
    intro s μ
    rw [fb_ape1_eq_id_sub_curlStarCurl]
    have hcc : fbCurlStarCurl kStar (fbBStrAdj kStar uMin) s μ = 8 * fbBStrAdj kStar uMin s μ := by
      have hh := fb_maxwell_laplacian_decomp kStar (fbBStrAdj kStar uMin) s μ
      rw [hlap8] at hh
      have hg : fbGrad kStar (fbDiv kStar (fbBStrAdj kStar uMin)) s μ = 0 := by
        unfold fbGrad; rw [hdivMin, hdivMin]; ring
      rw [hg, add_zero] at hh
      exact hh
    rw [hcc]; push_cast; ring
  have hiterMin : ∀ n : ℕ, ∀ s μ, (fbAPE1 kStar α)^[n] (fbBStrAdj kStar uMin) s μ =
      (((1 - (4 / 3) * α) ^ n : ℝ) : ℂ) * fbBStrAdj kStar uMin s μ := by
    intro n
    induction n with
    | zero => intro s μ; simp
    | succ r ih =>
      intro s μ
      rw [Function.iterate_succ_apply']
      have hlin : ∀ (c : ℂ) (B : Cell4 → Fin 4 → ℂ),
          fbAPE1 kStar α (fun t ν => c * B t ν) s μ = c * fbAPE1 kStar α B s μ := by
        intro c B
        rw [fb_ape1_eq_id_sub_curlStarCurl, fb_ape1_eq_id_sub_curlStarCurl]
        have hcc : fbCurlStarCurl kStar (fun t ν => c * B t ν) s μ = c * fbCurlStarCurl kStar B s μ := by
          unfold fbCurlStarCurl fbCurl
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hcc]; ring
      have hfun : (fbAPE1 kStar α)^[r] (fbBStrAdj kStar uMin) =
          fun t ν => (((1 - (4 / 3) * α) ^ r : ℝ) : ℂ) * fbBStrAdj kStar uMin t ν := by
        funext t ν; exact ih t ν
      rw [hfun, hlin, heigMin, pow_succ]
      push_cast; ring
  -- (2) For `uMax = (1, 1, 1, 1)`: `fbBStrAdj kStar uMax` lies in `ker(d_{k*}^* d_{k*})`!
  have hkerMax : ∀ s μ, fbCurlStarCurl kStar (fbBStrAdj kStar uMax) s μ = 0 := by
    intro s μ
    have hdivMax0 : fbDiv kStar (fbBStrAdj kStar uMax) cellOrigin = 8 := by
      rw [(fb_bstr_noncorner_gauge_invariance kStar uMax).2.1, Fin.sum_univ_four]
      dsimp only [kStar, uMax]
      simp only [phM_half_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -4 * hI2
    have huMax : ∀ ν : Fin 4, uMax ν = 1 := fun ν => by
      dsimp only [uMax]
      match ν with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    have hgrad : fbGrad kStar (fbDiv kStar (fbBStrAdj kStar uMax)) s μ =
        8 * fbBStrAdj kStar uMax s μ := by
      unfold fbGrad
      by_cases hs0 : s = cellOrigin
      · subst hs0
        have hne : flipBit4 cellOrigin μ ≠ cellOrigin := flipBit4_ne_self cellOrigin μ
        rw [(fb_bstr_noncorner_gauge_invariance kStar uMax).1 _ hne, hdivMax0]
        unfold fbBStrAdj
        simp only [↓reduceIte, mul_zero, sub_zero, huMax, mul_one]
      · by_cases hs1 : s = flipBit4 cellOrigin μ
        · subst hs1
          rw [(fb_bstr_noncorner_gauge_invariance kStar uMax).1 _ hs0, flipBit4_invol, hdivMax0]
          unfold fbBStrAdj
          simp only [hs0, ↓reduceIte, zero_sub, huMax, mul_one]
          dsimp only [kStar]
          rw [phP_half_pi, phM_half_pi]; ring
        · have hne0 : flipBit4 s μ ≠ cellOrigin := fun heq =>
            hs1 ((flipBit4_eq_iff s cellOrigin μ).mp heq)
          rw [(fb_bstr_noncorner_gauge_invariance kStar uMax).1 _ hs0,
              (fb_bstr_noncorner_gauge_invariance kStar uMax).1 _ hne0]
          unfold fbBStrAdj
          simp [hs0, hs1]
    have hh := fb_maxwell_laplacian_decomp kStar (fbBStrAdj kStar uMax) s μ
    rw [hlap8, hgrad] at hh
    linear_combination hh
  have hiterMax : ∀ n : ℕ, ∀ s μ, (fbAPE1 kStar α)^[n] (fbBStrAdj kStar uMax) s μ =
      fbBStrAdj kStar uMax s μ := by
    intro n
    induction n with
    | zero => intro s μ; simp
    | succ r ih =>
      intro s μ
      rw [Function.iterate_succ_apply']
      have hfun : (fbAPE1 kStar α)^[r] (fbBStrAdj kStar uMax) = fbBStrAdj kStar uMax := by
        funext t ν; exact ih t ν
      rw [hfun, fb_ape1_eq_id_sub_curlStarCurl, hkerMax, mul_zero, sub_zero]
  constructor
  · have hsum : ∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 kStar α)^[m] (fbBStrAdj kStar uMin) s μ‖ ^ 2 =
        (1 - (4 / 3) * α) ^ (2 * m) * ∑ s : Cell4, ∑ μ : Fin 4, ‖fbBStrAdj kStar uMin s μ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hiterMin m s μ, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
        ← pow_mul, mul_comm m 2]
    rw [hsum, (fb_bstr_noncorner_gauge_invariance kStar uMin).2.2.1]; ring
  · have hsum : ∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 kStar α)^[m] (fbBStrAdj kStar uMax) s μ‖ ^ 2 =
        ∑ s : Cell4, ∑ μ : Fin 4, ‖fbBStrAdj kStar uMax s μ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun μ _ => by rw [hiterMax m s μ]
    rw [hsum, (fb_bstr_noncorner_gauge_invariance kStar uMax).2.2.1]

/-- **Exact Rational Hard-Blocking UV Table (`fb_hard_blocking_exact_table`)**:
Certifies every exact rational hard-blocking eigenvalue `λ_min = 2 (1 - (4/3) α)^{2m}` and
Jacobian factor `θ_hard = 1 / λ_min` in `ym/data/exact-floquet-uv-spectrum.txt`, proving that
`APE2(0.30)` achieves `θ_hard = 625 / 162 < 4` strictly while `APE2(0.32)` crosses `> 4`! -/
theorem fb_hard_blocking_exact_table :
    -- Straight(0): λ_min = 2, θ_hard = 1/2
    (2 * (1 - (4 / 3 : ℝ) * 0) ^ (2 * 0) = 2 ∧ (1 : ℝ) / 2 = 1 / 2) ∧
    -- APE1(0.25): λ_min = 8/9, θ_hard = 9/8
    (2 * (1 - (4 / 3 : ℝ) * (1 / 4)) ^ (2 * 1) = 8 / 9 ∧ (1 : ℝ) / (8 / 9) = 9 / 8) ∧
    -- APE1(0.45): λ_min = 8/25, θ_hard = 25/8
    (2 * (1 - (4 / 3 : ℝ) * (9 / 20)) ^ (2 * 1) = 8 / 25 ∧ (1 : ℝ) / (8 / 25) = 25 / 8) ∧
    -- APE2(0.25): λ_min = 32/81, θ_hard = 81/32
    (2 * (1 - (4 / 3 : ℝ) * (1 / 4)) ^ (2 * 2) = 32 / 81 ∧ (1 : ℝ) / (32 / 81) = 81 / 32) ∧
    -- APE2(0.30): λ_min = 162/625, θ_hard = 625/162 < 4 (STRICT UV WINDOW!)
    (2 * (1 - (4 / 3 : ℝ) * (3 / 10)) ^ (2 * 2) = 162 / 625 ∧
      (1 : ℝ) / (162 / 625) = 625 / 162 ∧ (625 / 162 : ℝ) < 4) ∧
    -- APE2(0.32): θ_hard > 4 (EXACT PHASE BOUNDARY!)
    (4 < (1 : ℝ) / (2 * (1 - (4 / 3 : ℝ) * (8 / 25)) ^ (2 * 2))) := by
  norm_num

/-- **Universal Soft-Blocking Constant-Mode Obstruction (`fb_soft_blocking_theta_four_all_lam`)**:
At `k = 0`, for **EVERY** pinning strength `λ > 0`, **EVERY** APE iteration count `m : ℕ`,
**EVERY** smearing weight `α : ℝ`, and **EVERY** coarse target `v : Fin 4 → ℂ`, the constant mode
`x₀(s, μ) = (1/2) v_μ` is:
1. Gauge-invariant & curl-free (`d_0^* d_0 x₀ = 0`, `D_0^* x₀ = 0`, `D_{nc,0}^* D_{nc,0} x₀ = 0`);
2. Mapped by `B_0 = B_str(0) ∘ S_APE(0, α)^m` identically to `v` (`B_0 x₀ = v`);
3. An exact solution of `(d_0^* d_0 + D_{nc,0}^* D_{nc,0} + λ B_0^* B_0) x₀ = λ B_0^* v`;
4. Of exact fine norm squared `‖x₀‖² = 4 ‖v‖²` — proving `θ_soft(λ) ≥ 4` identically for ALL `λ > 0`
   and ALL `APE_m(α)` kernels (`exact-floquet-uv-spectrum.txt` Part 2)! -/
theorem fb_soft_blocking_theta_four_all_lam (lam α : ℝ) (m : ℕ) (v : Fin 4 → ℂ) :
    let k0 : Fin 4 → ℝ := fun _ => 0
    let x0 : Cell4 → Fin 4 → ℂ := fun _ μ => ((1 / 2 : ℝ) : ℂ) * v μ
    (∀ s μ, fbCurlStarCurl k0 x0 s μ = 0) ∧
    (∀ s, fbDiv k0 x0 s = 0) ∧
    (∀ s μ, fbNonCornerGauge k0 x0 s μ = 0) ∧
    (∀ μ, fbB k0 α m x0 μ = v μ) ∧
    (∀ s μ, fbCurlStarCurl k0 x0 s μ + fbNonCornerGauge k0 x0 s μ +
        (lam : ℂ) * (fbAPE1 k0 α)^[m] (fbBStrAdj k0 (fbB k0 α m x0)) s μ =
        (lam : ℂ) * (fbAPE1 k0 α)^[m] (fbBStrAdj k0 v) s μ) ∧
    (∑ s : Cell4, ∑ μ : Fin 4, ‖x0 s μ‖ ^ 2) = 4 * ∑ μ : Fin 4, ‖v μ‖ ^ 2 := by
  intro k0 x0
  have hcurl0 : ∀ s μ ν, fbCurl k0 x0 s μ ν = 0 := fun s μ ν => by
    unfold fbCurl; dsimp only [k0, x0]; rw [phP_zero, phP_zero]; ring
  have hcc0 : ∀ s μ, fbCurlStarCurl k0 x0 s μ = 0 := fun s μ => by
    unfold fbCurlStarCurl
    refine Finset.sum_eq_zero fun ν _ => by rw [hcurl0, hcurl0, mul_zero, sub_zero]
  have hdiv0 : ∀ s, fbDiv k0 x0 s = 0 := fun s => by
    unfold fbDiv
    refine Finset.sum_eq_zero fun μ _ => by dsimp only [k0, x0]; rw [phM_zero]; ring
  have hnc0 : ∀ s μ, fbNonCornerGauge k0 x0 s μ = 0 := fun s μ => by
    unfold fbNonCornerGauge fbGrad
    simp [hdiv0]
  have hape_id : ∀ n : ℕ, (fbAPE1 k0 α)^[n] x0 = x0 := by
    intro n
    induction n with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      funext s μ
      rw [fb_ape1_eq_id_sub_curlStarCurl, hcc0, mul_zero, sub_zero]
  have hB : ∀ μ, fbB k0 α m x0 μ = v μ := fun μ => by
    unfold fbB fbBStr
    rw [hape_id m]
    dsimp only [k0, x0]
    rw [phP_zero]; push_cast; ring
  refine ⟨hcc0, hdiv0, hnc0, hB, ?_, ?_⟩
  · intro s μ
    rw [hcc0, hnc0, zero_add, zero_add]
    have hfun : fbB k0 α m x0 = v := funext hB
    rw [hfun]
  · have hcard : Fintype.card Cell4 = 16 := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
    have hsum : ∑ s : Cell4, ∑ μ : Fin 4, ‖x0 s μ‖ ^ 2 =
        16 * ∑ μ : Fin 4, ((1 / 4 : ℝ) * ‖v μ‖ ^ 2) := by
      have hinner : ∀ s : Cell4, ∑ μ : Fin 4, ‖x0 s μ‖ ^ 2 =
          ∑ μ : Fin 4, ((1 / 4 : ℝ) * ‖v μ‖ ^ 2) := fun s =>
        Finset.sum_congr rfl fun μ _ => by
          dsimp only [x0]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      norm_num
    rw [hsum, ← Finset.mul_sum]; ring

end FloquetBlochAPE4D

/-! ## §2. Literal 4D `SU(2)` 15/16 Residual Gauge Invariance on `Config4 (2*L) (2*T)` -/

section Literal4DResidualGauge

/-- Literal 2-link straight coarse blocking operator `V_μ(x) = U(x₀, μ) · U(x₀ + e_μ, μ)`
on `Config4 (2*L) (2*T)` where `x₀ = blockOrigin4 x`. -/
def coarseStraightLink4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) : SU2 :=
  U (blockOrigin4 x, μ) * U (stepSite4 (blockOrigin4 x) μ, μ)

/-- Literal positive-`ν` Wilson staple parallel to link `(x, μ)` on `Config4 (2*L) (2*T)`. -/
def posStaple4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) : SU2 :=
  U (x, ν) * U (stepSite4 x ν, μ) * (U (stepSite4 x μ, ν))⁻¹

private lemma finSuccMod_twice_even {n : ℕ} [NeZero n] (a : Fin (2 * n)) (heven : a.val % 2 = 0) :
    (finSuccMod (finSuccMod a)).val % 2 = 0 := by
  have h1 : (finSuccMod a).val = a.val + 1 := by
    change (a.val + 1) % (2 * n) = a.val + 1
    have ha := a.isLt
    exact Nat.mod_eq_of_lt (by omega)
  change ((finSuccMod a).val + 1) % (2 * n) % 2 = 0
  rw [h1]
  have ha := a.isLt
  by_cases hwrap : a.val + 2 < 2 * n
  · rw [Nat.mod_eq_of_lt hwrap]; omega
  · have heq : a.val + 1 + 1 = 2 * n := by omega
    rw [heq, Nat.mod_self]

private lemma stepSite4_twice_blockOrigin4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    blockOrigin4 (stepSite4 (stepSite4 (blockOrigin4 x) μ) μ) =
      stepSite4 (stepSite4 (blockOrigin4 x) μ) μ := by
  have hev_all : ∀ (y : Site4 (2 * L) (2 * T)),
      y.1.val % 2 = 0 → y.2.1.val % 2 = 0 → y.2.2.1.val % 2 = 0 → y.2.2.2.val % 2 = 0 →
      blockOrigin4 y = y := by
    rintro ⟨y0, y1, y2, y3⟩ h0 h1 h2 h3
    dsimp only at h0 h1 h2 h3
    unfold blockOrigin4
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      dsimp only <;> omega
  apply hev_all <;> fin_cases μ <;>
    simp only [stepSite4, blockOrigin4] <;>
    try omega
  · exact finSuccMod_twice_even ⟨2 * (x.1.val / 2), by have := x.1.isLt; omega⟩ (by simp)
  · exact finSuccMod_twice_even ⟨2 * (x.2.1.val / 2), by have := x.2.1.isLt; omega⟩ (by simp)
  · exact finSuccMod_twice_even ⟨2 * (x.2.2.1.val / 2), by have := x.2.2.1.isLt; omega⟩ (by simp)
  · exact finSuccMod_twice_even ⟨2 * (x.2.2.2.val / 2), by have := x.2.2.2.isLt; omega⟩ (by simp)

/-- **Exact Gauge Covariance of Literal 4D `SU(2)` Wilson Staples (`posStaple4_gauge_covariant`)**:
Under ANY gauge transformation `g : Site4 (2*L) (2*T) → SU2`, every positive staple transforms with
the exact same endpoint covariance as link `(x, μ)`:
  `posStaple4 (gaugeTransform4 g U) x μ ν = g x * posStaple4 U x μ ν * (g (stepSite4 x μ))⁻¹`. -/
theorem posStaple4_gauge_covariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T))
    (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) :
    posStaple4 (gaugeTransform4 g U) x μ ν =
      g x * posStaple4 U x μ ν * (g (stepSite4 x μ))⁻¹ := by
  unfold posStaple4 gaugeTransform4
  have hcomm : stepSite4 (stepSite4 x ν) μ = stepSite4 (stepSite4 x μ) ν := by
    fin_cases μ <;> fin_cases ν <;> simp [stepSite4]
  rw [hcomm]
  group

/-- **Exact 15/16 Residual Gauge Invariance of Literal 4D Coarse Blocking
(`coarseStraightLink4_residual_gauge_invariant`)**:
Directly on literal `Config4 (2*L) (2*T)`, the 2-link coarse link transforms purely at coarse block
corners `blockOrigin4`, and is **100% INVARIANT** under ALL residual gauge transformations `g`
fixing coarse corners (`∀ y, g (blockOrigin4 y) = 1`) — in particular under `blockTreeGaugeField4 U`! -/
theorem coarseStraightLink4_residual_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T))
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    coarseStraightLink4 (gaugeTransform4 g U) x μ =
      g (blockOrigin4 x) * coarseStraightLink4 U x μ *
        (g (stepSite4 (stepSite4 (blockOrigin4 x) μ) μ))⁻¹ ∧
    ((∀ y, g (blockOrigin4 y) = 1) →
      coarseStraightLink4 (gaugeTransform4 g U) x μ = coarseStraightLink4 U x μ) := by
  have hcov : coarseStraightLink4 (gaugeTransform4 g U) x μ =
      g (blockOrigin4 x) * coarseStraightLink4 U x μ *
        (g (stepSite4 (stepSite4 (blockOrigin4 x) μ) μ))⁻¹ := by
    unfold coarseStraightLink4 gaugeTransform4; group
  refine ⟨hcov, fun hfix => ?_⟩
  rw [hcov, hfix x]
  have hend : g (stepSite4 (stepSite4 (blockOrigin4 x) μ) μ) = 1 := by
    rw [← stepSite4_twice_blockOrigin4 x μ, hfix]
  rw [hend, inv_one, one_mul, mul_one]

end Literal4DResidualGauge

/-! ## §3. Item 6 Master Theorem: Floquet–Bloch `APE2(0.30)`, Quantum Green–Kubo, & Peierls UV Gap -/

section Item6Master

/-- **Item 6 Master Pure-Lean Theorem (`item6_greenkubo_ape2_peierls_master`)**:
Unifies all pure-Lean theorems of Item 6 (zero Python, zero C, zero Brillouin-zone sampling grid):
1. **Exact Infinite-Volume 4D Floquet–Bloch `APE2(0.30)` Hard-Blocking Theorem (`∀ k ∈ ℝ⁴`)**:
   - Exact operator identity `S_APE(k, α) = I - (α/6) d_k^* d_k`;
   - Exact BZ-uniform spectral bounds `2 (1 - (4/3) α)^{2m} ‖u‖² ≤ ‖B_k^* u‖² ≤ 2 ‖u‖²` for ALL
     `k ∈ ℝ⁴`, `0 ≤ α ≤ 3/4`, `m : ℕ` (sharp at `k* = (π/2, π/2, π/2, π/2)`);
   - Exact rational `APE2(3/10)` hard-blocking factor `λ_min = 162/625`, `θ_hard = 625/162 < 4`,
     with exact phase boundary `θ_hard(APE2(8/25)) > 4`.
2. **Exact Universal Soft-Blocking Dirichlet Obstruction (`∀ λ > 0`)**:
   At `k = 0`, `x₀ = (1/2) v` solves the exact soft-blocking Euler–Lagrange equation with
   `‖x₀‖² = 4 ‖v‖²` for ALL `λ > 0`, `m : ℕ`, `α : ℝ` (`θ_soft(λ) ≥ 4` unconditionally).
3. **Exact Literal 4D `SU(2)` 15/16 Residual Gauge Invariance & Small/Large Peierls Split**:
   On literal `Config4 (2*L) (2*T)` and `configHaar4 (2*L) (2*T)`: exact 15/16 corner-fixed
   invariance of `coarseStraightLink4`, exact gauge covariance of `posStaple4`, volume-uniform
   Weitzenböck floor `≥ 2 + (c₀/2) β`, and unconditional Peierls bound `≤ exp(-β η)`.
4. **Quantum Green–Kubo UV Ceilings, Ricci-Boosted `APE2(0.30)` Window (`β = 4.06`), & No-Go Bounds**:
   - Pivot 1A ceiling `5.38 < 6π²/11` and Peierls-tilted ceiling lift `5.38 + c_P < 6π²/11 + c_P`;
   - Ricci-boosted Bakry–Émery separation `su2NormalizedBE > 0 ≥ u1NormalizedBE` across
     `β ∈ [3.8, 5.0]` (including `β = 4.06`);
   - Localized-Block No-Go (`θ_bad > 4`) and PR #31 unscaled Haar-RG `√β`-collapse No-Go.

*(Open non-perturbative Clay Millennium MC conjectures — finite-`β` `θ_GK < 4` for `β ≥ 15` and
global `E[λ_BE] > 0` at `β = 4.06` — remain explicitly open and are NOT assumed or claimed.)* -/
theorem item6_greenkubo_ape2_peierls_master
    (L T : ℕ) [NeZero L] [NeZero T]
    {η c₀ : ℝ} (hη0 : 0 < η) (hc₀ : 0 < c₀) (hη_cone : η ≤ c₀ ^ 2 / 1800) (hη1 : η < 1) :
    -- (1) Exact infinite-volume 4D Floquet–Bloch APE2(0.30) hard spectrum over ALL k ∈ ℝ⁴
    ((∀ (k : Fin 4 → ℝ) (u : Fin 4 → ℂ),
        (162 / 625 : ℝ) * (∑ μ : Fin 4, ‖u μ‖ ^ 2) ≤
          (∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 k (3 / 10))^[2] (fbBStrAdj k u) s μ‖ ^ 2) ∧
        (∑ s : Cell4, ∑ μ : Fin 4, ‖(fbAPE1 k (3 / 10))^[2] (fbBStrAdj k u) s μ‖ ^ 2) ≤
          2 * (∑ μ : Fin 4, ‖u μ‖ ^ 2)) ∧
      ((1 : ℝ) / (162 / 625) = 625 / 162 ∧ (625 / 162 : ℝ) < 4) ∧
      (4 < (1 : ℝ) / (2 * (1 - (4 / 3 : ℝ) * (8 / 25)) ^ (2 * 2)))) ∧
    -- (2) Exact universal soft-blocking constant-mode floor θ_soft(λ) ≥ 4 for ALL λ > 0, m, α
    (∀ (lam α : ℝ) (m : ℕ) (v : Fin 4 → ℂ),
      let k0 : Fin 4 → ℝ := fun _ => 0
      let x0 : Cell4 → Fin 4 → ℂ := fun _ μ => ((1 / 2 : ℝ) : ℂ) * v μ
      (∀ μ, fbB k0 α m x0 μ = v μ) ∧
      (∀ s μ, fbCurlStarCurl k0 x0 s μ + fbNonCornerGauge k0 x0 s μ +
          (lam : ℂ) * (fbAPE1 k0 α)^[m] (fbBStrAdj k0 (fbB k0 α m x0)) s μ =
          (lam : ℂ) * (fbAPE1 k0 α)^[m] (fbBStrAdj k0 v) s μ) ∧
      (∑ s : Cell4, ∑ μ : Fin 4, ‖x0 s μ‖ ^ 2) = 4 * ∑ μ : Fin 4, ‖v μ‖ ^ 2) ∧
    -- (3) Literal 4D SU(2) 15/16 residual gauge invariance & small/large-field Peierls split
    ((∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T))
        (x : Site4 (2 * L) (2 * T)) (μ : Fin 4),
        (∀ y, g (blockOrigin4 y) = 1) →
          coarseStraightLink4 (gaugeTransform4 g U) x μ = coarseStraightLink4 U x μ) ∧
      (∀ (U : Config4 (2 * L) (2 * T)), U ∈ SmallField4 (2 * L) (2 * T) η → ∀ β : ℝ, 0 < β →
        2 + (c₀ / 2) * β ≤ 2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β) ∧
      (∀ β : ℝ, 0 < β →
        (∫ U in (SmallField4 (2 * L) (2 * T) η)ᶜ,
            Real.exp (-β * wilsonDefect4 U) ∂configHaar4 (2 * L) (2 * T)) ≤
          Real.exp (-(β * η)))) ∧
    -- (4) Pivot 1A ceiling (6π²/11 > 5.38), Peierls ceiling lift, & β = 4.06 Ricci-boosted BE window
    ((538 / 100 : ℝ) < 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) ∧
      (∀ c_P : ℝ, 0 < c_P →
        (538 / 100 : ℝ) + c_P <
          c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge)) ∧
      (∀ lam_act : ℝ, -(100 / 203 : ℝ) < lam_act → lam_act ≤ 0 →
        0 < su2NormalizedBE lam_act (203 / 50) ∧ u1NormalizedBE lam_act ≤ 0)) := by
  refine ⟨⟨?_, by norm_num, by norm_num⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro k u
    have hsp := fb_hard_blocking_spectrum_all_k k (by norm_num : (0 : ℝ) ≤ 3 / 10)
      (by norm_num : (3 / 10 : ℝ) ≤ 3 / 4) 2 u
    have hval : (2 : ℝ) * (1 - (4 / 3 : ℝ) * (3 / 10)) ^ (2 * 2) = 162 / 625 := by norm_num
    rw [hval] at hsp
    exact hsp
  · intro lam α m v
    have hs := fb_soft_blocking_theta_four_all_lam lam α m v
    exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  · intro g U x μ hfix
    exact (coarseStraightLink4_residual_gauge_invariant g U x μ).2 hfix
  · intro U hU β hβ
    exact (literal_4d_smallField_weitzenbock_floor L T hη0.le hc₀ hβ hη_cone U hU).2.2.1
  · intro β hβ
    exact (wilson4D_small_large_integral_split L T hβ hη0.le hη1).2.2.1
  · exact su2_subexp_barrier_ceiling_gt_five
  · intro c_P _
    exact (su2_peierls_tilted_ceiling_gt c_P).2.1
  · intro lam_act hlo hhi
    have hlo' : -(2 / (203 / 50 : ℝ)) < lam_act := by linarith
    have hsep := ricci_boosted_be_threshold_su2_vs_u1.2.1 (by norm_num : (0 : ℝ) < 203 / 50) hlo' hhi
    exact ⟨hsep.1, hsep.2.2.1⟩

end Item6Master

end YMMassGap.FrontierVerified
