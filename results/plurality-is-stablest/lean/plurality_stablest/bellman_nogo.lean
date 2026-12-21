module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bellman Semigroup No-Go Theorem (Theorem 2) & Doob Ground-State Jacobi Negativity (Theorem 3)

Formalizes two complementary structural theorems explaining the exact geometry of the
Gaussian Standard Simplex Conjecture (`q ≥ 3, ρ ∈ (0, 1)`):

1. **Theorem 2 (`bellman_simplex_nogo` & `no_sharp_bellman_supermartingale`)**:
   Why the Mossel–Neeman / Borell (`q = 2`) pointwise Bellman semigroup proof CANNOT extend to
   any `q ≥ 3, ρ ∈ (0, 1)`. Because the standard `q`-simplex `S_q` is a cone, its noise stability
   `S_ρ^{simp}(M_t, N_t)` is an EXACT martingale along the simplex Brownian flow `(M_t, N_t)`.
   Combined with the strict unequal-measure gap `J_ρ^{(q)} > S_ρ^{simp}` off `(m₀, m₀)`
   (Heilman–Mossel–Neeman 2016; also witnessed explicitly by our angle-deformed cone), ANY
   super-martingale `Φ : Δ_q × Δ_q → ℝ` dominating `J_ρ^{(q)}` MUST satisfy
   `Φ(m₀, m₀) > S_ρ^{simp}(m₀, m₀)` strictly!

2. **Theorem 3 (`doob_ground_state_dirichlet_nonpos`)**:
   Exact integral-operator Doob ground-state transformation (unifying our all-`ρ ∈ (0, 1)`
   Jacobi second-variation negativity around `S_q` with `ground_state_dirichlet_eq` in
   `ym/lean/ym_mass_gap/compensation/strain.lean` §4):
   for ANY symmetric nonnegative kernel `W(x, y) ≥ 0` and strictly positive eigenmode `h(x) > 0`
   with `∫ W(x, y) h(y) dμ(y) = κ(x) h(x)`:
   `⟨f, (K - diag(κ)) f⟩ = -(1/2) ∬ W(x, y) h(x) h(y) (f(x)/h(x) - f(y)/h(y))² dμ dμ ≤ 0`!
   Specialized immediately to:
   - `jacobi_orthogonal_mode_nonpos` (`h ≡ 1`, proving all orthogonal modes `m ≥ 1` of the
     `q`-simplex Jacobi operator are negative semidefinite for ALL `q ≥ 3, ρ ∈ (0, 1)`), and
   - `jacobi_q3_rotational_nonpos` (`h(r) = r > 0`, proving the `q = 3` rotational Jacobi
     operator `2(K_same - K_diff) - diag(κ_ρ)` is negative semidefinite for ALL `ρ ∈ (0, 1)`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set

namespace PluralityStablest

/-! ## 1. Theorem 2: Martingale Information-Gap / Bellman No-Go Theorem (`q ≥ 3`) -/

/-- **Bellman Semigroup No-Go Theorem (Strict Martingale Information Gap)**:
Let `ν` be a measure on a state space `S` (instantiated to the law of the simplex martingale
`(M_ε, N_ε)` on `Δ_q × Δ_q` started at `m₀ = (1/q, ..., 1/q)`).
Suppose:
1. `S_simp` is a martingale at `m₀`: `∫ x, S_simp x ∂ν = S_simp m₀`,
2. `Φ` is a super-martingale at `m₀`: `∫ x, Φ x ∂ν ≤ Φ m₀`,
3. `Φ` dominates the true extremal function `J` a.e.: `∀ᵐ x ∂ν, J x ≤ Φ x`,
4. `J` dominates `S_simp` a.e.: `∀ᵐ x ∂ν, S_simp x ≤ J x`,
5. On a measurable set `E` of strictly positive `ν`-measure (`0 < ν E`), `S_simp x < J x` strictly.

Then `S_simp m₀ < Φ m₀` strictly! -/
theorem bellman_simplex_nogo {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {Φ J S_simp : S → ℝ} {m₀ : S} {E : Set S}
    (hS_int : Integrable S_simp ν)
    (hJ_int : Integrable J ν)
    (hΦ_int : Integrable Φ ν)
    (hS_mart : ∫ x, S_simp x ∂ν = S_simp m₀)
    (hΦ_super : ∫ x, Φ x ∂ν ≤ Φ m₀)
    (hJ_le_Φ : ∀ᵐ x ∂ν, J x ≤ Φ x)
    (hS_le_J : ∀ᵐ x ∂ν, S_simp x ≤ J x)
    (hE_pos : 0 < ν E)
    (hE_strict : ∀ x ∈ E, S_simp x < J x) :
    S_simp m₀ < Φ m₀ := by
  have h1 : ∫ x, J x ∂ν ≤ ∫ x, Φ x ∂ν := integral_mono_ae hJ_int hΦ_int hJ_le_Φ
  -- Show ∫ (J - S_simp) ∂ν > 0 strictly using the positive-measure set E!
  have hdiff_nn : ∀ᵐ x ∂ν, 0 ≤ J x - S_simp x :=
    hS_le_J.mono fun x hx => sub_nonneg.mpr hx
  have hdiff_int : Integrable (fun x => J x - S_simp x) ν := hJ_int.sub hS_int
  have hdiff_pos : 0 < ∫ x, (J x - S_simp x) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
    have hsub : E ⊆ Function.support (fun x => J x - S_simp x) := fun x hx =>
      ne_of_gt (sub_pos.mpr (hE_strict x hx))
    exact lt_of_lt_of_le hE_pos (measure_mono hsub)
  rw [integral_sub hJ_int hS_int] at hdiff_pos
  linarith

/-- Immediate corollary: NO pointwise super-martingale Bellman function `Φ` dominating `J_ρ^{(q)}`
can be sharp (`Φ(m₀) = S_simp(m₀)`) whenever an unequal-measure gap exists on a positive-measure
set under `(M_ε, N_ε)`. -/
theorem no_sharp_bellman_supermartingale {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {Φ J S_simp : S → ℝ} {m₀ : S} {E : Set S}
    (hS_int : Integrable S_simp ν)
    (hJ_int : Integrable J ν)
    (hΦ_int : Integrable Φ ν)
    (hS_mart : ∫ x, S_simp x ∂ν = S_simp m₀)
    (hΦ_super : ∫ x, Φ x ∂ν ≤ Φ m₀)
    (hJ_le_Φ : ∀ᵐ x ∂ν, J x ≤ Φ x)
    (hS_le_J : ∀ᵐ x ∂ν, S_simp x ≤ J x)
    (hE_pos : 0 < ν E)
    (hE_strict : ∀ x ∈ E, S_simp x < J x) :
    Φ m₀ ≠ S_simp m₀ :=
  ne_of_gt (bellman_simplex_nogo hS_int hJ_int hΦ_int hS_mart hΦ_super hJ_le_Φ hS_le_J hE_pos hE_strict)

/-! ## 2. Theorem 3: Doob Ground-State Dirichlet Transformation & All-`ρ` Jacobi Negativity -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- **Doob Ground-State Dirichlet Form Identity & Negativity**:
For ANY symmetric nonnegative kernel `W(x, y) = W(y, x) ≥ 0` on `(X, μ)` and ANY strictly
positive eigenmode `h(x) > 0` with eigenvalue potential `κ(x) = (∫ y, W(x, y) h(y) dμ(y)) / h(x)`,
the quadratic form `⟨f, (K - diag(κ)) f⟩` equals minus half the Doob-transformed Dirichlet energy:
  `∬ W(x, y) f(x) f(y) dμ dμ - ∫ κ(x) f(x)² dμ = -(1/2) ∬ W(x, y) h(x) h(y) (f(x)/h(x) - f(y)/h(y))² dμ dμ ≤ 0`!
This is the integral-operator counterpart of `ground_state_dirichlet_eq` in
`ym/lean/ym_mass_gap/compensation/strain.lean` §4. -/
theorem doob_ground_state_dirichlet_eq
    {W : X → X → ℝ} {h κ f : X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hh_pos : ∀ x, 0 < h x)
    (hκ_def : ∀ x, κ x * h x = ∫ y, W x y * h y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wfh : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ) - (∫ x, κ x * f x ^ 2 ∂μ)
      = -(1 / 2) * ∫ p : X × X,
          W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2 ∂(μ.prod μ) := by
  have hint_Wfh2 : Integrable (fun p : X × X => W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2) (μ.prod μ) := by
    have heq : (fun p : X × X => W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2)
        = (fun p : X × X => W p.2 p.1 * (h p.1 / h p.2) * f p.2 ^ 2) := by
      funext p; rw [hW_sym p.1 p.2]
    rw [heq]; exact hint_Wfh.swap
  -- Pointwise identity: W h(x) h(y) (f(x)/h(x) - f(y)/h(y))² = W (h(y)/h(x)) f(x)² + W (h(x)/h(y)) f(y)² - 2 W f(x) f(y)!
  have hpt : ∀ p : X × X,
      W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2
      = (W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2
        + W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2)
        - 2 * (W p.1 p.2 * (f p.1 * f p.2)) := by
    intro p
    have hx : h p.1 ≠ 0 := ne_of_gt (hh_pos p.1)
    have hy : h p.2 ≠ 0 := ne_of_gt (hh_pos p.2)
    field_simp [hx, hy]; ring
  simp_rw [hpt]
  have hint_add : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2
      + W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2) (μ.prod μ) := hint_Wfh.add hint_Wfh2
  rw [integral_sub hint_add (hint_Wff.const_mul 2),
      integral_add hint_Wfh hint_Wfh2, integral_const_mul]
  have hI1 : ∫ p : X × X, W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2 ∂(μ.prod μ)
      = ∫ x, κ x * f x ^ 2 ∂μ := by
    rw [integral_prod _ hint_Wfh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hx : h x ≠ 0 := ne_of_gt (hh_pos x)
    have hfact : (fun y => W x y * (h y / h x) * f x ^ 2)
        = (fun y => (W x y * h y) * (f x ^ 2 / h x)) := by funext y; field_simp [hx]
    rw [hfact, integral_mul_const, ← hκ_def x]
    field_simp [hx]
  have hI2 : ∫ p : X × X, W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2 ∂(μ.prod μ)
      = ∫ x, κ x * f x ^ 2 ∂μ := by
    rw [integral_prod_symm _ hint_Wfh2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hy : h y ≠ 0 := ne_of_gt (hh_pos y)
    have hfact : (fun x => W x y * (h x / h y) * f y ^ 2)
        = (fun x => (W y x * h x) * (f y ^ 2 / h y)) := by
      funext x; rw [hW_sym x y]; field_simp [hy]
    rw [hfact, integral_mul_const, ← hκ_def y]
    field_simp [hy]
  have hI3 : ∫ p : X × X, W p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ)
      = ∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ := by
    rw [integral_prod _ hint_Wff]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hI1, hI2, hI3]
  ring

/-- **Doob Ground-State Spectral Negativity**: under the hypotheses of
`doob_ground_state_dirichlet_eq` plus `W ≥ 0`, `⟨f, (K - diag(κ)) f⟩ ≤ 0` for EVERY mode `f`! -/
theorem doob_ground_state_dirichlet_nonpos
    {W : X → X → ℝ} {h κ f : X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hh_pos : ∀ x, 0 < h x)
    (hκ_def : ∀ x, κ x * h x = ∫ y, W x y * h y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wfh : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ) - (∫ x, κ x * f x ^ 2 ∂μ) ≤ 0 := by
  rw [doob_ground_state_dirichlet_eq hW_sym hh_pos hκ_def hint_Wff hint_Wfh]
  have hnn : 0 ≤ ∫ p : X × X,
      W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2 ∂(μ.prod μ) := by
    apply integral_nonneg
    intro p
    have h1 := hW_nn p.1 p.2
    have h2 := le_of_lt (hh_pos p.1)
    have h3 := le_of_lt (hh_pos p.2)
    have h4 := sq_nonneg (f p.1 / h p.1 - f p.2 / h p.2)
    positivity
  linarith

/-- **Corollary 3a (All Orthogonal Modes `m ≥ 1` of the `q`-Simplex Jacobi Operator, all `q ≥ 3, ρ ∈ (0, 1)`)**:
Taking `h ≡ 1` and `W_m(x, y) = ρ^m T_ρ(x, y) ≤ ρ T_ρ(x, y)` (so `∫ W_m(x, y) dμ(y) ≤ κ_ρ(x)`
using the exact translation identity `κ_ρ = ρ T_ρ 1`), EVERY orthogonal mode `m ≥ 1` is negative
semidefinite for ALL `q ≥ 3` and ALL `ρ ∈ (0, 1)`! -/
theorem jacobi_orthogonal_mode_nonpos
    {W_std : X → X → ℝ} {κ_ρ f : X → ℝ} {ρ : ℝ} {m : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 1 ≤ m)
    (hW_sym : ∀ x y, W_std x y = W_std y x)
    (hW_nn : ∀ x y, 0 ≤ W_std x y)
    (hκ_trans : ∀ x, κ_ρ x = ρ * ∫ y, W_std x y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W_std p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wf2 : Integrable (fun p : X × X => W_std p.1 p.2 * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, (ρ ^ m * W_std x y) * f x * f y ∂μ) ∂μ) - (∫ x, κ_ρ x * f x ^ 2 ∂μ) ≤ 0 := by
  have hbase := doob_ground_state_dirichlet_nonpos (μ := μ) (W := fun x y => ρ ^ m * W_std x y)
    (h := fun _ => 1) (κ := fun x => ρ ^ m * ∫ y, W_std x y ∂μ) (f := f)
    (fun x y => by rw [hW_sym x y])
    (fun x y => mul_nonneg (pow_nonneg hρ0 m) (hW_nn x y))
    (fun _ => zero_lt_one)
    (fun x => by rw [mul_one]; simp only [mul_one, integral_const_mul])
    (by
      have heq : (fun p : X × X => (ρ ^ m * W_std p.1 p.2) * (f p.1 * f p.2))
          = (fun p : X × X => ρ ^ m * (W_std p.1 p.2 * (f p.1 * f p.2))) := by funext p; ring
      rw [heq]; exact hint_Wff.const_mul (ρ ^ m))
    (by
      have heq : (fun p : X × X => (ρ ^ m * W_std p.1 p.2) * (1 / 1) * f p.1 ^ 2)
          = (fun p : X × X => ρ ^ m * (W_std p.1 p.2 * f p.1 ^ 2)) := by funext p; ring
      rw [heq]; exact hint_Wf2.const_mul (ρ ^ m))
  have hpow : ρ ^ m ≤ ρ := by
    have h1 : ρ ^ m ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1 hm
    simpa only [pow_one] using h1
  have hκ_le : ∫ x, (ρ ^ m * ∫ y, W_std x y ∂μ) * f x ^ 2 ∂μ ≤ ∫ x, κ_ρ x * f x ^ 2 ∂μ := by
    have hint1 : Integrable (fun x => (ρ ^ m * ∫ y, W_std x y ∂μ) * f x ^ 2) μ := by
      have := (hint_Wf2.const_mul (ρ ^ m)).integral_prod_left
      have heq : (fun x => ∫ y, ρ ^ m * (W_std x y * f x ^ 2) ∂μ)
          = (fun x => (ρ ^ m * ∫ y, W_std x y ∂μ) * f x ^ 2) := by
        funext x; rw [integral_const_mul, integral_mul_const]; ring
      rwa [heq] at this
    have hint2 : Integrable (fun x => κ_ρ x * f x ^ 2) μ := by
      have := (hint_Wf2.const_mul ρ).integral_prod_left
      have heq : (fun x => ∫ y, ρ * (W_std x y * f x ^ 2) ∂μ)
          = (fun x => κ_ρ x * f x ^ 2) := by
        funext x; rw [integral_const_mul, integral_mul_const, hκ_trans x]; ring
      rwa [heq] at this
    refine integral_mono hint1 hint2 fun x => ?_
    rw [hκ_trans x]
    have hWint_nn : 0 ≤ ∫ y, W_std x y ∂μ := integral_nonneg fun y => hW_nn x y
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hWint_nn) (sq_nonneg _)
  linarith

/-- **Corollary 3b (All-`ρ ∈ (0, 1)` `q = 3` Rotational Jacobi Negativity)**:
For the `q = 3` rotational irrep kernel `W_rot(r, s) = 2(K_same(r, s) - K_diff(r, s)) ≥ 0` on
`X = { r : ℝ // 0 < r }` with exact positive rotation zero-mode `h(r) = r > 0`
(`∫ W_rot(r, s) s dμ(s) = κ_ρ(r) r`), the rotational Jacobi operator is negative semidefinite
for ALL `ρ ∈ (0, 1)`! -/
theorem jacobi_q3_rotational_nonpos
    {W_rot : { r : ℝ // 0 < r } → { r : ℝ // 0 < r } → ℝ}
    {μ_rad : Measure { r : ℝ // 0 < r }} [SFinite μ_rad]
    {κ_ρ f : { r : ℝ // 0 < r } → ℝ}
    (hW_sym : ∀ r s, W_rot r s = W_rot s r)
    (hW_nn : ∀ r s, 0 ≤ W_rot r s)
    (hrot_mode : ∀ r, κ_ρ r * r.val = ∫ s, W_rot r s * s.val ∂μ_rad)
    (hint_Wff : Integrable (fun p : { r : ℝ // 0 < r } × { r : ℝ // 0 < r } =>
      W_rot p.1 p.2 * (f p.1 * f p.2)) (μ_rad.prod μ_rad))
    (hint_Wfr : Integrable (fun p : { r : ℝ // 0 < r } × { r : ℝ // 0 < r } =>
      W_rot p.1 p.2 * (p.2.val / p.1.val) * f p.1 ^ 2) (μ_rad.prod μ_rad)) :
    (∫ r, (∫ s, W_rot r s * f r * f s ∂μ_rad) ∂μ_rad) - (∫ r, κ_ρ r * f r ^ 2 ∂μ_rad) ≤ 0 :=
  doob_ground_state_dirichlet_nonpos hW_sym hW_nn (fun r => r.property) hrot_mode hint_Wff hint_Wfr

/-! ## 3. Riesz–Baernstein Circular-Rearrangement No-Go Theorem (`q = 3, ρ → 1⁻`) -/

/-- Exact scale-invariant `ρ → 1⁻` excess perimeter integrand of the Riesz–Baernstein circular
rearrangement functional `R_{3,ρ}[L]` for the balanced 1-zero profile `L₁(r) = (1/3)(1 - t/r)₊`,
`L₂ = L₃ = (1 - L₁)/2` (in dimensionless radial coordinate `u = r / t ∈ (1, ∞)`):
`u · a'(u) = 1 / (3u)` for `A₁*` and `(1/2) u · a'(u) = 1 / (6u)` for each of `A₂*, A₃*`. -/
def rieszExcessIntegrand (u : ℝ) : ℝ :=
  (Real.sqrt (1 + (Real.pi / (3 * u)) ^ 2) - 1)
    + 2 * (Real.sqrt (1 + (Real.pi / (6 * u)) ^ 2) - 1)

private lemma sqrt_one_add_sub_one_le {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (1 + y) - 1 ≤ y / 2 := by
  have h1 : Real.sqrt (1 + y) ≤ 1 + y / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- Pointwise bound on `rieszExcessIntegrand`: for all `u > 0`,
`0 ≤ rieszExcessIntegrand u ≤ (π² / 12) · u⁻²`. -/
lemma rieszExcessIntegrand_le {u : ℝ} (hu : 0 < u) :
    rieszExcessIntegrand u ≤ (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ) := by
  unfold rieszExcessIntegrand
  have h1 := sqrt_one_add_sub_one_le (sq_nonneg (Real.pi / (3 * u)))
  have h2 := sqrt_one_add_sub_one_le (sq_nonneg (Real.pi / (6 * u)))
  have hpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hu),
        Real.rpow_natCast, one_div]
  rw [hpow]
  have hid : (Real.pi / (3 * u)) ^ 2 / 2 + 2 * ((Real.pi / (6 * u)) ^ 2 / 2)
      = (Real.pi ^ 2 / 12) * (1 / u ^ 2) := by
    field_simp [ne_of_gt hu]; ring
  linarith

lemma rieszExcessIntegrand_nonneg (u : ℝ) : 0 ≤ rieszExcessIntegrand u := by
  unfold rieszExcessIntegrand
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Real.pi / (3 * u)) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.pi / (3 * u))])
  have h2 : (1 : ℝ) ≤ Real.sqrt (1 + (Real.pi / (6 * u)) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.pi / (6 * u))])
  linarith

/-- **Riesz–Baernstein Circular-Rearrangement No-Go Theorem (`q = 3, ρ → 1⁻`)**:
Independent circular symmetrization `R_{3,ρ}[L]` decouples the three sets `A₁*, A₂*, A₃*`, cutting
the radial bending cost of `A₂*, A₃*` in half (so the quadratic coefficient drops from `π²/9 > 1`
for actual 2D disjoint 3-partitions to `π²/12 < 1` for `R_{3,ρ}[L]`). Consequently, the explicit
1-zero profile `L₁(r) = c_t (1 - t/r)₊, L₂ = L₃ = (1 - L₁)/2` has total excess perimeter strictly
less than the inner-disk saving `1` (`∫₁^∞ rieszExcessIntegrand u du ≤ π²/12 < 1`), proving that
`R_{3,ρ}[L]` CANNOT prove the 3-set Standard Simplex Conjecture up to `ρ → 1⁻`! -/
theorem riesz_relaxation_nogo_perimeter :
    (∫ u in Set.Ioi (1 : ℝ), rieszExcessIntegrand u) ≤ Real.pi ^ 2 / 12 ∧
    Real.pi ^ 2 / 12 < 1 ∧
    (1 : ℝ) < Real.pi ^ 2 / 9 := by
  have hint_dom : IntegrableOn (fun u : ℝ => (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ)) (Set.Ioi 1) := by
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hmeas : AEStronglyMeasurable rieszExcessIntegrand (volume.restrict (Set.Ioi (1 : ℝ))) := by
    unfold rieszExcessIntegrand
    fun_prop
  have hint_f : IntegrableOn rieszExcessIntegrand (Set.Ioi 1) := by
    refine Integrable.mono' hint_dom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (rieszExcessIntegrand_nonneg u)]
    exact rieszExcessIntegrand_le (lt_trans zero_lt_one hu)
  have hle : (∫ u in Set.Ioi (1 : ℝ), rieszExcessIntegrand u)
      ≤ ∫ u in Set.Ioi (1 : ℝ), (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ) := by
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun u hu => ?_
    exact rieszExcessIntegrand_le (lt_trans zero_lt_one hu)
  have hval : (∫ u in Set.Ioi (1 : ℝ), (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ)) = Real.pi ^ 2 / 12 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

end PluralityStablest
