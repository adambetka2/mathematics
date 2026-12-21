module

public import ym_mass_gap.scale_anomaly.quantum_greenkubo_uv_theorems
public import ym_mass_gap.nonabelian_rigidity.su2_chordal_w1

/-!
# Exact 1-Link `S³` Left+Right Symmetric Dual-Thomson Ricci Drop & 1-Loop/2-Loop Hierarchy

Formalizes the exact non-Abelian Left+Right symmetric flux (`W_sym = (1/2)(X^L + X^R)`) mechanism
behind the Dual-Thomson variational Green–Kubo bound:

1. **Exact Unit-Quaternion Symmetric-Flux Identity (`§1`)**:
   - For any unit quaternion `u = (u₀, u₁, u₂, u₃)` (`u₀² + u₁² + u₂² + u₃² = 1`),
     with left-invariant generator `X₁^L = (1, 0, 0)` and adjoint-rotated partner
     `X₁^R = (1 - 2(u₂² + u₃²), 2(u₁ u₂ + u₀ u₃), 2(u₁ u₃ - u₀ u₂))` (and likewise for the
     inverse conjugation `Ad(u⁻¹)`), proves:
     `‖(1/2)(X₁^L + X₁^R)‖² = 1 - (u₂² + u₃²)` **IDENTICALLY**,
   - Proves the general unit-axis `ξ ∈ S²` identity `‖(1/2)(ξ + Ad(u) ξ)‖² = 1 - (‖u_im‖² - ⟨u_im, ξ⟩²)`,
   - Proves the exact 1-link `S³` zero-residual (`E_r = 0`) identity: left and right directional
     derivatives of `S(u) = κ u₀` along `e₁` both equal `-κ u₁`, so `W_sym` satisfies
     `⟨∇S, W_sym⟩ = -κ u₁` identically with ZERO residual!
2. **Exact `S³` Gibbs Integration & Gate-1 `U(1)` Contrast (`§2`)**:
   - Integrates `1 - (u₂² + u₃²)` over the `S³` Gibbs measure `μ_κ` (using `su2CPerp_eq_meanCos_div`
     and `su2MeanCos_enclosure` from `su2_chordal_w1.lean`) to prove:
     - `E_{μ_κ}[1 - (u₂² + u₃²)] = 1 - 2 * su2CPerp κ`,
     - `1 - 2 * su2CPerp κ ≤ 1 - 2 / (2 + √(4 + κ²)) < 1` for EVERY `κ > 0`
       (exact `Ric_{S³} = 2` drop `1 - 2/κ + O(1/κ²)` with **ZERO residual `E_r = 0`**!),
     - **Gate-1 `U(1)` Contrast**: on Abelian `U(1)` (`X^L = X^R`), `‖(1/2)(X^L + X^R)‖² = 1`
       identically (zero drop!).
3. **Exact 1-Loop / 2-Loop Dual-Thomson Perturbative Hierarchy (`§3`)**:
   - Proves `dual_thomson_order2_beats_four`: if `E_W ≤ 4 - c_AF / β` (`c_AF > 0`),
     `γ_fluct ≥ c_g * β` (`c_g > 0`), and `E_r ≤ C_r / β²`, then constructively
     `∃ β₀ > 0, ∀ β ≥ β₀, (√E_W + √(E_r / γ_fluct))² < 4`, wired directly into
     `dual_thomson_greenkubo_bound`!
   - Proves the quantitative 1st-order `W₁` contrast (`dual_thomson_order1_competes_at_one_div_beta`):
     when `E_r = C₁ / β` (from `W₁` alone without 2nd-order `W₂`), `√(E_r / γ_fluct) = √(C₁ / c_g) / β`
     still competes directly at `O(1/β)` with `c_AF / (4 β)` and exceeds `4` whenever
     `c_AF < 4 √(C₁ / c_g)`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory intervalIntegral
open scoped RealInnerProductSpace
open YMMassGap.NonabelianRigidity

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Exact Unit-Quaternion Left+Right Symmetric Flux Algebra on `S³ = SU(2)` -/

section UnitQuaternionWSym

/-- Left-invariant basis vector `X₁^L = (1, 0, 0) ∈ ℝ³ ≅ su(2)`. -/
def su2X1L : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Adjoint-rotated right-invariant partner `X₁^R(u) = (1 - 2(u₂² + u₃²), 2(u₁ u₂ + u₀ u₃), 2(u₁ u₃ - u₀ u₂))`
for a unit quaternion `u = (u₀, u₁, u₂, u₃)`. -/
def su2X1R (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  ![1 - 2 * (u₂ ^ 2 + u₃ ^ 2), 2 * (u₁ * u₂ + u₀ * u₃), 2 * (u₁ * u₃ - u₀ * u₂)]

/-- Inverse-adjoint partner `X₁^{R,-}(u) = (1 - 2(u₂² + u₃²), 2(u₁ u₂ - u₀ u₃), 2(u₁ u₃ + u₀ u₂))`
(`u⁻¹ i u`). -/
def su2X1RInv (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  ![1 - 2 * (u₂ ^ 2 + u₃ ^ 2), 2 * (u₁ * u₂ - u₀ * u₃), 2 * (u₁ * u₃ + u₀ * u₂)]

/-- Squared Euclidean norm on `ℝ³ ≅ su(2)`. -/
def vec3NormSq (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Left+Right symmetric flux `W_sym(u) = (1/2)(X₁^L + X₁^R(u))`. -/
def su2WSym1 (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  fun i => (1 / 2 : ℝ) * (su2X1L i + su2X1R u₀ u₁ u₂ u₃ i)

/-- Left+Right symmetric flux using inverse adjoint `W_sym^-(u) = (1/2)(X₁^L + X₁^{R,-}(u))`. -/
def su2WSym1Inv (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  fun i => (1 / 2 : ℝ) * (su2X1L i + su2X1RInv u₀ u₁ u₂ u₃ i)

/-- Exact quaternion conjugation verification: `u * (0,1,0,0) * u⁻¹ = (0, su2X1R u)` and
`u⁻¹ * (0,1,0,0) * u = (0, su2X1RInv u)` on `S³` (`u₀² + u₁² + u₂² + u₃² = 1`). -/
theorem su2X1R_eq_qmul_adjoint {u₀ u₁ u₂ u₃ : ℝ}
    (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) :
    let u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
    let e₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
    (SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 0 = 0 ∧
     SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 1 = su2X1R u₀ u₁ u₂ u₃ 0 ∧
     SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 2 = su2X1R u₀ u₁ u₂ u₃ 1 ∧
     SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 3 = su2X1R u₀ u₁ u₂ u₃ 2) ∧
    (SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 0 = 0 ∧
     SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 1 = su2X1RInv u₀ u₁ u₂ u₃ 0 ∧
     SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 2 = su2X1RInv u₀ u₁ u₂ u₃ 1 ∧
     SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 3 = su2X1RInv u₀ u₁ u₂ u₃ 2) := by
  dsimp only
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [SU2.qmul, SU2.qconj, su2X1R] <;>
      nlinarith [hs3]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [SU2.qmul, SU2.qconj, su2X1RInv] <;>
      nlinarith [hs3]

/-- **Exact Unit-Quaternion Left+Right Symmetric Flux Identity (`s3_wsym_norm_sq_exact`)**:
For EVERY unit quaternion `u = (u₀, u₁, u₂, u₃) ∈ S³` (`u₀² + u₁² + u₂² + u₃² = 1`):
`‖(1/2)(X₁^L + X₁^R)‖² = 1 - (u₂² + u₃²)` **IDENTICALLY** (for both `Ad(u)` and `Ad(u⁻¹)`),
while `‖X₁^L‖² = ‖X₁^R‖² = 1`! -/
theorem s3_wsym_norm_sq_exact {u₀ u₁ u₂ u₃ : ℝ}
    (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) :
    vec3NormSq (su2WSym1 u₀ u₁ u₂ u₃) = 1 - (u₂ ^ 2 + u₃ ^ 2) ∧
    vec3NormSq (su2WSym1Inv u₀ u₁ u₂ u₃) = 1 - (u₂ ^ 2 + u₃ ^ 2) ∧
    vec3NormSq su2X1L = 1 ∧
    vec3NormSq (su2X1R u₀ u₁ u₂ u₃) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vec3NormSq su2WSym1 su2X1L su2X1R
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h : u₀ ^ 2 + u₁ ^ 2 = 1 - (u₂ ^ 2 + u₃ ^ 2) := by linarith
    nlinarith [hs3, h]
  · unfold vec3NormSq su2WSym1Inv su2X1L su2X1RInv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h : u₀ ^ 2 + u₁ ^ 2 = 1 - (u₂ ^ 2 + u₃ ^ 2) := by linarith
    nlinarith [hs3, h]
  · unfold vec3NormSq su2X1L
    norm_num
  · unfold vec3NormSq su2X1R
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hs3]

/-- General unit-axis `ξ ∈ S²` adjoint action `Ad(u) ξ` and symmetric flux norm-drop identity:
`‖(1/2)(ξ + Ad(u) ξ)‖² = 1 - ((u₁² + u₂² + u₃²) - (u₁ ξ₁ + u₂ ξ₂ + u₃ ξ₃)²)`! -/
theorem s3_wsym_general_axis_exact {u₀ u₁ u₂ u₃ ξ₁ ξ₂ ξ₃ : ℝ}
    (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1)
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2 = 1) :
    let u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
    let ξq : Fin 4 → ℝ := ![0, ξ₁, ξ₂, ξ₃]
    let adq : Fin 4 → ℝ := SU2.qmul u (SU2.qmul ξq (SU2.qconj u))
    ((1 / 2 : ℝ) * (ξ₁ + adq 1)) ^ 2 +
    ((1 / 2 : ℝ) * (ξ₂ + adq 2)) ^ 2 +
    ((1 / 2 : ℝ) * (ξ₃ + adq 3)) ^ 2 =
      1 - ((u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) - (u₁ * ξ₁ + u₂ * ξ₂ + u₃ * ξ₃) ^ 2) := by
  dsimp only
  set u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
  set ξq : Fin 4 → ℝ := ![0, ξ₁, ξ₂, ξ₃]
  set adq : Fin 4 → ℝ := SU2.qmul u (SU2.qmul ξq (SU2.qconj u))
  have had0 : adq 0 = 0 := by
    dsimp only [adq, u, ξq]; simp [SU2.qmul, SU2.qconj]; ring
  have had_norm : adq 1 ^ 2 + adq 2 ^ 2 + adq 3 ^ 2 = 1 := by
    have hq1 := qmul_euclidSq u (SU2.qmul ξq (SU2.qconj u))
    have hq2 := qmul_euclidSq ξq (SU2.qconj u)
    have hq3 := qconj_euclidSq u
    have hu : euclidSq u = 1 := by dsimp only [euclidSq, u]; simpa using hs3
    have hξq : euclidSq ξq = 1 := by dsimp only [euclidSq, ξq]; simp [hξ]
    have had_eq : euclidSq adq = 1 := by
      change euclidSq (SU2.qmul u (SU2.qmul ξq (SU2.qconj u))) = 1
      rw [hq1, hq2, hq3, hu, hξq]; ring
    dsimp only [euclidSq] at had_eq
    rw [had0] at had_eq
    linarith
  have hdot : ξ₁ * adq 1 + ξ₂ * adq 2 + ξ₃ * adq 3 =
      (u₀ ^ 2 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) * (ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2) +
        2 * (u₁ * ξ₁ + u₂ * ξ₂ + u₃ * ξ₃) ^ 2 := by
    dsimp only [adq, u, ξq]
    simp only [SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hξ, mul_one] at hdot
  have hsum : ((1 / 2 : ℝ) * (ξ₁ + adq 1)) ^ 2 + ((1 / 2 : ℝ) * (ξ₂ + adq 2)) ^ 2 +
      ((1 / 2 : ℝ) * (ξ₃ + adq 3)) ^ 2 =
      (1 / 4) * ((ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2) + (adq 1 ^ 2 + adq 2 ^ 2 + adq 3 ^ 2) +
        2 * (ξ₁ * adq 1 + ξ₂ * adq 2 + ξ₃ * adq 3)) := by ring
  rw [hsum, hξ, had_norm, hdot]
  linarith

/-- **Exact 1-Link `S³` Zero-Residual (`E_r = 0`) Identity**:
For the 1-link Wilson action `S(u) = κ u₀` on `S³`, the left-invariant gradient of `u₀` in the
orthonormal frame `{X₁^L, X₂^L, X₃^L}` is `(-u₁, -u₂, -u₃)`. Pairing with `W_sym(u)` gives
`⟨∇S(u), W_sym(u)⟩ = -κ u₁ = ⟨∇S(u), X₁^L⟩` IDENTICALLY, so the Dual-Thomson residual
`r(u) = κ u₁ + ⟨∇S(u), W_sym(u)⟩ = 0` vanishes pointwise everywhere on `S³` (`E_r = 0`)! -/
theorem s3_one_link_wsym_zero_residual (κ u₀ u₁ u₂ u₃ : ℝ) :
    let gradS : Fin 3 → ℝ := ![-κ * u₁, -κ * u₂, -κ * u₃]
    let W : Fin 3 → ℝ := su2WSym1 u₀ u₁ u₂ u₃
    let Winv : Fin 3 → ℝ := su2WSym1Inv u₀ u₁ u₂ u₃
    (κ * u₁ + (gradS 0 * W 0 + gradS 1 * W 1 + gradS 2 * W 2) = 0) ∧
    (κ * u₁ + (gradS 0 * Winv 0 + gradS 1 * Winv 1 + gradS 2 * Winv 2) = 0) := by
  dsimp only
  unfold su2WSym1 su2WSym1Inv su2X1L su2X1R su2X1RInv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

end UnitQuaternionWSym

/-! ## 2. Exact `S³` Gibbs Integration (`Ric_{S³} = 2` Drop) & Gate-1 `U(1)` Contrast -/

section S3GibbsIntegration

/-- Radial Gibbs integral on `S³` for `E_{μ_κ}[1 - (u₂² + u₃²)]` (by `SO(3)` isotropy of
`(u₁, u₂, u₃)`, the conditional average of `u₂² + u₃²` at fixed `u₀ = x` is `(2/3)(1 - x²)`). -/
def su2WSymGibbsEnergy (κ : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, (1 - (2 / 3) * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) /
    su2Z1 κ

/-- **Exact `S³` Gibbs Integral Identity**:
`su2WSymGibbsEnergy κ = 1 - 2 * su2CPerp κ` for EVERY real `κ`. -/
theorem su2WSymGibbsEnergy_eq_one_sub_two_cPerp (κ : ℝ) :
    su2WSymGibbsEnergy κ = 1 - 2 * su2CPerp κ := by
  unfold su2WSymGibbsEnergy su2CPerp
  have hZ : su2Z1 κ ≠ 0 := (su2Z1_pos κ).ne'
  have h1 : IntervalIntegrable (fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun x => (2 / 3 : ℝ) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hsplit : (∫ x in (-1 : ℝ)..1,
      (1 - (2 / 3) * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
      su2Z1 κ - (2 / 3) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
    have hcongr : (∫ x in (-1 : ℝ)..1,
        (1 - (2 / 3) * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
        ∫ x in (-1 : ℝ)..1,
          (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) -
            (2 / 3 : ℝ) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))) := by
      apply intervalIntegral.integral_congr
      intro x _; ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit]
  set I3 : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
  field_simp [hZ]

/-- **Exact 1-Link `S³` Symmetric-Flux Dual-Thomson Ricci Drop Theorem**:
For EVERY coupling `κ > 0`:
1. `su2WSymGibbsEnergy κ = 1 - 2 * su2CPerp κ`,
2. `1 - 2 * su2CPerp κ ≤ 1 - 2 / (2 + √(4 + κ²))` (exact `Ric_{S³} = 2` drop `-2/κ + O(1/κ²)`),
3. `1 / 2 < 1 - 2 * su2CPerp κ ∧ 1 - 2 * su2CPerp κ < 1` (strictly `< 1` for EVERY `κ > 0`, with
   **ZERO residual `E_r = 0`**!),
4. **Gate-1 `U(1)` Contrast**: on Abelian `U(1)` (`X^L = X^R`), for every unit `X` (`X² = 1`),
   `((1/2)(X + X))² = 1` identically (ZERO drop!). -/
theorem s3_wsym_ricci_drop_vs_u1_gate1 {κ : ℝ} (hκ : 0 < κ) :
    su2WSymGibbsEnergy κ = 1 - 2 * su2CPerp κ ∧
    1 - 2 * su2CPerp κ ≤ 1 - 2 / (2 + Real.sqrt (4 + κ ^ 2)) ∧
    1 / 2 < 1 - 2 * su2CPerp κ ∧
    1 - 2 * su2CPerp κ < 1 ∧
    (∀ X : ℝ, X ^ 2 = 1 → ((1 / 2 : ℝ) * (X + X)) ^ 2 = 1) := by
  have heq := su2WSymGibbsEnergy_eq_one_sub_two_cPerp κ
  have hlo := (su2MeanCos_enclosure hκ).1
  have hcp_eq := su2CPerp_eq_meanCos_div hκ
  have hcp_q := su2CPerp_lt_quarter hκ
  have hcp_ge : 1 / (2 + Real.sqrt (4 + κ ^ 2)) ≤ su2CPerp κ := by
    rw [hcp_eq, le_div_iff₀ hκ]
    calc 1 / (2 + Real.sqrt (4 + κ ^ 2)) * κ = κ / (2 + Real.sqrt (4 + κ ^ 2)) := by ring
      _ ≤ su2MeanCos κ := hlo
  have h2cp : 2 / (2 + Real.sqrt (4 + κ ^ 2)) ≤ 2 * su2CPerp κ := by
    have : 2 / (2 + Real.sqrt (4 + κ ^ 2)) = 2 * (1 / (2 + Real.sqrt (4 + κ ^ 2))) := by ring
    linarith
  refine ⟨heq, by linarith, by linarith [hcp_q.2], by linarith [hcp_q.1], ?_⟩
  intro X hX
  have : ((1 / 2 : ℝ) * (X + X)) ^ 2 = X ^ 2 := by ring
  rw [this, hX]

end S3GibbsIntegration

/-! ## 3. Exact 1-Loop / 2-Loop Dual-Thomson Perturbative Hierarchy Lemma -/

section DualThomsonHierarchy

/-- Elementary sharp concave-square-root upper bound: for `0 ≤ x ≤ 4`, `√(4 - x) ≤ 2 - x / 4`. -/
lemma sqrt_four_sub_le {x : ℝ} (hx4 : x ≤ 4) :
    Real.sqrt (4 - x) ≤ 2 - x / 4 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg x]

/-- **Exact 2-Loop (`E_r = O(β⁻²)`) Dual-Thomson Perturbative Hierarchy Lemma**:
If `E_W β ≤ 4 - c_AF / β` (`c_AF > 0`), `γ_fluct β ≥ c_g * β` (`c_g > 0`), and
`0 ≤ E_r β ≤ C_r / β²` (`C_r ≥ 0`), then for EVERY `β ≥ max (c_AF / 4) (16 * C_r / (c_g * c_AF²)) + 1`:
`(√(E_W β) + √(E_r β / γ_fluct β))² < 4`!
This proves quantitatively why cancelling the quadratic residual to `E_r = O(β⁻²)` via 2nd-order
flux `W_2` cleanly beats `4` for EVERY `c_AF > 0`, `c_g > 0`, `C_r ≥ 0`. -/
theorem dual_thomson_order2_beats_four
    {c_AF c_g C_r : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hCr : 0 ≤ C_r)
    {E_W E_r γ_fluct : ℝ → ℝ}
    (hEW_le : ∀ β, 0 < β → E_W β ≤ 4 - c_AF / β)
    (hgam_ge : ∀ β, 0 < β → c_g * β ≤ γ_fluct β)
    (hEr_le : ∀ β, 0 < β → E_r β ≤ C_r / β ^ 2) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      (Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β)) ^ 2 < 4 := by
  let β₀ : ℝ := max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) + 1
  have hβ₀_pos : 0 < β₀ := by
    dsimp only [β₀]
    have : 0 ≤ max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨β₀, hβ₀_pos, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hβ_gt1 : c_AF / 4 < β := by
    have : c_AF / 4 ≤ max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) := le_max_left _ _
    dsimp only [β₀] at hβ; linarith
  have hβ_gt2 : 16 * C_r / (c_g * c_AF ^ 2) < β := by
    have : 16 * C_r / (c_g * c_AF ^ 2) ≤ max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) := le_max_right _ _
    dsimp only [β₀] at hβ; linarith
  have hx_le4 : c_AF / β ≤ 4 := by
    rw [div_le_iff₀ hβ_pos]; linarith
  have hsqrt_EW : Real.sqrt (E_W β) ≤ 2 - c_AF / (4 * β) := by
    calc Real.sqrt (E_W β)
        ≤ Real.sqrt (4 - c_AF / β) := Real.sqrt_le_sqrt (hEW_le β hβ_pos)
      _ ≤ 2 - (c_AF / β) / 4 := sqrt_four_sub_le hx_le4
      _ = 2 - c_AF / (4 * β) := by ring
  have hgam_pos : 0 < γ_fluct β := lt_of_lt_of_le (mul_pos hcg hβ_pos) (hgam_ge β hβ_pos)
  have hratio_lt : E_r β / γ_fluct β < (c_AF / (4 * β)) ^ 2 := by
    have h1 : E_r β / γ_fluct β ≤ (C_r / β ^ 2) / (c_g * β) :=
      div_le_div₀ (by positivity) (hEr_le β hβ_pos) (mul_pos hcg hβ_pos) (hgam_ge β hβ_pos)
    have h2 : (C_r / β ^ 2) / (c_g * β) = C_r / (c_g * β ^ 3) := by
      field_simp [hβ_pos.ne', hcg.ne']
    have h3 : C_r / (c_g * β ^ 3) < (c_AF / (4 * β)) ^ 2 := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul : 16 * C_r < β * (c_g * c_AF ^ 2) := (div_lt_iff₀ (by positivity)).mp hβ_gt2
      have hmul2 : C_r * (4 * β) ^ 2 = (16 * C_r) * β ^ 2 := by ring
      have hmul3 : c_AF ^ 2 * (c_g * β ^ 3) = (β * (c_g * c_AF ^ 2)) * β ^ 2 := by ring
      rw [hmul2, hmul3]
      exact mul_lt_mul_of_pos_right hmul (sq_pos_of_pos hβ_pos)
    linarith
  have hsqrt_Er : Real.sqrt (E_r β / γ_fluct β) < c_AF / (4 * β) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hratio_lt
  have hsum_nn : 0 ≤ Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β) := by positivity
  have hsum_lt : Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β) < 2 := by linarith
  have hsq : (Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β)) ^ 2 < 2 ^ 2 := by
    nlinarith
  linarith

/-- **Direct Hilbert-Space Wiring into `dual_thomson_greenkubo_bound`**:
Under the 2-loop residual scaling `E_r ≤ C_r / β²`, `E_W ≤ 4 - c_AF / β`, `γ_fluct ≥ c_g * β`,
every Poisson solution `L u_ξ = g_ξ` satisfying the Dual-Thomson flux split enjoys the strict
variational bound `⟪u_ξ, g_ξ⟫ < 4 * normXiSq` (for `normXiSq > 0`) for all `β ≥ β₀`! -/
theorem dual_thomson_order2_hilbert_beats_four
    {c_AF c_g C_r : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hCr : 0 ≤ C_r)
    {E_W E_r γ_fluct : ℝ → ℝ}
    (hEW_nn : ∀ β, 0 < β → 0 ≤ E_W β)
    (hEW_le : ∀ β, 0 < β → E_W β ≤ 4 - c_AF / β)
    (hgam_ge : ∀ β, 0 < β → c_g * β ≤ γ_fluct β)
    (hEr_nn : ∀ β, 0 < β → 0 ≤ E_r β)
    (hEr_le : ∀ β, 0 < β → E_r β ≤ C_r / β ^ 2) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        {G : H →L[ℝ] K} {L : H →L[ℝ] H},
        (∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫) →
        ∀ {u_ξ g_ξ r_ξ : H} {W : K} {normXiSq : ℝ},
          0 < normXiSq →
          L u_ξ = g_ξ →
          ⟪u_ξ, g_ξ⟫ = ⟪G u_ξ, W⟫ + ⟪u_ξ, r_ξ⟫ →
          γ_fluct β * ‖u_ξ‖ ^ 2 ≤ ‖G u_ξ‖ ^ 2 →
          ‖W‖ ^ 2 ≤ E_W β * normXiSq →
          ‖r_ξ‖ ^ 2 ≤ E_r β * normXiSq →
          ⟪u_ξ, g_ξ⟫ < 4 * normXiSq := by
  obtain ⟨β₀, hβ₀_pos, hlt⟩ :=
    dual_thomson_order2_beats_four hcAF hcg hCr hEW_le hgam_ge hEr_le
  refine ⟨β₀, hβ₀_pos, fun β hβ H K _ _ _ _ G L hDir u_ξ g_ξ r_ξ W normXiSq hXi hPois hDiv hPoinc hW hr => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hgam_pos : 0 < γ_fluct β := lt_of_lt_of_le (mul_pos hcg hβ_pos) (hgam_ge β hβ_pos)
  have hdt := dual_thomson_greenkubo_bound hDir hgam_pos (hEW_nn β hβ_pos) (hEr_nn β hβ_pos)
    hXi.le hPois hDiv hPoinc hW hr
  exact lt_of_le_of_lt hdt (mul_lt_mul_of_pos_right (hlt β hβ) hXi)

/-- **Quantitative 1st-Order (`E_r = O(β⁻¹)`) Competition Contrast**:
When `E_W = 4 - c_AF / β`, `γ_fluct = c_g * β`, and `E_r = C₁ / β` (1st-order flux `W_1` alone,
without 2nd-order `W_2`), the residual term `√(E_r / γ_fluct) = √(C₁ / c_g) / β` has the EXACT
same `O(1/β)` scaling as `2 - √E_W ≈ c_AF / (4 β)`. Whenever `c_AF < 4 √(C₁ / c_g)`, the
Dual-Thomson upper bound remains strictly `> 4` for all sufficiently large `β`! -/
theorem dual_thomson_order1_competes_at_one_div_beta
    {c_AF c_g C₁ : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hC₁ : 0 < C₁)
    (hcomp : c_AF < 4 * Real.sqrt (C₁ / c_g)) :
    ∃ β₁ > 0, ∀ β ≥ β₁,
      4 < (Real.sqrt (4 - c_AF / β) + Real.sqrt ((C₁ / β) / (c_g * β))) ^ 2 := by
  set α : ℝ := Real.sqrt (C₁ / c_g)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hC₁ hcg)
  have hgap : 0 < 4 * α - c_AF := sub_pos.mpr hcomp
  let β₁ : ℝ := max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) + 1
  have hβ₁_pos : 0 < β₁ := by
    dsimp only [β₁]
    have : 0 ≤ max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨β₁, hβ₁_pos, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁_pos hβ
  have hβ_gt1 : c_AF / 2 < β := by
    have : c_AF / 2 ≤ max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) := le_max_left _ _
    dsimp only [β₁] at hβ; linarith
  have hβ_gt2 : α ^ 2 / (4 * α - c_AF) < β := by
    have : α ^ 2 / (4 * α - c_AF) ≤ max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) := le_max_right _ _
    dsimp only [β₁] at hβ; linarith
  have hsqrt_r : Real.sqrt ((C₁ / β) / (c_g * β)) = α / β := by
    have heq : (C₁ / β) / (c_g * β) = (C₁ / c_g) / β ^ 2 := by
      field_simp [hβ_pos.ne', hcg.ne']
    rw [heq, Real.sqrt_div (div_nonneg hC₁.le hcg.le), Real.sqrt_sq hβ_pos.le]
  rw [hsqrt_r]
  have h4sub_pos : 0 < 4 - c_AF / β := by
    have : c_AF / β < 2 := (div_lt_iff₀ hβ_pos).mpr (by linarith)
    linarith
  have h2sub_lt : 2 - α / β < Real.sqrt (4 - c_AF / β) := by
    by_cases hneg : 2 - α / β < 0
    · exact lt_of_lt_of_le hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      have hmul : α ^ 2 < β * (4 * α - c_AF) := (div_lt_iff₀ hgap).mp hβ_gt2
      have hdiff : (4 - c_AF / β) - (2 - α / β) ^ 2 =
          ((4 * α - c_AF) * β - α ^ 2) / β ^ 2 := by
        field_simp [hβ_pos.ne']; ring
      have hpos : 0 < ((4 * α - c_AF) * β - α ^ 2) / β ^ 2 :=
        div_pos (by nlinarith) (sq_pos_of_pos hβ_pos)
      linarith
  have hsum_gt : 2 < Real.sqrt (4 - c_AF / β) + α / β := by linarith
  nlinarith [Real.sqrt_nonneg (4 - c_AF / β)]

end DualThomsonHierarchy

end YMMassGap.ScaleAnomaly
