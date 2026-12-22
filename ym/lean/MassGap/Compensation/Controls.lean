module

public import MassGap.Compensation.Split
public import MassGap.Compensation.Flow
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YMMassGap.Compensation

open scoped RealInnerProductSpace

section Crossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def rankOne (e : H) : H →L[ℝ] H := (innerSL ℝ e).smulRight e

theorem rankOne_apply (e x : H) : rankOne e x = ⟪e, x⟫ • e := rfl

theorem rankOne_symm (e x y : H) : ⟪rankOne e x, y⟫ = ⟪x, rankOne e y⟫ := by
  rw [rankOne_apply, rankOne_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e x]
  ring

variable {e₀ e₁ : H}

def lower (h₀ : ‖e₀‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    Branch (family (rankOne e₁) (rankOne e₀)) where
  vec := fun _ => e₀
  level := fun lam => lam
  unit := fun _ => h₀
  eigen := fun lam => by
    have h : family (rankOne e₁) (rankOne e₀) lam e₀ =
        ⟪e₁, e₀⟫ • e₁ + lam • (⟪e₀, e₀⟫ • e₀) := rfl
    rw [h, real_inner_comm e₀ e₁, orth, real_inner_self_eq_norm_sq, h₀]
    simp

def upper (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    Branch (family (rankOne e₁) (rankOne e₀)) where
  vec := fun _ => e₁
  level := fun _ => 1
  unit := fun _ => h₁
  eigen := fun lam => by
    have h : family (rankOne e₁) (rankOne e₀) lam e₁ =
        ⟪e₁, e₁⟫ • e₁ + lam • (⟪e₀, e₁⟫ • e₀) := rfl
    rw [h, orth, real_inner_self_eq_norm_sq, h₁]
    simp

theorem crossing_gap (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) (lam : ℝ) :
    gap (lower h₀ orth) (upper h₁ orth) lam = 1 - lam := rfl

theorem mean_electric_upper (h₁ : ‖e₁‖ = 1) : mean (rankOne e₁) e₁ = 1 := by
  unfold mean
  rw [rankOne_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, h₁]; norm_num

theorem mean_electric_lower (orth : ⟪e₀, e₁⟫ = 0) : mean (rankOne e₁) e₀ = 0 := by
  unfold mean
  rw [rankOne_apply, real_inner_smul_right, real_inner_comm e₀ e₁, orth]; norm_num

theorem mean_magnetic_upper (orth : ⟪e₀, e₁⟫ = 0) : mean (rankOne e₀) e₁ = 0 := by
  unfold mean
  rw [rankOne_apply, real_inner_smul_right, orth]; norm_num

theorem mean_magnetic_lower (h₀ : ‖e₀‖ = 1) : mean (rankOne e₀) e₀ = 1 := by
  unfold mean
  rw [rankOne_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, h₀]; norm_num

theorem crossing_electric (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0)
    (lam : ℝ) : electric (lower h₀ orth) (upper h₁ orth) lam = 1 := by
  change mean (rankOne e₁) e₁ - mean (rankOne e₁) e₀ = 1
  rw [mean_electric_upper h₁, mean_electric_lower orth]; norm_num

theorem crossing_magnetic (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0)
    (lam : ℝ) : magnetic (lower h₀ orth) (upper h₁ orth) lam = -lam := by
  change lam * (mean (rankOne e₀) e₁ - mean (rankOne e₀) e₀) = -lam
  rw [mean_magnetic_upper orth, mean_magnetic_lower h₀]; ring

theorem crossing_cancels (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    magnetic (lower h₀ orth) (upper h₁ orth) 1 =
      -electric (lower h₀ orth) (upper h₁ orth) 1 := by
  rw [crossing_magnetic, crossing_electric]

theorem crossing_slope (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) (lam : ℝ) :
    HasDerivAt (gap (lower h₀ orth) (upper h₁ orth)) (-1) lam := by
  have h := gap_deriv (lower h₀ orth) (upper h₁ orth) (lam := lam)
    (rankOne_symm e₁) (rankOne_symm e₀)
    (hasDerivAt_const lam e₀) (hasDerivAt_const lam e₁)
  refine h.congr_deriv ?_
  change mean (rankOne e₀) e₁ - mean (rankOne e₀) e₀ = -1
  rw [mean_magnetic_upper orth, mean_magnetic_lower h₀]; norm_num

end Crossing

theorem power_parts {μ K U s q : ℝ} (hs : s ≠ 0) (split : μ = K + U)
    (slope : s * (q * μ / s) = K - U) : K = (1+q)/2 * μ ∧ U = (1-q)/2 * μ := by
  have h : q * μ = K - U := by rw [← slope]; field_simp
  constructor <;> linarith

theorem linear_parts {μ K U s : ℝ} (hs : s ≠ 0) (split : μ = K + U)
    (slope : s * (1 * μ / s) = K - U) : K = μ ∧ U = 0 := by
  obtain ⟨hK, hU⟩ := power_parts hs split slope
  constructor <;> linarith

theorem harmonic_parts {μ K U s : ℝ} (hs : s ≠ 0) (split : μ = K + U)
    (slope : s * (0 * μ / s) = K - U) : K = μ/2 ∧ U = μ/2 := by
  obtain ⟨hK, hU⟩ := power_parts hs split slope
  constructor <;> linarith

def scalingLaw (A b₀ s : ℝ) : ℝ := A * Real.exp (-(2*b₀*s)⁻¹)

theorem scalingLaw_deriv (A : ℝ) {b₀ s : ℝ} (hb : b₀ ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (scalingLaw A b₀) (scalingLaw A b₀ s / (2*b₀*s^2)) s := by
  have hne : 2*b₀*s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hs
  have hlin : HasDerivAt (fun u : ℝ => 2*b₀*u) (2*b₀) s := by
    simpa using (hasDerivAt_id' s).const_mul (2*b₀)
  have hinv : HasDerivAt (fun u : ℝ => -(2*b₀*u)⁻¹) (-(-(2*b₀) / (2*b₀*s)^2)) s :=
    (hlin.inv hne).neg
  have h : HasDerivAt (fun u : ℝ => A * Real.exp (-(2*b₀*u)⁻¹))
      (A * (Real.exp (-(2*b₀*s)⁻¹) * (-(-(2*b₀) / (2*b₀*s)^2)))) s :=
    hinv.exp.const_mul A
  refine h.congr_deriv ?_
  unfold scalingLaw
  field_simp

theorem scaling_parts {μ K U b₀ s : ℝ} (hb : 0 < b₀) (hs : 0 < s) (split : μ = K + U)
    (slope : s * (μ / (2*b₀*s^2)) = K - U) :
    μ = scalingFraction b₀ s * K ∧ -U = (1 - scalingFraction b₀ s) * K := by
  have hD : (1 + 2*b₀*s) ≠ 0 := by positivity
  have h : μ = 2*b₀*s*(K - U) := by
    rw [← slope]; field_simp
  have hK : μ * (1 + 2*b₀*s) = 4*b₀*s*K := by
    rw [split] at h ⊢; nlinarith
  have h1 : μ = scalingFraction b₀ s * K := by
    unfold scalingFraction
    rw [div_mul_eq_mul_div, eq_div_iff hD]; exact hK
  refine ⟨h1, ?_⟩
  rw [sub_mul, one_mul, ← h1]; linarith

theorem scalingLaw_exact (A : ℝ) {b₀ s₁ s₀ : ℝ} (hb : b₀ ≠ 0) (h1 : s₁ ≠ 0) (h0 : s₀ ≠ 0) :
    scalingLaw A b₀ s₀ * Real.exp (-(1/(2*b₀) * (1/s₁ - 1/s₀))) = scalingLaw A b₀ s₁ := by
  unfold scalingLaw
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem ising_parts {f f' K U lam : ℝ} (hf : f = 2*(1-lam)) (hf' : f' = -2)
    (split : f = K + U) (slope : U = lam * f') : K = 2 ∧ U = -2*lam ∧ f = (1-lam) * K := by
  subst hf hf'
  refine ⟨by linarith, by linarith, ?_⟩
  have : K = 2 := by linarith
  rw [this]; ring

end YMMassGap.Compensation
