module

public import MassGap.Bending.GaussCost
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
open scoped RealInnerProductSpace
namespace YMMassGap.Turning

theorem mixed {a b d u v z : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : d ≤ a) (h₂ : d ≤ b) (sep : a*b ≤ 3*(a-d)*(b-d)) (angle : 3*z^2 ≤ u*v) :
    2*a*b*z ≤ a*(b-d)*u + b*(a-d)*v := by
  have h₃ : (a*b*z)^2 ≤ (a*(b-d)*u)*(b*(a-d)*v) := by
    have hc := mul_le_mul_of_nonneg_left angle (show 0 ≤ (a*b)^2 by positivity)
    have hs := mul_le_mul_of_nonneg_right sep (show 0 ≤ a*b*u*v by positivity)
    linarith only [hc,hs]
  have h₄ := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h₂)) hu
  have h₅ := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr h₁)) hv
  nlinarith only [h₄,h₅,h₃,sq_nonneg (a*(b-d)*u-b*(a-d)*v)]

theorem projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (h₁ : d ≤ a) (h₂ : d ≤ b)
    (sep : a*b ≤ 3*(a-d)*(b-d)) (x p q : H)
    (hp : ⟪x,p⟫ = ‖p‖^2) (hq : ⟪x,q⟫ = ‖q‖^2)
    (angle : 3*⟪p,q⟫^2 ≤ ‖p‖^2*‖q‖^2) :
    d*‖x‖^2 ≤ a*‖x-p‖^2+b*‖x-q‖^2 := by
  let L := a+b-d
  have hl : 0 < L := by unfold L; linarith
  have hm := mixed ha hb (sq_nonneg ‖p‖) (sq_nonneg ‖q‖) h₁ h₂ sep angle
  have he := sq_nonneg ‖L • x - (a • p + b • q)‖
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hp,hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  rw [norm_sub_sq_real,norm_sub_sq_real,hp,hq]
  apply le_of_mul_le_mul_left _ hl
  unfold L at *
  linarith only [hm,he]

theorem transverse {p m : ℕ} (stabilizer : p = m) (live : p+m ≠ 0) : 2 ≤ p+m := by
  omega

theorem overlap {n : ℕ} (hn : 2 ≤ n) : 1/((n:ℝ)+1) ≤ 1/3 := by
  exact one_div_le_one_div_of_le (by norm_num)
    (by have he : (2:ℝ) ≤ n := by exact_mod_cast hn
        linarith)

end YMMassGap.Turning
