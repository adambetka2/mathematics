module
public import wave3.free_tori.modulation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Wave3.FreeTori.Tri
open Matrix
/-- Eliminate the two mixed velocities by pairing with the velocity of
each plane curve. The remaining determinant has a uniform positive lower bound. -/
lemma rank5 (s c Z W X U V : ℝ) (unit : s^2+c^2=1)
    (r₁ : (c-s)*Z + (-s-c)*W - (8+s+c)*X - 2*(c+s)*U = 0)
    (i₁ : 2*(c+s)*Z + 2*(c-s)*W - (-1+2*(s-c))*X + (c-s)*U = 0)
    (r₂ : -s*Z - c*W + (c-2)*X - c*V = 0)
    (i₂ : c*Z - s*W + s*X - s*V = 0)
    (last : s*Z+c*W=0) :
    Z = 0 ∧ W = 0 ∧ X = 0 ∧ U = 0 ∧ V = 0 := by
  have a : (5+6*s*c)*Z+3*(c^2-s^2)*W-(6*c-10*s-3*(c^2-s^2))*X=0 := by
    linear_combination (c-s)*r₁ + 2*(c+s)*i₁ - 5*Z*unit
  have b : Z + 2*s*X = 0 := by
    linear_combination -s*r₂ + c*i₂ - Z*unit
  have d : (6-3*c*(c^2-s^2))*X=0 := by
    linear_combination -c*a + 3*(c^2-s^2)*last + (5*c+3*s)*b -
      (-3*s*Z + 6*X)*unit
  have bound : |c*(c^2-s^2)| ≤ 1 := by
    rw [abs_mul]
    have hc : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg s],by nlinarith [sq_nonneg s]⟩
    have hs : |c^2-s^2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c],by nlinarith [sq_nonneg s]⟩
    simpa using mul_le_mul hc hs (abs_nonneg _) zero_le_one
  have ex := (mul_eq_zero.mp d).resolve_left (by linarith [(abs_le.mp bound).2])
  subst X
  have ez : Z = 0 := by linarith
  subst Z
  have ew : W = 0 := by
    linear_combination 2*c*last - a/3 - W*unit
  have ev : V = 0 := by
    rw [ew] at r₂ i₂
    linear_combination -c*r₂ - s*i₂ - V*unit
  have eu : U = 0 := by
    have e : ((c-s)^2 + (2*(c+s))^2)*U = 0 := by
      subst W
      linear_combination (c-s)*i₁-2*(c+s)*r₁
    apply (mul_eq_zero.mp e).resolve_left
    nlinarith [sq_nonneg (c+s)]
  exact ⟨rfl,ew,rfl,eu,ev⟩
end Wave3.FreeTori.Tri
