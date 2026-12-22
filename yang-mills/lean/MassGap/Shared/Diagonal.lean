module

public import MassGap.ContinuumTarget.Fields

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

open YMMassGap.ContinuumTarget
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) (x : H) {s t h Δ : ℝ}

def diag (t : ℝ) := (inner ℂ x (S.T t x)).re

theorem tilt (E : ℝ) (hst : s ≤ t) (hh : 0 ≤ h) :
    exp (-Δ*(t-s))*(exp (-E*(s+h))-exp (-Δ*h)*exp (-E*s)) ≤
      exp (-E*(t+h))-exp (-Δ*h)*exp (-E*t) := by
  have he (r : ℝ) : exp (-E*(r+h))-exp (-Δ*h)*exp (-E*r) =
      exp (-E*r)*(exp (-E*h)-exp (-Δ*h)) := by
    rw [mul_add,exp_add,mul_sub,mul_comm (exp (-Δ*h))]
  rw [he,he,← mul_assoc,← exp_add]
  rcases le_total E Δ with hl|hl
  · apply mul_le_mul_of_nonneg_right
    · exact exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hst)])
    · exact sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hl hh]))
  · apply mul_le_mul_of_nonpos_right
    · exact exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hst)])
    · exact sub_nonpos.mpr (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hl hh]))

theorem earlier (hs : 0 ≤ s) (hst : s ≤ t) (hh : 0 ≤ h)
    (ht : diag S x (t+h) ≤ exp (-Δ*h)*diag S x t) :
    diag S x (s+h) ≤ exp (-Δ*h)*diag S x s := by
  have ht₀ := hs.trans hst
  have hi (r : ℝ) (hr : 0 ≤ r) := (S.integrable x (add_nonneg hr hh)).sub
    ((S.integrable x hr).const_mul (exp (-Δ*h)))
  have hb := integral_mono ((hi s hs).const_mul (exp (-Δ*(t-s)))) (hi t ht₀)
    (fun p => tilt (Δ:=Δ) (p 0) hst hh)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub (S.integrable x (add_nonneg hs hh))
    ((S.integrable x hs).const_mul _),integral_sub (S.integrable x (add_nonneg ht₀ hh))
    ((S.integrable x ht₀).const_mul _)] at hb
  rw [diag,diag,S.laplace _ (add_nonneg ht₀ hh),S.laplace _ ht₀] at ht
  rw [diag,diag,S.laplace _ (add_nonneg hs hh),S.laplace _ hs]
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right (hb.trans (sub_nonpos.mpr ht)) (exp_pos _)

theorem late_drop (hh : 0 < h)
    (hu : ∃ᶠ t : ℝ in atTop, diag S x (t+h) ≤ exp (-Δ*h)*diag S x t) :
    S.Sparse x Δ := by
  have he (n : ℕ) : diag S x (n*h) ≤ exp (-Δ*(n*h))*diag S x 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp hu (n*h)
      rw [Nat.cast_succ,add_mul,one_mul,mul_add,exp_add,mul_comm (exp (-Δ*(n*h))),mul_assoc]
      exact (earlier S x (by positivity) ht hh.le ht').trans
        (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
  refine ⟨diag S x 0,fun r => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (r/h)
  exact ⟨n*h,((div_lt_iff₀ hh).mp hn).le,he n⟩

end YMMassGap.SelfRotor
