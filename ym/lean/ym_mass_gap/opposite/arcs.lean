module

public import ym_mass_gap.opposite.dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Discretize a great circle in SU(2) without choosing a measurable logarithm. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

lemma polar (g : SU2) :
    ∃ (θ x y z : ℝ), 0 ≤ θ ∧ θ ≤ π ∧ x^2+y^2+z^2 = 1 ∧
      g.1 0 = cos θ ∧ g.1 1 = sin θ*x ∧ g.1 2 = sin θ*y ∧ g.1 3 = sin θ*z := by
  let θ := arccos (g.1 0)
  have hc : cos θ = g.1 0 := cos_arccos (abs_le.mp (SU2.abs_normTrace_le_one g)).1
    (abs_le.mp (SU2.abs_normTrace_le_one g)).2
  have p := sin_sq_add_cos_sq θ
  rw [hc] at p
  have eq : g.1 1^2 + g.1 2^2 + g.1 3^2 = sin θ^2 := by linarith [g.2]
  have h := arccos_nonneg (g.1 0)
  have k := arccos_le_pi (g.1 0)
  by_cases a : sin θ = 0
  · rw [a] at eq
    refine ⟨θ,1,0,0,h,k,by norm_num,hc.symm,?_⟩
    rw [a]
    exact ⟨by nlinarith [sq_nonneg (g.1 2),sq_nonneg (g.1 3)],
      by nlinarith [sq_nonneg (g.1 1),sq_nonneg (g.1 3)],
      by nlinarith [sq_nonneg (g.1 1),sq_nonneg (g.1 2)]⟩
  refine ⟨θ,g.1 1/sin θ,g.1 2/sin θ,g.1 3/sin θ,h,k,?_,hc.symm,?_⟩
  · rw [div_pow,div_pow,div_pow,← add_div,← add_div,eq,div_self (by positivity)]
  · simp [mul_div_cancel₀ _ a]

def arc {x y z : ℝ} (h : x^2+y^2+z^2 = 1) (t : ℝ) : SU2 :=
  ⟨![cos t,sin t*x,sin t*y,sin t*z], by
    change cos t^2+(sin t*x)^2+(sin t*y)^2+(sin t*z)^2 = 1
    linear_combination sin t^2*h + sin_sq_add_cos_sq t⟩

lemma arc_cost {x y z : ℝ} (h : x^2+y^2+z^2 = 1) (s t : ℝ) (a : SU2) :
    displacement (arc h s * a,arc h t * a) ≤ (s-t)^2 := by
  have f : qdot (arc h s).1 (arc h t).1 = cos (s-t) := by
    rw [cos_sub]
    change cos s*cos t+sin s*x*(sin t*x)+sin s*y*(sin t*y)+sin s*z*(sin t*z) = _
    linear_combination sin s*sin t*h
  change qnormSq ((arc h s*a).1-(arc h t*a).1) ≤ _
  rw [chord,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,
    ← qdot_su2_eq_normTrace_mul_inv,f]
  linarith [one_sub_sq_div_two_le_cos (x:=s-t)]

theorem short_path (g : SU2) (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ → SU2, u 0 = 1 ∧ u n = g ∧
      ∀ i a, displacement (u i*a,u (i+1)*a) ≤ (π/n)^2 := by
  obtain ⟨θ,x,y,z,lo,hi,h,g0,g1,g2,g3⟩ := polar g
  let d := θ/n
  refine ⟨fun i => arc h (i*d),?_,?_,?_⟩
  · apply Subtype.ext
    change _ = SU2.qone
    funext j
    fin_cases j <;> simp [arc,SU2.qone]
  · change arc h ((n:ℝ)*d) = g
    rw [show (n:ℝ)*d = θ from mul_div_cancel₀ _ (by positivity)]
    apply Subtype.ext
    funext j
    fin_cases j
    · exact g0.symm
    · exact g1.symm
    · exact g2.symm
    · exact g3.symm
  · intro i a
    refine (arc_cost h _ _ a).trans ?_
    rw [Nat.cast_add,Nat.cast_one,show (i:ℝ)*d-((i:ℝ)+1)*d = -d by ring,neg_sq]
    exact pow_le_pow_left₀ (div_nonneg lo (by positivity)) (div_le_div_of_nonneg_right hi (by positivity)) _

end YMMassGap.Opposite.Field
