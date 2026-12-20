module

public import gromov.quantum.gtg.fields.flow
public import gromov.quantum.gtg.fields.homogeneous

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff
open Set Real MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills
namespace Gromov.Quantum.GTG.Fields.Gauge

open Box

/-- The energy theorem applies to a genuinely non-Abelian global solution of the
SU(2) Yang–Mills equations in 3+1 dimensions, with nonzero energy. -/
theorem witness : ∃ A : YMField 4 3, ContDiff ℝ ∞ A ∧ Periodic A ∧ (∀ x, Evolves su2 A x) ∧
    (∀ x, Constrained su2 A x) ∧ (∃ x, ymCurvature su2 A x 1 2 ≠ 0) ∧ ∀ t, total (density su2 A) t = 3/2 := by
  obtain ⟨a,ha,h0,h1,ode⟩ := oscillator
  have da : Differentiable ℝ a := ha.differentiable (by simp)
  have per : Periodic (locked a) := by
    intro j x
    have e : (x + eVec j.succ) 0 = x 0 := by simp [eVec]
    unfold locked
    rw [e]
  have ev := locked_evolves ha ode
  refine ⟨locked a,locked_smooth ha,per,ev,locked_constrained ha,⟨0,?_⟩,fun t => ?_⟩
  · refine locked_noncommuting da ?_
    change a 0 ≠ 0
    rw [h0]
    exact one_ne_zero
  · rw [energy su2 (locked_smooth ha) per ev t 0]
    have e (y : Vec 3) : density su2 (locked a) (event 0 y) = 3/2 := by
      rw [locked_density da]
      change 3/2*(deriv a 0^2+a 0^4) = _
      rw [h0, h1]
      norm_num
    unfold total
    simp_rw [e]
    rw [setIntegral_const, Measure.real, Real.volume_Icc_pi]
    simp

end Gromov.Quantum.GTG.Fields.Gauge
