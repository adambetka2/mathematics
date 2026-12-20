module

public import gromov.quantum.gtg.evolution.chaos
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

def logistic (x : ℝ) := 4*x*(1-x)
def angle (t : ℝ) := (1-cos (π*t))/2

theorem angle_factor : Function.Semiconj angle tent logistic := by
  intro t
  have he : cos (π * tent t) = 2*cos (π*t)^2-1 := by
    unfold tent
    rcases le_total (2*t) 1 with h|h
    · rw [abs_of_nonpos (by linarith : 2*t-1 ≤ 0),
        show π*(1- -(2*t-1)) = 2*(π*t) by ring,cos_two_mul]
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2*t-1),
        show π*(1-(2*t-1)) = 2*π-2*(π*t) by ring,cos_two_pi_sub,cos_two_mul]
  unfold angle logistic
  rw [he]
  ring

theorem angle_unit (t : ℝ) : angle t ∈ Icc (0:ℝ) 1 := by
  unfold angle
  exact ⟨by linarith [cos_le_one (π*t)],by linarith [neg_one_le_cos (π*t)]⟩

theorem logistic_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : logistic x ∈ Icc (0:ℝ) 1 := by
  unfold logistic
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2),
    by nlinarith only [sq_nonneg (2*x-1)]⟩

theorem angle_onto {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ Icc (0:ℝ) 1, angle z = x := by
  have hc : Continuous angle := by unfold angle; fun_prop
  apply intermediate_value_Icc zero_le_one hc.continuousOn
  simpa [angle,cos_pi] using hx

private theorem lift_ball {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ δ > 0, ∀ z, |z-t| < δ → |angle z-x| < ε := by
  obtain ⟨t,ht,rfl⟩ := angle_onto hx
  have hc : Continuous angle := by unfold angle; fun_prop
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) ε he
  exact ⟨t,ht,δ,hd,fun z hz => by
    rw [← Real.dist_eq]; exact h (by rwa [Real.dist_eq])⟩

theorem logistic_exact {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Icc (0:ℝ) 1, ∃ z ∈ Icc (0:ℝ) 1,
      logistic^[n] z = y ∧ |z-x| < ε := by
  obtain ⟨t,ht,δ,hd,lift⟩ := lift_ball hx he
  obtain ⟨N,h⟩ := tent_exact ht hd
  refine ⟨N,fun n hn y hy => ?_⟩
  obtain ⟨w,hw,rfl⟩ := angle_onto hy
  obtain ⟨z,_,hz,hs⟩ := h n hn w hw
  exact ⟨angle z,angle_unit _,(angle_factor.iterate_right n z).symm.trans
    (congrArg angle hz),lift z hs⟩

theorem logistic_periodic {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ z ∈ Icc (0:ℝ) 1, logistic^[n] z = z ∧ |z-x| < ε := by
  obtain ⟨t,ht,δ,hd,lift⟩ := lift_ball hx he
  obtain ⟨n,hn,z,_,hz,hs⟩ := periodic_dense ht hd
  exact ⟨n,hn,angle z,angle_unit _,(angle_factor.iterate_right n z).symm.trans
    (congrArg angle hz),lift z hs⟩

end Gromov.Quantum.GTG.Evolution
