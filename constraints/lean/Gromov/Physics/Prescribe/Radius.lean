module

public import Gromov.Physics.Prescribe.Geometry

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Prescribe
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U} {t r s C D K ε δ A b : ℝ}
  {S : Y × U →L[ℝ] X} {x y : X}

structure Budget (K δ A b ε : ℝ) : Prop where
  pos : 0 < b
  below : b < δ
  half : K^2*(A*b) ≤ 1/2
  target : (‖tensor‖*K^2+1)*(A*b)*(2*K) ≤ ε

theorem budget (K : ℝ) (hδ : 0 < δ) (A : ℝ) (hε : 0 < ε) : ∃ b, Budget K δ A b ε := by
  have hh : Tendsto (fun u : ℝ => K^2*(A*u)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => K^2*(A*u)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he : Tendsto (fun u : ℝ => (‖tensor‖*K^2+1)*(A*u)*(2*K)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => (‖tensor‖*K^2+1)*(A*u)*(2*K)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have hb₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), u < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  obtain ⟨b,hb,hb',h₁,h₂⟩ := (hp.and (hb₀.and
    ((hh.eventually_le_const (by norm_num : (0:ℝ)<1/2)).and (he.eventually_le_const hε)))).exists
  exact ⟨b,hb,hb',h₁,h₂⟩

def radius (t r s b : ℝ) := b*d t r / s

structure Patch (t r s K δ A b ε : ℝ) (P : Out →L[ℝ] U) (S : Y × U →L[ℝ] X) : Prop where
  regular : Safe t r s δ A
  solver : Freedom.System t r K ε P S
  cut : Budget K δ A b ε
  cost : 1 ≤ K
  parameter : |t| ≤ 1
  positive : 0 < r
  small : r ≤ 1/2

namespace Patch
variable (h : Patch t r s K δ A b ε P S)
include h

theorem pos : 0 < radius t r s b :=
  div_pos (mul_pos h.cut.pos (d_pos t h.positive)) h.regular.scale

theorem cost_pos : 0 < K := lt_of_lt_of_le one_pos h.cost

theorem within (hx : ‖x‖ ≤ radius t r s b) : s*‖x‖ ≤ b*d t r :=
  (le_div_iff₀' h.regular.scale).mp hx

theorem small_input (hx : ‖x‖ ≤ radius t r s b) : s*‖x‖ ≤ b :=
  (h.within hx).trans (mul_le_of_le_one_right h.cut.pos.le (d_le h.parameter h.positive h.small))

theorem inside (hx : ‖x‖ ≤ radius t r s b) : s*‖x‖ < δ :=
  (h.small_input hx).trans_lt h.cut.below

theorem nonlinear_bound (hx : ‖x‖ ≤ radius t r s b) (hy : ‖y‖ ≤ radius t r s b) :
    ‖defect t r s P x - defect t r s P y‖ ≤ d t r * (A*b*‖x-y‖) ∧
    ‖secondOrder s x - secondOrder s y‖ ≤ A*b*‖x-y‖ := by
  obtain ⟨h₁,h₂⟩ := h.regular.bounds x y (h.inside hx) (h.inside hy)
  have he : A*s*max ‖x‖ ‖y‖ * ‖x-y‖ ≤ d t r * (A*b*‖x-y‖) := by
    rw [mul_assoc A s, mul_left_comm (d t r),mul_assoc A b]
    have hm : s*max ‖x‖ ‖y‖ ≤ b*d t r := by
      rw [mul_max_of_nonneg _ _ h.regular.scale.le]
      exact max_le (h.within hx) (h.within hy)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm h.regular.coeff.le)
      (norm_nonneg _)).trans (le_of_eq (by ring))
  have hu := h₂.trans he
  refine ⟨?_,hu.trans (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg h.regular.coeff.le h.cut.pos.le) (norm_nonneg _))
    (d_le h.parameter h.positive h.small))⟩
  rw [Prod.norm_def]
  refine max_le (h₁.trans he) ?_
  change ‖P (secondOrder s x) - P (secondOrder s y)‖ ≤ _
  rw [← map_sub]
  exact (h.solver.proj.bound _).trans hu

end Patch

end Gromov.Physics.Prescribe
