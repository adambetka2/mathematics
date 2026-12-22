module

public import Gromov.Physics.Sobolev.Envelope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Physics.Dilation (insert)

def rem (t r : ℝ) (v : Tests) (x : E) := residual Φ (base t r x) (perturb v x)

theorem local_bound :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
      ∀ v w : Tests, ‖Dilation.insert v‖ ≤ ε → ‖Dilation.insert w‖ ≤ ε →
      (∀ x ∈ ball, base t r x + perturb v x ∈ domain3) ∧
      ∃ W, Controlled W total ∧ ∀ x ∈ ball,
        ‖rem t r v x - rem t r w x‖ ≤
          A * max ‖Dilation.insert v‖ ‖Dilation.insert w‖ *
            ‖Dilation.insert v - Dilation.insert w‖ * W x := by
  obtain ⟨δ,K,hδ,hK,h⟩ := pointwise
  have hc := C_pos
  refine ⟨δ/C,K*C^2,by positivity,by positivity,fun t r ht hr v w hv hw => ?_⟩
  let a := ‖Dilation.insert v‖
  let b := ‖Dilation.insert w‖
  let d := ‖Dilation.insert v - Dilation.insert w‖
  have ha : C*a ≤ δ := (le_div_iff₀' hc).mp hv
  have hb : C*b ≤ δ := (le_div_iff₀' hc).mp hw
  obtain ⟨W,hW,hu⟩ := triple v w
  have he (x) (hx : x ∈ ball) : base t r x + perturb v x ∈ domain3 ∧
      ‖rem t r v x - rem t r w x‖ ≤ K*C^2 * max a b * d * W x := by
    obtain ⟨u,hn,hp,hv',hw',hd'⟩ := hu x hx
    obtain ⟨hm,hb'⟩ := h t r u ht hr hn x hx _ _ (hv'.trans ha) (hw'.trans hb)
    refine ⟨hm,?_⟩
    have hl := max_le (hv'.trans (mul_le_mul_of_nonneg_left (le_max_left a b) hc.le))
      (hw'.trans (mul_le_mul_of_nonneg_left (le_max_right a b) hc.le))
    calc
      _ = W x * (u^2 * ‖rem t r v x - rem t r w x‖) := by rw [← mul_assoc,hp,one_mul]
      _ ≤ W x * (K * (C * max a b) * (C * d)) := by
        apply mul_le_mul_of_nonneg_left _ (hW.pos x)
        exact hb'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl hK.le) hd'
          (norm_nonneg _) (mul_nonneg hK.le (mul_nonneg hc.le
            (le_max_of_le_left (norm_nonneg _)))))
      _ = _ := by ring
  exact ⟨fun x hx => (he x hx).1,W,hW,fun x hx => (he x hx).2⟩

end Gromov.Physics.Sobolev
