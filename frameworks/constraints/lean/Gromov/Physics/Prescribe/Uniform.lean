module

public import Gromov.Physics.Prescribe.SectionResult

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

structure Choice (K c η ε : ℝ) (U : Submodule ℝ Out) : Prop where
  closed : IsClosed (U : Set Out)
  infinite : ¬FiniteDimensional ℝ U
  choose : ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → 0 < s →
    ∃ σ : Y × U → X, Section t r s K c ε U σ

theorem prescribe :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η ≤ 1/2 ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (A : Out →L[ℝ] F), ∃ U : Submodule ℝ Out,
        (∀ u : U, A u.val = 0) ∧ Choice K c η ε U := by
  obtain ⟨K,hK,H⟩ := Freedom.linear
  obtain ⟨δ,C,hδ,_,h⟩ := safe
  have hk : 0 < K := lt_of_lt_of_le one_pos hK
  refine ⟨2*K,by linarith,fun ε he => ?_⟩
  have hp : 0 < ε/2 := by positivity
  obtain ⟨b,hb⟩ := budget K hδ C hp
  obtain ⟨η,hη,hη',h'⟩ := H _ hp
  refine ⟨b/(2*K),η,div_pos hb.pos (by positivity),hη,hη',fun F _ _ _ A => ?_⟩
  obtain ⟨U,P,hw,hh⟩ := h' F A
  refine ⟨U,hw.silent,hw.closed,hw.infinite,fun t r s ht hr hr' hs => ?_⟩
  obtain ⟨S,hS⟩ := hh t r ht hr hr'
  have hu := hr'.trans hη'
  have g : Patch t r s K δ C b (ε/2) P S := ⟨h t r s ht hr hu hs,hS,hb,hK,ht,hr,hu⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using g.section_exists

variable {c η : ℝ} {σ : Y × U → X}

theorem Section.size (h : Section t r s K c ε U σ) (hc : 0 < c) (hr : 0 < r)
    {p : Y × U} (hp : fits t r s c p) : ‖σ p‖ ≤ K*price t r p := by
  simpa only [h.zero,sub_zero] using (h.stable p 0 hp (fits_zero hc hr)).2

theorem Section.vacuum (h : Section t r 1 K c ε U σ) :
    ∃ u : U → X, u 0 = 0 ∧
      (∀ w : U, ‖w‖ ≤ c*d t r → Solves t r 1 (u w) 0 ∧ Known (u w) (actual (u w)) ∧
        ∀ z ∈ U, ⟪actual (u w)-w.val,z⟫ = 0) ∧
      ∀ w v : U, ‖w‖ ≤ c*d t r → ‖v‖ ≤ c*d t r →
        ‖w-v‖ ≤ K*‖u w - u v‖ ∧ ‖u w - u v‖ ≤ K*‖w-v‖ ∧
        ‖w-v‖ ≤ ‖actual (u w)-actual (u v)‖ ∧
        ‖actual (u w)-actual (u v)-(w.val-v.val)‖ ≤ ε*‖w-v‖ := by
  have he (w : U) (hw : ‖w‖ ≤ c*d t r) : fits t r 1 c ((0:Y),w) := by
    simpa [fits,price,profile] using hw
  refine ⟨fun w => σ (0,w),h.zero,fun w hw => ?_,fun w v hw hv => ?_⟩
  · simpa [Realizes,curvature] using h.solves _ (he w hw)
  · have hb := h.stable _ _ (he w hw) (he v hv)
    have hs := h.slice 0 w v (he w hw) (he v hv)
    simp [price,profile] at hb
    simp [curvature] at hs
    exact ⟨hb.1,hb.2,hs⟩

end Gromov.Physics.Prescribe
