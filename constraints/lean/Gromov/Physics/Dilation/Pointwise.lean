module

public import Gromov.Physics.Dilation.Vacuum
public import Gromov.Physics.Dilation.Taylor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature
open Einstein.Augmented Einstein.FlatCorrection Shrinking

abbrev domain3 := (einsteinOp 3).dom
abbrev Φ := (einsteinOp 3).F

theorem compact_base :
    ∃ K : Set (Data 3), IsCompact K ∧ K ⊆ domain3 ∧ ∀ t r u : ℝ,
      |t| ≤ 1 → |r| ≤ 1/2 → u ∈ Set.Icc (0:ℝ) 1 → ∀ x ∈ ball,
      stretch u 2 (base t r x) ∈ K := by
  let S : Set (ℝ × Box) := Set.Icc 0 1 ×ˢ Shrinking.patch
  let P (w : ℝ × Box) : Scaling.Q := ((w.2.1,w.2.2.1),w.2.2.2)
  let A (w : ℝ × Box) : Data 3 :=
    stretch (w.1*w.2.2.1) 2 (Transition.jets 2 (P w))
  have hs : IsCompact S := isCompact_Icc.prod patch_compact
  have he {w} (hw : w ∈ S) : stretch w.1 2 (base w.2.1 w.2.2.1 w.2.2.2) = A w :=
    base_shift _ _ (abs_le.mpr hw.2.2.1) hw.2.2.2
  have hc : ContinuousOn A S := by
    intro w hw
    have hh : Transition.point (P w) ∈ vacPatch3 :=
      in_chart (r := w.2.2.1) (abs_le.mpr hw.2.2.1) hw.2.2.2
    have hp := (Transition.jets_smooth 2 hh).continuousAt.comp
      (f := P) (show ContinuousAt P w by unfold P; fun_prop)
    have hc : ContinuousAt (fun z : ℝ × Box => (z.1*z.2.2.1,Transition.jets 2 (P z))) w :=
      (show ContinuousAt (fun z : ℝ × Box => z.1*z.2.2.1) w by fun_prop).prodMk hp
    exact (stretch_cont.continuousAt.comp (x := w)
      (f := fun z : ℝ × Box => (z.1*z.2.2.1,Transition.jets 2 (P z))) hc).continuousWithinAt
  refine ⟨A '' S,hs.image_of_continuousOn hc,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    rw [← he hw]
    exact (stretch_dom _ _).mpr (base_dom _ (abs_le.mpr hw.2.2.1) hw.2.2.2)
  · intro t r u ht hr hu x hx
    have hw : (u,t,r,x) ∈ S := ⟨hu,abs_le.mp ht,abs_le.mp hr,hx⟩
    exact ⟨_,hw,(he hw).symm⟩

theorem scale_residual (u : ℝ) {a z : Data 3} (ha : a ∈ domain3) (hz : a+z ∈ domain3) :
    residual Φ (stretch u 2 a) (stretch u 2 z) = u^2 • residual Φ a z := by
  unfold residual Φ
  rw [← map_add,constraint u hz,constraint u ha,linear u ha,smul_sub,smul_sub]

theorem pointwise :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r u : ℝ,
      |t| ≤ 1 → |r| ≤ 1/2 → u ∈ Set.Icc (0:ℝ) 1 → ∀ x ∈ ball,
      ∀ z w : Data 3, ‖stretch u 2 z‖ ≤ δ → ‖stretch u 2 w‖ ≤ δ →
      base t r x + z ∈ domain3 ∧
      u^2 * ‖residual Φ (base t r x) z - residual Φ (base t r x) w‖ ≤
        C * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ * ‖stretch u 2 (z-w)‖ := by
  obtain ⟨K,hK,hs,hm⟩ := compact_base
  let : ProperSpace (Data 3) := FiniteDimensional.proper ℝ _
  obtain ⟨δ,C,hδ,hC,h⟩ := uniform hK (einsteinOp 3).isOpen hs (einsteinOp 3).smooth
  refine ⟨δ,C,hδ,hC,fun t r u ht hr hu x hx z w hz hw => ?_⟩
  obtain ⟨hd,hb⟩ := h _ (hm t r u ht hr hu x hx)
  have hc {v : Data 3} (hv : ‖stretch u 2 v‖ ≤ δ) : base t r x + v ∈ domain3 := by
    apply (stretch_dom u _).mp
    rw [map_add]
    exact hd _ hv
  refine ⟨hc hz,?_⟩
  have he := hb _ _ hz hw
  change ‖residual Φ _ _ - residual Φ _ _‖ ≤ _ at he
  rw [scale_residual u (base_dom _ hr hx) (hc hz), scale_residual u (base_dom _ hr hx) (hc hw),
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg u),← map_sub] at he
  exact he

end Gromov.Physics.Dilation
