module

public import Gromov.Physics.Curvature.Linear

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology

open Sobolev

theorem pointwise_curvature :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ u : ℝ, ∀ z w : V,
      ‖stretch u 2 z‖ ≤ δ → ‖stretch u 2 w‖ ≤ δ →
      g₀ + z ∈ domain3 ∧ u^2 * ‖deviation z - deviation w‖ ≤
      K * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ * ‖stretch u 2 (z-w)‖ := by
  let : ProperSpace V := FiniteDimensional.proper ℝ _
  obtain ⟨δ,K,hδ,hK,h⟩ := Dilation.uniform isCompact_singleton
    (einsteinOp 3).isOpen (Set.singleton_subset_iff.mpr dom) regular
  refine ⟨δ,K,hδ,hK,fun u z w hz hw => ?_⟩
  obtain ⟨ha,hb⟩ := h g₀ rfl
  have hh {v : V} (hv : ‖stretch u 2 v‖ ≤ δ) : g₀ + v ∈ domain3 := by
    apply (stretch_dom u _).mp
    rw [map_add,invariant]
    exact ha _ hv
  refine ⟨hh hz,?_⟩
  have he := hb _ _ hz hw
  change ‖deviation _ - deviation _‖ ≤ _ at he
  rw [deviation_weight u (hh hz),deviation_weight u (hh hw),← mul_sub,norm_mul,
    Real.norm_eq_abs (u^2),abs_of_nonneg (sq_nonneg _),← map_sub] at he
  exact he

theorem estimate :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
      (∀ v, ‖ι v‖ ≤ ε → Good deviation v) ∧ WeakConstraint.Estimate ι (value deviation) ε A := by
  obtain ⟨δ,K,hδ,hK,h⟩ := pointwise_curvature
  have hc := C_pos
  have ht := total_pos
  have hg (v : Tests) (hv : ‖ι v‖ ≤ δ/C) : Good deviation v := by
    refine deviation_good v fun x hx => ?_
    obtain ⟨W,_,hu⟩ := triple v v
    obtain ⟨u,_,_,hp,_⟩ := hu x hx
    have hh := hp.trans ((le_div_iff₀' hc).mp hv)
    exact (h u _ _ hh hh).1
  refine ⟨δ/C,K*C^2*total,by positivity,by positivity,hg,fun v w hv hw => ?_⟩
  let a := ‖ι v‖
  let b := ‖ι w‖
  let d := ‖ι v - ι w‖
  have ha : C*a ≤ δ := (le_div_iff₀' hc).mp hv
  have hb : C*b ≤ δ := (le_div_iff₀' hc).mp hw
  obtain ⟨W,hW,hu⟩ := triple v w
  have he (x) (hx : x ∈ ball) :
      ‖deviation (perturb v x) - deviation (perturb w x)‖ ≤ K*C^2 * max a b * d * W x := by
    obtain ⟨u,_,hp,hv',hw',hd'⟩ := hu x hx
    have hb' := (h u _ _ (hv'.trans ha) (hw'.trans hb)).2
    have hl := max_le (hv'.trans (mul_le_mul_of_nonneg_left (le_max_left a b) hc.le))
      (hw'.trans (mul_le_mul_of_nonneg_left (le_max_right a b) hc.le))
    calc
      _ = W x * (u^2 * ‖deviation (perturb v x) - deviation (perturb w x)‖) := by
        rw [← mul_assoc,hp,one_mul]
      _ ≤ W x * (K * (C * max a b) * (C * d)) := by
        apply mul_le_mul_of_nonneg_left _ (hW.pos x)
        exact hb'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl hK.le) hd'
          (norm_nonneg _) (mul_nonneg hK.le (mul_nonneg hc.le
            (le_max_of_le_left (norm_nonneg _)))))
      _ = _ := by ring
  exact (compare (hg _ hv) (hg _ hw) hW (by unfold a b d; positivity) he).trans_eq
    (by unfold a b d; ring)

end Gromov.Physics.Curvature
