module

public import Gromov.Physics.Freedom.Value

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Freedom
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Modes Obstruction
open scoped NNReal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Out →L[ℝ] F} {U : Submodule ℝ Out} {B : U →L[ℝ] X}
  {t r C D M : ℝ} {R : Y →L[ℝ] X}

open CostLaw Projected.Transfer

theorem choose_scale {ε D C K : ℝ} (hε : 0 < ε) (hD : 0 < D) (hc : 0 < C) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ 14*C^3*(K*(b*D+b*D)) ≤ ε := by
  refine ⟨ε/(28*C^3*K*D),by positivity,le_of_eq ?_⟩
  field_simp
  ring

theorem small :
    ∃ D C η : ℝ, 0 < D ∧ 1 ≤ C ∧ 0 < η ∧ η ≤ 1/2 ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ b : ℝ, 0 < b ∧ b ≤ η ∧ ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (A : Out →L[ℝ] F),
    ∃ (U : Submodule ℝ Out) (B : U →L[ℝ] X), Base A D b⁻¹ U B ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ b → ∃ R : Y →L[ℝ] X,
        Solves (L t r) (Q t r) R C ∧ ∀ u, ‖R (L t r (B u))‖ ≤ ε*‖u‖ := by
  obtain ⟨D,hD,H⟩ := common
  obtain ⟨C,η,hc,hη,hη',h⟩ := CostLaw.right_inverse
  obtain ⟨K,hK,hf⟩ := measured_flat
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  refine ⟨D,C,η,hD,hc,hη,hη',fun ε hε => ?_⟩
  obtain ⟨a,ha,hs⟩ := choose_scale hε hD hc' hK
  let b := min a η
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,min_le_right _ _,fun F _ _ _ A => ?_⟩
  obtain ⟨U,B,g⟩ := H b⁻¹ (by positivity) F A
  refine ⟨U,B,g,fun t r ht hr hr' => ?_⟩
  have hm := hr'.trans (min_le_right a η)
  obtain ⟨R,hR⟩ := h t r ht hr hm
  refine ⟨R,hR,fun u => (hR.upper _).trans ?_⟩
  have hn : ‖values (B u)‖ ≤ a*(D*‖u‖) :=
    ((inv_mul_le_iff₀ hb).mp (g.small u)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hk : r*‖B u‖ ≤ a*(D*‖u‖) := mul_le_mul (hr'.trans (min_le_left _ _))
    (g.bound u) (norm_nonneg _) ha.le
  calc
    _ ≤ 14*C^3*(K*(a*(D*‖u‖)+a*(D*‖u‖))) :=
      mul_le_mul_of_nonneg_left ((hf t r ht hr (hm.trans hη') _ (g.flat u)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hk hn) hK.le)) (by positivity)
    _ = 14*C^3*(K*(a*D+a*D))*‖u‖ := by ring
    _ ≤ ε*‖u‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end Gromov.Physics.Freedom
