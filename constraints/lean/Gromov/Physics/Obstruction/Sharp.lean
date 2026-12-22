module

public import Gromov.Physics.Obstruction.Witness
public import Gromov.Physics.Scaling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

theorem witness_ne : witness ≠ 0 := by
  intro h
  have he := sees_witness 0 (by norm_num : (0:ℝ) < 1/2) le_rfl
  rw [h, map_zero] at he
  norm_num at he

def forcing : Y := ‖witness‖⁻¹ • witness

theorem forcing_unit : ‖forcing‖ = 1 := by
  rw [forcing, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr witness_ne)]

theorem forcing_smooth :
    ∃ j : CcInfB EuclVec, forcing = (0, embedL2B j) ∧
      tsupport j.1 ⊆ closedBallE (1/2) := by
  let c := ‖witness‖⁻¹
  refine ⟨c • axialTest, ?_, ?_⟩
  · rw [map_smul]
    exact Prod.ext (smul_zero c) rfl
  · refine Set.Subset.trans ?_ bumpEta_tsupport_subset
    refine closure_minimal (fun x hx => subset_closure ?_) isClosed_closure
    change bumpEta x ≠ 0
    intro hz
    apply hx
    change c • toE3 (axial x) = 0
    have hu : axial x = 0 := by funext i; fin_cases i <;> simp [axial,hz]
    rw [hu,map_zero,smul_zero]

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
      ∀ v, L t r v = forcing → c ≤ r^3 * (|t|+r) * ‖v‖ := by
  obtain ⟨c,hc,h⟩ := witness_lower
  have hw := norm_pos_iff.mpr witness_ne
  refine ⟨c / ‖witness‖,by positivity,fun t r ht hr hr' v hv => ?_⟩
  have he : L t r (‖witness‖ • v) = witness := by
    rw [map_smul,hv,forcing,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
  rw [div_le_iff₀ hw]
  apply (h t r ht hr hr' _ he).trans
  rw [norm_smul,norm_norm]
  exact le_of_eq (by ring)

theorem central :
    ∃ δ c C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ t r : ℝ, |t| ≤ r → 0 < r → r ≤ δ →
      (∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧ ∀ f, r^4*‖R f‖ ≤ C*‖f‖) ∧
      ∀ v, L t r v = forcing → c ≤ r^4 * ‖v‖ := by
  obtain ⟨δ,C,hδ,hd,hC,h⟩ := Scaling.fourth_power
  obtain ⟨c,hc,h'⟩ := lower
  refine ⟨δ,c/2,C,hδ,hd,by positivity,hC,fun t r ht hr hr' => ?_⟩
  have hs : |t| ≤ 1 := by linarith
  obtain ⟨R,hR,hu,-⟩ := h t r hs hr hr'
  refine ⟨⟨R,hR,hu⟩,fun v hv => ?_⟩
  have he := h' t r hs hr (hr'.trans hd) v hv
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left ht r) (pow_nonneg hr.le 3)) (norm_nonneg v)
  linarith only [he,hh]

end Gromov.Physics.Obstruction
