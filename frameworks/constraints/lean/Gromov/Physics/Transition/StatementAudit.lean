import Gromov.Physics.Transition

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Gromov.Physics Gromov.Physics.Einstein
open Gromov.Physics.Einstein.FlatCorrection Gromov.Physics.Einstein.Augmented
open Gromov.Physics.Shrinking Gromov.Physics.Transition

example : ∃ (δ c C : ℝ) (g : L2B ℝ × L2B EuclVec), 0 < δ ∧ 0 < c ∧ 0 < C ∧ ‖g‖ = 1 ∧
    (∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)) ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
    ∃ (T : (H02 Sym2Tensor × H01 Sym2Tensor) →L[ℝ] (L2B ℝ × L2B EuclVec))
      (R : (L2B ℝ × L2B EuclVec) →L[ℝ] (H02 Sym2Tensor × H01 Sym2Tensor)),
      (∀ h k : CcInfB Sym2Tensor,
        ((T (embedH02 h, embedH01 k)).1 : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall]
          (fun x => (linEinstein (fun _ => matOne 3) (fun y => r • vacK3 t (r • y))
            (fun y => (h.1 y).val) (fun y => (k.1 y).val) x).1) ∧
        ((T (embedH02 h, embedH01 k)).2 : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
          (fun x => toE3 (linEinstein (fun _ => matOne 3) (fun y => r • vacK3 t (r • y))
            (fun y => (h.1 y).val) (fun y => (k.1 y).val) x).2)) ∧
      (∀ f, T (R f) = f) ∧ (∀ f, r^3*(|t|+r) * ‖R f‖ ≤ C * ‖f‖) ∧
      (∀ f, (∀ i : Fin 10, moment0 i f = 0) → r^2*(|t|+r) * ‖R f‖ ≤ C * ‖f‖) ∧
      ∀ v, T v = g → c ≤ r^3*(|t|+r) * ‖v‖ := by
  obtain ⟨δ,c,C,g,hd,hδ,hc,hC,hg,hj,h⟩ := sharp
  refine ⟨δ,c,C,g,hd,hc,hC,hg,hj,fun t r ht hr hrd => ?_⟩
  obtain ⟨⟨R,hR,ha,hb⟩,hl⟩ := h t r ht hr hrd
  exact ⟨L t r,R,vacuum_agrees t ((abs_of_pos hr).le.trans (hrd.trans hδ)),
    hR,ha,fun f hf => hb f (funext hf),hl⟩
