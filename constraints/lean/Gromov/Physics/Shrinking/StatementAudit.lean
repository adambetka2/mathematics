import Gromov.Physics.Shrinking

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Gromov.Physics Gromov.Physics.Einstein
open Gromov.Physics.Einstein.FlatCorrection Gromov.Physics.Einstein.Augmented
open Gromov.Physics.Shrinking

example : Module.finrank ℝ ((L2B ℝ × L2B EuclVec) ⧸
    ((restrictB.prodMap restrictB).comp weakLin0).range) = 10 :=
  flat_codimension

example : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
    ‖L t r - (restrictB.prodMap restrictB).comp weakLin0‖ ≤ C * |r| :=
  uniform_perturbation

example : ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
    ∃ (T : (H02 Sym2Tensor × H01 Sym2Tensor) →L[ℝ] (L2B ℝ × L2B EuclVec))
      (R : (L2B ℝ × L2B EuclVec) →L[ℝ] (H02 Sym2Tensor × H01 Sym2Tensor)),
      (∀ h k : CcInfB Sym2Tensor,
        ((T (embedH02 h, embedH01 k)).1 : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall]
          (fun x => (linEinstein (fun _ => matOne 3) (fun y => r • vacK3 t (r • y))
            (fun y => (h.1 y).val) (fun y => (k.1 y).val) x).1) ∧
        ((T (embedH02 h, embedH01 k)).2 : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
          (fun x => toE3 (linEinstein (fun _ => matOne 3) (fun y => r • vacK3 t (r • y))
            (fun y => (h.1 y).val) (fun y => (k.1 y).val) x).2)) ∧ ∀ f, T (R f) = f := by
  obtain ⟨δ,hd,-,h⟩ := small_ball
  refine ⟨δ,hd,fun t r ht hr hrd => ?_⟩
  obtain ⟨ha,-,R,_,_,_,-,-,hR,-⟩ := h t r ht hr hrd
  exact ⟨_,R,ha,hR⟩

example : ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
    ∀ (ρ : CcInfB ℝ) (j : CcInfB EuclVec), ∃ h k : CcInfB Sym2Tensor,
      (tsupport h.1 ∪ tsupport k.1) ⊆ (tsupport ρ.1 ∪ tsupport j.1) ∧
      ∀ x ∈ unitBall, linEinstein (fun _ => matOne 3) (fun y => r • vacK3 t (r • y))
        (fun y => (h.1 y).val) (fun y => (k.1 y).val) x = (ρ.1 x, ofE3 (j.1 x)) := by
  obtain ⟨δ,hd,-,h⟩ := smooth_onto
  refine ⟨δ,hd,fun t r ht hr hrd ρ j => ?_⟩
  obtain ⟨u,v,-,hu,hv,he⟩ := h t r ht hr hrd ρ j
  exact ⟨u,v, Set.union_subset hu hv,he⟩
