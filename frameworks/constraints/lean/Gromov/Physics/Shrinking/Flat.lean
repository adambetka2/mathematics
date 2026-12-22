module

public import Gromov.Physics.Einstein.FlatCorrection.Solver
public import Gromov.Physics.Projected.Probe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

abbrev X := H02 Sym2Tensor × H01 Sym2Tensor
abbrev Y := L2B ℝ × L2B EuclVec
abbrev Z := Fin 10 → ℝ

def flat : X →L[ℝ] Y := (restrictB.prodMap restrictB).comp weakLin0

def moments : Y →L[ℝ] Z := ContinuousLinearMap.pi moment0

def bumps : Z →L[ℝ] Y :=
  (∑ i : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ)
    (i.castAdd 6)).smulRight (dualBumpHL2 i)).prod
  (∑ j : Fin 6, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ)
    (j.natAdd 4)).smulRight (dualBumpML2 j))

theorem moments_left (f : Y) (i : Fin 4) :
    moments f (i.castAdd 6) = momentH i f.1 := by
  change moment0 _ f = _
  rw [moment0, dite_eq_left (show (i.castAdd 6).val < 4 from i.isLt)]
  rfl

theorem moments_right (f : Y) (j : Fin 6) :
    moments f (j.natAdd 4) = momentM j f.2 := by
  change moment0 _ f = _
  rw [moment0, dite_eq_right (show ¬(j.natAdd 4).val < 4 by simp)]
  simp

theorem bumps_left (z : Z) : (bumps z).1 = ∑ i : Fin 4, z (i.castAdd 6) • dualBumpHL2 i := by
  simp [bumps]

theorem bumps_right (z : Z) : (bumps z).2 = ∑ j : Fin 6, z (j.natAdd 4) • dualBumpML2 j := by
  simp [bumps]

theorem moments_bumps (z : Z) : moments (bumps z) = z := by
  funext k
  refine Fin.addCases (m := 4) (n := 6)
    (motive := fun k => moments (bumps z) k = z k) ?_ ?_ k
  · intro i
    rw [moments_left, bumps_left]
    simp [map_sum, momentH_dualBumpHL2]
  · intro j
    rw [moments_right, bumps_right]
    simp [map_sum, momentM_dualBumpML2]

theorem bumps_moments (f : Y) : bumps (moments f) = proj0 f := by
  apply Prod.ext
  · change _ = projH f.1
    rw [bumps_left, projH_apply]
    simp only [moments_left]
  · change _ = projM f.2
    rw [bumps_right, projM_apply]
    simp only [moments_right]

theorem flat_S0 (f : Y) : flat (S0 f) = f - bumps (moments f) := by
  rw [bumps_moments]
  change (restrictB (weakLin0 (S0 f)).1, restrictB (weakLin0 (S0 f)).2) = _
  rw [weakLin0_S0]
  simp [proj0]
  rfl

theorem moments_flat (x : X) : moments (flat x) = 0 :=
  funext (weakLin0_moment_eq_zero x)

theorem flat_exact : flat.range = moments.ker := by
  ext f
  change (∃ x, flat x = f) ↔ moments f = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact moments_flat x
  · intro h
    exact ⟨S0 f, by rw [flat_S0, h, map_zero, sub_zero]⟩

theorem flat_codimension : Module.finrank ℝ (Y ⧸ flat.range) = 10 := by
  rw [flat_exact]
  let e := moments.toLinearMap.quotKerEquivOfSurjective
    (show Function.Surjective moments.toLinearMap from fun z => ⟨bumps z, moments_bumps z⟩)
  exact e.finrank_eq.trans (by simp [Z])

theorem small_error (L : X →L[ℝ] Y) (he : ‖L - flat‖ * ‖S0‖ ≤ 1 / 2) :
    ∃ G : Y →L[ℝ] X, ‖G‖ ≤ 2 * ‖S0‖ ∧ ∀ f, ∃ z, f - L (G f) = bumps z :=
  Projected.flat_correct L flat S0 bumps moments flat_S0 he

end Gromov.Physics.Shrinking
