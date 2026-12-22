module

public import Gromov.Physics.Einstein.SharpCost.Repair
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gromov.Physics.Einstein.SharpCost

theorem flat_correct [CompleteSpace Y] (L L₀ : X →L[ℝ] Y) (S : Y →L[ℝ] X)
    (B : Z →L[ℝ] Y) (M : Y →L[ℝ] Z) (h0 : ∀ f, L₀ (S f) = f - B (M f))
    (he : ‖L - L₀‖ * ‖S‖ ≤ 1 / 2) :
    ∃ G : Y →L[ℝ] X, ‖G‖ ≤ 2 * ‖S‖ ∧ ∀ f, ∃ z, f - L (G f) = B z := by
  obtain ⟨U,hu,hb⟩ := remove_error ((L - L₀).comp S)
    (((L - L₀).opNorm_comp_le S).trans he)
  refine ⟨S.comp U, (S.opNorm_comp_le U).trans ?_, fun f => ⟨M (U f), ?_⟩⟩
  · rw [mul_comm 2]
    gcongr
  · have hi := hu f
    change U f + (L (S (U f)) - L₀ (S (U f))) = f at hi
    rw [h0] at hi
    change f - L (S (U f)) = _
    exact (congrArg (fun x => x - L (S (U f))) hi.symm).trans (by abel)

theorem measured_lower (L : X →L[ℝ] Y) (Q : Y →L[ℝ] Z) (x : X) :
    ‖L x‖ + ‖Q (L x)‖ ≤ (‖L‖ + ‖Q.comp L‖) * ‖x‖ := by
  rw [add_mul]
  exact add_le_add (L.le_opNorm x) ((Q.comp L).le_opNorm x)

theorem recover_residual [FiniteDimensional ℝ Z] (B : Z →L[ℝ] Y)
    (Q : Y →L[ℝ] Z) (T : Z →L[ℝ] Y)
    (hr : ∀ z, ∃ w, T z = B w) (hi : ∀ z, Q (T z) = z) :
    ∀ y, (∃ w, y = B w) → T (Q y) = y := by
  have hs : Function.Surjective (Q.comp B).toLinearMap := by
    intro z
    obtain ⟨w, hw⟩ := hr z
    exact ⟨w, show Q (B w) = z by rw [← hw, hi]⟩
  have h := LinearMap.injective_iff_surjective.mpr hs
  rintro _ ⟨z,rfl⟩
  obtain ⟨w,hw⟩ := hr (Q (B z))
  rw [hw]
  exact congrArg B (h (show Q (B w) = Q (B z) by rw [← hw,hi]))

theorem probe_repair [FiniteDimensional ℝ Z] (L : X →L[ℝ] Y)
    (B : Z →L[ℝ] Y) (G : Y →L[ℝ] X) (Q : Y →L[ℝ] Z) (K : Z →L[ℝ] X)
    (hres : ∀ f, ∃ z, f - L (G f) = B z)
    (he : ‖(Q.comp L).comp K - ContinuousLinearMap.id ℝ Z‖ +
      ‖Q.comp L‖ * ‖G‖ * ‖L.comp K‖ ≤ 1/2) :
    ∃ R : Y →L[ℝ] X, (∀ f, L (R f) = f) ∧ ∀ f,
      ‖R f‖ ≤ ‖G‖ * ‖f‖ + (‖K‖ + ‖G‖ * ‖L.comp K‖) *
        (2 * (‖Q f‖ + ‖Q.comp L‖ * (‖G‖ * ‖f‖))) := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  let P := K - G.comp (L.comp K)
  let A := Q.comp L
  let E := A.comp P - ContinuousLinearMap.id ℝ Z
  have heq : E = (A.comp K - ContinuousLinearMap.id ℝ Z) -
      (A.comp G).comp (L.comp K) := by
    ext z
    change A (K z - G (L (K z))) - z = A (K z) - z - A (G (L (K z)))
    rw [map_sub]
    abel
  have hsmall : ‖E‖ ≤ 1/2 := by
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply le_trans _ he
    exact add_le_add le_rfl (((A.comp G).opNorm_comp_le (L.comp K)).trans
      (mul_le_mul_of_nonneg_right (A.opNorm_comp_le G) (norm_nonneg _)))
  obtain ⟨U, hu, hb⟩ := remove_error E hsmall
  let T := L.comp (P.comp U)
  have hi (z : Z) : Q (T z) = z := by
    have hz := hu z
    change U z + (Q (T z) - U z) = z at hz
    exact Eq.trans (by abel) hz
  have ht (z : Z) : ∃ w, T z = B w := by
    change ∃ w, L (K (U z) - G (L (K (U z)))) = B w
    rw [map_sub]
    exact hres _
  have hP : ‖P‖ ≤ ‖K‖ + ‖G‖ * ‖L.comp K‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (G.opNorm_comp_le _))
  let D := ContinuousLinearMap.id ℝ Y - L.comp G
  refine ⟨G + P.comp (U.comp (Q.comp D)), fun f => ?_, fun f => ?_⟩
  · change L (G f + P (U (Q (f - L (G f))))) = f
    rw [map_add]
    change L (G f) + T (Q (f - L (G f))) = f
    rw [recover_residual B Q T ht hi _ (hres f)]
    abel
  · have hq : ‖Q (D f)‖ ≤ ‖Q f‖ + ‖A‖ * (‖G‖ * ‖f‖) := by
      change ‖Q (f - L (G f))‖ ≤ _
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg _))))
    change ‖G f + P (U (Q (D f)))‖ ≤ _
    apply (norm_add_le _ _).trans
    apply add_le_add (G.le_opNorm f)
    apply (P.le_opNorm _).trans
    refine mul_le_mul hP ?_ (norm_nonneg _) (by positivity)
    exact (U.le_opNorm _).trans (mul_le_mul hb hq (norm_nonneg _) (by norm_num))

end Gromov.Physics.Projected
