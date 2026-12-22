module

public import Gromov.Physics.Shrinking.Flat

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

def S : Y →L[ℝ] X := S0.comp (ContinuousLinearMap.id ℝ Y - bumps.comp moments)

theorem S_bumps (z : Z) : S (bumps z) = 0 := by
  change S0 (bumps z - bumps (moments (bumps z))) = 0
  rw [moments_bumps, sub_self, map_zero]

theorem flat_S (f : Y) : flat (S f) = f - bumps (moments f) := by
  change flat (S0 (f - bumps (moments f))) = _
  rw [flat_S0, map_sub moments, moments_bumps, sub_self, map_zero, sub_zero]

structure Reduction (L : X →L[ℝ] Y) (G : Y →L[ℝ] X) (D : Y →L[ℝ] Z) : Prop where
  split : ∀ f, L (G f) = f - bumps (D f)
  cancel : ∀ f, D (L (S f)) = 0
  normalized : ∀ z, D (bumps z) = z
  cost : ‖G‖ ≤ 2 * ‖S‖
  bound : ‖D‖ ≤ 2 * ‖moments‖
  drift : ‖D - moments‖ ≤ 2 * ‖moments‖ * ‖L - flat‖ * ‖S‖

theorem reduction (L : X →L[ℝ] Y) (he : ‖L - flat‖ * ‖S‖ ≤ 1 / 2) :
    ∃ (G : Y →L[ℝ] X) (D : Y →L[ℝ] Z), Reduction L G D := by
  let E := (L - flat).comp S
  have he' : ‖E‖ ≤ 1 / 2 := ((L - flat).opNorm_comp_le S).trans he
  obtain ⟨U, hu, hb⟩ := SharpCost.remove_error E he'
  have hinj : Function.Injective (fun f => f + E f) := by
    intro f g h
    have hh : f - g = -E (f - g) := by
      rw [map_sub]
      change f + E f = g + E g at h
      exact (congrArg (fun a => a - g) (eq_sub_iff_add_eq.mpr h)).trans (by abel)
    have hn := (E.le_opNorm (f-g)).trans
      (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
    have hq := congrArg norm hh
    rw [norm_neg] at hq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (f-g)]))
  have hi (f : Y) : U (f + E f) = f := hinj (hu _)
  have hz (z : Z) : U (bumps z) = bumps z := by
    simpa [E, S_bumps] using hi (bumps z)
  have hm : ‖moments.comp U‖ ≤ 2 * ‖moments‖ :=
    (moments.opNorm_comp_le U).trans (by rw [mul_comm 2]; gcongr)
  refine ⟨S.comp U, moments.comp U, ?_, ?_, ?_, ?_, hm, ?_⟩
  · intro f
    have h := hu f
    change U f + (L (S (U f)) - flat (S (U f))) = f at h
    rw [flat_S] at h
    change L (S (U f)) = f - bumps (moments (U f))
    exact eq_sub_iff_add_eq.mpr (Eq.trans (by abel) h)
  · intro f
    have h : L (S f) = f + E f - bumps (moments f) := by
      change L (S f) = f + (L (S f) - flat (S f)) - bumps (moments f)
      rw [flat_S]
      abel
    change moments (U (L (S f))) = 0
    rw [h, map_sub, hi, hz, map_sub, moments_bumps, sub_self]
  · intro z
    change moments (U (bumps z)) = z
    rw [hz, moments_bumps]
  · exact (S.opNorm_comp_le U).trans (by rw [mul_comm 2]; gcongr)
  · have h : moments.comp U - moments = -((moments.comp U).comp E) := by
      apply ContinuousLinearMap.ext
      intro f
      change moments (U f) - moments f = -moments (U (E f))
      have ha := hi f
      rw [map_add] at ha
      exact sub_eq_iff_eq_add.mpr (by rw [neg_add_eq_sub, eq_sub_iff_add_eq, ← map_add, ha])
    rw [h, norm_neg, mul_assoc (2 * ‖moments‖)]
    exact ((moments.comp U).opNorm_comp_le E).trans
      (mul_le_mul hm ((L-flat).opNorm_comp_le S) (norm_nonneg _) (by positivity))

end Gromov.Physics.Shrinking
