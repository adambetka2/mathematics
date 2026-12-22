module

public import Gromov.Physics.Scaling.Profiles

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

open Gromov.Physics.Shrinking

theorem bumps_smooth (z : Z) : ∃ ρ j, source ρ j = bumps z := by
  refine ⟨∑ i : Fin 4, z (i.castAdd 6) • dualBumpHCcInf i,
    ∑ i : Fin 6, z (i.natAdd 4) • dualBumpMCcInf i, ?_⟩
  apply Prod.ext
  · rw [bumps_left]
    simp [source, map_sum, dualBumpHL2]
  · rw [bumps_right]
    simp [source, map_sum, dualBumpML2]

theorem projected_identity (z : Z) : ∑ i : Fin 10, z i • bumps (Pi.single i 1) = bumps z := by
  simp only [← map_smul, ← map_sum]
  apply congrArg bumps
  funext j
  simp [Pi.single_apply]

theorem ten_modes {δ : ℝ} (hd : Healthy δ) (hw : WindowOK δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
    ∃ B : Z →L[ℝ] X, (∀ z, L t r (B z) = bumps z) ∧ ∀ z, r^4 * ‖B z‖ ≤ C * ‖z‖ := by
  have hall (i : Fin 10) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x, L t r x = bumps (Pi.single i 1) ∧ r^4 * ‖x‖ ≤ C := by
    obtain ⟨ρ,j,he⟩ := bumps_smooth (Pi.single i 1)
    obtain ⟨C,hc,h⟩ := fixed_profile hd hw ρ j
    refine ⟨C,hc,fun t r ht hr hrd => ?_⟩
    obtain ⟨u,v,hh,-,-,hb⟩ := h t r ht hr hrd
    exact ⟨_,hh.trans he,hb⟩
  choose C hc h using hall
  refine ⟨∑ i, C i, sum_nonneg (fun i _ => hc i),fun t r ht hr hrd => ?_⟩
  choose u hu hb using (fun i => h i t r ht hr hrd)
  let B : Z →L[ℝ] X := ∑ i : Fin 10, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 10 => ℝ) i).smulRight (u i)
  have he (z : Z) : B z = ∑ i, z i • u i := by simp [B]
  refine ⟨B,fun z => ?_,fun z => ?_⟩
  · rw [he,map_sum]
    simp only [map_smul,hu,projected_identity]
  · rw [he]
    calc
      _ ≤ r^4 * ∑ i, ‖z i • u i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ _ := by
        rw [mul_sum,sum_mul]
        apply sum_le_sum
        intro i _
        rw [norm_smul, mul_left_comm, mul_comm (C i)]
        exact mul_le_mul (norm_le_pi_norm z i) (hb i) (by positivity) (norm_nonneg _)

end Gromov.Physics.Scaling
