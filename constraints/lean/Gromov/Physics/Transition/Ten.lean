module

public import Gromov.Physics.Transition.Combine

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking

theorem fixed {δ : ℝ} (hd : Healthy δ) (hw : WindowOK δ)
    (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ u v : Test, L t r (test u v) = source ρ j ∧
        tsupport u.1 ⊆ support ρ j ∧ tsupport v.1 ⊆ support ρ j ∧
        r^3*(|t|+r)*‖test u v‖ ≤ C := by
  obtain ⟨A,ha,hA⟩ := secondary hd ρ j
  obtain ⟨B,hb,hB⟩ := fixed_profile hd hw ρ j
  refine ⟨2 * max A B,by positivity,fun t r ht hr hrd => ?_⟩
  obtain ⟨a,b,he,h₁,h₂,hu⟩ := hA t r ht hr hrd
  obtain ⟨c,d,hf,h₃,h₄,hv⟩ := hB t r ht hr hrd
  have hs := (support_compact ρ j).isClosed
  refine ⟨mix t r a c,mix t r b d,?_,mix_support _ _ hs h₁ h₃, mix_support _ _ hs h₂ h₄,?_⟩
  · rw [mix_test]
    exact mix_eq hr he hf
  · rw [mix_test]
    exact mix_bound hr (ha.trans (le_max_left _ _))
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)) (hv.trans (le_max_right _ _))

theorem ten {δ : ℝ} (hd : Healthy δ) (hw : WindowOK δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
    ∃ B : Z →L[ℝ] X, (∀ z, L t r (B z) = bumps z) ∧ ∀ z, (r^3*(|t|+r)) * ‖B z‖ ≤ C * ‖z‖ := by
  have hall (i : Fin 10) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x, L t r x = bumps (Pi.single i 1) ∧ (r^3*(|t|+r)) * ‖x‖ ≤ C := by
    obtain ⟨ρ,j,he⟩ := bumps_smooth (Pi.single i 1)
    obtain ⟨C,hc,h⟩ := fixed hd hw ρ j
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
      _ ≤ (r^3*(|t|+r)) * ∑ i, ‖z i • u i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ _ := by
        rw [mul_sum,sum_mul]
        apply sum_le_sum
        intro i _
        rw [norm_smul, mul_left_comm, mul_comm (C i)]
        exact mul_le_mul (norm_le_pi_norm z i) (hb i) (by positivity) (norm_nonneg _)

end Gromov.Physics.Transition
