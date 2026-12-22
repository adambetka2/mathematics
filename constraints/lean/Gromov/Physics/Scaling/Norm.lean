module

public import Gromov.Physics.Scaling.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

open Gromov.Physics.Shrinking

def D2 (u : Q → Sym2Tensor) (w : Q) (i j : Fin 3) : Sym2Tensor :=
  iteratedFDeriv ℝ 2 u w (fun a => (ContinuousLinearMap.inr ℝ P (Vec 3)) (![eVec i, eVec j] a))

theorem bound_D2 {δ : ℝ} {u : Q → Sym2Tensor} (hu : ∀ w ∈ region δ, ContDiffAt ℝ ∞ u w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ region δ, ∀ i j, ‖D2 u w i j‖ ≤ B := by
  have hc : ContinuousOn (D2 u) (region δ) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Q) Sym2Tensor
      (fun a => (ContinuousLinearMap.inr ℝ P (Vec 3)) (![eVec i,eVec j] a))
    have hh : ContinuousOn (iteratedFDeriv ℝ 2 u) (region δ) :=
      fun w hw => ((hu w hw).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    exact T.continuous.comp_continuousOn hh
  obtain ⟨B,h⟩ := (compact_region δ).exists_bound_of_continuousOn (f := D2 u) hc
  refine ⟨max B 0,le_max_right _ _,fun w hw i j => ?_⟩
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans ((h w hw).trans (le_max_left _ _)))

theorem D2_eq {p : P} {x : Vec 3} {u : Q → Sym2Tensor} (hu : ContDiffAt ℝ ∞ u (p,x))
    {h : Test} (hh : h.1 =ᶠ[nhds x] fun y => u (p,y)) (i j : Fin 3) :
    (pderivCcInfB i (pderivCcInfB j h)).1 x = D2 u (p,x) i j := by
  change pderiv i (pderiv j h.1) x = _
  rw [← jetVal2_jet 2 le_rfl _ _ (CcInfB.contDiff h).contDiffAt]
  change iteratedFDeriv ℝ 2 h.1 x ![eVec i,eVec j] = _
  rw [(hh.iteratedFDeriv ℝ 2).eq_of_nhds, fiber_at 2 hu]
  rfl

theorem l2_embed_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : Test) (C : ℝ), 0 ≤ C →
    (∀ x ∈ unitBall, ‖h.1 x‖ ≤ C) → ‖embedL2R3 h‖ ≤ A*C := by
  let : IsFiniteMeasure Shrinking.μB :=
    ⟨by simpa [Shrinking.μB] using unitBall_volume_lt_top⟩
  refine ⟨(measureUnivNNReal Shrinking.μB : ℝ) ^ ((2 : ENNReal).toReal⁻¹), by positivity, ?_⟩
  intro h C hc hh
  rw [← zeroExt_embedL2B, LinearIsometry.norm_map]
  apply Lp.norm_le_of_ae_bound hc
  filter_upwards [embedL2B_coeFn h, ae_restrict_mem unitBall_measurableSet] with x he hx
  rw [he]
  exact hh x hx

theorem sobolev {δ : ℝ} {u : Q → Sym2Tensor} (hu : ∀ w ∈ region δ, ContDiffAt ℝ ∞ u w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P), |p.1| ≤ 1 → 0 ≤ p.2 → p.2 ≤ δ →
      ∀ h : Test, Set.EqOn h.1 (fun y => u (p,y)) unitBall →
        ‖embedH02 h‖ ≤ C ∧ ‖embedH01 h‖ ≤ C := by
  obtain ⟨B,hb,hB⟩ := bound_D2 hu
  obtain ⟨A,ha,hA⟩ := l2_embed_bound
  refine ⟨5 * (3*(A*B)), by positivity, ?_⟩
  intro p ht hr hr' h he
  let v := embedH02 h
  have hd (i j : Fin 3) : ‖v.1.d2 i j‖ ≤ A * B := by
    apply hA (pderivCcInfB j (pderivCcInfB i h)) B hb
    intro x hx
    have hw : (p,x) ∈ region δ := ⟨⟨abs_le.mp ht,hr,hr'⟩,unitBall_subset_closedBallE_one hx⟩
    rw [D2_eq (hu _ hw) (he.eventuallyEq_of_mem (unitBall_isOpen.mem_nhds hx))]
    exact hB _ hw j i
  have hh : H02.homNorm v ≤ 3*(A*B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [H02.homNorm, H2Space.homNorm_sq]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (A*B)^2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by gcongr; exact hd i j
      _ = _ := by simp; ring
  have h2 := (H02.norm_le_five_homNorm v).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  exact ⟨h2, (H2Space.norm_toH1_le_norm v.1).trans h2⟩

end Gromov.Physics.Scaling
