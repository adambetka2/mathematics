module

public import Gromov.Physics.Transition.Identity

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

variable {u : Q → Sym2Tensor} {δ : ℝ}

theorem D2_smooth {w : Q} (h : ContDiffAt ℝ ∞ u w) : ContDiffAt ℝ ∞ (D2 u) w := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Q) Sym2Tensor
    (fun a => (ContinuousLinearMap.inr ℝ P (Vec 3)) (![eVec i,eVec j] a))
  have hh : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ 2 u) w := h.iteratedFDeriv_right (by simp)
  exact T.contDiff.contDiffAt.comp w hh

theorem D2_zero {p : P} {x : Vec 3} (h : ContDiffAt ℝ ∞ u (p,x))
    (hz : ∀ y, u (p,y) = 0) : D2 u (p,x) = 0 := by
  funext i j
  have he : D2 u (p,x) i j =
      iteratedFDeriv ℝ 2 (fun y => u (p,y)) x ![eVec i,eVec j] := by
    rw [fiber_at 2 h]
    rfl
  rw [he,funext hz,iteratedFDeriv_succ_const 1]
  rfl

theorem linear_D2 (hu : ∀ w ∈ region δ, ContDiffAt ℝ ∞ u w)
    (hz : ∀ t x, u ((t,0),x) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ region δ, ∀ i j, ‖D2 u w i j‖ ≤ B*w.1.2 := by
  have hc : ContinuousOn (fderiv ℝ (D2 u)) (region δ) := fun w hw =>
    ((D2_smooth (hu _ hw)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := (compact_region δ).exists_bound_of_continuousOn (f := fderiv ℝ (D2 u)) hc
  refine ⟨max B 0,le_max_right _ _,?_⟩
  rintro ⟨⟨t,r⟩,x⟩ ⟨⟨ht,hr⟩,hx⟩ i j
  let I : Set Q := (Set.Icc (-1) 1 ×ˢ Set.Icc 0 δ) ×ˢ {x}
  have hsub : I ⊆ region δ := by
    rintro ⟨p,y⟩ ⟨hp,hy⟩
    change y = x at hy
    exact ⟨hp,hy.symm ▸ hx⟩
  have hcv : Convex ℝ I :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_singleton _)
  have he : ((t,0),x) ∈ I := ⟨⟨ht, le_rfl,hr.1.trans hr.2⟩,rfl⟩
  have h := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (D2_smooth (hu _ (hsub hp))).differentiableAt (by simp))
    (fun p hp => (hB p (hsub hp)).trans (le_max_left _ 0))
    he (show ((t,r),x) ∈ I from ⟨⟨ht,hr⟩,rfl⟩)
  have hr' : 0 ≤ r := hr.1
  have hd : ‖(((t,r),x) : Q) - ((t,0),x)‖ = r := by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hr',hr']
  rw [D2_zero (hu _ (hsub he)) (hz t), sub_zero,hd] at h
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h)

theorem sobolev_rate (hu : ∀ w ∈ region δ, ContDiffAt ℝ ∞ u w)
    (hz : ∀ t x, u ((t,0),x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P), |p.1| ≤ 1 → 0 ≤ p.2 → p.2 ≤ δ →
      ∀ h : Test, Set.EqOn h.1 (fun y => u (p,y)) unitBall →
        ‖embedH02 h‖ ≤ C*p.2 ∧ ‖embedH01 h‖ ≤ C*p.2 := by
  obtain ⟨B,hb,hB⟩ := linear_D2 hu hz
  obtain ⟨A,ha,hA⟩ := l2_embed_bound
  refine ⟨5 * (3*(A*B)), by positivity, ?_⟩
  intro p ht hr hr' h he
  let v := embedH02 h
  have hd (i j : Fin 3) : ‖v.1.d2 i j‖ ≤ A * (B*p.2) := by
    apply hA (pderivCcInfB j (pderivCcInfB i h)) (B*p.2) (by positivity)
    intro x hx
    have hw : (p,x) ∈ region δ := ⟨⟨abs_le.mp ht,hr,hr'⟩,unitBall_subset_closedBallE_one hx⟩
    rw [D2_eq (hu _ hw) (he.eventuallyEq_of_mem (unitBall_isOpen.mem_nhds hx))]
    exact hB _ hw j i
  have hh : H02.homNorm v ≤ 3*(A*(B*p.2)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [H02.homNorm, H2Space.homNorm_sq]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (A*(B*p.2))^2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by gcongr; exact hd i j
      _ = _ := by simp; ring
  have h2 := (H02.norm_le_five_homNorm v).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [show 5 * (3*(A*B)) * p.2 = 5 * (3*(A*(B*p.2))) by ring]
  exact ⟨h2, (H2Space.norm_toH1_le_norm v.1).trans h2⟩

end Gromov.Physics.Transition
