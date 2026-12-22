module

public import MassGap.WeakCoupling.NoiseCancellation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

structure SmoothAction (L T : ℕ) [NeZero L] [NeZero T] where
  S : Config4 L T → ℝ
  D1 : Direction L T → Config4 L T → ℝ
  D2 : Direction L T → Direction L T → Config4 L T → ℝ
  D3 : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ
  D4 : Direction L T → Direction L T → Direction L T → Direction L T → Config4 L T → ℝ
  h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (D1 i)
  h2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)
  h3 : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (D2 j k) (D3 i j k)
  h4 : ∀ i j k l, HasLinkLeftDeriv i.1 i.2 (D3 j k l) (D4 i j k l)
  comm : ∀ i j U, D2 i j U - D2 j i U =
    if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0

namespace SmoothAction

variable (A : SmoothAction L T)

def bend (U : Config4 L T) (i j : Direction L T) : ℝ := (A.D2 j i U + A.D2 i j U) / 2

def slope (c : ℝ) (i j k : Direction L T) (U : Config4 L T) : ℝ :=
  c * ((A.D3 i k j U + A.D3 i j k U) / 2)

def spread (c : ℝ) (i j k : Direction L T) (U : Config4 L T) : ℝ :=
  c * ((A.D4 i i k j U + A.D4 i i j k U) / 2)

lemma slope_deriv (c : ℝ) (i j k : Direction L T) :
    HasLinkLeftDeriv i.1 i.2 (A.slope c i j k) (A.spread c i j k) := by
  have a := A.h4 i i k j
  have b := A.h4 i i j k
  refine ⟨continuous_const.mul ((a.1.add b.1).div_const 2),
    continuous_const.mul ((a.2.1.add b.2.1).div_const 2), fun U t => ?_⟩
  exact (((a.2.2 U t).add (b.2.2 U t)).div_const 2).const_mul c

lemma slope_symm (c : ℝ) (i j k : Direction L T) (U : Config4 L T) :
    A.slope c i j k U = A.slope c i k j U := by
  unfold slope; ring

def curvature (c : ℝ) (U : Config4 L T) (v : Direction L T → ℝ) : ℝ :=
  correctedCurvature (A.bend U) (fun i => A.D1 i U) (fun i j k => A.slope c i j k U)
    (fun i j k => A.spread c i j k U) v

end SmoothAction

structure Potential (A : SmoothAction L T) (F : Config4 L T → ℝ) (m : ℝ) where
  u : Config4 L T → ℝ
  D1 : Direction L T → Config4 L T → ℝ
  D2 : Direction L T → Direction L T → Config4 L T → ℝ
  D3 : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ
  h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i)
  h2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)
  h3 : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (D2 j k) (D3 i j k)
  comm : ∀ i j U, D2 i j U - D2 j i U =
    if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D1 (j.1, c) U else 0
  comm2 : ∀ i j k U, D3 i j k U - D3 j i k U =
    if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * D2 (j.1, c) k U else 0
  solves : ∀ U, ∑ e, ∑ a, (-D2 (e, a) (e, a) U + A.D1 (e, a) U * D1 (e, a) U) = F U - m

theorem explicit_gap (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {m ρ : ℝ} (hρ : 0 < ρ) (P : Potential A F m)
    (curved : ρ * ∫ U, (∑ e, ∑ a, P.D1 (e, a) U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, A.curvature c U (fun i => P.D1 i U) * Real.exp (-A.S U) ∂configHaar4 L T) :
    ∫ U, (F U - m) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T :=
  corrected_gap (S := A.S) (XS := fun e a => A.D1 (e, a))
    (XXS := fun e a e' b => A.D2 (e, a) (e', b))
    (fun e a => A.h1 (e, a)) (fun e a e' b => A.h2 (e', b) (e, a))
    (fun e a e' b U => by
      have h := A.comm (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (u := P.u) (Xu := fun e a => P.D1 (e, a)) (XXu := fun e a e' b => P.D2 (e, a) (e', b))
    (XXXu := fun e a e' b e'' d => P.D3 (e, a) (e', b) (e'', d))
    (fun e a => P.h1 (e, a)) (fun e a e' b => P.h2 (e', b) (e, a))
    (fun e a e' b e'' d => P.h3 (e'', d) (e', b) (e, a))
    (fun e a e' b U => by
      have h := P.comm (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (fun e a e' b e'' d U => by
      have h := P.comm2 (e'', d) (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (M := fun i j k => A.slope c i j k) (DM := fun i j k => A.spread c i j k)
    (A.slope_deriv c) (A.slope_symm c) hF hρ P.solves curved

theorem explicit_gap_of_pointwise (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {m ρ : ℝ} (hρ : 0 < ρ) (P : Potential A F m)
    (cont : Continuous fun U => A.curvature c U fun i => P.D1 i U)
    (curved : ∀ U v, ρ * ∑ i, v i ^ 2 ≤ A.curvature c U v) :
    ∫ U, (F U - m) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  refine explicit_gap A c hF hρ P ?_
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cg : Continuous fun U => ∑ e, ∑ a, P.D1 (e, a) U ^ 2 :=
    continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ => (P.h1 (e, a)).2.1.pow 2
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous (continuous_const.mul (cg.mul cw)))
    (integrable_of_continuous (cont.mul cw)) fun U => ?_
  have h := curved U fun i => P.D1 i U
  rw [Fintype.sum_prod_type (f := fun i : Direction L T => P.D1 i U ^ 2)] at h
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (-A.S U)).le
  dsimp only
  linarith

end YMMassGap.WeakCoupling
