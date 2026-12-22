module

public import MassGap.WeakCoupling.LinkFlux

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def ConditionalGap (β lam : ℝ) (V : Config4 L T) (γ : ℝ) : Prop :=
  ∀ (f : Fine L T → ℝ) (Xf : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ),
    (∀ e b, HasLinkLeftDeriv e b f (Xf e b)) → Invariant f →
      condWilsonVar4 β lam coarseStraightMap4 V f ≤
        (1 / γ) * condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, Xf e b U ^ 2

lemma continuous_block : Continuous (coarseStraightMap4 (L := L) (T := T)) :=
  (coarseStraightMap4_continuous_and_gauge_covariant L T).1

lemma PosExp_mono {X : Type*} [TopologicalSpace X] (P : PosExp X) {F G : X → ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, F x ≤ G x) : P.E F ≤ P.E G := by
  have := P.nonneg (F := fun x => G x - F x) fun x => sub_nonneg.mpr (h x)
  rw [P.sub hG hF] at this; linarith

lemma residual_variance_le {β lam γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) {V : Config4 L T}
    (gap : ConditionalGap β lam V γ) (ξ : Link4 L T → Fin 3 → ℝ) :
    condWilsonVar4 β lam coarseStraightMap4 V (residual β ξ) ≤
      (72 * β) ^ 2 / γ * ∑ c, ∑ a, ξ c a ^ 2 := by
  have h1 := gap (residual β ξ) (residualDeriv β ξ) (residual_hasDeriv β ξ) (residual_invariant β ξ)
  have c1 : Continuous fun U : Fine L T => ∑ e, ∑ b, residualDeriv β ξ e b U ^ 2 :=
    continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun b _ =>
      ((residual_hasDeriv β ξ e b).2.1).pow 2
  have h2 : condWilsonExpect4 β lam coarseStraightMap4 V
      (fun U => ∑ e, ∑ b, residualDeriv β ξ e b U ^ 2) ≤ (72 * β) ^ 2 * ∑ c, ∑ a, ξ c a ^ 2 := by
    rw [← cond_E β lam continuous_block]
    refine (PosExp_mono _ c1 continuous_const fun U => residual_gradient_le hβ ξ U).trans_eq ?_
    exact cond_one β lam continuous_block V _
  calc _ ≤ _ := h1
    _ ≤ (1 / γ) * ((72 * β) ^ 2 * ∑ c, ∑ a, ξ c a ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem direction_le {β lam γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) {V : Config4 L T}
    (gap : ConditionalGap β lam V γ) {F : Fine L T → ℝ}
    {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F)
    (ξ : Link4 L T → Fin 3 → ℝ) :
    deriv (fun s => condWilsonExpect4 β lam coarseStraightMap4 (move V ξ s) F) 0 ^ 2 ≤
      (1 + 72 * β / γ) ^ 2 * (∑ c, ∑ a, ξ c a ^ 2) *
        condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  obtain ⟨XS, hS⟩ := tot_smooth β lam V
  set P := cond β lam continuous_block V with hP
  have cF := (hF (0, 0) 0).1
  have cR : Continuous (residual (L := L) (T := T) β ξ) := (residual_hasDeriv β ξ (0, 0) 0).1
  set a := P.E F
  set r := P.E (residual β ξ)
  set s := ∑ c, ∑ a, ξ c a ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have one : ∀ c : ℝ, P.E (fun _ => c) = c := cond_one β lam continuous_block V
  have cf : Continuous fun U => F U - a := cF.sub continuous_const
  have split := cond_split continuous_block V hS hF (flux_hasDeriv ξ) ξ a
  simp_rw [source_sub_wdiv hS] at split
  have centre : P.E (fun U => (F U - a) * residual β ξ U) =
      P.E fun U => (F U - a) * (residual β ξ U - r) := by
    have e1 : (fun U => (F U - a) * (residual β ξ U - r)) = fun U =>
        (F U - a) * residual β ξ U - r * (F U - a) := funext fun _ => by ring
    rw [e1, P.sub (cmul cf cR) (csmul r cf), P.smul, P.sub cF continuous_const, one]
    simp [a]
  rw [← hP, centre] at split
  have g1 := gap F XF hF inv
  unfold condWilsonVar4 at g1
  simp_rw [← cond_E β lam continuous_block, ← Fintype.sum_prod_type'
    (f := fun e b => XF e b _ ^ 2)] at g1
  have main := P.flux hγ cf (cR.sub continuous_const)
    (fun i : Link4 (2 * L) (2 * T) × Fin 3 => (hF i.1 i.2).2.1)
    (fun i => (flux_hasDeriv ξ i.1 i.2).1) split g1
  rw [(cond_deriv β lam continuous_block V ξ cF).deriv]
  have energy : P.E (fun U => ∑ i : Link4 (2 * L) (2 * T) × Fin 3, flux ξ i.1 i.2 U ^ 2) = s := by
    have e1 : (fun U : Fine L T => ∑ i : Link4 (2 * L) (2 * T) × Fin 3, flux ξ i.1 i.2 U ^ 2) =
        fun _ => s := funext fun U => by
      rw [Fintype.sum_prod_type (fun i : Link4 (2 * L) (2 * T) × Fin 3 => flux ξ i.1 i.2 U ^ 2)]
      exact flux_energy ξ U
    rw [e1, one]
  have var : P.E (fun U => (residual β ξ U - r) ^ 2) / γ ≤ (72 * β / γ) ^ 2 * s := by
    have h := residual_variance_le hβ hγ gap ξ
    unfold condWilsonVar4 at h
    simp_rw [← cond_E β lam continuous_block] at h
    calc _ ≤ ((72 * β) ^ 2 / γ * s) / γ := div_le_div_of_nonneg_right h hγ.le
      _ = _ := by field_simp
  have root : √(P.E fun U => ∑ i : Link4 (2 * L) (2 * T) × Fin 3, flux ξ i.1 i.2 U ^ 2) +
      √(P.E (fun U => (residual β ξ U - r) ^ 2) / γ) ≤ (1 + 72 * β / γ) * √s := by
    have h := Real.sqrt_le_sqrt var
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
    rw [energy]; linarith
  have e3 : condWilsonExpect4 β lam coarseStraightMap4 V (fun U => ∑ e, ∑ b, XF e b U ^ 2) =
      P.E fun U => ∑ i : Link4 (2 * L) (2 * T) × Fin 3, XF i.1 i.2 U ^ 2 := by
    rw [hP, cond_E]
    exact congrArg _ (funext fun U =>
      (Fintype.sum_prod_type (fun i : Link4 (2 * L) (2 * T) × Fin 3 => XF i.1 i.2 U ^ 2)).symm)
  rw [e3]
  refine main.trans (mul_le_mul_of_nonneg_right ?_
    (P.nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc _ ≤ ((1 + 72 * β / γ) * √s) ^ 2 := pow_le_pow_left₀ (by positivity) root 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hs]

theorem coarse_gradient_le {β lam γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) {V : Config4 L T}
    (gap : ConditionalGap β lam V γ) {F : Fine L T → ℝ}
    {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F) :
    ∑ e, ∑ a, deriv (fun s => condWilsonExpect4 β lam coarseStraightMap4
        (Function.update V e (V e * su2ExpAxis a s)) F) 0 ^ 2 ≤
      (1 + 72 * β / γ) ^ 2 *
        condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  have hB := continuous_block (L := L) (T := T)
  have cF := (hF (0, 0) 0).1
  set D := condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2
  have hD : 0 ≤ D := by
    simp only [D, ← cond_E β lam hB]
    exact (cond β lam hB V).nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ξ : Link4 L T → Fin 3 → ℝ := fun e a => deriv (fun s => condWilsonExpect4 β lam
    coarseStraightMap4 (Function.update V e (V e * su2ExpAxis a s)) F) 0
  change ∑ e, ∑ a, ξ e a ^ 2 ≤ _
  set s := ∑ e, ∑ a, ξ e a ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b := direction_le hβ hγ gap hF inv ξ
  have key : deriv (fun s => condWilsonExpect4 β lam coarseStraightMap4 (move V ξ s) F) 0 = s := by
    rw [(cond_deriv β lam hB V ξ cF).deriv]
    set c := (cond β lam hB V).E F
    have cg : ∀ i : Link4 L T × Fin 3, Continuous fun U =>
        ξ i.1 i.2 * ((F U - c) * (lam * su2Im ((V i.1)⁻¹ * coarseStraightMap4 U i.1) i.2)) :=
      fun i => continuous_const.mul ((cF.sub continuous_const).mul (continuous_const.mul
        ((continuous_su2Im i.2).comp (continuous_const.mul ((continuous_apply i.1).comp hB)))))
    have e1 : (fun U => (F U - c) * source lam coarseStraightMap4 V ξ U) = fun U =>
        ∑ i : Link4 L T × Fin 3,
          ξ i.1 i.2 * ((F U - c) * (lam * su2Im ((V i.1)⁻¹ * coarseStraightMap4 U i.1) i.2)) := by
      funext U
      unfold source
      refine Eq.trans ?_ (Fintype.sum_prod_type (fun i : Link4 L T × Fin 3 =>
        ξ i.1 i.2 * ((F U - c) * (lam * su2Im ((V i.1)⁻¹ * coarseStraightMap4 U i.1) i.2)))).symm
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, (cond β lam hB V).sum _ cg]
    refine (Fintype.sum_prod_type _).trans ?_
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    rw [(cond β lam hB V).smul, ← single_deriv hB V cF e a, sq]
  rw [key] at b
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc s * s = s ^ 2 := by ring
      _ ≤ _ := b
      _ = _ := by ring

end YMMassGap.WeakCoupling
