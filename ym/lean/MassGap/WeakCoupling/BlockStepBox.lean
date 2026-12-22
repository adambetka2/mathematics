module

public import MassGap.WeakCoupling.InvariantBox
public import MassGap.WeakCoupling.ActionAlgebra
public import MassGap.WeakCoupling.CoarseGradient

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

variable (L T) in
def corners : Finset (Site4 (2 * L) (2 * T)) := Finset.univ.image liftCorner4

lemma corners_iff (f : Fine L T → ℝ) : InvariantOff (corners L T) f ↔ Invariant f := by
  constructor
  · intro h g hg
    refine h g fun x hx => ?_
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hg y
  · intro h g hg
    exact h g fun y => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))

lemma smooth_fixed {M N : ℕ} [NeZero M] [NeZero N] (n : ℕ) (g : SU2) :
    SmoothEntries n fun _ : Config4 M N => g := fun i => by
  have h := smooth_scale (g.1 i) (smooth_polynomial n (one_mem_polynomials (L := M) (T := N) 0))
  simpa using h

lemma tot_action_smooth (n : ℕ) (β lam : ℝ) (V : Config4 L T) :
    WeakCoupling.Smooth n (tot β lam coarseStraightMap4 V) := by
  have wilson : WeakCoupling.Smooth n (wilsonAction4 (L := 2 * L) (T := 2 * T) β) := by
    unfold wilsonAction4
    refine smooth_scale β (smooth_sum _ fun x => smooth_sum _ fun p => ?_)
    exact smooth_product (smooth_product (smooth_product (smooth_link n (x, p.1))
      (smooth_link n (stepSite4 x p.1, p.2))) (smooth_inverse (smooth_link n (stepSite4 x p.2, p.1))))
      (smooth_inverse (smooth_link n (x, p.2))) 0
  have pinned : WeakCoupling.Smooth n (pin lam coarseStraightMap4 V) := by
    unfold pin
    refine smooth_scale lam (smooth_sum _ fun e => ?_)
    exact smooth_product (smooth_fixed n (V e)⁻¹) (smooth_product (smooth_link n (liftCorner4 e.1, e.2))
      (smooth_link n (stepSite4 (liftCorner4 e.1) e.2, e.2))) 0
  have h := smooth_add (smooth_scale (-1) wilson) (smooth_scale (-1) pinned)
  have e : tot β lam coarseStraightMap4 V =
      fun U => -1 * wilsonAction4 β U + -1 * pin lam coarseStraightMap4 V U := by
    funext U
    unfold tot
    ring
  rw [e]
  exact h

lemma tot_invariant (β lam : ℝ) (V : Config4 L T) : Invariant (tot β lam coarseStraightMap4 V) := by
  intro g hg U
  unfold tot pin
  rw [wilsonAction4_gauge_invariant, (coarseStraightMap4_continuous_and_gauge_covariant L T).2.2 g U hg]

def blockAction (β lam : ℝ) (V : Config4 L T) : SmoothAction (2 * L) (2 * T) :=
  actionOf (tot β lam coarseStraightMap4 V) (tot_action_smooth 4 β lam V)

theorem blockAction_S (β lam : ℝ) (V : Config4 L T) : (blockAction β lam V).S = fun U =>
    -wilsonAction4 β U - lam * ∑ c, SU2.normTrace ((V c)⁻¹ * coarseStraightMap4 U c) :=
  actionOf_S _

lemma condWilsonExpect4_eq (β lam : ℝ) (V : Config4 L T) (F : Fine L T → ℝ) :
    condWilsonExpect4 β lam coarseStraightMap4 V F =
      (∫ U, Real.exp (-(blockAction β lam V).S U) ∂configHaar4 (2 * L) (2 * T))⁻¹ *
        ∫ U, F U * Real.exp (-(blockAction β lam V).S U) ∂configHaar4 (2 * L) (2 * T) := by
  have e : ∀ U, CoarseFlux.dens β lam coarseStraightMap4 V U =
      Real.exp (-(blockAction β lam V).S U) := fun U => by
    rw [blockAction_S]
    unfold CoarseFlux.dens pin wilsonWeight4
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← cond_E β lam continuous_block]
  simp_rw [← e]
  rfl

theorem conditional_gap_of_mean_gap {β lam γ : ℝ} {V : Config4 L T}
    (gap : ∀ (F : Fine L T → ℝ) (XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ),
      (∀ e b, HasLinkLeftDeriv e b F (XF e b)) → InvariantOff (corners L T) F →
      ∫ U, (F U - (∫ W, F W * Real.exp (-(blockAction β lam V).S W) ∂configHaar4 (2 * L) (2 * T)) /
          ∫ W, Real.exp (-(blockAction β lam V).S W) ∂configHaar4 (2 * L) (2 * T)) ^ 2 *
            Real.exp (-(blockAction β lam V).S U) ∂configHaar4 (2 * L) (2 * T) ≤
        (1 / γ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-(blockAction β lam V).S U)
          ∂configHaar4 (2 * L) (2 * T)) : ConditionalGap β lam V γ := by
  intro F XF hF inv
  have h := gap F XF hF ((corners_iff F).mpr inv)
  unfold condWilsonVar4
  rw [condWilsonExpect4_eq, condWilsonExpect4_eq, condWilsonExpect4_eq]
  rw [div_eq_inv_mul] at h
  have pos : 0 ≤ (∫ U, Real.exp (-(blockAction β lam V).S U) ∂configHaar4 (2 * L) (2 * T))⁻¹ :=
    inv_nonneg.mpr (integral_nonneg fun U => (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left h pos).trans_eq ?_
  ring

theorem conditional_gap_of_boxes (β lam : ℝ) (V : Config4 L T) {ι : Type*} [Fintype ι] {κ δ s : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (w : ι → Direction (2 * L) (2 * T) → ℝ) (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1)
    (near : ι → Finset (Direction (2 * L) (2 * T)))
    (H : ι → Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Fine L T) (v : Direction (2 * L) (2 * T) → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤
        ∑ j, ∑ k, (blockAction β lam V).bend U j k * v j * v k +
          s * ∑ x ∈ (corners L T)ᶜ, ∑ c, turn U v x c ^ 2)
    (box : ∀ (a : ι) (f : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Df : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ U, (∑ j, w a j * f j U ^ 2) * Real.exp (-(blockAction β lam V).S U)
          ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ U, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j U ^ 2 + ∑ j, ∑ k, H a j k U * f j U * f k U) *
          Real.exp (-(blockAction β lam V).S U) ∂configHaar4 (2 * L) (2 * T)) :
    ConditionalGap β lam V (2 * (1 - δ) + κ) := by
  have inv : InvariantOff (corners L T) (blockAction β lam V).S := by
    rw [corners_iff]
    exact (actionOf_S (tot_action_smooth 4 β lam V)).symm ▸ tot_invariant β lam V
  exact conditional_gap_of_mean_gap fun F XF hF iF =>
    invariant_box_gap (blockAction β lam V) (corners L T) inv h0 h1 hκ w hw cover near H cH share box hF iF

theorem conditional_gap_of_frozen_boxes (β lam : ℝ) (V : Config4 L T) {ι : Type*} [Fintype ι]
    {κ δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (w : ι → Direction (2 * L) (2 * T) → ℝ) (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1)
    (free : ι → Finset (Link4 (2 * L) (2 * T))) (near : ι → Finset (Direction (2 * L) (2 * T)))
    (H : ι → Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Fine L T) (v : Direction (2 * L) (2 * T) → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤
        ∑ j, ∑ k, (blockAction β lam V).bend U j k * v j * v k +
          s * ∑ x ∈ (corners L T)ᶜ, ∑ c, turn U v x c ^ 2)
    (box : ∀ (a : ι) (U : Fine L T) (f : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Df : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ W, (∑ j, w a j * f j (mix (free a) U W) ^ 2) *
          Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ W, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j (mix (free a) U W) ^ 2 +
          ∑ j, ∑ k, H a j k (mix (free a) U W) * f j (mix (free a) U W) * f k (mix (free a) U W)) *
            Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T)) :
    ConditionalGap β lam V (2 * (1 - δ) + κ) :=
  conditional_gap_of_boxes β lam V h0 h1 hκ w hw cover near H cH share fun a f Df hf =>
    box_of_frozen (blockAction β lam V) (w a) (free a) (near a) (H a) (cH a) hf fun U => box a U f Df hf

theorem coarse_gradient_of_boxes {β : ℝ} (hβ : 0 ≤ β) (lam : ℝ) (V : Config4 L T) {ι : Type*}
    [Fintype ι] {κ δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (w : ι → Direction (2 * L) (2 * T) → ℝ) (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1)
    (near : ι → Finset (Direction (2 * L) (2 * T)))
    (H : ι → Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Fine L T) (v : Direction (2 * L) (2 * T) → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤
        ∑ j, ∑ k, (blockAction β lam V).bend U j k * v j * v k +
          s * ∑ x ∈ (corners L T)ᶜ, ∑ c, turn U v x c ^ 2)
    (box : ∀ (a : ι) (f : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Df : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ U, (∑ j, w a j * f j U ^ 2) * Real.exp (-(blockAction β lam V).S U)
          ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ U, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j U ^ 2 + ∑ j, ∑ k, H a j k U * f j U * f k U) *
          Real.exp (-(blockAction β lam V).S U) ∂configHaar4 (2 * L) (2 * T))
    {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F) :
    ∑ e, ∑ a, deriv (fun t => condWilsonExpect4 β lam coarseStraightMap4
        (Function.update V e (V e * su2ExpAxis a t)) F) 0 ^ 2 ≤
      (1 + 72 * β / (2 * (1 - δ) + κ)) ^ 2 *
        condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 :=
  coarse_gradient_le hβ hκ (conditional_gap_of_boxes β lam V h0 h1 hκ w hw cover near H cH share box)
    hF inv

theorem coarse_gradient_of_frozen_boxes {β : ℝ} (hβ : 0 ≤ β) (lam : ℝ) (V : Config4 L T) {ι : Type*}
    [Fintype ι] {κ δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (w : ι → Direction (2 * L) (2 * T) → ℝ) (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1)
    (free : ι → Finset (Link4 (2 * L) (2 * T))) (near : ι → Finset (Direction (2 * L) (2 * T)))
    (H : ι → Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Fine L T) (v : Direction (2 * L) (2 * T) → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤
        ∑ j, ∑ k, (blockAction β lam V).bend U j k * v j * v k +
          s * ∑ x ∈ (corners L T)ᶜ, ∑ c, turn U v x c ^ 2)
    (box : ∀ (a : ι) (U : Fine L T) (f : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Df : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ W, (∑ j, w a j * f j (mix (free a) U W) ^ 2) *
          Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ W, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j (mix (free a) U W) ^ 2 +
          ∑ j, ∑ k, H a j k (mix (free a) U W) * f j (mix (free a) U W) * f k (mix (free a) U W)) *
            Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T))
    {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F) :
    ∑ e, ∑ a, deriv (fun t => condWilsonExpect4 β lam coarseStraightMap4
        (Function.update V e (V e * su2ExpAxis a t)) F) 0 ^ 2 ≤
      (1 + 72 * β / (2 * (1 - δ) + κ)) ^ 2 *
        condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 :=
  coarse_gradient_le hβ hκ (conditional_gap_of_frozen_boxes β lam V h0 h1 hκ w hw cover free near H cH
    share box) hF inv

end YMMassGap.WeakCoupling
