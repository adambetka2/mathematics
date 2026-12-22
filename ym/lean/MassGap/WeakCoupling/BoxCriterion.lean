module

public import MassGap.WeakCoupling.SpectralGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma symmetric_square (D : Direction L T → Direction L T → ℝ) (v : Direction L T → ℝ)
    (comm : ∀ i j, D i j - D j i = twist v i j) :
    ∑ i, ∑ j, ((D j i + D i j) / 2) ^ 2 = ∑ i, ∑ j, D i j ^ 2 - 2 * ∑ i, v i ^ 2 := by
  have flip : ∑ i, ∑ j, D i j ^ 2 = ∑ i, ∑ j, D j i ^ 2 := Finset.sum_comm
  have double : 2 * ∑ i, ∑ j, D i j ^ 2 = 2 * (∑ i, ∑ j, ((D j i + D i j) / 2) ^ 2 +
      ∑ i, ∑ j, (twist v i j / 2) ^ 2) := by
    calc _ = ∑ i, ∑ j, D i j ^ 2 + ∑ i, ∑ j, D j i ^ 2 := by rw [← flip]; ring
      _ = _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← comm i j]; ring
  rw [twist_square] at double
  linarith

lemma pull_zero (v : Direction L T → ℝ) (i j : Direction L T) :
    pull (fun _ _ _ => 0) v i j = 0 := by unfold pull; simp

theorem second_order_identity (A : SmoothAction L T) {F : Config4 L T → ℝ} {m : ℝ}
    (P : Potential A F m) :
    ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
        Real.exp (-A.S U) ∂configHaar4 L T =
      ∫ U, (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) *
        Real.exp (-A.S U) ∂configHaar4 L T := by
  have ident := noise_cancelled_identity (S := A.S) (XS := fun e a => A.D1 (e, a))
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
    (M := fun i j k => A.slope 0 i j k) (DM := fun i j k => A.spread 0 i j k)
    (A.slope_deriv 0) (A.slope_symm 0)
  rw [ident]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  congr 1
  have h := symmetric_square (fun i j => P.D2 i j U) (fun i => P.D1 i U) fun i j => by
    have h := P.comm i j U
    rw [h]
    unfold twist
    by_cases e : i.1 = j.1
    · simp [e]
    · simp [e]
  have e0 : (fun i j k => A.slope 0 i j k U) = fun _ _ _ => (0 : ℝ) := by
    funext i j k; unfold SmoothAction.slope; ring
  have e1 : (fun i j k => A.spread 0 i j k U) = fun _ _ _ => (0 : ℝ) := by
    funext i j k; unfold SmoothAction.spread; ring
  change correctedCurvature (A.bend U) (fun i => A.D1 i U) (fun i j k => A.slope 0 i j k U)
      (fun i j k => A.spread 0 i j k U) (fun i => P.D1 i U) +
    ∑ i, ∑ j, ((P.D2 j i U + P.D2 i j U) / 2 +
      (pull (fun i j k => A.slope 0 i j k U) (fun i => P.D1 i U) i j +
        pull (fun i j k => A.slope 0 i j k U) (fun i => P.D1 i U) j i) / 2) ^ 2 = _
  rw [e0, e1]
  simp only [correctedCurvature, pull_zero, mul_zero, sub_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [h]
  ring

theorem box_gap (A : SmoothAction L T) {ι : Type*} [Fintype ι] {κ δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hκ : 0 < 2 * (1 - δ) + κ) (w : ι → Direction L T → ℝ) (hw : ∀ a j, 0 ≤ w a j)
    (cover : ∀ j, ∑ a, w a j = 1) (near : ι → Finset (Direction L T))
    (H : ι → Direction L T → Direction L T → Config4 L T → ℝ) (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤ ∑ j, ∑ k, A.bend U j k * v j * v k)
    (box : ∀ (a : ι) (f : Direction L T → Config4 L T → ℝ)
      (Df : Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ U, (∑ j, w a j * f j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
        ∫ U, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j U ^ 2 + ∑ j, ∑ k, H a j k U * f j U * f k U) *
          Real.exp (-A.S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / (2 * (1 - δ) + κ)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U)
        ∂configHaar4 L T := by
  refine gap_of_potential_energy A hκ (fun G P => ?_) hF
  rw [second_order_identity A P]
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cv : ∀ i, Continuous (P.D1 i) := fun i => (P.h1 i).2.1
  have cD : ∀ i j, Continuous (P.D2 i j) := fun i j => (P.h2 i j).2.1
  have flat : ∀ U, ∑ e, ∑ a, P.D1 (e, a) U ^ 2 = ∑ i, P.D1 i U ^ 2 := fun U =>
    (Fintype.sum_prod_type (f := fun i : Direction L T => P.D1 i U ^ 2)).symm
  simp_rw [flat]
  have c1 : Continuous fun U => ∑ i, P.D1 i U ^ 2 := continuous_finsetSum _ fun i _ => (cv i).pow 2
  have cl : ∀ a, Continuous fun U => ∑ j, w a j * P.D1 j U ^ 2 := fun a =>
    continuous_finsetSum _ fun j _ => continuous_const.mul ((cv j).pow 2)
  have cr : ∀ a, Continuous fun U => δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U := fun a =>
    (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => (cD i j).pow 2))).add
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        ((cH a j k).mul (cv j)).mul (cv k))
  have cb : Continuous fun U => ∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((A.h2 j i).2.1.add (A.h2 i j).2.1).div_const 2).mul (cv i)).mul (cv j)
  have cd : Continuous fun U => ∑ i, ∑ j, P.D2 i j U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (cD i j).pow 2
  have each : ∀ a, κ * ∫ U, (∑ j, w a j * P.D1 j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U) ∂configHaar4 L T :=
    fun a => box a P.D1 P.D2 P.h2
  have total := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset ι)) => each a
  rw [← Finset.mul_sum, ← integral_sum_continuous (fun a U => (∑ j, w a j * P.D1 j U ^ 2) *
      Real.exp (-A.S U)) fun a => (cl a).mul cw,
    ← integral_sum_continuous (fun a U => (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U)) fun a => (cr a).mul cw] at total
  have left : ∀ U, ∑ a, (∑ j, w a j * P.D1 j U ^ 2) * Real.exp (-A.S U) =
      (∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U) := fun U => by
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, cover j, one_mul]
  simp_rw [left] at total
  have point : ∀ U, 2 * (1 - δ) * ((∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U)) +
      ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U) ≤
      (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) *
        Real.exp (-A.S U) := by
    intro U
    have s1 := share U fun i => P.D1 i U
    have s2 := symmetric_square (fun i j => P.D2 i j U) (fun i => P.D1 i U) fun i j => by
      have h := P.comm i j U
      rw [h]
      unfold twist
      by_cases e : i.1 = j.1
      · simp [e]
      · simp [e]
    have s3 : 0 ≤ ∑ i, ∑ j, ((P.D2 j i U + P.D2 i j U) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have s4 : ∑ a, ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 ≤ ∑ i, ∑ j, P.D2 i j U ^ 2 := by
      calc _ ≤ ∑ a, ∑ j, w a j * ∑ i, P.D2 i j U ^ 2 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (hw a j)
        _ = ∑ j, ∑ i, P.D2 i j U ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, cover j, one_mul]
        _ = _ := Finset.sum_comm
    have s5 : 2 * (1 - δ) * ∑ i, P.D1 i U ^ 2 ≤ (1 - δ) * ∑ i, ∑ j, P.D2 i j U ^ 2 := by
      nlinarith
    have s6 := mul_le_mul_of_nonneg_left s4 h0
    rw [← Finset.sum_mul, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have i1 : Integrable (fun U => 2 * (1 - δ) * ((∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U)))
      (configHaar4 L T) := integrable_of_continuous (continuous_const.mul (c1.mul cw))
  have i2 : Integrable (fun U => ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous (continuous_finsetSum _ fun a _ => (cr a).mul cw)
  have final := integral_mono (i1.add i2) (integrable_of_continuous ((cb.add cd).mul cw)) point
  have split : ∫ U, (2 * (1 - δ) * ((∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U)) +
      ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U)) ∂configHaar4 L T =
      2 * (1 - δ) * ∫ U, (∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T +
      ∫ U, ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U) ∂configHaar4 L T := by
    rw [integral_add i1 i2, integral_const_mul]
  have joined : (2 * (1 - δ) + κ) * ∫ U, (∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (2 * (1 - δ) * ((∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U)) +
      ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U)) ∂configHaar4 L T := by
    rw [split, add_mul]; linarith
  exact joined.trans final

def mix (E : Finset (Link4 L T)) (U W : Config4 L T) : Config4 L T :=
  fun e => if e ∈ E then W e else U e

lemma continuous_mix (E : Finset (Link4 L T)) :
    Continuous fun p : Config4 L T × Config4 L T => mix E p.1 p.2 := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ E
  · have : (fun p : Config4 L T × Config4 L T => mix E p.1 p.2 e) = fun p => p.2 e :=
      funext fun p => ite_eq_left h
    rw [this]
    exact (continuous_apply e).comp continuous_snd
  · have : (fun p : Config4 L T × Config4 L T => mix E p.1 p.2 e) = fun p => p.1 e :=
      funext fun p => ite_eq_right h
    rw [this]
    exact (continuous_apply e).comp continuous_fst

lemma mix_preserves (E : Finset (Link4 L T)) :
    MeasurePreserving (fun p : Config4 L T × Config4 L T => mix E p.1 p.2)
      ((configHaar4 L T).prod (configHaar4 L T)) (configHaar4 L T) := by
  refine ⟨(continuous_mix E).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_mix E).measurable (MeasurableSet.univ_pi hs)]
  have pre : (fun p : Config4 L T × Config4 L T => mix E p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun e => if e ∈ E then Set.univ else s e) ×ˢ
        (Set.univ.pi fun e => if e ∈ E then s e else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> have q := h e <;> unfold mix at q <;>
        by_cases c : e ∈ E <;> simp_all
    · rintro ⟨h1, h2⟩ e
      have q1 := h1 e
      have q2 := h2 e
      unfold mix
      by_cases c : e ∈ E <;> simp_all
  rw [pre, Measure.prod_prod]
  unfold configHaar4 piHaar
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases c : e ∈ E <;> simp [c]

lemma integrable_mix (E : Finset (Link4 L T)) {g : Config4 L T → ℝ} (hg : Continuous g) :
    Integrable (fun p : Config4 L T × Config4 L T => g (mix E p.1 p.2))
      ((configHaar4 L T).prod (configHaar4 L T)) :=
  (hg.comp (continuous_mix E)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_mix (E : Finset (Link4 L T)) {g : Config4 L T → ℝ} (hg : Continuous g) :
    ∫ U, ∫ W, g (mix E U W) ∂configHaar4 L T ∂configHaar4 L T = ∫ U, g U ∂configHaar4 L T := by
  calc _ = ∫ p : Config4 L T × Config4 L T, g (mix E p.1 p.2)
        ∂((configHaar4 L T).prod (configHaar4 L T)) := (integral_prod _ (integrable_mix E hg)).symm
    _ = ∫ U, g U ∂(((configHaar4 L T).prod (configHaar4 L T)).map
        fun p : Config4 L T × Config4 L T => mix E p.1 p.2) :=
        (integral_map (continuous_mix E).measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [(mix_preserves E).map_eq]

theorem frozen_box_gap (A : SmoothAction L T) {ι : Type*} [Fintype ι] {κ δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ) (w : ι → Direction L T → ℝ)
    (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1) (free : ι → Finset (Link4 L T))
    (near : ι → Finset (Direction L T))
    (H : ι → Direction L T → Direction L T → Config4 L T → ℝ) (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤ ∑ j, ∑ k, A.bend U j k * v j * v k)
    (box : ∀ (a : ι) (U : Config4 L T) (f : Direction L T → Config4 L T → ℝ)
      (Df : Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ W, (∑ j, w a j * f j (mix (free a) U W) ^ 2) * Real.exp (-A.S (mix (free a) U W))
          ∂configHaar4 L T ≤
        ∫ W, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j (mix (free a) U W) ^ 2 +
          ∑ j, ∑ k, H a j k (mix (free a) U W) * f j (mix (free a) U W) * f k (mix (free a) U W)) *
            Real.exp (-A.S (mix (free a) U W)) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / (2 * (1 - δ) + κ)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U)
        ∂configHaar4 L T := by
  refine box_gap A h0 h1 hκ w hw cover near H cH share (fun a f Df hf => ?_) hF
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cf : ∀ j, Continuous (f j) := fun j => (hf (default, 0) j).1
  have cD : ∀ i j, Continuous (Df i j) := fun i j => (hf i j).2.1
  have cl : Continuous fun U => (∑ j, w a j * f j U ^ 2) * Real.exp (-A.S U) :=
    (continuous_finsetSum _ fun j _ => continuous_const.mul ((cf j).pow 2)).mul cw
  have cr : Continuous fun U => (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * f j U * f k U) * Real.exp (-A.S U) :=
    ((continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => (cD i j).pow 2))).add
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        ((cH a j k).mul (cf j)).mul (cf k))).mul cw
  rw [← integral_mix (free a) cl, ← integral_mix (free a) cr, ← integral_const_mul]
  exact integral_mono ((integrable_mix (free a) cl).integral_prod_left.const_mul κ)
    (integrable_mix (free a) cr).integral_prod_left fun U => box a U f Df hf

end YMMassGap.WeakCoupling
