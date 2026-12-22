module

public import MassGap.WeakCoupling.WindowCut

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

def turnEntry (x : Site4 L T) (c : Fin 3) (i : Direction L T) (U : Config4 L T) : ℝ :=
  (if i.1.1 = x then turned (U i.1)⁻¹ c i.2 else 0) -
    if stepSite4 i.1.1 i.1.2 = x then (Pi.single c 1 : Fin 3 → ℝ) i.2 else 0

lemma continuous_turnEntry (x : Site4 L T) (c : Fin 3) (i : Direction L T) :
    Continuous (turnEntry x c i) := by
  unfold turnEntry
  refine Continuous.sub ?_ continuous_const
  split_ifs
  · exact (continuous_turned c i.2).comp (continuous_apply i.1).inv
  · exact continuous_const

def gaugedEntry (A : SmoothAction L T) (C : Finset (Site4 L T)) (s : ℝ) (j k : Direction L T)
    (U : Config4 L T) : ℝ :=
  A.bend U j k + s * ∑ x ∈ Cᶜ, ∑ c, turnEntry x c j U * turnEntry x c k U

lemma continuous_gaugedEntry (A : SmoothAction L T) (C : Finset (Site4 L T)) (s : ℝ)
    (j k : Direction L T) : Continuous (gaugedEntry A C s j k) :=
  (A.continuous_bend j k).add (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun c _ => (continuous_turnEntry x c j).mul (continuous_turnEntry x c k)))

lemma gaugedStiffness_eq (A : SmoothAction L T) (C : Finset (Site4 L T)) (s : ℝ) (U : Config4 L T)
    (v : Direction L T → ℝ) :
    gaugedStiffness A C s U v = ∑ j, ∑ k, gaugedEntry A C s j k U * v j * v k := by
  have square : ∀ x c, turn U v x c ^ 2 =
      ∑ j, ∑ k, turnEntry x c j U * turnEntry x c k U * v j * v k := fun x c => by
    rw [← turn_eq_sum U v x c, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by unfold turnEntry; ring
  have inner : ∀ j k, gaugedEntry A C s j k U * v j * v k = A.bend U j k * v j * v k +
      s * ∑ x ∈ Cᶜ, ∑ c, turnEntry x c j U * turnEntry x c k U * v j * v k := fun j k => by
    unfold gaugedEntry
    rw [add_mul, add_mul, mul_assoc s, mul_assoc s]
    congr 2
    simp_rw [Finset.sum_mul]
  unfold gaugedStiffness SmoothAction.stiffness
  simp_rw [inner, Finset.sum_add_distrib, square]
  congr 1
  simp_rw [Finset.mul_sum]
  calc _ = ∑ x ∈ Cᶜ, ∑ j, ∑ c, ∑ k, s * (turnEntry x c j U * turnEntry x c k U * v j * v k) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x ∈ Cᶜ, ∑ k, ∑ c, s * (turnEntry x c j U * turnEntry x c k U * v j * v k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

def softEntry (A : SmoothAction L T) (C : Finset (Site4 L T)) (s p : ℝ) (χ : Link4 L T → ℝ)
    (j k : Direction L T) (U : Config4 L T) : ℝ :=
  χ j.1 * χ k.1 * gaugedEntry A C s j k U - if j = k then p * χ j.1 ^ 2 else 0

lemma continuous_softEntry (A : SmoothAction L T) (C : Finset (Site4 L T)) (s p : ℝ)
    (χ : Link4 L T → ℝ) (j k : Direction L T) : Continuous (softEntry A C s p χ j k) :=
  (continuous_const.mul (continuous_gaugedEntry A C s j k)).sub continuous_const

lemma softEntry_form (A : SmoothAction L T) (C : Finset (Site4 L T)) (s p : ℝ) (χ : Link4 L T → ℝ)
    (U : Config4 L T) (v : Direction L T → ℝ) :
    ∑ j, ∑ k, softEntry A C s p χ j k U * v j * v k =
      gaugedStiffness A C s U (fun j => χ j.1 * v j) - p * ∑ j, (χ j.1 * v j) ^ 2 := by
  have inner : ∀ j k, softEntry A C s p χ j k U * v j * v k =
      gaugedEntry A C s j k U * (χ j.1 * v j) * (χ k.1 * v k) -
        if j = k then p * (χ j.1 * v j) ^ 2 else 0 := fun j k => by
    unfold softEntry
    split_ifs with h
    · subst h
      ring
    · ring
  rw [gaugedStiffness_eq]
  simp_rw [inner, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]

theorem conditional_gap_of_soft_boxes {β lam s p κ δ : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (V : Config4 L T)
    {ι : Type*} [Fintype ι] (χ : ι → Link4 (2 * L) (2 * T) → ℝ) (one : ∀ e, ∑ a, χ a e ^ 2 = 1)
    (paired : ∀ a (c : Link4 L T), χ a (liftCorner4 c.1, c.2) = χ a (far c))
    (row : ∀ e, ∑ e', (β * touch e e' + s * meet (corners L T) e e') * (1 - windowOverlap χ e e') ≤ p)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (free : ι → Finset (Link4 (2 * L) (2 * T))) (near : ι → Finset (Direction (2 * L) (2 * T)))
    (box : ∀ (a : ι) (U : Fine L T) (g : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Dg : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (g j) (Dg i j)) →
      (∀ j, χ a j.1 = 0 → ∀ W, g j W = 0) →
      (κ + p) * ∫ W, (∑ j, g j (mix (free a) U W) ^ 2) *
          Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ W, (δ * ∑ j, ∑ i ∈ near a, Dg i j (mix (free a) U W) ^ 2 +
          gaugedStiffness (blockAction β lam V) (corners L T) s (mix (free a) U W)
            fun j => g j (mix (free a) U W)) *
              Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T)) :
    ConditionalGap β lam V (2 * (1 - δ) + κ) := by
  refine conditional_gap_of_frozen_boxes β lam V (s := s) h0 h1 hκ (fun a j => χ a j.1 ^ 2)
    (fun _ _ => sq_nonneg _) (fun j => one j.1) free near
    (fun a => softEntry (blockAction β lam V) (corners L T) s p (χ a))
    (fun a => continuous_softEntry _ _ _ _ _) (fun U v => ?_) fun a U f Df hf => ?_
  · simp_rw [softEntry_form]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have cut := window_cut (lam := lam) hβ hs V one paired row U v
    have total : ∑ a, ∑ j : Direction (2 * L) (2 * T), (χ a j.1 * v j) ^ 2 = ∑ j, v j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_pow]
      rw [← Finset.sum_mul, one, one_mul]
    rw [total]
    change _ ≤ gaugedStiffness (blockAction β lam V) (corners L T) s U v
    linarith
  · have h := box a U (fun j W => χ a j.1 * f j W) (fun i j W => χ a j.1 * Df i j W)
      (fun i j => link_scale _ (hf i j)) fun j z W => by rw [z, zero_mul]
    obtain ⟨M, hM⟩ : ∃ M : Fine L T → Fine L T, M = fun W => mix (free a) U W := ⟨_, rfl⟩
    have cM : Continuous M := by
      rw [hM]
      exact (continuous_mix (free a)).comp (continuous_const.prodMk continuous_id)
    have cw : Continuous fun W => Real.exp (-(blockAction β lam V).S (M W)) :=
      (Real.continuous_exp.comp ((blockAction β lam V).h1 (default, 0)).1.neg).comp cM
    have cg : ∀ j, Continuous fun W => χ a j.1 * f j (M W) := fun j =>
      continuous_const.mul ((hf (default, 0) j).1.comp cM)
    have cD : ∀ i j, Continuous fun W => χ a j.1 * Df i j (M W) := fun i j =>
      continuous_const.mul ((hf i j).2.1.comp cM)
    have cS : Continuous fun W => gaugedStiffness (blockAction β lam V) (corners L T) s (M W)
        fun j => χ a j.1 * f j (M W) := by
      simp_rw [gaugedStiffness_eq]
      exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (((continuous_gaugedEntry _ _ _ j k).comp cM).mul (cg j)).mul (cg k)
    have i1 : Integrable (fun W => (δ * ∑ j, ∑ i ∈ near a, (χ a j.1 * Df i j (M W)) ^ 2 +
        gaugedStiffness (blockAction β lam V) (corners L T) s (M W) fun j => χ a j.1 * f j (M W)) *
          Real.exp (-(blockAction β lam V).S (M W))) (configHaar4 (2 * L) (2 * T)) :=
      integrable_of_continuous (((continuous_const.mul (continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun i _ => (cD i j).pow 2)).add cS).mul cw)
    have i2 : Integrable (fun W => p * ((∑ j, (χ a j.1 * f j (M W)) ^ 2) *
        Real.exp (-(blockAction β lam V).S (M W)))) (configHaar4 (2 * L) (2 * T)) :=
      integrable_of_continuous (continuous_const.mul ((continuous_finsetSum _ fun j _ =>
        (cg j).pow 2).mul cw))
    have left : ∀ W, ∑ j : Direction (2 * L) (2 * T), χ a j.1 ^ 2 * f j (M W) ^ 2 =
        ∑ j, (χ a j.1 * f j (M W)) ^ 2 := fun W =>
      Finset.sum_congr rfl fun j _ => (mul_pow _ _ _).symm
    have right : ∀ W, (δ * ∑ j : Direction (2 * L) (2 * T), χ a j.1 ^ 2 * ∑ i ∈ near a, Df i j (M W) ^ 2 +
        ∑ j, ∑ k, softEntry (blockAction β lam V) (corners L T) s p (χ a) j k (M W) * f j (M W) *
          f k (M W)) * Real.exp (-(blockAction β lam V).S (M W)) =
        (δ * ∑ j, ∑ i ∈ near a, (χ a j.1 * Df i j (M W)) ^ 2 +
          gaugedStiffness (blockAction β lam V) (corners L T) s (M W) fun j => χ a j.1 * f j (M W)) *
            Real.exp (-(blockAction β lam V).S (M W)) -
          p * ((∑ j, (χ a j.1 * f j (M W)) ^ 2) * Real.exp (-(blockAction β lam V).S (M W))) := by
      intro W
      have inside : ∑ j : Direction (2 * L) (2 * T), χ a j.1 ^ 2 * ∑ i ∈ near a, Df i j (M W) ^ 2 =
          ∑ j, ∑ i ∈ near a, (χ a j.1 * Df i j (M W)) ^ 2 := by
        simp_rw [mul_pow, Finset.mul_sum]
      rw [softEntry_form (blockAction β lam V) (corners L T) s p (χ a) (M W) fun j => f j (M W), inside]
      ring
    simp only [show ∀ W, mix (free a) U W = M W from fun W => by rw [hM]] at h ⊢
    simp_rw [left, right]
    rw [integral_sub i1 i2, integral_const_mul]
    linarith

theorem coarse_gradient_of_soft_boxes {β lam s p κ δ : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (V : Config4 L T) {ι : Type*} [Fintype ι] (χ : ι → Link4 (2 * L) (2 * T) → ℝ)
    (one : ∀ e, ∑ a, χ a e ^ 2 = 1)
    (paired : ∀ a (c : Link4 L T), χ a (liftCorner4 c.1, c.2) = χ a (far c))
    (row : ∀ e, ∑ e', (β * touch e e' + s * meet (corners L T) e e') * (1 - windowOverlap χ e e') ≤ p)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (free : ι → Finset (Link4 (2 * L) (2 * T))) (near : ι → Finset (Direction (2 * L) (2 * T)))
    (box : ∀ (a : ι) (U : Fine L T) (g : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Dg : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (g j) (Dg i j)) →
      (∀ j, χ a j.1 = 0 → ∀ W, g j W = 0) →
      (κ + p) * ∫ W, (∑ j, g j (mix (free a) U W) ^ 2) *
          Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ W, (δ * ∑ j, ∑ i ∈ near a, Dg i j (mix (free a) U W) ^ 2 +
          gaugedStiffness (blockAction β lam V) (corners L T) s (mix (free a) U W)
            fun j => g j (mix (free a) U W)) *
              Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T))
    {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F) :
    ∑ e, ∑ a, deriv (fun t => condWilsonExpect4 β lam coarseStraightMap4
        (Function.update V e (V e * su2ExpAxis a t)) F) 0 ^ 2 ≤
      (1 + 72 * β / (2 * (1 - δ) + κ)) ^ 2 *
        condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 :=
  coarse_gradient_le hβ hκ
    (conditional_gap_of_soft_boxes hβ hs V χ one paired row h0 h1 hκ free near box) hF inv

end YMMassGap.WeakCoupling
