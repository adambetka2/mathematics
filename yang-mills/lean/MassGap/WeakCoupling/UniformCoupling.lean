module

public import MassGap.WeakCoupling.LinkPullback
public import MassGap.WeakCoupling.RestingPoints

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

theorem uniform_resting_points_gap {l t : ℕ} [NeZero l] [NeZero t] (A₀ : SmoothAction l t)
    (N₀ : Finset (Direction l t)) {H₀ : Direction l t → Direction l t → Config4 l t → ℝ}
    (cH₀ : ∀ j k, Continuous (H₀ j k)) {w₀ : Direction l t → ℝ} (hw₀ : ∀ j, 0 ≤ w₀ j)
    (support : ∀ j k U, w₀ j = 0 ∨ w₀ k = 0 → H₀ j k U = 0) {δ c₀ M : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (hc : 0 < c₀)
    (lower : ∀ (U : Config4 l t) (v : Direction l t → ℝ),
      -M * ∑ j, w₀ j * v j ^ 2 ≤ ∑ j, ∑ k, H₀ j k U * v j * v k)
    (rest : ∀ U : Config4 l t, (∀ i ∈ N₀, A₀.D1 i U = 0) →
      ∃ P : Direction l t → Direction l t → ℝ, (∀ i ∈ N₀, ∀ k ∈ N₀, P i k = P k i) ∧
        (∀ i ∈ N₀, ∀ k ∈ N₀, ∑ m ∈ N₀, P i m * P m k = P i k) ∧
        ∀ v : Direction l t → ℝ, c₀ * ∑ j, w₀ j * v j ^ 2 ≤ ∑ j, ∑ k, H₀ j k U * v j * v k +
          δ * (∑ j, w₀ j * v j ^ 2) * -∑ i ∈ N₀, ∑ k ∈ N₀, P i k * A₀.D2 i k U) :
    ∃ b₀ : ℝ, ∀ (L T : ℕ) [NeZero L] [NeZero T] (A : SmoothAction L T) (ι : Type*) [Fintype ι]
      (φ : ι → Link4 l t → Link4 L T) (w : ι → Direction L T → ℝ)
      (H : ι → Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ a, Function.Injective (φ a)) →
      (∀ a, ∀ i ∈ N₀, ∀ U, A.D1 (carry (φ a) i) U = A₀.D1 i (pullLinks (φ a) U)) →
      (∀ a j, w a (carry (φ a) j) = w₀ j) →
      (∀ a j, j.1 ∉ Set.range (φ a) → w a j = 0) →
      (∀ a j k U, H a (carry (φ a) j) (carry (φ a) k) U = H₀ j k (pullLinks (φ a) U)) →
      (∀ a j k U, j.1 ∉ Set.range (φ a) ∨ k.1 ∉ Set.range (φ a) → H a j k U = 0) →
      (∀ j, ∑ a, w a j = 1) →
      (∀ (U : Config4 L T) (v : Direction L T → ℝ),
        ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤ ∑ j, ∑ k, A.bend U j k * v j * v k) →
      ∀ b, b₀ ≤ b → ∀ (F : Config4 L T → ℝ) (XF : Link4 L T → Fin 3 → Config4 L T → ℝ),
        (∀ e a, HasLinkLeftDeriv e a F (XF e a)) →
        ∫ U, (F U - (∫ V, F V * Real.exp (-(A.scale b).S V) ∂configHaar4 L T) /
          ∫ V, Real.exp (-(A.scale b).S V) ∂configHaar4 L T) ^ 2 * Real.exp (-(A.scale b).S U)
            ∂configHaar4 L T ≤
        (1 / (2 * (1 - δ) + b * c₀ / 2)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) *
          Real.exp (-(A.scale b).S U) ∂configHaar4 L T := by
  obtain ⟨b₁, certified⟩ := pointwise_certificate A₀ N₀ cH₀ hw₀ support h0 hc lower rest
  refine ⟨max 1 b₁, ?_⟩
  intro L T _ _ A ι _ φ w H inj force wn wf Hn Hf cover share b hb F XF hF
  have pos : 0 < b := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hb)
  obtain ⟨n, χ, Dχ, Y, DY, hχ, hY, one, point⟩ := certified b ((le_max_right _ _).trans hb)
  have cH : ∀ a j k, Continuous (H a j k) := by
    intro a j k
    by_cases h : j ∈ Set.range (carry (φ a)) ∧ k ∈ Set.range (carry (φ a))
    · obtain ⟨⟨j, rfl⟩, ⟨k, rfl⟩⟩ := h
      rw [show H a (carry (φ a) j) (carry (φ a) k) = _ from funext (Hn a j k)]
      exact (cH₀ j k).comp (continuous_pullLinks (φ a))
    · have far : j.1 ∉ Set.range (φ a) ∨ k.1 ∉ Set.range (φ a) := by
        rw [← carry_range, ← carry_range]
        exact not_and_or.mp h
      rw [show H a j k = fun _ => 0 from funext fun U => Hf a j k U far]
      exact continuous_const
  have hw : ∀ a j, 0 ≤ w a j := by
    intro a j
    by_cases h : j ∈ Set.range (carry (φ a))
    · obtain ⟨j, rfl⟩ := h
      rw [wn]
      exact hw₀ j
    · exact (wf a j fun r => h (carry_range.mpr r)).ge
  have shared : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      ∑ a, ∑ j, ∑ k, b * H a j k U * v j * v k ≤ ∑ j, ∑ k, (A.scale b).bend U j k * v j * v k := by
    intro U v
    have e1 : ∑ a, ∑ j, ∑ k, b * H a j k U * v j * v k =
        b * ∑ a, ∑ j, ∑ k, H a j k U * v j * v k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ j, ∑ k, (A.scale b).bend U j k * v j * v k =
        b * ∑ j, ∑ k, A.bend U j k * v j * v k := by
      simp only [Finset.mul_sum, scale_bend]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (share U v) pos.le
  have same : ∀ a, ∀ i ∈ N₀, ∀ U,
      (A.scale b).D1 (carry (φ a) i) U = (A₀.scale b).D1 i (pullLinks (φ a) U) := fun a i hi U =>
    congrArg (b * ·) (force a i hi U)
  refine box_gap (A.scale b) h0.le h1 (by have := mul_pos pos hc; linarith) w hw cover
    (fun a => N₀.map ⟨carry (φ a), carry_injective (inj a)⟩) (fun a j k U => b * H a j k U)
    (fun a j k => continuous_const.mul (cH a j k)) shared (fun a => ?_) hF
  refine box_of_certificate (A.scale b) _ (G := fun j k U => b * H a j k U)
    (fun j k => continuous_const.mul (cH a j k)) (hw a) h0.le
    (χ := fun x U => χ x (pullLinks (φ a) U)) (Dχ := fun x => carried (φ a) (Dχ x))
    (Y := fun x => carried (φ a) (Y x)) (DY := fun x => carried (φ a) (DY x))
    (fun x i => patch_pull (inj a) (hχ x) i) (fun x i => field_pull (inj a) (hY x) i)
    (fun U => one (pullLinks (φ a) U)) fun U v => ?_
  rw [patchedGain_pull (inj a) (same a)]
  have weigh : ∑ j, w a j * v j ^ 2 = ∑ j, w₀ j * v (carry (φ a) j) ^ 2 := by
    rw [sum_carry (inj a) _ fun j h => by rw [wf a j h, zero_mul]]
    exact Finset.sum_congr rfl fun j _ => by rw [wn]
  have form : ∑ j, ∑ k, b * H a j k U * v j * v k =
      ∑ j, ∑ k, b * H₀ j k (pullLinks (φ a) U) * v (carry (φ a) j) * v (carry (φ a) k) := by
    rw [sum_carry (inj a) _ fun j h => Finset.sum_eq_zero fun k _ => by
      rw [Hf a j k U (Or.inl h)]; ring]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_carry (inj a) _ fun k h => by rw [Hf a _ k U (Or.inr h)]; ring]
    exact Finset.sum_congr rfl fun k _ => by rw [Hn]
  rw [weigh, form]
  exact point (pullLinks (φ a) U) fun j => v (carry (φ a) j)

end YMMassGap.WeakCoupling
