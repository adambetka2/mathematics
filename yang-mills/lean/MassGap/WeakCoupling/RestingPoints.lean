module

public import MassGap.WeakCoupling.LargeCoupling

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

lemma scale_bend (A : SmoothAction L T) (b : ℝ) (U : Config4 L T) (j k : Direction L T) :
    (A.scale b).bend U j k = b * A.bend U j k := by
  change (b * A.D2 k j U + b * A.D2 j k U) / 2 = b * ((A.D2 k j U + A.D2 j k U) / 2)
  ring

theorem resting_points_gap (A : SmoothAction L T) {ι : Type*} [Fintype ι] {δ c₀ M : ℝ}
    (h0 : 0 < δ) (h1 : δ ≤ 1) (hc : 0 < c₀) (w : ι → Direction L T → ℝ) (hw : ∀ a j, 0 ≤ w a j)
    (cover : ∀ j, ∑ a, w a j = 1) (near : ι → Finset (Direction L T))
    (H : ι → Direction L T → Direction L T → Config4 L T → ℝ) (cH : ∀ a j k, Continuous (H a j k))
    (support : ∀ a j k U, w a j = 0 ∨ w a k = 0 → H a j k U = 0)
    (share : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤ ∑ j, ∑ k, A.bend U j k * v j * v k)
    (lower : ∀ (a : ι) (U : Config4 L T) (v : Direction L T → ℝ),
      -M * ∑ j, w a j * v j ^ 2 ≤ ∑ j, ∑ k, H a j k U * v j * v k)
    (rest : ∀ (a : ι) (U : Config4 L T), (∀ i ∈ near a, A.D1 i U = 0) →
      ∃ P : Direction L T → Direction L T → ℝ, (∀ i ∈ near a, ∀ k ∈ near a, P i k = P k i) ∧
        (∀ i ∈ near a, ∀ k ∈ near a, ∑ l ∈ near a, P i l * P l k = P i k) ∧
        ∀ v : Direction L T → ℝ, c₀ * ∑ j, w a j * v j ^ 2 ≤ ∑ j, ∑ k, H a j k U * v j * v k +
          δ * (∑ j, w a j * v j ^ 2) * -∑ i ∈ near a, ∑ k ∈ near a, P i k * A.D2 i k U)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∃ b₀ : ℝ, ∀ b, b₀ ≤ b →
      ∫ U, (F U - (∫ V, F V * Real.exp (-(A.scale b).S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-(A.scale b).S V) ∂configHaar4 L T) ^ 2 * Real.exp (-(A.scale b).S U)
          ∂configHaar4 L T ≤
      (1 / (2 * (1 - δ) + b * c₀ / 2)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) *
        Real.exp (-(A.scale b).S U) ∂configHaar4 L T := by
  choose b₀ hb using fun a => box_of_resting_points A (near a) (cH a) (hw a) (support a) h0 hc
    (lower a) (rest a)
  refine ⟨max 1 (∑ a, |b₀ a|), fun b h => ?_⟩
  have pos : 0 < b := lt_of_lt_of_le one_pos ((le_max_left _ _).trans h)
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
  refine box_gap (A.scale b) h0.le h1 (by have := mul_pos pos hc; linarith) w hw cover near
    (fun a j k U => b * H a j k U) (fun a j k => continuous_const.mul (cH a j k)) shared
    (fun a f Df hf => hb a b ?_ f Df hf) hF
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun a => |b₀ a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans ((le_max_right _ _).trans h))

end YMMassGap.WeakCoupling
