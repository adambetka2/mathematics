module

public import MassGap.Feedback.Conditional

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace YMMassGap.Feedback

variable {G : Type*} [Group G]

def mirror (x z y : G) := x*y⁻¹*z

theorem heat_exchange {p : G → ℝ} (hc : ∀ a g, p (g⁻¹*a*g) = p a) (x z y : G) :
    p (x⁻¹*mirror x z y) * p ((mirror x z y)⁻¹*z) =
      p (x⁻¹*y)*p (y⁻¹*z) := by
  have he : x⁻¹*mirror x z y = y⁻¹*z := by simp [mirror,mul_assoc]
  have he' : (mirror x z y)⁻¹*z = (y⁻¹*z)⁻¹*(x⁻¹*y)*(y⁻¹*z) := by
    simp [mirror,mul_inv_rev,mul_assoc]
  rw [he,he',hc,mul_comm]

def pair (k : G → G → ℝ) (x z y : G) := k x y * k y z

theorem pair_bounds {p : G → ℝ} {k : G → G → ℝ} {a b : ℝ} (ha : 0 < a)
    (hp : ∀ g, 0 ≤ p g) (hk : ∀ x y, a*p (x⁻¹*y) ≤ k x y ∧ k x y ≤ b*p (x⁻¹*y))
    (x z y : G) :
    a^2*(p (x⁻¹*y)*p (y⁻¹*z)) ≤ pair k x z y ∧
    pair k x z y ≤ b^2*(p (x⁻¹*y)*p (y⁻¹*z)) := by
  have hn (u v : G) : 0 ≤ k u v := (mul_nonneg ha.le (hp _)).trans (hk u v).1
  unfold pair
  rw [sq,sq,mul_mul_mul_comm a a,mul_mul_mul_comm b b]
  exact ⟨mul_le_mul (hk x y).1 (hk y z).1 (mul_nonneg ha.le (hp _)) (hn x y),
    mul_le_mul (hk x y).2 (hk y z).2 (hn y z) ((hn x y).trans (hk x y).2)⟩

theorem pair_change {p : G → ℝ} {k : G → G → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hp : ∀ g, 0 ≤ p g) (hc : ∀ u g, p (g⁻¹*u*g) = p u)
    (hk : ∀ x y, a*p (x⁻¹*y) ≤ k x y ∧ k x y ≤ b*p (x⁻¹*y))
    (x z y : G) :
    |pair k x z y - pair k x z (mirror x z y)| ≤ ((b/a)^2-1)*pair k x z y := by
  have hu := pair_bounds ha hp hk x z y
  have hv := pair_bounds ha hp hk x z (mirror x z y)
  rw [heat_exchange hc] at hv
  have ht := mul_le_mul_of_nonneg_left hu.1
    (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab 2))
  have he : (b/a)^2-1 = (b^2-a^2)/a^2 := by field_simp
  rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he' : |pair k x z y - pair k x z (mirror x z y)| ≤
      (b^2-a^2)*(p (x⁻¹*y)*p (y⁻¹*z)) := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  linarith only [ht,mul_le_mul_of_nonneg_right he' (sq_nonneg a)]

variable [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem mirror_preserves (x z : G) : MeasurePreserving (mirror x z) μ μ := by
  have hi : MeasurePreserving (fun y : G => y⁻¹) μ μ :=
    ⟨measurable_inv,Measure.IsInvInvariant.inv_eq_self⟩
  exact (measurePreserving_mul_right μ z).comp ((measurePreserving_mul_left μ x).comp hi)

theorem conditional_change {p : G → ℝ} {k : G → G → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hp : ∀ g, 0 ≤ p g) (hc : ∀ u g, p (g⁻¹*u*g) = p u)
    (hk : ∀ x y, a*p (x⁻¹*y) ≤ k x y ∧ k x y ≤ b*p (x⁻¹*y))
    (x z : G) {f : G → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M)
    (hw : Integrable (pair k x z) μ) (hi : Integrable (fun y => f y*pair k x z y) μ)
    (hj : Integrable (fun y => f (mirror x z y)*pair k x z y) μ) :
    |(∫ y, f (mirror x z y)*pair k x z y ∂μ) - ∫ y, f y*pair k x z y ∂μ| ≤
      M*((b/a)^2-1)*(∫ y, pair k x z y ∂μ) := by
  have hs := mirror_preserves μ x z
  have he : MeasurableEmbedding (mirror x z) :=
    (((MeasurableEquiv.inv G).trans (MeasurableEquiv.mulLeft x)).trans
      (MeasurableEquiv.mulRight z)).measurableEmbedding
  have ht : Integrable (fun y => f (mirror x z y)*pair k x z (mirror x z y)) μ :=
    hs.integrable_comp_of_integrable hi
  rw [← hs.integral_comp he (fun y => f y*pair k x z y),← integral_sub hj ht,
    ← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hj.sub ht).norm
    (hw.const_mul _) ?_)
  intro y
  change ‖f (mirror x z y)*pair k x z y - f (mirror x z y)*pair k x z (mirror x z y)‖ ≤ M*((b/a)^2-1)*pair k x z y
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_assoc M]
  exact mul_le_mul (hf _) (pair_change ha hab hp hc hk x z y) (abs_nonneg _) ((abs_nonneg _).trans (hf y))

end YMMassGap.Feedback
