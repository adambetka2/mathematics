module

public import MassGap.Crossing.Mix
public import MassGap.Crossing.Dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
namespace YMMassGap.Crossing

def radial (b z : ℝ) := 8*b*z^2*(4*z^2-3)

theorem rotor_jet (b z : ℝ) :
    -2*((12*b*z^2)*(1-z^2) - z*(4*b*z^3)) = radial b z ∧
    12*b*z^2*(1-z^2)+4*b*z^3*(-1-2*z)+(4*b*z^3)^2*(1-z^2) =
      b*(12*z^2-4*z^3-20*z^4)+16*b^2*z^6*(1-z^2) := by
  unfold radial
  constructor <;> ring

theorem central {b z : ℝ} (hb : 2 ≤ b) (hz : |z| ≤ 1/b^2) :
    -(24/b^3) ≤ radial b z ∧ radial b z ≤ 0 := by
  have hp : 0 < b := by linarith
  have hs : z^2 ≤ (1/b^2)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have ht : |z| ≤ 1/4 :=
    hz.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hu : 4*z^2-3 ≤ 0 := by
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    nlinarith
  unfold radial
  constructor
  · have he : -(24/b^3) = -(24*b*(1/b^2)^2) := by field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,
      mul_nonneg hp.le (sq_nonneg (z^2))]
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu

theorem shoulder {b z : ℝ} (hb : 2 ≤ b) (hl : 29/32 ≤ z) (hr : z ≤ 1) :
    b ≤ radial b z ∧ radial b z ≤ 8*b := by
  have hp : 0 < b := by linarith
  have hh : 4/5 ≤ z^2 := by nlinarith
  have hu : z^2 ≤ 1 := by nlinarith
  have h₁ : 1 ≤ 8*z^2*(4*z^2-3) := by nlinarith
  have h₂ : 8*z^2*(4*z^2-3) ≤ 8 := by nlinarith
  unfold radial
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ hp.le]

theorem residual {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T w : X → ℝ} {a c : ℝ} (hw : Integrable w μ)
    (ht : Integrable (fun x => T x*w x) μ)
    (h₂ : Integrable (fun x => T x^2*w x) μ)
    (range : ∀ᵐ x ∂μ, 0 ≤ w x ∧ (w x ≠ 0 → -a ≤ T x ∧ T x ≤ c))
    (cancel : (∫ x, T x*w x ∂μ) = 0) :
    (∫ x, T x^2*w x ∂μ) ≤ a*c*∫ x, w x ∂μ := by
  calc
    _ ≤ ∫ x, a*c*w x+(c-a)*(T x*w x) ∂μ := by
      apply integral_mono_ae h₂ ((hw.const_mul _).add (ht.const_mul _))
      filter_upwards [range] with x hx
      by_cases h : w x = 0
      · simp [h]
      obtain ⟨hl,hr⟩ := hx.2 h
      simp only [Pi.add_apply]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)) hx.1]
    _ = _ := by
      rw [integral_add (hw.const_mul _) (ht.const_mul _),integral_const_mul,
        integral_const_mul,cancel,mul_zero,add_zero]

theorem residual_rate {b : ℝ} (hb : 2 ≤ b) :
    24/b^3*(8*b) = 192/b^2 := by
  have hp : 0 < b := by linarith
  field_simp
  ring

theorem rotor_mix {b p g vp vg : ℝ} (hb : 2 ≤ b) (hp : 0 < p) (hg : 0 < g)
    (neg : -(24/b^3)*p ≤ vp) (hn : vp < 0) (pos : b*g ≤ vg) :
    ∃ α : ℝ, 0 < α ∧ vp+α^2*vg = 0 ∧ p+α^2*g ≤ (1+24/b^4)*p := by
  have h : 0 < b := by linarith
  have hv := (mul_pos h hg).trans_le pos
  let α := √(-vp/vg)
  have he : α^2*vg = -vp := by
    rw [show α^2 = -vp/vg from sq_sqrt (div_pos (neg_pos.mpr hn) hv).le]
    exact div_mul_cancel₀ _ hv.ne'
  refine ⟨α,sqrt_pos.mpr (div_pos (neg_pos.mpr hn) hv),by linarith only [he],?_⟩
  have hx : b*(α^2*g) ≤ (24/b^3)*p := by
    linarith only [he,neg,mul_le_mul_of_nonneg_left pos (sq_nonneg α)]
  have he' : b*(24/b^4*p) = 24/b^3*p := by field_simp
  linarith only [le_of_mul_le_mul_left (hx.trans_eq he'.symm) h]

theorem cap_variance {x y m c : ℝ} (hm : 0 ≤ m) (hxy : 1 ≤ y-x) :
    m/2 ≤ m*(x-c)^2+m*(y-c)^2 := by
  have hh : 1/2 ≤ (x-c)^2+(y-c)^2 := by
    nlinarith only [sq_nonneg (x+y-2*c),show 1 ≤ (y-x)^2 by nlinarith]
  linarith only [mul_le_mul_of_nonneg_left hh hm]

theorem decaying_cost (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b : ℝ => C*b^2*exp (-(a*b))) atTop (𝓝 0) := by
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop ha)).const_mul (C/a^2)
  rw [mul_zero] at he
  refine he.congr fun x => ?_
  simp only [Function.comp_def,id_eq]
  field_simp

end YMMassGap.Crossing
