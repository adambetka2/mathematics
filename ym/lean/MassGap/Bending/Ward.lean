module

public import MassGap.Bending.TwoAxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex

namespace YMMassGap.Bending.Ward

def Packets (m M : ℝ) : Prop :=
  ∀ τ ρ η : ℝ, 0 < τ → 0 < ρ → ρ < (M-3*τ)/2 → 0 < η →
  ∃ (s : ℝ) (f : ℂ → ℂ), 0 < s ∧ 1 ≤ ‖f 0‖ ∧
    (∀ z, ‖z‖ ≤ ρ → DifferentiableAt ℂ f z) ∧
    (∀ z, ‖z‖ ≤ ρ →
      ‖f z‖ ≤ Real.exp (s*(η + 2*τ + ((M-3*τ)/2 - √(((M-3*τ)/2)^2 - z.im^2))))) ∧
    (∀ z, ‖z‖ ≤ ρ → z.im = 0 →
      ‖f z‖ ≤ Real.exp (s*(η + 3*τ + (m - √(m^2+z.re^2)))))

theorem real_curve {m x ρ : ℝ} (hm : 0 ≤ m) (hr : 0 < ρ) (hx : |x| ≤ ρ) :
    m - √(m^2+x^2) ≤ -(1/(2*m+ρ))*x^2 := by
  have hp : 0 < 2*m+ρ := by positivity
  have hu : √(m^2+x^2) ≤ m+ρ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [show x^2 ≤ ρ^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2]
  have hl : m ≤ √(m^2+x^2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ m^2+x^2 by positivity),
      Real.sqrt_nonneg (m^2+x^2),sq_nonneg x]
  rw [neg_mul,div_mul_eq_mul_div,one_mul,le_neg,div_le_iff₀ hp]
  nlinarith only [Real.sq_sqrt (show 0 ≤ m^2+x^2 by positivity),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl)]

theorem imag_curve {γ y ρ B : ℝ} (hr : 0 < ρ) (hg : ρ < γ)
    (hb : 0 < B) (hB : B ≤ 2*γ-ρ) (hy : |y| ≤ ρ) :
    γ - √(γ^2-y^2) ≤ (1/B)*y^2 := by
  have h₀ : y^2 ≤ ρ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h₁ := Real.sq_sqrt (show 0 ≤ γ^2-y^2 by nlinarith)
  have h₂ := Real.sqrt_nonneg (γ^2-y^2)
  have ht : γ-ρ ≤ √(γ^2-y^2) := by nlinarith
  have hu : √(γ^2-y^2) ≤ γ := by nlinarith [sq_nonneg y]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hb]
  nlinarith only [h₁, mul_le_mul_of_nonneg_left
    (show B ≤ γ+√(γ^2-y^2) by linarith) (sub_nonneg.mpr hu)]

def tilt (q s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * Complex.exp (((s*q:ℝ):ℂ)*z^2)

theorem tilt_bound {q s a b x y : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hs : 0 < s) (h : ‖f z‖ ≤ Real.exp (s*(a+x)))
    (hb : a+x+q*(z.re^2-z.im^2) ≤ b+y) :
    ‖tilt q s f z‖ ≤ Real.exp (s*b)*Real.exp (s*y) := by
  simp only [tilt,norm_mul,norm_exp]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,pow_two] at *
  linarith only [mul_le_mul_of_nonneg_left hb hs.le]

theorem threshold {m M : ℝ} (hm : 0 ≤ m) (h : Packets m M) : M ≤ 2*m := by
  by_contra! hgap
  let ρ := (M-2*m)/16
  have hr : 0 < ρ := by unfold ρ; linarith
  have hrM : 2*m+16*ρ = M := by unfold ρ;ring
  let a := 1/(2*m+ρ)
  let b := 1/(M-4*ρ)
  let q := (a+b)/2
  let δ := (a-b)/8
  have hB : 0 < M-4*ρ := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hba : b < a := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hq : 0 < q := by unfold q;linarith
  have hδ : 0 < δ := by unfold δ;linarith
  have hd : 2*δ ≤ q := by unfold q δ;linarith
  have he : b+4*δ = q := by unfold q δ;ring
  have he' : q+4*δ = a := by unfold q δ;ring
  obtain ⟨κ,hκ,hmax⟩ := two_axes hq hδ hd hr
  let τ := min ρ (κ/8)
  have ht : 0 < τ := by unfold τ; positivity
  have ht₁ : τ ≤ ρ := min_le_left _ _
  have ht₂ : τ ≤ κ/8 := min_le_right _ _
  have hγ : ρ < (M-3*τ)/2 := by linarith
  obtain ⟨s,f,hs,h₀,hf,hg,ha⟩ := h τ ρ (κ/8) ht hr hγ (by positivity)
  have hdiff : ∀ z, ‖z‖ ≤ ρ → DifferentiableAt ℂ (tilt q s f) z := by
    intro z hz
    unfold tilt
    exact (hf z hz).mul (by fun_prop)
  have im (z : ℂ) (hz : ‖z‖ ≤ ρ) := imag_curve hr hγ hB (by linarith) (z.abs_im_le_norm.trans hz)
  have hg' (z : ℂ) (hz : ‖z‖ ≤ ρ) :
      ‖tilt q s f z‖ ≤ Real.exp (s*(κ/8+3*τ))*Real.exp (s*(q*‖z‖^2)) := by
    apply tilt_bound hs (hg z hz)
    have hi : (M-3*τ)/2 - √(((M-3*τ)/2)^2-z.im^2) ≤ b*z.im^2 := im z hz
    linarith only [hi,ht,congrArg (fun x => x*z.im^2) he,
      congrArg (fun x => q*x) (Complex.sq_norm_sub_sq_re z),
      mul_nonneg hq.le (sq_nonneg z.im),mul_nonneg hδ.le (sq_nonneg z.im)]
  have ha' (z : ℂ) (hz : ‖z‖ ≤ ρ) (hax : (z^2).im = 0) :
      ‖tilt q s f z‖ ≤ Real.exp (s*(κ/8+3*τ))*Real.exp (s*(-4*δ*‖z‖^2)) := by
    have hc : z.re = 0 ∨ z.im = 0 := by
      rw [pow_two,mul_im] at hax
      exact mul_eq_zero.mp (show z.re*z.im = 0 by linarith)
    rcases hc with hRe|hIm
    · apply tilt_bound hs (hg z hz)
      have hi : (M-3*τ)/2 - √(((M-3*τ)/2)^2-z.im^2) ≤ b*z.im^2 := im z hz
      have hw : ‖z‖^2 = z.im^2 := by simpa [hRe] using Complex.sq_norm_sub_sq_re z
      rw [hw,hRe]
      linarith only [hi,ht,congrArg (fun x => x*z.im^2) he]
    · apply tilt_bound hs (ha z hz hIm)
      have hi : m - √(m^2+z.re^2) ≤ -a*z.re^2 := real_curve hm hr (z.abs_re_le_norm.trans hz)
      have hw : ‖z‖^2 = z.re^2 := sub_eq_zero.mp (by rw [Complex.sq_norm_sub_sq_re,hIm];norm_num)
      rw [hw,hIm]
      linarith only [hi,congrArg (fun x => x*z.re^2) he']
  have hv := hmax _ _ s hs.le (Real.exp_pos _).le hdiff hg' ha'
  rw [← Real.exp_add] at hv
  have ht' : 1 ≤ Real.exp (s*(κ/8+3*τ)+s*(-κ)) := by simpa [tilt] using
    (le_trans (show 1 ≤ ‖tilt q s f 0‖ by simpa [tilt] using h₀) hv)
  rw [Real.one_le_exp_iff] at ht'
  nlinarith only [ht',mul_neg_of_pos_of_neg hs (show κ/8+3*τ-κ < 0 by linarith)]

end YMMassGap.Bending.Ward
