module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology

namespace YMMassGap.StripResponse.Benchmark

def mass2 (c₀ Λ b : ℝ) : ℝ := Λ^2 / (exp (b/c₀) - 1)

theorem one_lt_exp_div {c₀ b : ℝ} (hc : 0 < c₀) (hb : 0 < b) : 1 < exp (b/c₀) := by
  have h := Real.add_one_lt_exp (div_pos hb hc).ne'
  linarith only [h,div_pos hb hc]

theorem mass2_pos {c₀ Λ b : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) (hb : 0 < b) : 0 < mass2 c₀ Λ b :=
  div_pos (pow_pos hΛ 2) (sub_pos.mpr (one_lt_exp_div hc hb))

theorem gap_iff {c₀ Λ b M : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) (hb : 0 < b) (hM : 0 < M) :
    c₀ * log (1 + Λ^2/M) = b ↔ M = mass2 c₀ Λ b := by
  have d : 0 < exp (b/c₀) - 1 := sub_pos.mpr (one_lt_exp_div hc hb)
  have q : 0 < Λ^2/M := div_pos (pow_pos hΛ 2) hM
  unfold mass2
  constructor
  · intro h
    have l : log (1 + Λ^2/M) = b/c₀ := by
      rw [eq_div_iff hc.ne']
      linarith only [h]
    have x : 1 + Λ^2/M = exp (b/c₀) := by
      rw [← l, exp_log (by linarith only [q])]
    rw [eq_div_iff d.ne']
    have c := div_mul_cancel₀ (Λ^2) hM.ne'
    have y : exp (b/c₀) - 1 = Λ^2/M := by linarith only [x]
    rw [y]
    linarith only [c]
  · intro h
    have y : Λ^2/M = exp (b/c₀) - 1 := by
      rw [h, div_div_cancel₀ (pow_pos hΛ 2).ne']
    rw [y, add_sub_cancel, log_exp, mul_div_cancel₀ _ hc.ne']

theorem mass2_ge {c₀ Λ b : ℝ} (hc : 0 < c₀) (hb : 0 < b) :
    Λ^2 / exp (b/c₀) ≤ mass2 c₀ Λ b :=
  div_le_div_of_nonneg_left (sq_nonneg Λ) (sub_pos.mpr (one_lt_exp_div hc hb))
    (by linarith only)

theorem mass2_le {c₀ Λ b : ℝ} (hc : 0 < c₀) (hb : c₀ * log 2 ≤ b) :
    mass2 c₀ Λ b ≤ 2 * Λ^2 / exp (b/c₀) := by
  have two : 2 ≤ exp (b/c₀) := by
    have h : log 2 ≤ b/c₀ := by
      rw [le_div_iff₀ hc]
      linarith only [hb]
    have e := exp_le_exp.mpr h
    rwa [exp_log (by norm_num : (0:ℝ) < 2)] at e
  unfold mass2
  rw [div_le_div_iff₀ (by linarith only [two]) (exp_pos _)]
  nlinarith only [two,sq_nonneg Λ]

theorem rate {c₀ : ℝ} (hc : 0 < c₀) (Λ : ℝ) :
    Tendsto (fun b => mass2 c₀ Λ b * exp (b/c₀)) atTop (𝓝 (Λ^2)) := by
  have lim : Tendsto (fun b : ℝ => exp (-(b/c₀))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hc)
  have t := (tendsto_const_nhds (x := Λ^2)).div ((tendsto_const_nhds (x := (1:ℝ))).sub lim)
    (by norm_num)
  rw [sub_zero, div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have e : exp (b/c₀) ≠ 0 := (exp_pos _).ne'
  have k : 1 - (exp (b/c₀))⁻¹ = (exp (b/c₀) - 1) / exp (b/c₀) := by
    field_simp
  change Λ^2 / (1 - exp (-(b/c₀))) = mass2 c₀ Λ b * exp (b/c₀)
  unfold mass2
  rw [exp_neg, k, div_div_eq_mul_div, div_mul_eq_mul_div]

theorem flat_limit (Λ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun c₀ => mass2 c₀ Λ b) (𝓝[>] 0) (𝓝 0) := by
  have big : Tendsto (fun c₀ : ℝ => b/c₀) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hb
  have grow : Tendsto (fun c₀ : ℝ => exp (b/c₀) - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp big)
  exact (tendsto_const_nhds (x := Λ^2)).div_atTop grow

def cmass2 (c₀ Λ : ℝ) (b : ℂ) : ℂ := (Λ:ℂ)^2 / (Complex.exp (b/c₀) - 1)

theorem cmass2_real (c₀ Λ b : ℝ) : cmass2 c₀ Λ b = (mass2 c₀ Λ b : ℝ) := by
  unfold cmass2 mass2
  push_cast
  rfl

theorem strip {c₀ Λ : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) {b : ℂ} (hre : 0 < b.re)
    (him : |b.im| < π * c₀) : cmass2 c₀ Λ b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h0 : b.im = 0
  · left
    have eb : b = (b.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [eb, cmass2_real, Complex.ofReal_re]
    exact mass2_pos hc hΛ hre
  · right
    have small : |b.im/c₀| < π := by
      rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
      exact him
    have ne : b.im/c₀ ≠ 0 := div_ne_zero h0 hc.ne'
    have sin_ne : sin (b.im/c₀) ≠ 0 := by
      rcases lt_or_gt_of_ne ne with n|p
      · exact (sin_neg_of_neg_of_neg_pi_lt n (abs_lt.mp small).1).ne
      · exact (sin_pos_of_pos_of_lt_pi p (abs_lt.mp small).2).ne'
    have im : (Complex.exp (b/c₀) - 1).im = exp (b.re/c₀) * sin (b.im/c₀) := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im]
    have im_ne : (Complex.exp (b/c₀) - 1).im ≠ 0 := by
      rw [im]
      exact mul_ne_zero (exp_pos _).ne' sin_ne
    have w_ne : Complex.exp (b/c₀) - 1 ≠ 0 := fun e => im_ne (by rw [e]; rfl)
    have i₂ : ((Λ:ℂ)^2).im = 0 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_im _
    have r₂ : ((Λ:ℂ)^2).re = Λ^2 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    unfold cmass2
    rw [Complex.div_im, i₂, r₂, zero_mul, zero_div, zero_sub, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero (pow_pos hΛ 2).ne' im_ne) (Complex.normSq_pos.mpr w_ne).ne'

theorem edge {c₀ : ℝ} (hc : 0 < c₀) (Λ x : ℝ) :
    cmass2 c₀ Λ ((x:ℂ) + ((π*c₀ : ℝ):ℂ) * Complex.I) =
      ((-(Λ^2 / (exp (x/c₀) + 1)) : ℝ) : ℂ) := by
  have c0 : (c₀:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h : ((x:ℂ) + ((π*c₀ : ℝ):ℂ) * Complex.I) / (c₀:ℂ) =
      ((x/c₀ : ℝ):ℂ) + (π:ℂ) * Complex.I := by
    push_cast
    field_simp
  unfold cmass2
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  rw [mul_neg_one, ← neg_add', div_neg]

def width (c₀ : ℝ) : ℝ := π * c₀

theorem rate_of_width {c₀ : ℝ} (hc : 0 < c₀) : π / (2 * width c₀) = 1 / (2*c₀) := by
  unfold width
  have := pi_pos
  field_simp

theorem sphere_width : width (1/(4*π)) = 1/4 := by
  unfold width
  have := pi_pos
  field_simp

theorem sphere_rate : π / (2 * width (1/(4*π))) = 2*π := by
  rw [sphere_width]
  ring

def oneLoop (cA : ℝ) : ℝ := 11 * cA / (48 * π^2)

theorem width_pos_iff (cA : ℝ) : 0 < width (oneLoop cA) ↔ 0 < cA := by
  unfold width oneLoop
  have p := pi_pos
  have e : π * (11 * cA / (48 * π^2)) = 11/(48*π) * cA := by
    field_simp
  rw [e]
  exact ⟨fun h => by
    by_contra! n
    have : 11/(48*π) * cA ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) n
    linarith only [h,this],fun h => by positivity⟩

theorem abelian_width : width (oneLoop 0) = 0 := by
  unfold width oneLoop
  simp

theorem su2_width : 4 * width (oneLoop 2) = 11 / (6*π) := by
  unfold width oneLoop
  have := pi_pos
  field_simp
  ring

def four (Λ M : ℝ) : ℝ := Λ^2 - M * log (1 + Λ^2/M)

theorem four_lt {Λ M : ℝ} (hΛ : 0 < Λ) (hM : 0 < M) : four Λ M < Λ^2 := by
  have q : 0 < Λ^2/M := div_pos (pow_pos hΛ 2) hM
  have l : 0 < log (1 + Λ^2/M) := log_pos (by linarith only [q])
  unfold four
  linarith only [mul_pos hM l]

theorem four_pos {Λ M : ℝ} (hΛ : 0 < Λ) (hM : 0 < M) : 0 < four Λ M := by
  have q : 0 < Λ^2/M := div_pos (pow_pos hΛ 2) hM
  have l := Real.log_lt_sub_one_of_pos (by linarith only [q] : 0 < 1 + Λ^2/M)
    (by linarith only [q])
  have c := div_mul_cancel₀ (Λ^2) hM.ne'
  unfold four
  nlinarith only [l,c,hM]

theorem four_critical {Λ b : ℝ} (hΛ : 0 < Λ) (hb : Λ^2 ≤ b) {M : ℝ} (hM : 0 < M) :
    four Λ M ≠ b :=
  ((four_lt hΛ hM).trans_le hb).ne

def freeRemainder (R : ℂ) : ℂ := 1/(1 - Complex.exp (-R)) - 1

theorem free_small {R : ℂ} (h : log 2 ≤ R.re) : ‖freeRemainder R‖ ≤ 2 * exp (-R.re) := by
  have n : ‖Complex.exp (-R)‖ = exp (-R.re) := by
    rw [Complex.norm_exp, Complex.neg_re]
  have half : exp (-R.re) ≤ 1/2 := by
    have e : exp (-R.re) ≤ exp (-(log 2)) := exp_le_exp.mpr (by linarith only [h])
    have v : exp (-(log 2)) = 1/2 := by
      rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2), one_div]
    exact e.trans_eq v
  have low : 1/2 ≤ ‖1 - Complex.exp (-R)‖ := by
    have t := norm_sub_norm_le (1:ℂ) (Complex.exp (-R))
    rw [norm_one, n] at t
    linarith only [t,half]
  have ne : 1 - Complex.exp (-R) ≠ 0 := fun e => by
    rw [e, norm_zero] at low
    norm_num at low
  have id : freeRemainder R = Complex.exp (-R) / (1 - Complex.exp (-R)) := by
    unfold freeRemainder
    field_simp
    ring
  rw [id, norm_div, n, div_le_iff₀ (by linarith only [low])]
  nlinarith only [low,exp_pos (-R.re)]

theorem free_zone {C : ℝ} (hC : 1 ≤ C) {R : ℂ} (h : C * log (2 + ‖R‖) ≤ R.re) :
    ‖freeRemainder R‖ ≤ 2 * exp (-R.re) := by
  refine free_small ?_
  have l : log 2 ≤ log (2 + ‖R‖) :=
    log_le_log (by norm_num) (by linarith only [norm_nonneg R])
  have l0 : 0 ≤ log (2 + ‖R‖) := (log_nonneg (by norm_num)).trans l
  nlinarith only [h,l,l0,hC]

theorem free_edge : ¬ ∃ (K : ℝ) (m : ℕ), ∀ R : ℂ, 0 < R.re →
    ‖freeRemainder R‖ ≤ K * (1 + ‖R‖)^m := by
  rintro ⟨K,m,h⟩
  obtain ⟨ε,hε⟩ : ∃ ε : ℝ, ε = 1/(|K| * 2^m + 2) := ⟨_,rfl⟩
  have big : 0 < |K| * 2^m + 2 := by positivity
  have ε0 : 0 < ε := by
    rw [hε]
    exact one_div_pos.mpr big
  have ε1 : ε ≤ 1/2 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [(by positivity : (0:ℝ) ≤ |K| * 2^m)])
  have b := h (ε:ℂ) (by simpa using ε0)
  have nR : ‖(ε:ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg ε0.le]
  rw [nR] at b
  have lt1 : exp (-ε) < 1 := by
    have l := exp_lt_exp.mpr (show -ε < 0 by linarith only [ε0])
    rwa [exp_zero] at l
  have val : freeRemainder (ε:ℂ) = ((exp (-ε) / (1 - exp (-ε)) : ℝ) : ℂ) := by
    have ne : 1 - exp (-ε) ≠ 0 := by linarith only [lt1]
    have ne' : (1:ℂ) - Complex.exp (-(ε:ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
      exact_mod_cast ne
    unfold freeRemainder
    push_cast
    field_simp
    ring
  have ge : 1 - ε ≤ exp (-ε) := by
    have := Real.add_one_le_exp (-ε)
    linarith only [this]
  have small : 1 - exp (-ε) ≤ ε := by linarith only [ge]
  have q : (1-ε)/ε ≤ exp (-ε) / (1 - exp (-ε)) := by
    rw [div_le_div_iff₀ ε0 (by linarith only [lt1])]
    nlinarith only [ge,small,ε0,lt1,ε1]
  have nval : ‖freeRemainder (ε:ℂ)‖ = exp (-ε) / (1 - exp (-ε)) := by
    rw [val, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (exp_pos _).le (by linarith only [lt1]))]
  rw [nval] at b
  have pw : (1+ε)^m ≤ 2^m := pow_le_pow_left₀ (by linarith only [ε0]) (by linarith only [ε1]) m
  have up : K * (1+ε)^m ≤ |K| * 2^m :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left pw (abs_nonneg K))
  have inv : (1-ε)/ε = |K| * 2^m + 1 := by
    rw [hε]
    field_simp
    ring
  linarith only [b,q,up,inv]

end YMMassGap.StripResponse.Benchmark
