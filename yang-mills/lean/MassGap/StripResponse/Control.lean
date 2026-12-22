module

public import MassGap.StripResponse.Corridor
public import MassGap.StripResponse.Benchmark

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology

namespace YMMassGap.StripResponse.Benchmark

def size (c₀ : ℝ) (k : ℕ) (b : ℝ) : ℝ := 3^(k+1) * exp (-(b/(2*c₀)))

theorem size_succ (c₀ : ℝ) (k : ℕ) (b : ℝ) : size c₀ (k+1) b = 3 * size c₀ k b := by
  unfold size
  ring

theorem size_cont (c₀ : ℝ) (k : ℕ) : Continuous (size c₀ k) :=
  continuous_const.mul (continuous_id.div_const _).neg.rexp

theorem size_deriv (c₀ : ℝ) (k : ℕ) (b : ℝ) :
    HasDerivAt (size c₀ k) (-(size c₀ k b / (2*c₀))) b := by
  have g : HasDerivAt (fun b : ℝ => -(b/(2*c₀))) (-(1/(2*c₀))) b :=
    ((hasDerivAt_id b).div_const _).neg
  have h : HasDerivAt (fun b : ℝ => (3:ℝ)^(k+1) * exp (-(b/(2*c₀))))
      ((3:ℝ)^(k+1) * (exp (-(b/(2*c₀))) * -(1/(2*c₀)))) b := g.exp.const_mul _
  have e : -(size c₀ k b / (2*c₀)) = (3:ℝ)^(k+1) * (exp (-(b/(2*c₀))) * -(1/(2*c₀))) := by
    unfold size
    ring
  rw [e]
  exact h

theorem size_exp (c₀ : ℝ) (k : ℕ) (b : ℝ) :
    size c₀ k b = exp ((k+1) * log 3 - b/(2*c₀)) := by
  have p : (3:ℝ)^(k+1) = exp (((k:ℝ)+1) * log 3) := by
    have h := Real.exp_natCast_mul (k+1) (log 3)
    rw [exp_log (by norm_num : (0:ℝ) < 3)] at h
    rw [← h]
    push_cast
    rfl
  unfold size
  rw [p, ← exp_add]
  congr 1

def model (c₀ : ℝ) : Readings where
  r k b := 3/2000 * exp (1 - size c₀ k b)
  cont k := continuous_const.mul (continuous_const.sub (size_cont c₀ k)).rexp
  low k := by
    have s : (1:ℝ) < size c₀ k 0 := by
      unfold size
      rw [zero_div, neg_zero, exp_zero, mul_one]
      exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    have e : exp (1 - size c₀ k 0) < 1 := by
      have l := exp_lt_exp.mpr (show 1 - size c₀ k 0 < 0 by linarith only [s])
      rwa [exp_zero] at l
    linarith only [e]
  next k b h := by
    have one : 1 ≤ size c₀ k b := by
      have a := Real.add_one_le_exp (1 - size c₀ k b)
      linarith only [a,h]
    rw [size_succ]
    have m : exp (1 - 3 * size c₀ k b) ≤ exp (-2) := exp_le_exp.mpr (by linarith only [one])
    have t : exp (-2:ℝ) ≤ 1/3 := by
      have a := Real.add_one_le_exp (2:ℝ)
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [a])
    linarith only [m,t]

theorem model_deriv (c₀ : ℝ) (k : ℕ) (b : ℝ) :
    HasDerivAt ((model c₀).r k)
      (3/2000 * (exp (1 - size c₀ k b) * (size c₀ k b / (2*c₀)))) b := by
  have h := ((size_deriv c₀ k b).const_sub 1).exp.const_mul (3/2000 : ℝ)
  rw [neg_neg] at h
  exact h

theorem model_response {c₀ : ℝ} (hc : 0 < c₀) (k : ℕ) (b : ℝ) :
    3/2000 * (exp (1 - size c₀ k b) * (size c₀ k b / (2*c₀))) ≤ 3/(4000*c₀) := by
  have a := Real.add_one_le_exp (size c₀ k b - 1)
  have m := mul_le_mul_of_nonneg_right a (exp_pos (1 - size c₀ k b)).le
  rw [← exp_add] at m
  have z : size c₀ k b - 1 + (1 - size c₀ k b) = 0 := by ring
  rw [z, exp_zero] at m
  have e : 3/2000 * (exp (1 - size c₀ k b) * (size c₀ k b / (2*c₀))) =
      3/(4000*c₀) * ((size c₀ k b - 1 + 1) * exp (1 - size c₀ k b)) := by
    field_simp
    ring
  rw [e]
  have p : 0 < 3/(4000*c₀) := by positivity
  exact (mul_le_mul_of_nonneg_left m p.le).trans_eq (mul_one _)

theorem model_corridor {c₀ : ℝ} (hc : 0 < c₀) (B : ℝ) :
    (model c₀).Corridor B fun _ => 3/(4000*c₀) := by
  intro k x y _ hxy _ _
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
    ((model c₀).cont k).continuousOn
    (fun z _ => (model_deriv c₀ k z).differentiableAt.differentiableWithinAt)
    (fun z _ => ?_) x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  rw [(model_deriv c₀ k z).deriv]
  exact model_response hc k z

theorem model_passes {c₀ : ℝ} (hc : 0 < c₀) {b : ℝ} (hb : 0 ≤ b) {m : ℕ}
    (hm : 3*b/(4*c₀) < m) : (model c₀).r m b ≤ 3/2000 := by
  refine (model c₀).length_bound (B := b) (C := 3/(4000*c₀)) (by positivity)
    (model_corridor hc b) ⟨hb,le_rfl⟩ ?_
  have e : 1000 * b * (3/(4000*c₀)) = 3*b/(4*c₀) := by
    field_simp
    ring
  rw [e]
  exact hm

theorem model_exact (c₀ : ℝ) (k : ℕ) (b : ℝ) :
    (model c₀).r k b ≤ 3/2000 ↔ b/(2*c₀) ≤ (k+1) * log 3 := by
  change 3/2000 * exp (1 - size c₀ k b) ≤ 3/2000 ↔ _
  constructor
  · intro h
    have a := Real.add_one_le_exp (1 - size c₀ k b)
    have one : 1 ≤ size c₀ k b := by linarith only [a,h]
    rw [size_exp] at one
    by_contra! neg
    have l := exp_lt_exp.mpr (show (k+1) * log 3 - b/(2*c₀) < 0 by linarith only [neg])
    rw [exp_zero] at l
    linarith only [l,one]
  · intro h
    have one : 1 ≤ size c₀ k b := by
      rw [size_exp]
      have l := exp_le_exp.mpr (show (0:ℝ) ≤ (k+1) * log 3 - b/(2*c₀) by linarith only [h])
      rwa [exp_zero] at l
    have e : exp (1 - size c₀ k b) ≤ 1 := by
      have l := exp_le_exp.mpr (show 1 - size c₀ k b ≤ 0 by linarith only [one])
      rwa [exp_zero] at l
    linarith only [e]

theorem model_absorbs {c₀ : ℝ} (hc : 0 < c₀) (B : ℝ) :
    (model c₀).Absorbs B fun _ => 2 * c₀ * log 3 := by
  intro k b δ _ _ small _ pass
  have small : δ ≤ 2 * c₀ * log 3 := small
  rw [model_exact] at pass ⊢
  rw [div_le_iff₀ (by positivity)] at pass ⊢
  push_cast
  linarith only [pass,small]

theorem model_flat {c₀ b : ℝ} (hc : 0 < c₀) (k : ℕ) (h : 2 * c₀ * ((k+1) * log 3) < b) :
    3/2000 < (model c₀).r k b := by
  by_contra! pass
  have e := (model_exact c₀ k b).mp pass
  rw [div_le_iff₀ (by positivity)] at e
  linarith only [e,h]

def csize (c₀ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (((3:ℝ)^(k+1) : ℝ) : ℂ) * Complex.exp (-(z / ((2*c₀ : ℝ) : ℂ)))

theorem csize_norm (c₀ : ℝ) (k : ℕ) (z : ℂ) : ‖csize c₀ k z‖ = size c₀ k z.re := by
  unfold csize size
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
    Complex.neg_re, Complex.div_ofReal_re]

theorem csize_re (c₀ : ℝ) (k : ℕ) (z : ℂ) :
    (csize c₀ k z).re = size c₀ k z.re * cos (z.im/(2*c₀)) := by
  unfold csize size
  rw [Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_re, Complex.neg_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, cos_neg]
  ring

theorem csize_strip {c₀ : ℝ} (hc : 0 < c₀) (k : ℕ) {z : ℂ} (h : |z.im| < width c₀) :
    0 < (csize c₀ k z).re := by
  rw [csize_re]
  have s : 0 < size c₀ k z.re := by
    unfold size
    positivity
  refine mul_pos s (cos_pos_of_mem_Ioo ?_)
  unfold width at h
  have b := abs_lt.mp h
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [b.1]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [b.2]

theorem csize_edge {c₀ : ℝ} (hc : 0 < c₀) (k : ℕ) {z : ℂ} (h : z.im = width c₀) :
    (csize c₀ k z).re = 0 := by
  rw [csize_re, h]
  have e : width c₀ / (2*c₀) = π/2 := by
    unfold width
    field_simp
  rw [e, cos_pi_div_two, mul_zero]

end YMMassGap.StripResponse.Benchmark
