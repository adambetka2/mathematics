module

public import MassGap.Bending.Hankel
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Bending.Hankel

def Allowed (v : ℕ → ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ form a b c (v 0) (v 1) (v 2) (v 3) (v 4)

def samples (S : Spectrum) (t h : ℝ) (i : ℕ) :=
  S.D (Square.r t ((i:ℝ)*h))/S.D t

theorem allowed (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 ≤ h) :
    Allowed (samples S t h) := by
  intro a b c
  have hp := S.pos ht
  have he : Square.r t 0 = t := by simp [Square.r,sqrt_sq (S.cut_nonneg.trans ht.le)]
  simp only [samples,Nat.cast_ofNat,Nat.cast_zero,zero_mul,he,Nat.cast_one,one_mul]
  refine le_trans (div_nonneg (positive S ht hh a b c) hp.le) (le_of_eq ?_)
  unfold test form
  ring

def profile (q A B : ℝ) (j : ℕ) := q^j*(1+A*j+B*(j:ℝ)^2)

theorem witness (q A B : ℝ) :
    form (q^2*(1-2*B)) (-2*q) 1
      (profile q A B 0) (profile q A B 1) (profile q A B 2)
      (profile q A B 3) (profile q A B 4) = -4*q^4*B^2 := by
  unfold form profile
  push_cast
  ring

theorem excluded {q B : ℝ} (A : ℝ) (hq : q ≠ 0) (hb : B ≠ 0) :
    ¬ Allowed (profile q A B) := by
  intro h
  have hh := h (q^2*(1-2*B)) (-2*q) 1
  rw [witness] at hh
  have hp := sq_pos_of_ne_zero (pow_ne_zero 2 hq)
  linarith only [hh,mul_pos hp (sq_pos_of_ne_zero hb)]

theorem stability {u v : ℕ → ℝ} {ε : ℝ} (a b c : ℝ)
    (h : ∀ i : ℕ, i ≤ 4 → |u i-v i| ≤ ε) :
    form a b c (u 0) (u 1) (u 2) (u 3) (u 4) ≤
    form a b c (v 0) (v 1) (v 2) (v 3) (v 4) + (|a|+|b|+|c|)^2*ε := by
  have h₀ (x : ℝ) (i : ℕ) (hi : i ≤ 4) : x*(u i-v i) ≤ |x| * ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  have h₁ := h₀ (a*b) 1 (by decide)
  have h₂ := h₀ (a*c) 2 (by decide)
  have h₃ := h₀ (b*c) 3 (by decide)
  rw [abs_mul] at h₁ h₂ h₃
  have h₄ (x : ℝ) (i : ℕ) (hi : i ≤ 4) : x^2*(u i-v i) ≤ x^2*ε := by
    have he := h₀ (x^2) i hi
    rw [abs_pow,sq_abs] at he
    exact he
  unfold form
  linarith only [h₁,h₂,h₃,h₄ a 0 (by decide),h₄ b 2 (by decide),h₄ c 4 (by decide),
    congrArg (fun r => r*ε) (sq_abs a),congrArg (fun r => r*ε) (sq_abs b),
    congrArg (fun r => r*ε) (sq_abs c)]

theorem robust {v : ℕ → ℝ} {q A B ε : ℝ} (hv : Allowed v)
    (h : ∀ i : ℕ, i ≤ 4 → |v i-profile q A B i| ≤ ε) :
    4*q^4*B^2 ≤ (|q^2*(1-2*B)|+|-2*q|+1)^2*ε := by
  have hl := (hv _ _ _).trans (stability (q^2*(1-2*B)) (-2*q) 1 h)
  rw [witness,abs_one] at hl
  linarith

theorem shear_error {v : ℕ → ℝ} (hv : Allowed v) (A : ℝ) :
    ∃ i : ℕ, i ≤ 4 ∧ 1/6000 < |v i-profile (exp (-1)) A (1/11) i| := by
  by_contra! h
  have hh := robust hv h
  have hl : 367/1000 ≤ exp (-1) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  have hu : exp (-1) ≤ 368/1000 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith only [Real.exp_one_gt_d9]
  have hp := exp_pos (-1)
  have hc : 0 ≤ (1:ℝ)-2*(1/11) := by norm_num
  rw [abs_of_nonneg (by positivity : 0 ≤ exp (-1)^2*(1-2*(1/11))),
      abs_of_nonpos (by linarith : -2*exp (-1) ≤ 0)] at hh
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 367/1000) hl 4
  have hn := pow_le_pow_left₀ hp.le hu 2
  have hz : exp (-1)^2*(1-2*(1/11)) + -(-2*exp (-1)) + 1 ≤
      (368/1000:ℝ)^2*(1-2*(1/11))+2*(368/1000)+1 := by linarith
  linarith only [hh,ht,pow_le_pow_left₀ (by linarith only [mul_nonneg (sq_nonneg (exp (-1))) hc,hp]) hz 2]

theorem gaussian (q : ℝ) : Allowed (fun i => q^i) := by
  intro a b c
  unfold form
  exact le_trans (sq_nonneg (a+b*q+c*q^2)) (le_of_eq (by ring))

end YMMassGap.Bending.Hankel
