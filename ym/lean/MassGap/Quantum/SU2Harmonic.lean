module

public import MassGap.Defs
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace YMMassGap

theorem chebyshevU_mul_one (m : ℕ) (x : ℝ) :
    chebyshevU 1 x * chebyshevU (m + 1) x = chebyshevU (m + 2) x + chebyshevU m x := by
  simp only [chebyshevU]
  ring

theorem chebyshevU_cos_mul_sin : ∀ (m : ℕ) (θ : ℝ),
    chebyshevU m (Real.cos θ) * Real.sin θ = Real.sin (((m : ℝ) + 1) * θ)
  | 0, θ => by simp [chebyshevU]
  | 1, θ => by
    simp only [chebyshevU, Nat.cast_one]
    have h := Real.sin_two_mul θ
    have h2 : ((1 : ℝ) + 1) * θ = 2 * θ := by ring
    rw [h2, h]
    ring
  | m + 2, θ => by
    have h1 := chebyshevU_cos_mul_sin (m + 1) θ
    have h0 := chebyshevU_cos_mul_sin m θ
    have hadd : Real.sin ((((m + 2 : ℕ) : ℝ) + 1) * θ) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * θ) * Real.cos θ +
        Real.cos ((((m + 1 : ℕ) : ℝ) + 1) * θ) * Real.sin θ := by
      rw [← Real.sin_add]
      congr 1
      push_cast
      ring
    have hsub : Real.sin (((m : ℝ) + 1) * θ) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * θ) * Real.cos θ -
        Real.cos ((((m + 1 : ℕ) : ℝ) + 1) * θ) * Real.sin θ := by
      rw [← Real.sin_sub]
      congr 1
      push_cast
      ring
    simp only [chebyshevU]
    linear_combination 2 * Real.cos θ * h1 - h0 - hadd - hsub

theorem chebyshevU_one : ∀ (m : ℕ), chebyshevU m 1 = (m : ℝ) + 1
  | 0 => by simp [chebyshevU]
  | 1 => by simp [chebyshevU]; norm_num
  | m + 2 => by
    have h1 := chebyshevU_one (m + 1)
    have h0 := chebyshevU_one m
    simp only [chebyshevU]
    push_cast at h1 ⊢
    linarith

theorem chebyshevU_neg : ∀ (m : ℕ) (x : ℝ), chebyshevU m (-x) = (-1 : ℝ) ^ m * chebyshevU m x
  | 0, _ => by simp [chebyshevU]
  | 1, x => by simp [chebyshevU]
  | m + 2, x => by
    have h1 := chebyshevU_neg (m + 1) x
    have h0 := chebyshevU_neg m x
    simp only [chebyshevU, h1, h0, pow_succ]
    ring

theorem chebyshevU_neg_one (m : ℕ) : chebyshevU m (-1) = (-1 : ℝ) ^ m * ((m : ℝ) + 1) := by
  rw [chebyshevU_neg, chebyshevU_one]

theorem chebyshevU_continuous : ∀ (m : ℕ), Continuous (chebyshevU m)
  | 0 => by
    change Continuous (fun _ : ℝ => (1 : ℝ))
    exact continuous_const
  | 1 => by
    change Continuous (fun x : ℝ => 2 * x)
    exact continuous_const.mul continuous_id
  | m + 2 => by
    have h1 := chebyshevU_continuous (m + 1)
    have h0 := chebyshevU_continuous m
    change Continuous (fun x : ℝ => 2 * x * chebyshevU (m + 1) x - chebyshevU m x)
    exact ((continuous_const.mul continuous_id).mul h1).sub h0

theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ := by
      rw [← Real.sin_add]
      congr 1
      push_cast
      ring
    calc
      |Real.sin (((n + 1 : ℕ) : ℝ) * θ)|
          ≤ |Real.sin ((n : ℝ) * θ) * Real.cos θ| + |Real.cos ((n : ℝ) * θ) * Real.sin θ| := by
            rw [hsplit]
            exact abs_add_le _ _
      _ = |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| := by
            rw [abs_mul, abs_mul]
      _ ≤ ((n : ℝ) * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
            · exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := by
            push_cast
            ring

theorem abs_sin_nat_mul_lt {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    |Real.sin ((n : ℝ) * θ)| < (n : ℝ) * Real.sin θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hcos_lt : |Real.cos θ| < 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    have hsin_sq : 0 < (Real.sin θ) ^ 2 := sq_pos_of_pos hsin
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Real.sin ((2 : ℝ) * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [Nat.cast_ofNat, h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hsin]
    nlinarith
  | succ k hk ih =>
    have hsplit : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [← Real.sin_add]
      congr 1
      push_cast
      ring
    have h1 : |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((k : ℝ) * θ)| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have h2 : |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| ≤ Real.sin θ := by
      rw [abs_of_pos hsin]
      exact mul_le_of_le_one_left hsin.le (Real.abs_cos_le_one _)
    calc
      |Real.sin (((k + 1 : ℕ) : ℝ) * θ)|
          ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := by
            rw [hsplit]
            exact abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
            rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * θ)| + Real.sin θ := add_le_add h1 h2
      _ < (k : ℝ) * Real.sin θ + Real.sin θ := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * Real.sin θ := by push_cast; ring

theorem abs_chebyshevU_cos_le (m : ℕ) (θ : ℝ) :
    |chebyshevU m (Real.cos θ)| ≤ (m : ℝ) + 1 := by
  by_cases hsin : Real.sin θ = 0
  · have hsq : (Real.cos θ) ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      rw [hsin] at h
      linarith
    have hcos : Real.cos θ = 1 ∨ Real.cos θ = -1 := sq_eq_one_iff.mp hsq
    rcases hcos with hcos | hcos
    · rw [hcos, chebyshevU_one, abs_of_nonneg (by positivity)]
    · rw [hcos, chebyshevU_neg_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
  · have hpos : 0 < |Real.sin θ| := abs_pos.mpr hsin
    have hmul : |chebyshevU m (Real.cos θ)| * |Real.sin θ| ≤ ((m : ℝ) + 1) * |Real.sin θ| := by
      rw [← abs_mul, chebyshevU_cos_mul_sin]
      simpa [Nat.cast_add, Nat.cast_one] using abs_sin_nat_mul_le (m + 1) θ
    exact le_of_mul_le_mul_right hmul hpos

theorem abs_chebyshevU_cos_lt {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    |chebyshevU m (Real.cos θ)| < (m : ℝ) + 1 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hmul : |chebyshevU m (Real.cos θ)| * Real.sin θ < ((m : ℝ) + 1) * Real.sin θ := by
    rw [← abs_of_pos hsin, ← abs_mul, chebyshevU_cos_mul_sin, abs_of_pos hsin]
    simpa [Nat.cast_add, Nat.cast_one] using abs_sin_nat_mul_lt (by omega : 2 ≤ m + 1) h0 hpi
  exact lt_of_mul_lt_mul_right hmul hsin.le

theorem abs_chebyshevU_le_of_abs_le_one (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |chebyshevU m x| ≤ (m : ℝ) + 1 := by
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rw [← Real.cos_arccos hx1 hx2]
  exact abs_chebyshevU_cos_le m (Real.arccos x)

theorem abs_su2Char_le (m : ℕ) (g : SU2) : |su2Char m g| ≤ (m : ℝ) + 1 :=
  abs_chebyshevU_le_of_abs_le_one m (SU2.abs_normTrace_le_one g)

theorem su2Weyl_intervalIntegrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    IntervalIntegrable (fun θ => (Real.sin θ) ^ 2 * f (Real.cos θ)) volume 0 Real.pi := by
  refine ContinuousOn.intervalIntegrable ?_
  have hcos : ContinuousOn (fun θ => f (Real.cos θ)) (uIcc 0 Real.pi) :=
    hf.comp Real.continuous_cos.continuousOn fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  exact ((Real.continuous_sin.pow 2).continuousOn).mul hcos

private lemma integral_cos_int_mul_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun t => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have hd2 : HasDerivAt (fun t => Real.sin ((k : ℝ) * t)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
        (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hd1
      have hd3 := hd2.div_const (k : ℝ)
      have hsimp : Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * θ) :=
        mul_div_cancel_right₀ _ hkr
      rwa [hsimp] at hd3
    have hint : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sin_int_mul_pi k]

theorem su2_char_orthonormal (m k : ℕ) :
    su2WeylIntegral (fun x => chebyshevU m x * chebyshevU k x) = if m = k then 1 else 0 := by
  unfold su2WeylIntegral
  have hpoint : ∀ θ : ℝ,
      (Real.sin θ) ^ 2 * (chebyshevU m (Real.cos θ) * chebyshevU k (Real.cos θ)) =
      (1 / 2 : ℝ) *
        (Real.cos ((((m : ℤ) - (k : ℤ)) : ℝ) * θ) -
         Real.cos ((((m + k + 2 : ℕ) : ℤ) : ℝ) * θ)) := by
    intro θ
    have hm := chebyshevU_cos_mul_sin m θ
    have hk := chebyshevU_cos_mul_sin k θ
    have hprod : (Real.sin θ) ^ 2 * (chebyshevU m (Real.cos θ) * chebyshevU k (Real.cos θ)) =
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ) := by
      rw [← hm, ← hk]
      ring
    rw [hprod]
    have hsub : Real.cos ((((m : ℤ) - (k : ℤ)) : ℝ) * θ) =
        Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * θ) +
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ) := by
      rw [← Real.cos_sub]
      congr 1
      push_cast
      ring
    have hadd : Real.cos ((((m + k + 2 : ℕ) : ℤ) : ℝ) * θ) =
        Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * θ) -
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ) := by
      rw [← Real.cos_add]
      congr 1
      push_cast
      ring
    linarith
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun θ => Real.cos ((((m : ℤ) - (k : ℤ)) : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ => Real.cos ((((m + k + 2 : ℕ) : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hI1 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (k : ℤ)) : ℝ) * θ) =
      if (m : ℤ) - (k : ℤ) = 0 then Real.pi else 0 := by
    simpa [Int.cast_sub] using integral_cos_int_mul_pi ((m : ℤ) - (k : ℤ))
  have hI2 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m + k + 2 : ℕ) : ℤ) : ℝ) * θ) = 0 := by
    rw [integral_cos_int_mul_pi ((m + k + 2 : ℕ) : ℤ)]
    have hne : ((m + k + 2 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  rw [hI1, hI2]
  by_cases hmk : m = k
  · subst hmk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [sub_self, ↓reduceIte, sub_zero]
    field_simp
  · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
    simp [hmk, hne]

theorem su2WeylIntegral_one : su2WeylIntegral (fun _ => 1) = 1 := by
  simpa [chebyshevU] using su2_char_orthonormal 0 0

theorem su2WeylIntegral_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) :
    0 ≤ su2WeylIntegral f := by
  unfold su2WeylIntegral
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => ?_
  exact mul_nonneg (sq_nonneg _) (hf _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)

theorem su2WeylIntegral_smul (c : ℝ) (f : ℝ → ℝ) :
    su2WeylIntegral (fun x => c * f x) = c * su2WeylIntegral f := by
  unfold su2WeylIntegral
  have h : (fun θ => (Real.sin θ) ^ 2 * (c * f (Real.cos θ))) =
      fun θ => c * ((Real.sin θ) ^ 2 * f (Real.cos θ)) := by
    funext θ
    ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

theorem su2WeylIntegral_add {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    su2WeylIntegral (fun x => f x + g x) = su2WeylIntegral f + su2WeylIntegral g := by
  unfold su2WeylIntegral
  have h : (fun θ => (Real.sin θ) ^ 2 * (f (Real.cos θ) + g (Real.cos θ))) =
      fun θ => (Real.sin θ) ^ 2 * f (Real.cos θ) + (Real.sin θ) ^ 2 * g (Real.cos θ) := by
    funext θ
    ring
  rw [h, intervalIntegral.integral_add (su2Weyl_intervalIntegrable hf) (su2Weyl_intervalIntegrable hg)]
  ring

theorem su2WeylIntegral_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    su2WeylIntegral (fun x => f x - g x) = su2WeylIntegral f - su2WeylIntegral g := by
  unfold su2WeylIntegral
  have h : (fun θ => (Real.sin θ) ^ 2 * (f (Real.cos θ) - g (Real.cos θ))) =
      fun θ => (Real.sin θ) ^ 2 * f (Real.cos θ) - (Real.sin θ) ^ 2 * g (Real.cos θ) := by
    funext θ
    ring
  rw [h, intervalIntegral.integral_sub (su2Weyl_intervalIntegrable hf) (su2Weyl_intervalIntegrable hg)]
  ring

theorem su2WeylIntegral_mono {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hfg : ∀ x ∈ Icc (-1 : ℝ) 1, f x ≤ g x) :
    su2WeylIntegral f ≤ su2WeylIntegral g := by
  unfold su2WeylIntegral
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (su2Weyl_intervalIntegrable hf) (su2Weyl_intervalIntegrable hg) fun θ _ => ?_
  exact mul_le_mul_of_nonneg_left (hfg _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) (sq_nonneg _)

theorem abs_su2WeylIntegral_le (f : ℝ → ℝ) :
    |su2WeylIntegral f| ≤ su2WeylIntegral (fun x => |f x|) := by
  unfold su2WeylIntegral
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * f (Real.cos θ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |(Real.sin θ) ^ 2 * f (Real.cos θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
    _ = ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * |f (Real.cos θ)| := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]

theorem su2WeylIntegral_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hnonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) (hpos : 0 < f (Real.cos θ₀)) :
    0 < su2WeylIntegral f := by
  unfold su2WeylIntegral
  refine mul_pos (by positivity) ?_
  have hcont : ContinuousOn (fun θ => (Real.sin θ) ^ 2 * f (Real.cos θ)) (Icc 0 Real.pi) :=
    ((Real.continuous_sin.pow 2).continuousOn).mul
      (hf.comp Real.continuous_cos.continuousOn fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  refine intervalIntegral.integral_pos Real.pi_pos hcont ?_ ?_
  · intro θ _
    exact mul_nonneg (sq_nonneg _) (hnonneg _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  · refine ⟨θ₀, ⟨hθ₀.1.le, hθ₀.2.le⟩, ?_⟩
    exact mul_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)) hpos

theorem su2WeylIntegral_tsum {F : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hcont : ∀ n, ContinuousOn (F n) (Icc (-1) 1))
    (hbound : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, |F n x| ≤ M n)
    (hsum : Summable M) :
    su2WeylIntegral (fun x => ∑' n, F n x) = ∑' n, su2WeylIntegral (F n) := by
  unfold su2WeylIntegral
  rw [tsum_mul_left]
  congr 1
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  let G : ℕ → ℝ → ℝ := fun n θ => (Real.sin θ) ^ 2 * F n (Real.cos θ)
  have hG_eq : (fun θ => (Real.sin θ) ^ 2 * ∑' n, F n (Real.cos θ)) =
      fun θ => ∑' n, G n θ := by
    funext θ
    exact tsum_mul_left.symm
  rw [hG_eq]
  have hG_int : ∀ n, Integrable (G n) (volume.restrict (Ioc 0 Real.pi)) := by
    intro n
    have hc : ContinuousOn (G n) (Icc 0 Real.pi) :=
      ((Real.continuous_sin.pow 2).continuousOn).mul
        ((hcont n).comp Real.continuous_cos.continuousOn fun θ _ =>
          ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG_sum : Summable (fun n => ∫ θ in Ioc 0 Real.pi, ‖G n θ‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun θ => norm_nonneg _)
      (fun n => ?_) (hsum.mul_left Real.pi)
    have hle : ∫ θ in Ioc 0 Real.pi, ‖G n θ‖ ≤ ∫ _θ in Ioc 0 Real.pi, M n := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrableOn_const (by simp)) (ae_of_all _ fun θ => ?_)
      have hsin_le : (Real.sin θ) ^ 2 ≤ 1 := by
        have h := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (Real.cos θ)]
      have hFn : |F n (Real.cos θ)| ≤ M n :=
        hbound n (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      calc
        ‖G n θ‖ = (Real.sin θ) ^ 2 * |F n (Real.cos θ)| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ 1 * M n := mul_le_mul hsin_le hFn (abs_nonneg _) zero_le_one
        _ = M n := one_mul _
    calc
      ∫ θ in Ioc 0 Real.pi, ‖G n θ‖ ≤ ∫ _θ in Ioc 0 Real.pi, M n := hle
      _ = Real.pi * M n := by
        simp [Real.pi_pos.le, smul_eq_mul]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum).symm

theorem su2Casimir_nonneg (m : ℕ) : 0 ≤ su2Casimir m := by
  unfold su2Casimir
  positivity

theorem su2Casimir_zero : su2Casimir 0 = 0 := by
  simp [su2Casimir]

theorem su2Casimir_one : su2Casimir 1 = 3 / 4 := by
  simp [su2Casimir]
  norm_num

theorem su2Casimir_ge_one {m : ℕ} (hm : 1 ≤ m) : 3 / 4 ≤ su2Casimir m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold su2Casimir
  nlinarith

theorem su2Casimir_strictMono : StrictMono su2Casimir := by
  intro a b hab
  have h : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  unfold su2Casimir
  nlinarith

def su2HeatTerm (g2 t x : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * chebyshevU m x

def su2HeatKernel (g2 t x : ℝ) : ℝ :=
  ∑' m : ℕ, su2HeatTerm g2 t x m

theorem summable_su2HeatBound {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t)) := by
  set c : ℝ := g2 * t / 4
  have hc : 0 < c := by positivity
  set r : ℝ := Real.exp (-c)
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nonneg]
  have hs0 : Summable (fun m : ℕ => (m : ℝ) ^ 0 * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hr_norm
  have hs1 : Summable (fun m : ℕ => (m : ℝ) ^ 1 * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have hs2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  have hs_dom : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * r ^ m) := by
    have heq : (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * r ^ m) =
        fun m : ℕ => (m : ℝ) ^ 2 * r ^ m + 2 * ((m : ℝ) ^ 1 * r ^ m) + (m : ℝ) ^ 0 * r ^ m := by
      funext m
      ring
    rw [heq]
    exact (hs2.add (hs1.mul_left 2)).add hs0
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs_dom
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hexp : -(g2 / 2) * su2Casimir m * t ≤ -c * (m : ℝ) := by
    unfold su2Casimir
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hgt : 0 < g2 * t := mul_pos hg ht
    have hsq : 0 ≤ (m : ℝ) * (m : ℝ) := mul_self_nonneg _
    dsimp only [c]
    nlinarith
  calc
    Real.exp (-(g2 / 2) * su2Casimir m * t) ≤ Real.exp (-c * (m : ℝ)) := Real.exp_le_exp.mpr hexp
    _ = r ^ m := by
      rw [mul_comm, Real.exp_natCast_mul]

theorem su2HeatKernel_summable {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t)
    {x : ℝ} (hx : |x| ≤ 1) : Summable (su2HeatTerm g2 t x) := by
  refine Summable.of_norm_bounded (summable_su2HeatBound hg ht) fun m => ?_
  have hU : |chebyshevU m x| ≤ (m : ℝ) + 1 := abs_chebyshevU_le_of_abs_le_one m hx
  have h1 : 0 ≤ ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) := by positivity
  rw [Real.norm_eq_abs, su2HeatTerm, abs_mul, abs_of_nonneg h1]
  calc
    ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * |chebyshevU m x|
        ≤ ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hU h1
    _ = ((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t) := by ring

theorem su2HeatKernel_continuousOn {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t) :
    ContinuousOn (su2HeatKernel g2 t) (Icc (-1) 1) := by
  refine continuousOn_tsum (u := fun m : ℕ => ((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t))
    (fun m => ?_) (summable_su2HeatBound hg ht) (fun m x hx => ?_)
  · exact (continuous_const.mul (chebyshevU_continuous m)).continuousOn
  · have hU : |chebyshevU m x| ≤ (m : ℝ) + 1 :=
      abs_chebyshevU_le_of_abs_le_one m (abs_le.mpr hx)
    have h1 : 0 ≤ ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) := by positivity
    rw [Real.norm_eq_abs, su2HeatTerm, abs_mul, abs_of_nonneg h1]
    calc
      ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * |chebyshevU m x|
          ≤ ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hU h1
      _ = ((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t) := by ring

theorem su2HeatKernel_weyl_integral_char {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t) (k : ℕ) :
    su2WeylIntegral (fun x => su2HeatKernel g2 t x * chebyshevU k x) =
      ((k : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir k * t) := by
  have hfun : (fun x => su2HeatKernel g2 t x * chebyshevU k x) =
      fun x => ∑' m : ℕ, su2HeatTerm g2 t x m * chebyshevU k x := by
    funext x
    exact tsum_mul_right.symm
  rw [hfun]
  have hsumM : Summable (fun m : ℕ =>
      ((k : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t))) :=
    (summable_su2HeatBound hg ht).mul_left ((k : ℝ) + 1)
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => su2HeatTerm g2 t x m * chebyshevU k x) (Icc (-1) 1) :=
    fun m => ((continuous_const.mul (chebyshevU_continuous m)).mul
      (chebyshevU_continuous k)).continuousOn
  rw [su2WeylIntegral_tsum (M := fun m : ℕ =>
      ((k : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t)))
      hcont (fun m x hx => ?_) hsumM]
  · have hterm : ∀ m : ℕ,
        su2WeylIntegral (fun x => su2HeatTerm g2 t x m * chebyshevU k x) =
        if m = k then ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) else 0 := by
      intro m
      have hre : (fun x => su2HeatTerm g2 t x m * chebyshevU k x) =
          fun x => (((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t)) *
            (chebyshevU m x * chebyshevU k x) := by
        funext x
        simp only [su2HeatTerm]
        ring
      rw [hre, su2WeylIntegral_smul, su2_char_orthonormal]
      split_ifs <;> simp
    simp_rw [hterm]
    exact tsum_ite_eq k (fun m => ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t))
  · have hUm : |chebyshevU m x| ≤ (m : ℝ) + 1 :=
      abs_chebyshevU_le_of_abs_le_one m (abs_le.mpr hx)
    have hUk : |chebyshevU k x| ≤ (k : ℝ) + 1 :=
      abs_chebyshevU_le_of_abs_le_one k (abs_le.mpr hx)
    have h1 : 0 ≤ ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) := by positivity
    rw [su2HeatTerm, mul_assoc, abs_mul, abs_of_nonneg h1, abs_mul]
    calc
      ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) *
          (|chebyshevU m x| * |chebyshevU k x|)
          ≤ ((m : ℝ) + 1) * Real.exp (-(g2 / 2) * su2Casimir m * t) *
              (((m : ℝ) + 1) * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hUm hUk (abs_nonneg _) (by positivity)) h1
      _ = ((k : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(g2 / 2) * su2Casimir m * t)) := by
            ring

theorem su2HeatKernel_weyl_integral_one {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t) :
    su2WeylIntegral (su2HeatKernel g2 t) = 1 := by
  have h := su2HeatKernel_weyl_integral_char hg ht 0
  simpa [chebyshevU, su2Casimir_zero] using h

theorem su2HeatKernel_spectral_gap {g2 t : ℝ} (hg : 0 < g2) (ht : 0 < t)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(g2 / 2) * su2Casimir k * t) ≤ Real.exp (-(3 * g2 / 8) * t) := by
  refine Real.exp_le_exp.mpr ?_
  have hC := su2Casimir_ge_one hk
  have hgt : 0 < g2 * t := mul_pos hg ht
  nlinarith

def wilsonCharCoeff (β : ℝ) (m : ℕ) : ℝ :=
  su2WeylIntegral (fun x => Real.exp (β * x) * chebyshevU m x)

theorem wilsonCharCoeff_zero_pos (β : ℝ) : 0 < wilsonCharCoeff β 0 := by
  unfold wilsonCharCoeff
  have hfun : (fun x => Real.exp (β * x) * chebyshevU 0 x) = fun x => Real.exp (β * x) := by
    funext x
    simp [chebyshevU]
  rw [hfun]
  have hcont : ContinuousOn (fun x => Real.exp (β * x)) (Icc (-1) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine su2WeylIntegral_pos hcont (fun x _ => (Real.exp_pos _).le)
    (θ₀ := Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩ (Real.exp_pos _)

theorem su2WeylIntegral_id : su2WeylIntegral (fun x => x) = 0 := by
  have hfun : (fun x : ℝ => x) = fun x => (1 / 2 : ℝ) * (chebyshevU 1 x * chebyshevU 0 x) := by
    funext x
    simp [chebyshevU]
  rw [hfun, su2WeylIntegral_smul, su2_char_orthonormal 1 0]
  simp

theorem wilsonCharCoeff_zero_ge_one (β : ℝ) : 1 ≤ wilsonCharCoeff β 0 := by
  unfold wilsonCharCoeff
  have hfun : (fun x => Real.exp (β * x) * chebyshevU 0 x) = fun x => Real.exp (β * x) := by
    funext x
    simp [chebyshevU]
  rw [hfun]
  have hlin_cont : ContinuousOn (fun x => (1 : ℝ) + β * x) (Icc (-1) 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hexp_cont : ContinuousOn (fun x => Real.exp (β * x)) (Icc (-1) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hmono : su2WeylIntegral (fun x => (1 : ℝ) + β * x) ≤
      su2WeylIntegral (fun x => Real.exp (β * x)) :=
    su2WeylIntegral_mono hlin_cont hexp_cont fun x _ => by
      linarith [Real.add_one_le_exp (β * x)]
  have heval : su2WeylIntegral (fun x => (1 : ℝ) + β * x) = 1 := by
    have hmul_cont : ContinuousOn (fun x : ℝ => β * x) (Icc (-1) 1) :=
      (continuous_const.mul continuous_id).continuousOn
    rw [su2WeylIntegral_add continuousOn_const hmul_cont,
      su2WeylIntegral_one, su2WeylIntegral_smul, su2WeylIntegral_id, mul_zero, add_zero]
  linarith

theorem su2WeylIntegral_pow_zero_mul_chebyshevU (m : ℕ) :
    su2WeylIntegral (fun x => x ^ 0 * chebyshevU m x) = if m = 0 then 1 else 0 := by
  have hfun : (fun x : ℝ => x ^ 0 * chebyshevU m x) = fun x => chebyshevU m x * chebyshevU 0 x := by
    funext x
    simp [chebyshevU]
  rw [hfun, su2_char_orthonormal m 0]

theorem su2WeylIntegral_pow_succ_mul_chebyshevU_zero (k : ℕ) :
    su2WeylIntegral (fun x => x ^ (k + 1) * chebyshevU 0 x) =
      (1 / 2 : ℝ) * su2WeylIntegral (fun x => x ^ k * chebyshevU 1 x) := by
  have hfun : (fun x : ℝ => x ^ (k + 1) * chebyshevU 0 x) =
      fun x => (1 / 2 : ℝ) * (x ^ k * chebyshevU 1 x) := by
    funext x
    simp only [chebyshevU, pow_succ]
    ring
  rw [hfun, su2WeylIntegral_smul]

theorem su2WeylIntegral_pow_succ_mul_chebyshevU_succ (k j : ℕ) :
    su2WeylIntegral (fun x => x ^ (k + 1) * chebyshevU (j + 1) x) =
      (1 / 2 : ℝ) *
        (su2WeylIntegral (fun x => x ^ k * chebyshevU (j + 2) x) +
         su2WeylIntegral (fun x => x ^ k * chebyshevU j x)) := by
  have hfun : (fun x : ℝ => x ^ (k + 1) * chebyshevU (j + 1) x) =
      fun x => (1 / 2 : ℝ) * (x ^ k * chebyshevU (j + 2) x + x ^ k * chebyshevU j x) := by
    funext x
    have hcg : 2 * x * chebyshevU (j + 1) x = chebyshevU (j + 2) x + chebyshevU j x :=
      chebyshevU_mul_one j x
    rw [pow_succ]
    linear_combination (1 / 2 : ℝ) * x ^ k * hcg
  rw [hfun, su2WeylIntegral_smul, su2WeylIntegral_add]
  · exact ((continuous_id.pow k).mul (chebyshevU_continuous (j + 2))).continuousOn
  · exact ((continuous_id.pow k).mul (chebyshevU_continuous j)).continuousOn

theorem su2WeylIntegral_pow_mul_chebyshevU_eq_zero :
    ∀ {k m : ℕ}, k < m → su2WeylIntegral (fun x => x ^ k * chebyshevU m x) = 0
  | 0, m, hm => by
    rw [su2WeylIntegral_pow_zero_mul_chebyshevU]
    simp [show m ≠ 0 by omega]
  | k + 1, 0, hm => by omega
  | k + 1, j + 1, hm => by
    rw [su2WeylIntegral_pow_succ_mul_chebyshevU_succ]
    rw [su2WeylIntegral_pow_mul_chebyshevU_eq_zero (by omega : k < j + 2)]
    rw [su2WeylIntegral_pow_mul_chebyshevU_eq_zero (by omega : k < j)]
    ring

theorem su2WeylIntegral_pow_mul_chebyshevU_diag :
    ∀ (m : ℕ), su2WeylIntegral (fun x => x ^ m * chebyshevU m x) = (1 / 2 : ℝ) ^ m
  | 0 => by
    rw [su2WeylIntegral_pow_zero_mul_chebyshevU]
    simp
  | m + 1 => by
    rw [su2WeylIntegral_pow_succ_mul_chebyshevU_succ]
    rw [su2WeylIntegral_pow_mul_chebyshevU_eq_zero (by omega : m < m + 2)]
    rw [su2WeylIntegral_pow_mul_chebyshevU_diag m, zero_add, pow_succ']

theorem su2WeylIntegral_pow_mul_chebyshevU_nonneg :
    ∀ (k m : ℕ), 0 ≤ su2WeylIntegral (fun x => x ^ k * chebyshevU m x)
  | 0, m => by
    rw [su2WeylIntegral_pow_zero_mul_chebyshevU]
    split_ifs <;> norm_num
  | k + 1, 0 => by
    rw [su2WeylIntegral_pow_succ_mul_chebyshevU_zero]
    exact mul_nonneg (by norm_num) (su2WeylIntegral_pow_mul_chebyshevU_nonneg k 1)
  | k + 1, j + 1 => by
    rw [su2WeylIntegral_pow_succ_mul_chebyshevU_succ]
    exact mul_nonneg (by norm_num)
      (add_nonneg (su2WeylIntegral_pow_mul_chebyshevU_nonneg k (j + 2))
        (su2WeylIntegral_pow_mul_chebyshevU_nonneg k j))

private lemma abs_su2WeylIntegral_pow_mul_chebyshevU_le (k m : ℕ) :
    |su2WeylIntegral (fun x => x ^ k * chebyshevU m x)| ≤ (m : ℝ) + 1 := by
  calc
    |su2WeylIntegral (fun x => x ^ k * chebyshevU m x)|
        ≤ su2WeylIntegral (fun x => |x ^ k * chebyshevU m x|) := abs_su2WeylIntegral_le _
    _ ≤ su2WeylIntegral (fun _ => (m : ℝ) + 1) := by
          refine su2WeylIntegral_mono
            (((continuous_id.pow k).mul (chebyshevU_continuous m)).abs.continuousOn)
            continuousOn_const fun x hx => ?_
          have habs : |x| ≤ 1 := abs_le.mpr hx
          rw [abs_mul, abs_pow]
          calc
            |x| ^ k * |chebyshevU m x| ≤ 1 ^ k * ((m : ℝ) + 1) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs k)
                (abs_chebyshevU_le_of_abs_le_one m habs) (abs_nonneg _) (by positivity)
            _ = (m : ℝ) + 1 := by simp
    _ = (m : ℝ) + 1 := by
          have h : (fun _ : ℝ => (m : ℝ) + 1) = fun _ => ((m : ℝ) + 1) * (1 : ℝ) := by
            funext _
            ring
          rw [h, su2WeylIntegral_smul, su2WeylIntegral_one, mul_one]

theorem wilsonCharCoeff_eq_tsum (β : ℝ) (m : ℕ) :
    wilsonCharCoeff β m =
      ∑' k : ℕ, (β ^ k / (Nat.factorial k : ℝ)) *
        su2WeylIntegral (fun x => x ^ k * chebyshevU m x) := by
  unfold wilsonCharCoeff
  have hexp : ∀ x : ℝ, Real.exp (β * x) = ∑' k : ℕ, (β * x) ^ k / (Nat.factorial k : ℝ) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (β * x)).tsum_eq.symm
  have hfun : (fun x => Real.exp (β * x) * chebyshevU m x) =
      fun x => ∑' k : ℕ, ((β * x) ^ k / (Nat.factorial k : ℝ)) * chebyshevU m x := by
    funext x
    rw [hexp x, tsum_mul_right]
  rw [hfun]
  have hsumM : Summable (fun k : ℕ => ((m : ℝ) + 1) * (|β| ^ k / (Nat.factorial k : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp |β|).summable.mul_left ((m : ℝ) + 1)
  have hcont : ∀ k : ℕ, ContinuousOn
      (fun x => ((β * x) ^ k / (Nat.factorial k : ℝ)) * chebyshevU m x) (Icc (-1) 1) :=
    fun k => ((((continuous_const.mul continuous_id).pow k).div_const _).mul
      (chebyshevU_continuous m)).continuousOn
  rw [su2WeylIntegral_tsum (M := fun k : ℕ => ((m : ℝ) + 1) * (|β| ^ k / (Nat.factorial k : ℝ)))
      hcont (fun k x hx => ?_) hsumM]
  · refine tsum_congr fun k => ?_
    have hre : (fun x => ((β * x) ^ k / (Nat.factorial k : ℝ)) * chebyshevU m x) =
        fun x => (β ^ k / (Nat.factorial k : ℝ)) * (x ^ k * chebyshevU m x) := by
      funext x
      rw [mul_pow]
      ring
    rw [hre, su2WeylIntegral_smul]
  · have habs : |x| ≤ 1 := abs_le.mpr hx
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hfac]
    calc
      (|β| * |x|) ^ k / (Nat.factorial k : ℝ) * |chebyshevU m x|
          ≤ (|β| * 1) ^ k / (Nat.factorial k : ℝ) * ((m : ℝ) + 1) := by
            refine mul_le_mul ?_ (abs_chebyshevU_le_of_abs_le_one m habs)
              (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left habs (abs_nonneg _)) k)
              hfac.le
      _ = ((m : ℝ) + 1) * (|β| ^ k / (Nat.factorial k : ℝ)) := by ring

private lemma factorial_mul_factorial_le (k m : ℕ) :
    (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) ≤ (Nat.factorial (k + m) : ℝ) := by
  have hchoose : 1 ≤ Nat.choose (k + m) k := Nat.choose_pos (Nat.le_add_right k m)
  have hnat : Nat.factorial k * Nat.factorial m ≤ Nat.factorial (k + m) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at hmul
    calc
      Nat.factorial k * Nat.factorial m
          = 1 * (Nat.factorial k * Nat.factorial m) := (one_mul _).symm
      _ ≤ Nat.choose (k + m) k * (Nat.factorial k * Nat.factorial m) :=
            Nat.mul_le_mul_right _ hchoose
      _ = Nat.choose (k + m) k * Nat.factorial k * Nat.factorial m := by ring
      _ = Nat.factorial (k + m) := hmul
  exact_mod_cast hnat

theorem abs_wilsonCharCoeff_le_abs (β : ℝ) (m : ℕ) :
    |wilsonCharCoeff β m| ≤
      ((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ)) * Real.exp |β| := by
  rw [wilsonCharCoeff_eq_tsum β m]
  let a : ℕ → ℝ := fun k =>
    (β ^ k / (Nat.factorial k : ℝ)) * su2WeylIntegral (fun x => x ^ k * chebyshevU m x)
  have ha_zero : ∀ k < m, a k = 0 := fun k hk => by
    simp [a, su2WeylIntegral_pow_mul_chebyshevU_eq_zero hk]
  have ha_summable : Summable a := by
    refine Summable.of_norm_bounded
      ((NormedSpace.expSeries_div_hasSum_exp |β|).summable.mul_left ((m : ℝ) + 1)) fun k => ?_
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [Real.norm_eq_abs]
    dsimp only [a]
    rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac]
    calc
      |β| ^ k / (Nat.factorial k : ℝ) * |su2WeylIntegral (fun x => x ^ k * chebyshevU m x)|
          ≤ |β| ^ k / (Nat.factorial k : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (abs_su2WeylIntegral_pow_mul_chebyshevU_le k m) (by positivity)
      _ = ((m : ℝ) + 1) * (|β| ^ k / (Nat.factorial k : ℝ)) := by ring
  have hshift : (∑' k : ℕ, a k) = ∑' k : ℕ, a (k + m) := by
    rw [← Summable.sum_add_tsum_nat_add m ha_summable]
    have hzero : (∑ k ∈ Finset.range m, a k) = 0 :=
      Finset.sum_eq_zero fun k hk => ha_zero k (Finset.mem_range.mp hk)
    rw [hzero, zero_add]
  change |∑' k : ℕ, a k| ≤ _
  rw [hshift]
  have ha_shift_norm : Summable (fun k : ℕ => |a (k + m)|) :=
    (ha_summable.comp_injective (add_left_injective m)).abs
  have hdom_hasSum : HasSum
      (fun k : ℕ => (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ))) *
        (|β| ^ k / (Nat.factorial k : ℝ)))
      (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ)) * Real.exp |β|) := by
    have hexp : HasSum (fun k : ℕ => |β| ^ k / (Nat.factorial k : ℝ)) (Real.exp |β|) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp |β|
    exact hexp.mul_left (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ)))
  have hterm_le : ∀ k : ℕ, |a (k + m)| ≤
      (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ))) * (|β| ^ k / (Nat.factorial k : ℝ)) := by
    intro k
    have hfac_km : (0 : ℝ) < (Nat.factorial (k + m) : ℝ) := by positivity
    have hfac_prod : (0 : ℝ) < (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) := by positivity
    dsimp only [a]
    rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac_km]
    have hdiv : |β| ^ (k + m) / (Nat.factorial (k + m) : ℝ) ≤
        |β| ^ (k + m) / ((Nat.factorial k : ℝ) * (Nat.factorial m : ℝ)) :=
      div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) hfac_prod
        (factorial_mul_factorial_le k m)
    calc
      |β| ^ (k + m) / (Nat.factorial (k + m) : ℝ) *
          |su2WeylIntegral (fun x => x ^ (k + m) * chebyshevU m x)|
          ≤ |β| ^ (k + m) / ((Nat.factorial k : ℝ) * (Nat.factorial m : ℝ)) * ((m : ℝ) + 1) :=
            mul_le_mul hdiv (abs_su2WeylIntegral_pow_mul_chebyshevU_le (k + m) m)
              (abs_nonneg _) (by positivity)
      _ = (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ))) *
            (|β| ^ k / (Nat.factorial k : ℝ)) := by
            rw [pow_add]
            ring
  calc
    |∑' k : ℕ, a (k + m)| ≤ ∑' k : ℕ, |a (k + m)| := by
      have hsn : Summable (fun k : ℕ => ‖a (k + m)‖) := by
        simpa only [Real.norm_eq_abs] using ha_shift_norm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ))) *
          (|β| ^ k / (Nat.factorial k : ℝ)) :=
          ha_shift_norm.tsum_le_tsum hterm_le hdom_hasSum.summable
    _ = ((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ)) * Real.exp |β| := hdom_hasSum.tsum_eq

theorem abs_wilsonCharCoeff_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    |wilsonCharCoeff β m| ≤
      ((m : ℝ) + 1) * (β ^ m / (Nat.factorial m : ℝ)) * Real.exp β := by
  simpa [abs_of_nonneg hβ] using abs_wilsonCharCoeff_le_abs β m

theorem wilsonCharCoeff_ge_leading {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    (β / 2) ^ m / (Nat.factorial m : ℝ) ≤ wilsonCharCoeff β m := by
  rw [wilsonCharCoeff_eq_tsum β m]
  let a : ℕ → ℝ := fun k =>
    (β ^ k / (Nat.factorial k : ℝ)) * su2WeylIntegral (fun x => x ^ k * chebyshevU m x)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k =>
    mul_nonneg (by positivity) (su2WeylIntegral_pow_mul_chebyshevU_nonneg k m)
  have ha_summable : Summable a := by
    refine Summable.of_nonneg_of_le ha_nonneg (fun k => ?_)
      ((NormedSpace.expSeries_div_hasSum_exp β).summable.mul_left ((m : ℝ) + 1))
    have hI : su2WeylIntegral (fun x => x ^ k * chebyshevU m x) ≤ (m : ℝ) + 1 :=
      (le_abs_self _).trans (abs_su2WeylIntegral_pow_mul_chebyshevU_le k m)
    calc
      a k ≤ (β ^ k / (Nat.factorial k : ℝ)) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = ((m : ℝ) + 1) * (β ^ k / (Nat.factorial k : ℝ)) := by ring
  have hle : a m ≤ ∑' k : ℕ, a k := ha_summable.le_tsum m fun k _ => ha_nonneg k
  have ham : a m = (β / 2) ^ m / (Nat.factorial m : ℝ) := by
    dsimp only [a]
    rw [su2WeylIntegral_pow_mul_chebyshevU_diag m, div_pow, div_pow, one_pow]
    ring
  linarith

theorem wilsonCharCoeff_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ wilsonCharCoeff β m :=
  (by positivity : (0 : ℝ) ≤ (β / 2) ^ m / (Nat.factorial m : ℝ)).trans
    (wilsonCharCoeff_ge_leading hβ m)

theorem wilsonCharCoeff_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 < wilsonCharCoeff β m :=
  (by positivity : (0 : ℝ) < (β / 2) ^ m / (Nat.factorial m : ℝ)).trans_le
    (wilsonCharCoeff_ge_leading hβ.le m)

theorem abs_wilsonCharCoeff_div_lt (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |wilsonCharCoeff β m| / ((m : ℝ) + 1) < wilsonCharCoeff β 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hm_pos]
  have hcont_diff : ContinuousOn
      (fun x => Real.exp (β * x) * (((m : ℝ) + 1) - |chebyshevU m x|)) (Icc (-1) 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub (chebyshevU_continuous m).abs)).continuousOn
  have hpos_diff : 0 < su2WeylIntegral
      (fun x => Real.exp (β * x) * (((m : ℝ) + 1) - |chebyshevU m x|)) := by
    refine su2WeylIntegral_pos hcont_diff (fun x hx => ?_)
      (θ₀ := Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    · refine mul_nonneg (Real.exp_pos _).le ?_
      linarith [abs_chebyshevU_le_of_abs_le_one m (abs_le.mpr hx)]
    · refine mul_pos (Real.exp_pos _) ?_
      have hlt := abs_chebyshevU_cos_lt hm (by positivity : (0 : ℝ) < Real.pi / 2)
        (by linarith [Real.pi_pos])
      linarith
  have hsplit : su2WeylIntegral
      (fun x => Real.exp (β * x) * (((m : ℝ) + 1) - |chebyshevU m x|)) =
      ((m : ℝ) + 1) * wilsonCharCoeff β 0 -
        su2WeylIntegral (fun x => Real.exp (β * x) * |chebyshevU m x|) := by
    have hfun : (fun x => Real.exp (β * x) * (((m : ℝ) + 1) - |chebyshevU m x|)) =
        fun x => ((m : ℝ) + 1) * (Real.exp (β * x) * chebyshevU 0 x) -
          Real.exp (β * x) * |chebyshevU m x| := by
      funext x
      simp only [chebyshevU]
      ring
    have hf1 : ContinuousOn (fun x => ((m : ℝ) + 1) * (Real.exp (β * x) * chebyshevU 0 x))
        (Icc (-1) 1) :=
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (chebyshevU_continuous 0))).continuousOn
    have hf2 : ContinuousOn (fun x => Real.exp (β * x) * |chebyshevU m x|) (Icc (-1) 1) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (chebyshevU_continuous m).abs).continuousOn
    rw [hfun, su2WeylIntegral_sub hf1 hf2, su2WeylIntegral_smul]
    rfl
  have habs_le : |wilsonCharCoeff β m| ≤
      su2WeylIntegral (fun x => Real.exp (β * x) * |chebyshevU m x|) := by
    calc
      |wilsonCharCoeff β m|
          ≤ su2WeylIntegral (fun x => |Real.exp (β * x) * chebyshevU m x|) :=
            abs_su2WeylIntegral_le _
      _ = su2WeylIntegral (fun x => Real.exp (β * x) * |chebyshevU m x|) := by
            congr 1
            funext x
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith

theorem wilsonCharRatio_lt_one (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    wilsonCharCoeff β m / ((m : ℝ) + 1) < wilsonCharCoeff β 0 :=
  (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans_lt
    (abs_wilsonCharCoeff_div_lt β hm)

theorem wilsonCharNormRatio_lt_one (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    wilsonCharCoeff β m / (((m : ℝ) + 1) * wilsonCharCoeff β 0) < 1 := by
  have hpos : 0 < ((m : ℝ) + 1) * wilsonCharCoeff β 0 :=
    mul_pos (by positivity) (wilsonCharCoeff_zero_pos β)
  rw [div_lt_one hpos]
  have h := wilsonCharRatio_lt_one β hm
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)] at h
  linarith

private lemma nat_succ_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by omega
  | m + 1 => by
    have ih := nat_succ_le_two_pow m
    rw [pow_succ]
    omega

theorem wilsonCharCoeff_summable (β : ℝ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * |wilsonCharCoeff β m|) := by
  have hdom : Summable (fun m : ℕ =>
      Real.exp |β| * ((4 * |β|) ^ m / (Nat.factorial m : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp (4 * |β|)).summable.mul_left (Real.exp |β|)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  have hpow : ((m : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ m := by
    have hnat : (m + 1) ^ 2 ≤ 4 ^ m := by
      have h2 := nat_succ_le_two_pow m
      calc
        (m + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = (2 ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 4 ^ m := by norm_num
    exact_mod_cast hnat
  calc
    ((m : ℝ) + 1) * |wilsonCharCoeff β m|
        ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * (|β| ^ m / (Nat.factorial m : ℝ)) * Real.exp |β|) :=
          mul_le_mul_of_nonneg_left (abs_wilsonCharCoeff_le_abs β m) (by positivity)
    _ = Real.exp |β| * (((m : ℝ) + 1) ^ 2 * |β| ^ m / (Nat.factorial m : ℝ)) := by ring
    _ ≤ Real.exp |β| * ((4 : ℝ) ^ m * |β| ^ m / (Nat.factorial m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (abs_nonneg _) _)
    _ = Real.exp |β| * ((4 * |β|) ^ m / (Nat.factorial m : ℝ)) := by
          rw [mul_pow]

end YMMassGap
end
