module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology Set Real

namespace YMMassGap.Bending.GaussCost.Airy

def airyFCoeffQ : ℕ → ℚ
  | 0 => 1
  | n + 1 => airyFCoeffQ n / ((3 * n + 3) * (3 * n + 2))

def airyGCoeffQ : ℕ → ℚ
  | 0 => 1
  | n + 1 => airyGCoeffQ n / ((3 * n + 4) * (3 * n + 3))

def airyFCoeff (n : ℕ) : ℝ := (airyFCoeffQ n : ℝ)
def airyGCoeff (n : ℕ) : ℝ := (airyGCoeffQ n : ℝ)

lemma airyFCoeff_zero : airyFCoeff 0 = 1 := by simp [airyFCoeff, airyFCoeffQ]
lemma airyGCoeff_zero : airyGCoeff 0 = 1 := by simp [airyGCoeff, airyGCoeffQ]

lemma airyFCoeff_succ (n : ℕ) :
    airyFCoeff (n + 1) = airyFCoeff n / (((3 * n + 3 : ℕ) : ℝ) * ((3 * n + 2 : ℕ) : ℝ)) := by
  simp only [airyFCoeff, airyFCoeffQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
    Rat.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

lemma airyGCoeff_succ (n : ℕ) :
    airyGCoeff (n + 1) = airyGCoeff n / (((3 * n + 4 : ℕ) : ℝ) * ((3 * n + 3 : ℕ) : ℝ)) := by
  simp only [airyGCoeff, airyGCoeffQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
    Rat.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

lemma airyFCoeff_pos (n : ℕ) : 0 < airyFCoeff n := by
  induction n with
  | zero => rw [airyFCoeff_zero]; norm_num
  | succ n ih => rw [airyFCoeff_succ]; positivity

lemma airyGCoeff_pos (n : ℕ) : 0 < airyGCoeff n := by
  induction n with
  | zero => rw [airyGCoeff_zero]; norm_num
  | succ n ih => rw [airyGCoeff_succ]; positivity

private lemma airyFCoeff_le (n : ℕ) :
    airyFCoeff n ≤ 1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
  induction n with
  | zero => rw [airyFCoeff_zero]; norm_num
  | succ n ih =>
    rw [airyFCoeff_succ]
    have hden : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((3 * n + 3 : ℕ) : ℝ) * ((3 * n + 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hpos : 0 < (2 : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    calc airyFCoeff n / (((3 * n + 3 : ℕ) : ℝ) * ((3 * n + 2 : ℕ) : ℝ))
        ≤ airyFCoeff n / ((2 : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (airyFCoeff_pos n).le hpos hden
      _ ≤ (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) / ((2 : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right ih hpos.le
      _ = 1 / ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

private lemma airyGCoeff_le (n : ℕ) :
    airyGCoeff n ≤ 1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
  induction n with
  | zero => rw [airyGCoeff_zero]; norm_num
  | succ n ih =>
    rw [airyGCoeff_succ]
    have hden : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((3 * n + 4 : ℕ) : ℝ) * ((3 * n + 3 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hpos : 0 < (2 : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    calc airyGCoeff n / (((3 * n + 4 : ℕ) : ℝ) * ((3 * n + 3 : ℕ) : ℝ))
        ≤ airyGCoeff n / ((2 : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (airyGCoeff_pos n).le hpos hden
      _ ≤ (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) / ((2 : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right ih hpos.le
      _ = 1 / ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

private lemma three_n_add_four_le (n : ℕ) : ((3 * n + 4 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith

private lemma summable_majorant (C R : ℝ) :
    Summable fun n : ℕ => C * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by
  have h := (Real.summable_pow_div_factorial (R ^ 3)).mul_left C
  exact h.congr fun n => by ring

def airyF (x : ℝ) : ℝ := ∑' n : ℕ, airyFCoeff n * x ^ (3 * n)
def airyDF (x : ℝ) : ℝ := ∑' n : ℕ, (3 * (n : ℝ)) * airyFCoeff n * x ^ (3 * n - 1)
def airyG (x : ℝ) : ℝ := ∑' n : ℕ, airyGCoeff n * x ^ (3 * n + 1)
def airyDG (x : ℝ) : ℝ := ∑' n : ℕ, (3 * (n : ℝ) + 1) * airyGCoeff n * x ^ (3 * n)

private lemma summable_airyF_term (x : ℝ) : Summable fun n : ℕ => airyFCoeff n * x ^ (3 * n) := by
  let R := max |x| 1
  refine Summable.of_norm_bounded (summable_majorant 1 R) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (airyFCoeff_pos n), abs_pow]
  have h1 : airyFCoeff n ≤ 1 / (Nat.factorial n : ℝ) := by
    calc airyFCoeff n ≤ 1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := airyFCoeff_le n
      _ ≤ 1 / (1 * (Nat.factorial n : ℝ)) := by
          gcongr; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      _ = 1 / (Nat.factorial n : ℝ) := by ring
  have h2 : |x| ^ (3 * n) ≤ (R ^ 3) ^ n := by
    calc |x| ^ (3 * n) ≤ R ^ (3 * n) := pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) (3 * n)
      _ = (R ^ 3) ^ n := by rw [pow_mul]
  calc airyFCoeff n * |x| ^ (3 * n)
      ≤ (1 / (Nat.factorial n : ℝ)) * (R ^ 3) ^ n :=
        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg x) _) (by positivity)
    _ = 1 * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by ring

private lemma summable_airyDF_term (x : ℝ) :
    Summable fun n : ℕ => (3 * (n : ℝ)) * airyFCoeff n * x ^ (3 * n - 1) := by
  let R := max |x| 1
  have hR : 1 ≤ R := le_max_right _ _
  refine Summable.of_norm_bounded (summable_majorant 4 R) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * n),
    abs_of_pos (airyFCoeff_pos n), abs_pow]
  have h3n : 3 * (n : ℝ) * airyFCoeff n ≤ 4 / (Nat.factorial n : ℝ) := by
    have hle1 : 3 * (n : ℝ) ≤ ((3 * n + 4 : ℕ) : ℝ) := by push_cast; linarith
    calc 3 * (n : ℝ) * airyFCoeff n
        ≤ ((3 * n + 4 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
          mul_le_mul hle1 (airyFCoeff_le n) (airyFCoeff_pos n).le (by positivity)
      _ ≤ (4 * (2 : ℝ) ^ n) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
          mul_le_mul_of_nonneg_right (three_n_add_four_le n) (by positivity)
      _ = 4 / (Nat.factorial n : ℝ) := by field_simp
  have hpow : |x| ^ (3 * n - 1) ≤ (R ^ 3) ^ n := by
    calc |x| ^ (3 * n - 1) ≤ R ^ (3 * n - 1) :=
          pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) _
      _ ≤ R ^ (3 * n) := pow_le_pow_right₀ hR (Nat.sub_le _ _)
      _ = (R ^ 3) ^ n := by rw [pow_mul]
  calc 3 * (n : ℝ) * airyFCoeff n * |x| ^ (3 * n - 1)
      ≤ (4 / (Nat.factorial n : ℝ)) * (R ^ 3) ^ n :=
        mul_le_mul h3n hpow (pow_nonneg (abs_nonneg x) _) (by positivity)
    _ = 4 * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by ring

private lemma summable_airyG_term (x : ℝ) :
    Summable fun n : ℕ => airyGCoeff n * x ^ (3 * n + 1) := by
  let R := max |x| 1
  refine Summable.of_norm_bounded (summable_majorant R R) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (airyGCoeff_pos n), abs_pow]
  have h1 : airyGCoeff n ≤ 1 / (Nat.factorial n : ℝ) := by
    calc airyGCoeff n ≤ 1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := airyGCoeff_le n
      _ ≤ 1 / (1 * (Nat.factorial n : ℝ)) := by
          gcongr; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      _ = 1 / (Nat.factorial n : ℝ) := by ring
  have h2 : |x| ^ (3 * n + 1) ≤ R * (R ^ 3) ^ n := by
    calc |x| ^ (3 * n + 1) ≤ R ^ (3 * n + 1) :=
          pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) _
      _ = R * (R ^ 3) ^ n := by rw [pow_succ, pow_mul]; ring
  calc airyGCoeff n * |x| ^ (3 * n + 1)
      ≤ (1 / (Nat.factorial n : ℝ)) * (R * (R ^ 3) ^ n) :=
        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg x) _) (by positivity)
    _ = R * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by ring

private lemma summable_airyDG_term (x : ℝ) :
    Summable fun n : ℕ => (3 * (n : ℝ) + 1) * airyGCoeff n * x ^ (3 * n) := by
  let R := max |x| 1
  refine Summable.of_norm_bounded (summable_majorant 4 R) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * n + 1),
    abs_of_pos (airyGCoeff_pos n), abs_pow]
  have h3n : (3 * (n : ℝ) + 1) * airyGCoeff n ≤ 4 / (Nat.factorial n : ℝ) := by
    have hle1 : 3 * (n : ℝ) + 1 ≤ ((3 * n + 4 : ℕ) : ℝ) := by push_cast; linarith
    calc (3 * (n : ℝ) + 1) * airyGCoeff n
        ≤ ((3 * n + 4 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
          mul_le_mul hle1 (airyGCoeff_le n) (airyGCoeff_pos n).le (by positivity)
      _ ≤ (4 * (2 : ℝ) ^ n) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
          mul_le_mul_of_nonneg_right (three_n_add_four_le n) (by positivity)
      _ = 4 / (Nat.factorial n : ℝ) := by field_simp
  have hpow : |x| ^ (3 * n) ≤ (R ^ 3) ^ n := by
    calc |x| ^ (3 * n) ≤ R ^ (3 * n) := pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) (3 * n)
      _ = (R ^ 3) ^ n := by rw [pow_mul]
  calc (3 * (n : ℝ) + 1) * airyGCoeff n * |x| ^ (3 * n)
      ≤ (4 / (Nat.factorial n : ℝ)) * (R ^ 3) ^ n :=
        mul_le_mul h3n hpow (pow_nonneg (abs_nonneg x) _) (by positivity)
    _ = 4 * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by ring

theorem airyF_hasDerivAt (x : ℝ) : HasDerivAt airyF (airyDF x) x := by
  let R : ℝ := |x| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  unfold airyF airyDF
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => airyFCoeff n * z ^ (3 * n))
    (g' := fun n z => (3 * (n : ℝ)) * airyFCoeff n * z ^ (3 * n - 1))
    (u := fun n : ℕ => 4 * (R ^ 3) ^ n / (Nat.factorial n : ℝ))
    (t := Ioo (-R) R) (y₀ := 0)
    (summable_majorant 4 R) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    ⟨by linarith, by linarith⟩ (summable_airyF_term 0)
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  · intro n y _
    convert (hasDerivAt_pow (3 * n) y).const_mul (airyFCoeff n) using 1
    push_cast; ring
  · intro n y hy
    have habs : |y| ≤ R := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * n),
      abs_of_pos (airyFCoeff_pos n), abs_pow]
    have h3n : 3 * (n : ℝ) * airyFCoeff n ≤ 4 / (Nat.factorial n : ℝ) := by
      have hle1 : 3 * (n : ℝ) ≤ ((3 * n + 4 : ℕ) : ℝ) := by push_cast; linarith
      calc 3 * (n : ℝ) * airyFCoeff n
          ≤ ((3 * n + 4 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
            mul_le_mul hle1 (airyFCoeff_le n) (airyFCoeff_pos n).le (by positivity)
        _ ≤ (4 * (2 : ℝ) ^ n) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
            mul_le_mul_of_nonneg_right (three_n_add_four_le n) (by positivity)
        _ = 4 / (Nat.factorial n : ℝ) := by field_simp
    have hpow : |y| ^ (3 * n - 1) ≤ (R ^ 3) ^ n := by
      calc |y| ^ (3 * n - 1) ≤ R ^ (3 * n - 1) := pow_le_pow_left₀ (abs_nonneg y) habs _
        _ ≤ R ^ (3 * n) := pow_le_pow_right₀ hR (Nat.sub_le _ _)
        _ = (R ^ 3) ^ n := by rw [pow_mul]
    calc 3 * (n : ℝ) * airyFCoeff n * |y| ^ (3 * n - 1)
        ≤ (4 / (Nat.factorial n : ℝ)) * (R ^ 3) ^ n :=
          mul_le_mul h3n hpow (pow_nonneg (abs_nonneg y) _) (by positivity)
      _ = 4 * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by ring

theorem airyDF_hasDerivAt (x : ℝ) : HasDerivAt airyDF (x * airyF x) x := by
  let R : ℝ := |x| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  have htsum : HasDerivAt airyDF
      (∑' n : ℕ, (3 * (n : ℝ)) * ((3 * n - 1 : ℕ) : ℝ) * airyFCoeff n * x ^ (3 * n - 2)) x := by
    unfold airyDF
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z => (3 * (n : ℝ)) * airyFCoeff n * z ^ (3 * n - 1))
      (g' := fun n z => (3 * (n : ℝ)) * ((3 * n - 1 : ℕ) : ℝ) * airyFCoeff n * z ^ (3 * n - 2))
      (u := fun n : ℕ => 4 * R * (R ^ 3) ^ n / (Nat.factorial n : ℝ))
      (t := Ioo (-R) R) (y₀ := 0)
      (summable_majorant (4 * R) R) isOpen_Ioo isPreconnected_Ioo
      ?_ ?_ ⟨by linarith, by linarith⟩ (summable_airyDF_term 0)
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · intro n y _
      convert (hasDerivAt_pow (3 * n - 1) y).const_mul ((3 * (n : ℝ)) * airyFCoeff n) using 1
      have hsub : 3 * n - 1 - 1 = 3 * n - 2 := by omega
      rw [hsub]; ring
    · intro n y hy
      cases n with
      | zero => simp; positivity
      | succ m =>
        have habs : |y| ≤ R := (abs_lt.mpr hy).le
        have hcoef : (3 * ((m + 1 : ℕ) : ℝ)) * (((3 * (m + 1) - 1 : ℕ) : ℝ)) * airyFCoeff (m + 1) =
            airyFCoeff m := by
          rw [airyFCoeff_succ]
          have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          have h3 : 3 * ((m + 1 : ℕ) : ℝ) = ((3 * m + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub, h3]
          have hpos1 : (0 : ℝ) < ((3 * m + 3 : ℕ) : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((3 * m + 2 : ℕ) : ℝ) := by positivity
          field_simp
        rw [hcoef, Real.norm_eq_abs, abs_mul, abs_of_pos (airyFCoeff_pos m), abs_pow]
        have hpow_idx : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
        rw [hpow_idx]
        have h1 : airyFCoeff m ≤ 4 / (Nat.factorial (m + 1) : ℝ) := by
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
            have := three_n_add_four_le m; push_cast at this ⊢; linarith
          calc airyFCoeff m ≤ 1 / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) := airyFCoeff_le m
            _ = ((m + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ)) := by
                rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
            _ ≤ (4 * (2 : ℝ) ^ m) / ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ)) :=
                div_le_div_of_nonneg_right hm1 (by positivity)
            _ = 4 / (Nat.factorial (m + 1) : ℝ) := by field_simp
        have h2 : |y| ^ (3 * m + 1) ≤ R * (R ^ 3) ^ (m + 1) := by
          calc |y| ^ (3 * m + 1) ≤ R ^ (3 * m + 1) := pow_le_pow_left₀ (abs_nonneg y) habs _
            _ ≤ R ^ (3 * (m + 1) + 1) := pow_le_pow_right₀ hR (by omega)
            _ = R * (R ^ 3) ^ (m + 1) := by rw [pow_succ, pow_mul]; ring
        calc airyFCoeff m * |y| ^ (3 * m + 1)
            ≤ (4 / (Nat.factorial (m + 1) : ℝ)) * (R * (R ^ 3) ^ (m + 1)) :=
              mul_le_mul h1 h2 (pow_nonneg (abs_nonneg y) _) (by positivity)
          _ = 4 * R * (R ^ 3) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by ring
  convert htsum using 1
  have hshift :
      (∑' n : ℕ, (3 * (n : ℝ)) * ((3 * n - 1 : ℕ) : ℝ) * airyFCoeff n * x ^ (3 * n - 2)) =
      ∑' m : ℕ, airyFCoeff m * x ^ (3 * m + 1) := by
    have hsum1 : Summable fun m : ℕ => airyFCoeff m * x ^ (3 * m + 1) := by
      have h := (summable_airyF_term x).mul_left x
      exact h.congr fun m => by rw [pow_succ]; ring
    have hterm_succ : ∀ m : ℕ,
        (3 * ((m + 1 : ℕ) : ℝ)) * (((3 * (m + 1) - 1 : ℕ) : ℝ)) * airyFCoeff (m + 1) *
          x ^ (3 * (m + 1) - 2) = airyFCoeff m * x ^ (3 * m + 1) := fun m => by
      rw [airyFCoeff_succ]
      have hsub1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have hsub2 : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
      have h3 : 3 * ((m + 1 : ℕ) : ℝ) = ((3 * m + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub1, hsub2, h3]
      have hpos1 : (0 : ℝ) < ((3 * m + 3 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((3 * m + 2 : ℕ) : ℝ) := by positivity
      field_simp
    have hsum_all : Summable fun n : ℕ =>
        (3 * (n : ℝ)) * ((3 * n - 1 : ℕ) : ℝ) * airyFCoeff n * x ^ (3 * n - 2) := by
      rw [← summable_nat_add_iff 1]
      exact hsum1.congr fun m => (hterm_succ m).symm
    rw [hsum_all.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    exact tsum_congr hterm_succ
  rw [hshift, airyF, ← tsum_mul_left]
  exact tsum_congr fun m => by rw [pow_succ]; ring

theorem airyG_hasDerivAt (x : ℝ) : HasDerivAt airyG (airyDG x) x := by
  let R : ℝ := |x| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  unfold airyG airyDG
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => airyGCoeff n * z ^ (3 * n + 1))
    (g' := fun n z => (3 * (n : ℝ) + 1) * airyGCoeff n * z ^ (3 * n))
    (u := fun n : ℕ => 4 * (R ^ 3) ^ n / (Nat.factorial n : ℝ))
    (t := Ioo (-R) R) (y₀ := 0)
    (summable_majorant 4 R) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    ⟨by linarith, by linarith⟩ (summable_airyG_term 0)
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  · intro n y _
    convert (hasDerivAt_pow (3 * n + 1) y).const_mul (airyGCoeff n) using 1
    push_cast; ring
  · intro n y hy
    have habs : |y| ≤ R := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * n + 1),
      abs_of_pos (airyGCoeff_pos n), abs_pow]
    have h3n : (3 * (n : ℝ) + 1) * airyGCoeff n ≤ 4 / (Nat.factorial n : ℝ) := by
      have hle1 : 3 * (n : ℝ) + 1 ≤ ((3 * n + 4 : ℕ) : ℝ) := by push_cast; linarith
      calc (3 * (n : ℝ) + 1) * airyGCoeff n
          ≤ ((3 * n + 4 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
            mul_le_mul hle1 (airyGCoeff_le n) (airyGCoeff_pos n).le (by positivity)
        _ ≤ (4 * (2 : ℝ) ^ n) * (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) :=
            mul_le_mul_of_nonneg_right (three_n_add_four_le n) (by positivity)
        _ = 4 / (Nat.factorial n : ℝ) := by field_simp
    have hpow : |y| ^ (3 * n) ≤ (R ^ 3) ^ n := by
      calc |y| ^ (3 * n) ≤ R ^ (3 * n) := pow_le_pow_left₀ (abs_nonneg y) habs (3 * n)
        _ = (R ^ 3) ^ n := by rw [pow_mul]
    calc (3 * (n : ℝ) + 1) * airyGCoeff n * |y| ^ (3 * n)
        ≤ (4 / (Nat.factorial n : ℝ)) * (R ^ 3) ^ n :=
          mul_le_mul h3n hpow (pow_nonneg (abs_nonneg y) _) (by positivity)
      _ = 4 * (R ^ 3) ^ n / (Nat.factorial n : ℝ) := by ring

theorem airyDG_hasDerivAt (x : ℝ) : HasDerivAt airyDG (x * airyG x) x := by
  let R : ℝ := |x| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  have htsum : HasDerivAt airyDG
      (∑' n : ℕ, (3 * (n : ℝ) + 1) * (3 * (n : ℝ)) * airyGCoeff n * x ^ (3 * n - 1)) x := by
    unfold airyDG
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z => (3 * (n : ℝ) + 1) * airyGCoeff n * z ^ (3 * n))
      (g' := fun n z => (3 * (n : ℝ) + 1) * (3 * (n : ℝ)) * airyGCoeff n * z ^ (3 * n - 1))
      (u := fun n : ℕ => 4 * R ^ 2 * (R ^ 3) ^ n / (Nat.factorial n : ℝ))
      (t := Ioo (-R) R) (y₀ := 0)
      (summable_majorant (4 * R ^ 2) R) isOpen_Ioo isPreconnected_Ioo
      ?_ ?_ ⟨by linarith, by linarith⟩ (summable_airyDG_term 0)
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · intro n y _
      convert (hasDerivAt_pow (3 * n) y).const_mul ((3 * (n : ℝ) + 1) * airyGCoeff n) using 1
      push_cast; ring
    · intro n y hy
      cases n with
      | zero => simp; positivity
      | succ m =>
        have habs : |y| ≤ R := (abs_lt.mpr hy).le
        have hcoef : (3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ)) * airyGCoeff (m + 1) =
            airyGCoeff m := by
          rw [airyGCoeff_succ]
          have h1 : 3 * ((m + 1 : ℕ) : ℝ) + 1 = ((3 * m + 4 : ℕ) : ℝ) := by push_cast; ring
          have h2 : 3 * ((m + 1 : ℕ) : ℝ) = ((3 * m + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2]
          have hpos1 : (0 : ℝ) < ((3 * m + 4 : ℕ) : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((3 * m + 3 : ℕ) : ℝ) := by positivity
          field_simp
        rw [hcoef, Real.norm_eq_abs, abs_mul, abs_of_pos (airyGCoeff_pos m), abs_pow]
        have hpow_idx : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
        rw [hpow_idx]
        have h1 : airyGCoeff m ≤ 4 / (Nat.factorial (m + 1) : ℝ) := by
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
            have := three_n_add_four_le m; push_cast at this ⊢; linarith
          calc airyGCoeff m ≤ 1 / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) := airyGCoeff_le m
            _ = ((m + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ)) := by
                rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
            _ ≤ (4 * (2 : ℝ) ^ m) / ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ)) :=
                div_le_div_of_nonneg_right hm1 (by positivity)
            _ = 4 / (Nat.factorial (m + 1) : ℝ) := by field_simp
        have h2 : |y| ^ (3 * m + 2) ≤ R ^ 2 * (R ^ 3) ^ (m + 1) := by
          calc |y| ^ (3 * m + 2) ≤ R ^ (3 * m + 2) := pow_le_pow_left₀ (abs_nonneg y) habs _
            _ ≤ R ^ (3 * (m + 1) + 2) := pow_le_pow_right₀ hR (by omega)
            _ = R ^ 2 * (R ^ 3) ^ (m + 1) := by rw [pow_add, pow_mul]; ring
        calc airyGCoeff m * |y| ^ (3 * m + 2)
            ≤ (4 / (Nat.factorial (m + 1) : ℝ)) * (R ^ 2 * (R ^ 3) ^ (m + 1)) :=
              mul_le_mul h1 h2 (pow_nonneg (abs_nonneg y) _) (by positivity)
          _ = 4 * R ^ 2 * (R ^ 3) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by ring
  convert htsum using 1
  have hshift :
      (∑' n : ℕ, (3 * (n : ℝ) + 1) * (3 * (n : ℝ)) * airyGCoeff n * x ^ (3 * n - 1)) =
      ∑' m : ℕ, airyGCoeff m * x ^ (3 * m + 2) := by
    have hsum1 : Summable fun m : ℕ => airyGCoeff m * x ^ (3 * m + 2) := by
      have h := (summable_airyG_term x).mul_left x
      exact h.congr fun m => by rw [pow_succ]; ring
    have hterm_succ : ∀ m : ℕ,
        (3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ)) * airyGCoeff (m + 1) *
          x ^ (3 * (m + 1) - 1) = airyGCoeff m * x ^ (3 * m + 2) := fun m => by
      rw [airyGCoeff_succ]
      have h1 : 3 * ((m + 1 : ℕ) : ℝ) + 1 = ((3 * m + 4 : ℕ) : ℝ) := by push_cast; ring
      have h2 : 3 * ((m + 1 : ℕ) : ℝ) = ((3 * m + 3 : ℕ) : ℝ) := by push_cast; ring
      have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      rw [h1, h2, hsub]
      have hpos1 : (0 : ℝ) < ((3 * m + 4 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((3 * m + 3 : ℕ) : ℝ) := by positivity
      field_simp
    have hsum_all : Summable fun n : ℕ =>
        (3 * (n : ℝ) + 1) * (3 * (n : ℝ)) * airyGCoeff n * x ^ (3 * n - 1) := by
      rw [← summable_nat_add_iff 1]
      exact hsum1.congr fun m => (hterm_succ m).symm
    rw [hsum_all.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    exact tsum_congr hterm_succ
  rw [hshift, airyG, ← tsum_mul_left]
  exact tsum_congr fun m => by rw [pow_succ]; ring

lemma airyF_zero : airyF 0 = 1 := by
  unfold airyF
  rw [(summable_airyF_term 0).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, airyFCoeff (n + 1) * (0 : ℝ) ^ (3 * (n + 1))) = 0 := by
    have : (fun n : ℕ => airyFCoeff (n + 1) * (0 : ℝ) ^ (3 * (n + 1))) = fun _ => 0 := by
      funext n; simp [zero_pow (by omega : 3 * (n + 1) ≠ 0)]
    rw [this, tsum_zero]
  rw [htail, airyFCoeff_zero]; norm_num

lemma airyDF_zero : airyDF 0 = 0 := by
  unfold airyDF
  have : (fun n : ℕ => (3 * (n : ℝ)) * airyFCoeff n * (0 : ℝ) ^ (3 * n - 1)) = fun _ => 0 := by
    funext n
    cases n with
    | zero => simp
    | succ m => simp [zero_pow (by omega : 3 * (m + 1) - 1 ≠ 0)]
  rw [this, tsum_zero]

lemma airyG_zero : airyG 0 = 0 := by
  unfold airyG
  have : (fun n : ℕ => airyGCoeff n * (0 : ℝ) ^ (3 * n + 1)) = fun _ => 0 := by
    funext n; simp [zero_pow (by omega : 3 * n + 1 ≠ 0)]
  rw [this, tsum_zero]

lemma airyDG_zero : airyDG 0 = 1 := by
  unfold airyDG
  rw [(summable_airyDG_term 0).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, (3 * ((n + 1 : ℕ) : ℝ) + 1) * airyGCoeff (n + 1) * (0 : ℝ) ^ (3 * (n + 1))) = 0 := by
    have : (fun n : ℕ => (3 * ((n + 1 : ℕ) : ℝ) + 1) * airyGCoeff (n + 1) * (0 : ℝ) ^ (3 * (n + 1))) = fun _ => 0 := by
      funext n; simp [zero_pow (by omega : 3 * (n + 1) ≠ 0)]
    rw [this, tsum_zero]
  rw [htail, airyGCoeff_zero]; norm_num

theorem airy_wronskian (x : ℝ) : airyF x * airyDG x - airyDF x * airyG x = 1 := by
  let W : ℝ → ℝ := fun t => airyF t * airyDG t - airyDF t * airyG t
  have hW : ∀ t, HasDerivAt W 0 t := fun t => by
    have h1 := (airyF_hasDerivAt t).fun_mul (airyDG_hasDerivAt t)
    have h2 := (airyDF_hasDerivAt t).fun_mul (airyG_hasDerivAt t)
    convert h1.fun_sub h2 using 1
    ring
  have hconst : W x = W 0 := is_const_of_deriv_eq_zero (fun t => (hW t).differentiableAt)
    (fun t => (hW t).deriv) x 0
  simpa [W, airyF_zero, airyDF_zero, airyG_zero, airyDG_zero] using hconst

theorem airy_ode_unique {u u' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt u (u' x) x) (h2 : ∀ x, HasDerivAt u' (x * u x) x)
    {x₀ : ℝ} (hu : u x₀ = 0) (hu' : u' x₀ = 0) (x : ℝ) : u x = 0 ∧ u' x = 0 := by
  let R : ℝ := max |x₀| |x| + 1
  let M : ℝ := R + 1
  let E : ℝ → ℝ := fun t => (u t) ^ 2 + (u' t) ^ 2
  have hE_nonneg : ∀ t, 0 ≤ E t := fun t => by positivity
  have hE_deriv : ∀ t, HasDerivAt E (2 * (1 + t) * u t * u' t) t := fun t => by
    have ha := (h1 t).pow 2
    have hb := (h2 t).pow 2
    convert ha.fun_add hb using 1; ring
  have hE_le : ∀ t ∈ Icc (-R) R, |2 * (1 + t) * u t * u' t| ≤ M * E t := fun t ht => by
    have h1t : |1 + t| ≤ M := by
      have habs : |t| ≤ R := abs_le.mpr ht
      calc |1 + t| ≤ |1| + |t| := abs_add_le 1 t
        _ ≤ 1 + R := by norm_num; linarith
        _ = M := by ring
    have ham : 2 * |u t| * |u' t| ≤ E t := by
      dsimp only [E]
      have := sq_nonneg (|u t| - |u' t|)
      nlinarith [sq_abs (u t), sq_abs (u' t)]
    calc |2 * (1 + t) * u t * u' t|
        = |1 + t| * (2 * |u t| * |u' t|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ M * E t := mul_le_mul h1t ham (by positivity) (by positivity)
  have hE0 : E x₀ = 0 := by simp [E, hu, hu']
  have hx₀_mem : x₀ ∈ Icc (-R) R := abs_le.mp (by dsimp only [R]; linarith [le_max_left |x₀| |x|])
  have hx_mem : x ∈ Icc (-R) R := abs_le.mp (by dsimp only [R]; linarith [le_max_right |x₀| |x|])
  have hEx : E x = 0 := by
    rcases le_total x₀ x with hle | hle
    · let g : ℝ → ℝ := fun t => Real.exp (-M * t) * E t
      have hg_deriv : ∀ t ∈ Icc (-R) R, deriv g t ≤ 0 := fun t ht => by
        have hd : HasDerivAt g (Real.exp (-M * t) * (2 * (1 + t) * u t * u' t - M * E t)) t := by
          have hexp : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t := by
            have := ((hasDerivAt_id t).const_mul (-M)).exp
            simpa using this
          convert hexp.fun_mul (hE_deriv t) using 1; ring
        rw [hd.deriv]
        have hle1 : 2 * (1 + t) * u t * u' t ≤ M * E t := (le_abs_self _).trans (hE_le t ht)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hanti : AntitoneOn g (Icc (-R) R) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun t _ => ((differentiableAt_id.const_mul (-M)).exp.mul
            (hE_deriv t).differentiableAt).continuousAt.continuousWithinAt)
          (fun t _ => ((differentiableAt_id.const_mul (-M)).exp.mul
            (hE_deriv t).differentiableAt).differentiableWithinAt)
          (fun t ht => hg_deriv t (interior_subset ht))
      have hgx : g x ≤ g x₀ := hanti hx₀_mem hx_mem hle
      have hgx0 : g x₀ = 0 := by simp [g, hE0]
      have hgx_nn : 0 ≤ g x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
      have : g x = 0 := le_antisymm (by linarith) hgx_nn
      exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
    · let g : ℝ → ℝ := fun t => Real.exp (M * t) * E t
      have hg_deriv : ∀ t ∈ Icc (-R) R, 0 ≤ deriv g t := fun t ht => by
        have hd : HasDerivAt g (Real.exp (M * t) * (2 * (1 + t) * u t * u' t + M * E t)) t := by
          have hexp : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * t) * M) t := by
            have := ((hasDerivAt_id t).const_mul M).exp
            simpa using this
          convert hexp.fun_mul (hE_deriv t) using 1; ring
        rw [hd.deriv]
        have hge1 : -(M * E t) ≤ 2 * (1 + t) * u t * u' t := (abs_le.mp (hE_le t ht)).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hmono : MonotoneOn g (Icc (-R) R) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t _ => ((differentiableAt_id.const_mul M).exp.mul
            (hE_deriv t).differentiableAt).continuousAt.continuousWithinAt)
          (fun t _ => ((differentiableAt_id.const_mul M).exp.mul
            (hE_deriv t).differentiableAt).differentiableWithinAt)
          (fun t ht => hg_deriv t (interior_subset ht))
      have hgx : g x ≤ g x₀ := hmono hx_mem hx₀_mem hle
      have hgx0 : g x₀ = 0 := by simp [g, hE0]
      have hgx_nn : 0 ≤ g x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
      have : g x = 0 := le_antisymm (by linarith) hgx_nn
      exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
  have h1s : (u x) ^ 2 = 0 := by dsimp only [E] at hEx; nlinarith [sq_nonneg (u x), sq_nonneg (u' x)]
  have h2s : (u' x) ^ 2 = 0 := by dsimp only [E] at hEx; nlinarith [sq_nonneg (u x), sq_nonneg (u' x)]
  exact ⟨sq_eq_zero_iff.mp h1s, sq_eq_zero_iff.mp h2s⟩

lemma airyF_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 ≤ airyF x := by
  unfold airyF
  rw [(summable_airyF_term x).tsum_eq_zero_add]
  have htail : 0 ≤ ∑' n : ℕ, airyFCoeff (n + 1) * x ^ (3 * (n + 1)) :=
    tsum_nonneg fun n => mul_nonneg (airyFCoeff_pos _).le (pow_nonneg hx _)
  rw [airyFCoeff_zero]; norm_num; linarith

lemma airyG_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ airyG x := by
  unfold airyG
  rw [(summable_airyG_term x).tsum_eq_zero_add]
  have htail : 0 ≤ ∑' n : ℕ, airyGCoeff (n + 1) * x ^ (3 * (n + 1) + 1) :=
    tsum_nonneg fun n => mul_nonneg (airyGCoeff_pos _).le (pow_nonneg hx _)
  rw [airyGCoeff_zero]; norm_num; linarith

lemma airyDG_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 3 / 3 ≤ airyDG x := by
  unfold airyDG
  have h2 := (summable_airyDG_term x).sum_add_tsum_nat_add 2
  have htail : 0 ≤ ∑' n : ℕ, (3 * ((n + 2 : ℕ) : ℝ) + 1) * airyGCoeff (n + 2) * x ^ (3 * (n + 2)) :=
    tsum_nonneg fun n => by
      have hp := airyGCoeff_pos (n + 2)
      have hx' : 0 ≤ x ^ (3 * (n + 2)) := pow_nonneg hx _
      positivity
  have hsum2 : ∑ n ∈ Finset.range 2, (3 * (n : ℝ) + 1) * airyGCoeff n * x ^ (3 * n) =
      1 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [airyGCoeff_zero, airyGCoeff_succ, airyGCoeff_zero]
    norm_num; ring
  linarith

lemma airyDF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ airyDF x :=
  tsum_nonneg fun n => mul_nonneg (mul_nonneg (by positivity) (airyFCoeff_pos n).le) (pow_nonneg hx _)

def airyGamma : ℝ := sInf ((fun x : ℝ => airyF x / airyG x) '' Ioi 0)

def airyNorm (x : ℝ) : ℝ := airyF x - airyGamma * airyG x

def airyDNorm (x : ℝ) : ℝ := airyDF x - airyGamma * airyDG x

lemma airyNorm_hasDerivAt (x : ℝ) : HasDerivAt airyNorm (airyDNorm x) x :=
  (airyF_hasDerivAt x).fun_sub ((airyG_hasDerivAt x).const_mul airyGamma)

lemma airyDNorm_hasDerivAt (x : ℝ) : HasDerivAt airyDNorm (x * airyNorm x) x := by
  unfold airyDNorm airyNorm
  convert (airyDF_hasDerivAt x).fun_sub ((airyDG_hasDerivAt x).const_mul airyGamma) using 1
  ring

lemma airyNorm_zero : airyNorm 0 = 1 := by
  simp [airyNorm, airyF_zero, airyG_zero]

lemma airyDNorm_zero : airyDNorm 0 = -airyGamma := by
  simp [airyDNorm, airyDF_zero, airyDG_zero]

private lemma airy_ratio_strictAntiOn :
    StrictAntiOn (fun x : ℝ => airyF x / airyG x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    have hG : airyG x ≠ 0 := (lt_of_lt_of_le hx (airyG_ge_of_nonneg hx.le)).ne'
    exact ((airyF_hasDerivAt x).differentiableAt.continuousAt.div
      (airyG_hasDerivAt x).differentiableAt.continuousAt hG).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hGpos : 0 < airyG x := lt_of_lt_of_le hx (airyG_ge_of_nonneg hx.le)
    have hd : HasDerivAt (fun t => airyF t / airyG t)
        ((airyDF x * airyG x - airyF x * airyDG x) / (airyG x) ^ 2) x :=
      (airyF_hasDerivAt x).fun_div (airyG_hasDerivAt x) hGpos.ne'
    rw [hd.deriv]
    have hw : airyDF x * airyG x - airyF x * airyDG x = -1 := by linarith [airy_wronskian x]
    rw [hw]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hGpos)

private lemma airy_dratio_strictMonoOn :
    StrictMonoOn (fun x : ℝ => airyDF x / airyDG x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    have hDG : 0 < airyDG x := by linarith [airyDG_ge_of_nonneg hx.le, pow_nonneg hx.le 3]
    exact ((airyDF_hasDerivAt x).differentiableAt.continuousAt.div
      (airyDG_hasDerivAt x).differentiableAt.continuousAt hDG.ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hDGpos : 0 < airyDG x := by linarith [airyDG_ge_of_nonneg hx.le, pow_nonneg hx.le 3]
    have hd : HasDerivAt (fun t => airyDF t / airyDG t)
        (((x * airyF x) * airyDG x - airyDF x * (x * airyG x)) / (airyDG x) ^ 2) x :=
      (airyDF_hasDerivAt x).fun_div (airyDG_hasDerivAt x) hDGpos.ne'
    rw [hd.deriv]
    have hw : (x * airyF x) * airyDG x - airyDF x * (x * airyG x) = x := by
      calc (x * airyF x) * airyDG x - airyDF x * (x * airyG x)
          = x * (airyF x * airyDG x - airyDF x * airyG x) := by ring
        _ = x := by rw [airy_wronskian x]; ring
    rw [hw]
    exact div_pos hx (sq_pos_of_pos hDGpos)

private lemma airy_dratio_lt_ratio {x : ℝ} (hx : 0 < x) :
    airyDF x / airyDG x < airyF x / airyG x := by
  have hG : 0 < airyG x := lt_of_lt_of_le hx (airyG_ge_of_nonneg hx.le)
  have hDG : 0 < airyDG x := by linarith [airyDG_ge_of_nonneg hx.le, pow_nonneg hx.le 3]
  rw [div_lt_div_iff₀ hDG hG]
  linarith [airy_wronskian x]

theorem airyGamma_bracket {x : ℝ} (hx : 0 < x) :
    airyDF x / airyDG x < airyGamma ∧ airyGamma < airyF x / airyG x := by
  have hne : ((fun t : ℝ => airyF t / airyG t) '' Ioi 0).Nonempty := ⟨_, ⟨1, by norm_num, rfl⟩⟩
  have hbdd : BddBelow ((fun t : ℝ => airyF t / airyG t) '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hF : 0 < airyF t := by linarith [airyF_pos_of_nonneg ht.le]
    have hG : 0 < airyG t := lt_of_lt_of_le ht (airyG_ge_of_nonneg ht.le)
    exact (div_pos hF hG).le
  constructor
  · have hlt : airyDF x / airyDG x < airyDF (x + 1) / airyDG (x + 1) :=
      airy_dratio_strictMonoOn hx (by show (0 : ℝ) < x + 1; linarith) (by linarith)
    have hle : airyDF (x + 1) / airyDG (x + 1) ≤ airyGamma := by
      apply le_csInf hne
      rintro _ ⟨t, ht, rfl⟩
      let M := max (x + 1) t
      have hM : 0 < M := lt_of_lt_of_le (by linarith : (0 : ℝ) < x + 1) (le_max_left _ _)
      have h1 : airyDF (x + 1) / airyDG (x + 1) ≤ airyDF M / airyDG M :=
        airy_dratio_strictMonoOn.monotoneOn (by show (0 : ℝ) < x + 1; linarith) hM (le_max_left _ _)
      have h2 : airyDF M / airyDG M < airyF M / airyG M := airy_dratio_lt_ratio hM
      have h3 : airyF M / airyG M ≤ airyF t / airyG t :=
        airy_ratio_strictAntiOn.antitoneOn ht hM (le_max_right _ _)
      linarith
    linarith
  · have hlt : airyF (x + 1) / airyG (x + 1) < airyF x / airyG x :=
      airy_ratio_strictAntiOn hx (by show (0 : ℝ) < x + 1; linarith) (by linarith)
    have hle : airyGamma ≤ airyF (x + 1) / airyG (x + 1) :=
      csInf_le hbdd ⟨x + 1, by show (0 : ℝ) < x + 1; linarith, rfl⟩
    linarith

theorem airyNorm_decay_properties :
    (∀ x ≥ 0, 0 < airyNorm x) ∧
    (∀ x ≥ 0, airyDNorm x < 0) ∧
    Tendsto airyNorm atTop (𝓝 0) := by
  have hpos : ∀ x ≥ 0, 0 < airyNorm x := fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [airyNorm_zero]; norm_num
    · have hG : 0 < airyG x := lt_of_lt_of_le hxpos (airyG_ge_of_nonneg hxpos.le)
      have hlt := (airyGamma_bracket hxpos).2
      have : airyGamma * airyG x < airyF x := (lt_div_iff₀ hG).mp hlt
      unfold airyNorm; linarith
  have hneg : ∀ x ≥ 0, airyDNorm x < 0 := fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [airyDNorm_zero]
      have h1 := (airyGamma_bracket (by norm_num : (0 : ℝ) < 1)).1
      have hDF : 0 ≤ airyDF 1 := airyDF_nonneg (by norm_num)
      have hDG : 0 < airyDG 1 := by linarith [airyDG_ge_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      have : 0 ≤ airyDF 1 / airyDG 1 := div_nonneg hDF hDG.le
      linarith
    · have hDG : 0 < airyDG x := by linarith [airyDG_ge_of_nonneg hxpos.le, pow_nonneg hxpos.le 3]
      have hlt := (airyGamma_bracket hxpos).1
      have : airyDF x < airyGamma * airyDG x := (div_lt_iff₀ hDG).mp hlt
      unfold airyDNorm; linarith
  have hbound : ∀ x > 0, airyNorm x < (1 + x ^ 3 / 3)⁻¹ := fun x hx => by
    have hG : 0 < airyG x := lt_of_lt_of_le hx (airyG_ge_of_nonneg hx.le)
    have hDG : 0 < airyDG x := by linarith [airyDG_ge_of_nonneg hx.le, pow_nonneg hx.le 3]
    have h1 := (airyGamma_bracket hx).1
    have hdiff : airyF x / airyG x - airyDF x / airyDG x = 1 / (airyG x * airyDG x) := by
      have hw := airy_wronskian x
      field_simp; linarith
    have hlt1 : airyNorm x < (airyDG x)⁻¹ := by
      have : airyNorm x = airyG x * (airyF x / airyG x - airyGamma) := by
        unfold airyNorm; field_simp
      rw [this]
      calc airyG x * (airyF x / airyG x - airyGamma)
          < airyG x * (airyF x / airyG x - airyDF x / airyDG x) := by gcongr
        _ = airyG x * (1 / (airyG x * airyDG x)) := by rw [hdiff]
        _ = (airyDG x)⁻¹ := by field_simp
    have hlt2 : (airyDG x)⁻¹ ≤ (1 + x ^ 3 / 3)⁻¹ :=
      inv_anti₀ (by positivity) (airyDG_ge_of_nonneg hx.le)
    linarith
  have htend : Tendsto airyNorm atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun x hx => (hpos x (by linarith)).le⟩)
      (eventually_atTop.mpr ⟨1, fun x hx => (hbound x (by linarith)).le⟩) ?_
    have htop : Tendsto (fun x : ℝ => 1 + x ^ 3 / 3) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 3))
    exact tendsto_inv_atTop_zero.comp htop
  exact ⟨hpos, hneg, htend⟩

theorem airyNorm_unique_decaying {y y' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt y (y' x) x) (h2 : ∀ x, HasDerivAt y' (x * y x) x)
    (hy0 : y 0 = 1) (hdecay : Tendsto y atTop (𝓝 0)) : y = airyNorm := by
  let c : ℝ := y' 0
  have hrep : ∀ x, y x = airyF x + c * airyG x := fun x => by
    let u : ℝ → ℝ := fun t => y t - (airyF t + c * airyG t)
    let u' : ℝ → ℝ := fun t => y' t - (airyDF t + c * airyDG t)
    have hu1 : ∀ t, HasDerivAt u (u' t) t := fun t =>
      (h1 t).fun_sub ((airyF_hasDerivAt t).fun_add ((airyG_hasDerivAt t).const_mul c))
    have hu2 : ∀ t, HasDerivAt u' (t * u t) t := fun t => by
      convert (h2 t).fun_sub ((airyDF_hasDerivAt t).fun_add ((airyDG_hasDerivAt t).const_mul c)) using 1
      dsimp only [u]; ring
    have hu0 : u 0 = 0 := by simp [u, hy0, airyF_zero, airyG_zero]
    have hu'0 : u' 0 = 0 := by simp [u', c, airyDF_zero, airyDG_zero]
    have := (airy_ode_unique hu1 hu2 hu0 hu'0 x).1
    dsimp only [u] at this; linarith
  have hc_eq : c = -airyGamma := by
    by_contra hne
    have hdiff : ∀ x, y x - airyNorm x = (c + airyGamma) * airyG x := fun x => by
      rw [hrep x]; unfold airyNorm; ring
    have ht0 : Tendsto (fun x => y x - airyNorm x) atTop (𝓝 0) := by
      simpa using hdecay.sub airyNorm_decay_properties.2.2
    have hGtop : Tendsto airyG atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun x hx => airyG_ge_of_nonneg hx⟩) tendsto_id
    have hne0 : c + airyGamma ≠ 0 := fun h => hne (by linarith)
    have hdiv : Tendsto (fun x => |(c + airyGamma) * airyG x|) atTop atTop := by
      have hpos : 0 < |c + airyGamma| := abs_pos.mpr hne0
      have h1' : Tendsto (fun x => |c + airyGamma| * airyG x) atTop atTop :=
        hGtop.const_mul_atTop hpos
      refine h1'.congr' (eventually_atTop.mpr ⟨0, fun x hx => ?_⟩)
      dsimp only
      rw [abs_mul, abs_of_nonneg (le_trans hx (airyG_ge_of_nonneg hx))]
    have hzero : Tendsto (fun x => |(c + airyGamma) * airyG x|) atTop (𝓝 0) := by
      simpa [hdiff] using ht0.abs
    exact not_tendsto_nhds_of_tendsto_atTop hdiv 0 hzero
  funext x
  rw [hrep x, hc_eq]; unfold airyNorm; ring

private lemma tsum_tail_le_two_mul {a : ℕ → ℝ} {N : ℕ}
    (hratio : ∀ k : ℕ, |a (k + 1 + N)| ≤ (1 / 2 : ℝ) * |a (k + N)|) :
    |∑' k : ℕ, a (k + N)| ≤ 2 * |a N| := by
  have hbound : ∀ k : ℕ, |a (k + N)| ≤ (1 / 2 : ℝ) ^ k * |a N| := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc |a (k + 1 + N)| ≤ (1 / 2 : ℝ) * |a (k + N)| := hratio k
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |a N|) := by gcongr
        _ = (1 / 2 : ℝ) ^ (k + 1) * |a N| := by rw [pow_succ]; ring
  have hgeom : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * |a N| :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right |a N|
  have hs_shift : Summable fun k : ℕ => |a (k + N)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbound hgeom
  calc |∑' k : ℕ, a (k + N)|
      ≤ ∑' k : ℕ, |a (k + N)| := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => a (k + N)) (by simpa [Real.norm_eq_abs] using hs_shift)
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * |a N| := hs_shift.tsum_le_tsum hbound hgeom
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * |a N| := tsum_mul_right
    _ = 2 * |a N| := by rw [tsum_geometric_two]

def airyFSumQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => airyFSumQ n x + airyFCoeffQ n * x ^ (3 * n)

def airyDFSumQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => airyDFSumQ n x + (3 * (n : ℚ)) * airyFCoeffQ n * x ^ (3 * n - 1)

def airyGSumQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => airyGSumQ n x + airyGCoeffQ n * x ^ (3 * n + 1)

def airyDGSumQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => airyDGSumQ n x + (3 * (n : ℚ) + 1) * airyGCoeffQ n * x ^ (3 * n)

private lemma airyFSumQ_cast (N : ℕ) (x : ℚ) :
    (airyFSumQ N x : ℝ) = ∑ n ∈ Finset.range N, airyFCoeff n * (x : ℝ) ^ (3 * n) := by
  induction N with
  | zero => simp [airyFSumQ]
  | succ n ih =>
    rw [airyFSumQ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp [airyFCoeff]

private lemma airyDFSumQ_cast (N : ℕ) (x : ℚ) :
    (airyDFSumQ N x : ℝ) = ∑ n ∈ Finset.range N, (3 * (n : ℝ)) * airyFCoeff n * (x : ℝ) ^ (3 * n - 1) := by
  induction N with
  | zero => simp [airyDFSumQ]
  | succ n ih =>
    rw [airyDFSumQ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp [airyFCoeff]

private lemma airyGSumQ_cast (N : ℕ) (x : ℚ) :
    (airyGSumQ N x : ℝ) = ∑ n ∈ Finset.range N, airyGCoeff n * (x : ℝ) ^ (3 * n + 1) := by
  induction N with
  | zero => simp [airyGSumQ]
  | succ n ih =>
    rw [airyGSumQ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp [airyGCoeff]

private lemma airyDGSumQ_cast (N : ℕ) (x : ℚ) :
    (airyDGSumQ N x : ℝ) = ∑ n ∈ Finset.range N, (3 * (n : ℝ) + 1) * airyGCoeff n * (x : ℝ) ^ (3 * n) := by
  induction N with
  | zero => simp [airyDGSumQ]
  | succ n ih =>
    rw [airyDGSumQ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp [airyGCoeff]

private lemma airyF_approx {N : ℕ} (hN : 6 ≤ N) {x : ℚ} (hx : |(x : ℝ)| ≤ 5) :
    |airyF x - (airyFSumQ N x : ℝ)| ≤ 2 * (airyFCoeff N * |(x : ℝ)| ^ (3 * N)) := by
  have hsplit := (summable_airyF_term (x : ℝ)).sum_add_tsum_nat_add N
  have hdiff : airyF x - (airyFSumQ N x : ℝ) =
      ∑' k : ℕ, airyFCoeff (k + N) * (x : ℝ) ^ (3 * (k + N)) := by
    rw [airyFSumQ_cast]; unfold airyF; linarith
  rw [hdiff]
  have htail := tsum_tail_le_two_mul (a := fun n => airyFCoeff n * (x : ℝ) ^ (3 * n)) (N := N) fun k => by
    have hidx : k + 1 + N = (k + N) + 1 := by omega
    rw [hidx, airyFCoeff_succ, abs_mul, abs_mul, abs_of_pos (airyFCoeff_pos _),
      abs_of_pos (div_pos (airyFCoeff_pos _) (by positivity)), abs_pow, abs_pow]
    have hpow : |(x : ℝ)| ^ (3 * (k + N + 1)) = |(x : ℝ)| ^ 3 * |(x : ℝ)| ^ (3 * (k + N)) := by
      rw [show 3 * (k + N + 1) = 3 + 3 * (k + N) by omega, pow_add]
    rw [hpow]
    have hx3 : |(x : ℝ)| ^ 3 ≤ 125 := by
      calc |(x : ℝ)| ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
        _ = 125 := by norm_num
    have hden : (250 : ℝ) ≤ ((3 * (k + N) + 3 : ℕ) : ℝ) * ((3 * (k + N) + 2 : ℕ) : ℝ) := by
      have h1 : (21 : ℝ) ≤ ((3 * (k + N) + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ 3 * (k + N) + 3)
      have h2 : (20 : ℝ) ≤ ((3 * (k + N) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ 3 * (k + N) + 2)
      nlinarith
    have hfrac : |(x : ℝ)| ^ 3 / (((3 * (k + N) + 3 : ℕ) : ℝ) * ((3 * (k + N) + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc airyFCoeff (k + N) / (((3 * (k + N) + 3 : ℕ) : ℝ) * ((3 * (k + N) + 2 : ℕ) : ℝ)) *
          (|(x : ℝ)| ^ 3 * |(x : ℝ)| ^ (3 * (k + N)))
        = (|(x : ℝ)| ^ 3 / (((3 * (k + N) + 3 : ℕ) : ℝ) * ((3 * (k + N) + 2 : ℕ) : ℝ))) *
          (airyFCoeff (k + N) * |(x : ℝ)| ^ (3 * (k + N))) := by ring
      _ ≤ (1 / 2 : ℝ) * (airyFCoeff (k + N) * |(x : ℝ)| ^ (3 * (k + N))) :=
          mul_le_mul_of_nonneg_right hfrac (mul_nonneg (airyFCoeff_pos _).le (pow_nonneg (abs_nonneg _) _))
  simpa [abs_mul, abs_of_pos (airyFCoeff_pos N), abs_pow] using htail

private lemma airyG_approx {N : ℕ} (hN : 6 ≤ N) {x : ℚ} (hx : |(x : ℝ)| ≤ 5) :
    |airyG x - (airyGSumQ N x : ℝ)| ≤ 2 * (airyGCoeff N * |(x : ℝ)| ^ (3 * N + 1)) := by
  have hsplit := (summable_airyG_term (x : ℝ)).sum_add_tsum_nat_add N
  have hdiff : airyG x - (airyGSumQ N x : ℝ) =
      ∑' k : ℕ, airyGCoeff (k + N) * (x : ℝ) ^ (3 * (k + N) + 1) := by
    rw [airyGSumQ_cast]; unfold airyG; linarith
  rw [hdiff]
  have htail := tsum_tail_le_two_mul (a := fun n => airyGCoeff n * (x : ℝ) ^ (3 * n + 1)) (N := N) fun k => by
    have hidx : k + 1 + N = (k + N) + 1 := by omega
    rw [hidx, airyGCoeff_succ, abs_mul, abs_mul, abs_of_pos (airyGCoeff_pos _),
      abs_of_pos (div_pos (airyGCoeff_pos _) (by positivity)), abs_pow, abs_pow]
    have hpow : |(x : ℝ)| ^ (3 * (k + N + 1) + 1) = |(x : ℝ)| ^ 3 * |(x : ℝ)| ^ (3 * (k + N) + 1) := by
      rw [show 3 * (k + N + 1) + 1 = 3 + (3 * (k + N) + 1) by omega, pow_add]
    rw [hpow]
    have hx3 : |(x : ℝ)| ^ 3 ≤ 125 := by
      calc |(x : ℝ)| ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
        _ = 125 := by norm_num
    have hden : (250 : ℝ) ≤ ((3 * (k + N) + 4 : ℕ) : ℝ) * ((3 * (k + N) + 3 : ℕ) : ℝ) := by
      have h1 : (22 : ℝ) ≤ ((3 * (k + N) + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 22 ≤ 3 * (k + N) + 4)
      have h2 : (21 : ℝ) ≤ ((3 * (k + N) + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ 3 * (k + N) + 3)
      nlinarith
    have hfrac : |(x : ℝ)| ^ 3 / (((3 * (k + N) + 4 : ℕ) : ℝ) * ((3 * (k + N) + 3 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc airyGCoeff (k + N) / (((3 * (k + N) + 4 : ℕ) : ℝ) * ((3 * (k + N) + 3 : ℕ) : ℝ)) *
          (|(x : ℝ)| ^ 3 * |(x : ℝ)| ^ (3 * (k + N) + 1))
        = (|(x : ℝ)| ^ 3 / (((3 * (k + N) + 4 : ℕ) : ℝ) * ((3 * (k + N) + 3 : ℕ) : ℝ))) *
          (airyGCoeff (k + N) * |(x : ℝ)| ^ (3 * (k + N) + 1)) := by ring
      _ ≤ (1 / 2 : ℝ) * (airyGCoeff (k + N) * |(x : ℝ)| ^ (3 * (k + N) + 1)) :=
          mul_le_mul_of_nonneg_right hfrac (mul_nonneg (airyGCoeff_pos _).le (pow_nonneg (abs_nonneg _) _))
  simpa [abs_mul, abs_of_pos (airyGCoeff_pos N), abs_pow] using htail

private lemma airyDG_approx {N : ℕ} (hN : 6 ≤ N) {x : ℚ} (hx : |(x : ℝ)| ≤ 5) :
    |airyDG x - (airyDGSumQ N x : ℝ)| ≤ 2 * ((3 * (N : ℝ) + 1) * airyGCoeff N * |(x : ℝ)| ^ (3 * N)) := by
  have hsplit := (summable_airyDG_term (x : ℝ)).sum_add_tsum_nat_add N
  have hdiff : airyDG x - (airyDGSumQ N x : ℝ) =
      ∑' k : ℕ, (3 * ((k + N : ℕ) : ℝ) + 1) * airyGCoeff (k + N) * (x : ℝ) ^ (3 * (k + N)) := by
    rw [airyDGSumQ_cast]; unfold airyDG; linarith
  rw [hdiff]
  have htail := tsum_tail_le_two_mul
    (a := fun n => (3 * (n : ℝ) + 1) * airyGCoeff n * (x : ℝ) ^ (3 * n)) (N := N) fun k => by
    have hidx : k + 1 + N = (k + N) + 1 := by omega
    rw [hidx, airyGCoeff_succ, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 3 * ((k + N + 1 : ℕ) : ℝ) + 1),
      abs_of_pos (by positivity : (0 : ℝ) < 3 * ((k + N : ℕ) : ℝ) + 1),
      abs_of_pos (airyGCoeff_pos _),
      abs_of_pos (div_pos (airyGCoeff_pos _) (by positivity)), abs_pow, abs_pow]
    have hpow : |(x : ℝ)| ^ (3 * (k + N + 1)) = |(x : ℝ)| ^ 3 * |(x : ℝ)| ^ (3 * (k + N)) := by
      rw [show 3 * (k + N + 1) = 3 + 3 * (k + N) by omega, pow_add]
    rw [hpow]
    have hcancel : (3 * ((k + N + 1 : ℕ) : ℝ) + 1) = ((3 * (k + N) + 4 : ℕ) : ℝ) := by push_cast; ring
    have hpos4 : (0 : ℝ) < ((3 * (k + N) + 4 : ℕ) : ℝ) := by positivity
    have hpos3 : (0 : ℝ) < ((3 * (k + N) + 3 : ℕ) : ℝ) := by positivity
    have hpos1 : (0 : ℝ) < 3 * ((k + N : ℕ) : ℝ) + 1 := by positivity
    have hx3 : |(x : ℝ)| ^ 3 ≤ 125 := by
      calc |(x : ℝ)| ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
        _ = 125 := by norm_num
    have hden : (250 : ℝ) ≤ ((3 * (k + N) + 3 : ℕ) : ℝ) * (3 * ((k + N : ℕ) : ℝ) + 1) := by
      have h1 : (21 : ℝ) ≤ ((3 * (k + N) + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ 3 * (k + N) + 3)
      have h2 : (19 : ℝ) ≤ 3 * ((k + N : ℕ) : ℝ) + 1 := by
        have : (19 : ℕ) ≤ 3 * (k + N) + 1 := by omega
        exact_mod_cast this
      nlinarith
    have hfrac : |(x : ℝ)| ^ 3 / (((3 * (k + N) + 3 : ℕ) : ℝ) * (3 * ((k + N : ℕ) : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrew : (3 * ((k + N + 1 : ℕ) : ℝ) + 1) *
        (airyGCoeff (k + N) / (((3 * (k + N) + 4 : ℕ) : ℝ) * ((3 * (k + N) + 3 : ℕ) : ℝ))) *
        (|(x : ℝ)| ^ 3 * |(x : ℝ)| ^ (3 * (k + N))) =
        (|(x : ℝ)| ^ 3 / (((3 * (k + N) + 3 : ℕ) : ℝ) * (3 * ((k + N : ℕ) : ℝ) + 1))) *
        ((3 * ((k + N : ℕ) : ℝ) + 1) * airyGCoeff (k + N) * |(x : ℝ)| ^ (3 * (k + N))) := by
      rw [hcancel]; field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hfrac
      (mul_nonneg (mul_nonneg hpos1.le (airyGCoeff_pos _).le) (pow_nonneg (abs_nonneg _) _))
  simpa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * (N : ℝ) + 1),
    abs_of_pos (airyGCoeff_pos N), abs_pow] using htail

private lemma airyDF_ge_partial (N : ℕ) {x : ℚ} (hx : 0 ≤ (x : ℝ)) :
    (airyDFSumQ N x : ℝ) ≤ airyDF x := by
  rw [airyDFSumQ_cast]
  have hsplit := (summable_airyDF_term (x : ℝ)).sum_add_tsum_nat_add N
  have htail : 0 ≤ ∑' k : ℕ, (3 * ((k + N : ℕ) : ℝ)) * airyFCoeff (k + N) * (x : ℝ) ^ (3 * (k + N) - 1) :=
    tsum_nonneg fun k => mul_nonneg (mul_nonneg (by positivity) (airyFCoeff_pos _).le) (pow_nonneg hx _)
  unfold airyDF; linarith

private lemma airyG_ge_partial (N : ℕ) {x : ℚ} (hx : 0 ≤ (x : ℝ)) :
    (airyGSumQ N x : ℝ) ≤ airyG x := by
  rw [airyGSumQ_cast]
  have hsplit := (summable_airyG_term (x : ℝ)).sum_add_tsum_nat_add N
  have htail : 0 ≤ ∑' k : ℕ, airyGCoeff (k + N) * (x : ℝ) ^ (3 * (k + N) + 1) :=
    tsum_nonneg fun k => mul_nonneg (airyGCoeff_pos _).le (pow_nonneg hx _)
  unfold airyG; linarith

theorem airyGamma_bounds :
    (72901 / 100000 : ℝ) < airyGamma ∧ airyGamma < (72902 / 100000 : ℝ) := by
  have hbr := airyGamma_bracket (x := (5 : ℝ)) (by norm_num)
  have hDF_lo : (airyDFSumQ 13 5 : ℝ) ≤ airyDF 5 := by
    simpa using airyDF_ge_partial 13 (x := 5) (by norm_num)
  have hG_lo : (airyGSumQ 13 5 : ℝ) ≤ airyG 5 := by
    simpa using airyG_ge_partial 13 (x := 5) (by norm_num)
  have hF_hi : airyF 5 ≤ (airyFSumQ 13 5 : ℝ) + 2 * (airyFCoeff 13 * (5 : ℝ) ^ 39) := by
    have h := (abs_le.mp (airyF_approx (N := 13) (by omega) (x := 5) (by norm_num))).2
    have h5 : |(5 : ℝ)| = 5 := by norm_num
    simp only [Rat.cast_ofNat, h5] at h
    norm_num at h ⊢
    linarith
  have hDG_hi : airyDG 5 ≤ (airyDGSumQ 13 5 : ℝ) + 2 * (40 * airyGCoeff 13 * (5 : ℝ) ^ 39) := by
    have h := (abs_le.mp (airyDG_approx (N := 13) (by omega) (x := 5) (by norm_num))).2
    have h5 : |(5 : ℝ)| = 5 := by norm_num
    simp only [Rat.cast_ofNat, h5] at h
    norm_num at h ⊢
    linarith
  have hq_lo : (72901 / 100000 : ℚ) * (airyDGSumQ 13 5 + 2 * 40 * airyGCoeffQ 13 * 5 ^ 39) <
      airyDFSumQ 13 5 := by
    norm_num [airyDGSumQ, airyDFSumQ, airyFCoeffQ, airyGCoeffQ]
  have hq_hi : airyFSumQ 13 5 + 2 * airyFCoeffQ 13 * 5 ^ 39 <
      (72902 / 100000 : ℚ) * airyGSumQ 13 5 := by
    norm_num [airyFSumQ, airyGSumQ, airyFCoeffQ, airyGCoeffQ]
  have hG_pos : 0 < airyG 5 := lt_of_lt_of_le (by norm_num) (airyG_ge_of_nonneg (by norm_num))
  have hDG_pos : 0 < airyDG 5 := by linarith [airyDG_ge_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
  have hlo : (72901 / 100000 : ℝ) < airyDF 5 / airyDG 5 := by
    rw [lt_div_iff₀ hDG_pos]
    have hr : (72901 / 100000 : ℝ) * ((airyDGSumQ 13 5 : ℝ) + 2 * (40 * airyGCoeff 13 * (5 : ℝ) ^ 39)) <
        (airyDFSumQ 13 5 : ℝ) := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr hq_lo
      simpa [airyGCoeff, mul_assoc] using hcast
    nlinarith
  have hhi : airyF 5 / airyG 5 < (72902 / 100000 : ℝ) := by
    rw [div_lt_iff₀ hG_pos]
    have hr : (airyFSumQ 13 5 : ℝ) + 2 * (airyFCoeff 13 * (5 : ℝ) ^ 39) <
        (72902 / 100000 : ℝ) * (airyGSumQ 13 5 : ℝ) := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr hq_hi
      simpa [airyFCoeff, mul_assoc] using hcast
    nlinarith
  exact ⟨lt_trans hlo hbr.1, lt_trans hbr.2 hhi⟩

theorem airyNorm_neg_2338_pos : 0 < airyNorm (-(2338 / 1000 : ℝ)) := by
  let x1 : ℚ := -(2338 / 1000)
  have hx1_cast : (x1 : ℝ) = -(2338 / 1000 : ℝ) := by norm_num [x1]
  have hx1_abs : |(x1 : ℝ)| = (2338 / 1000 : ℝ) := by rw [hx1_cast]; norm_num
  have hF := (abs_le.mp (airyF_approx (N := 7) (by omega) (x := x1) (by rw [hx1_abs]; norm_num))).1
  have hG := (abs_le.mp (airyG_approx (N := 7) (by omega) (x := x1) (by rw [hx1_abs]; norm_num))).2
  rw [hx1_abs, hx1_cast] at hF hG
  have hqG_neg : airyGSumQ 7 x1 + 2 * airyGCoeffQ 7 * (2338 / 1000 : ℚ) ^ 22 < 0 := by
    norm_num [x1, airyGSumQ, airyGCoeffQ]
  have hqV_pos : (0 : ℚ) < (airyFSumQ 7 x1 - 2 * airyFCoeffQ 7 * (2338 / 1000 : ℚ) ^ 21) -
      (72901 / 100000 : ℚ) * (airyGSumQ 7 x1 + 2 * airyGCoeffQ 7 * (2338 / 1000 : ℚ) ^ 22) := by
    norm_num [x1, airyFSumQ, airyGSumQ, airyFCoeffQ, airyGCoeffQ]
  have hG_neg : airyG (-(2338 / 1000 : ℝ)) < 0 := by
    have hr := (Rat.cast_lt (K := ℝ)).mpr hqG_neg
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero] at hr
    change (airyGSumQ 7 x1 : ℝ) + 2 * airyGCoeff 7 * (2338 / 1000 : ℝ) ^ 22 < 0 at hr
    linarith
  have hV_pos : 0 < ((airyFSumQ 7 x1 : ℝ) - 2 * (airyFCoeff 7 * (2338 / 1000 : ℝ) ^ 21)) -
      (72901 / 100000 : ℝ) * ((airyGSumQ 7 x1 : ℝ) + 2 * (airyGCoeff 7 * (2338 / 1000 : ℝ) ^ 22)) := by
    have hr := (Rat.cast_lt (K := ℝ)).mpr hqV_pos
    simpa [airyFCoeff, airyGCoeff, mul_assoc] using hr
  have hglo := airyGamma_bounds.1
  unfold airyNorm
  nlinarith

theorem airyNorm_neg_40879_neg : airyNorm (-(40879 / 10000 : ℝ)) < 0 := by
  let x2 : ℚ := -(40879 / 10000)
  have hx2_cast : (x2 : ℝ) = -(40879 / 10000 : ℝ) := by norm_num [x2]
  have hx2_abs : |(x2 : ℝ)| = (40879 / 10000 : ℝ) := by rw [hx2_cast]; norm_num
  have hF := (abs_le.mp (airyF_approx (N := 11) (by omega) (x := x2) (by rw [hx2_abs]; norm_num))).2
  have hG := (abs_le.mp (airyG_approx (N := 11) (by omega) (x := x2) (by rw [hx2_abs]; norm_num))).1
  rw [hx2_abs, hx2_cast] at hF hG
  have hqG_pos : (0 : ℚ) < airyGSumQ 11 x2 - 2 * airyGCoeffQ 11 * (40879 / 10000 : ℚ) ^ 34 := by
    norm_num [x2, airyGSumQ, airyGCoeffQ]
  have hqV_neg : (airyFSumQ 11 x2 + 2 * airyFCoeffQ 11 * (40879 / 10000 : ℚ) ^ 33) -
      (72901 / 100000 : ℚ) * (airyGSumQ 11 x2 - 2 * airyGCoeffQ 11 * (40879 / 10000 : ℚ) ^ 34) < 0 := by
    norm_num [x2, airyFSumQ, airyGSumQ, airyFCoeffQ, airyGCoeffQ]
  have hG_pos : 0 < airyG (-(40879 / 10000 : ℝ)) := by
    have hr := (Rat.cast_lt (K := ℝ)).mpr hqG_pos
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero] at hr
    change 0 < (airyGSumQ 11 x2 : ℝ) - 2 * airyGCoeff 11 * (40879 / 10000 : ℝ) ^ 34 at hr
    linarith
  have hV_neg : ((airyFSumQ 11 x2 : ℝ) + 2 * (airyFCoeff 11 * (40879 / 10000 : ℝ) ^ 33)) -
      (72901 / 100000 : ℝ) * ((airyGSumQ 11 x2 : ℝ) - 2 * (airyGCoeff 11 * (40879 / 10000 : ℝ) ^ 34)) < 0 := by
    have hr := (Rat.cast_lt (K := ℝ)).mpr hqV_neg
    simpa [airyFCoeff, airyGCoeff, mul_assoc] using hr
  have hglo := airyGamma_bounds.1
  unfold airyNorm
  nlinarith

def airyV (x : ℝ) : ℝ := airyNorm (-x)
def airyDV (x : ℝ) : ℝ := -airyDNorm (-x)

lemma airyV_hasDerivAt (x : ℝ) : HasDerivAt airyV (airyDV x) x := by
  have h : HasDerivAt (fun t : ℝ => airyNorm (-t)) (airyDNorm (-x) * (-1)) x :=
    HasDerivAt.comp x (airyNorm_hasDerivAt (-x)) (hasDerivAt_neg x)
  unfold airyV airyDV
  convert h using 1
  ring

lemma airyDV_hasDerivAt (x : ℝ) : HasDerivAt airyDV (-x * airyV x) x := by
  have h1 : HasDerivAt (fun t : ℝ => airyDNorm (-t)) ((-x * airyNorm (-x)) * (-1)) x :=
    HasDerivAt.comp x (airyDNorm_hasDerivAt (-x)) (hasDerivAt_neg x)
  have h2 : HasDerivAt airyDV (-((-x * airyNorm (-x)) * (-1))) x := h1.neg
  convert h2 using 1
  unfold airyV; ring

lemma airyV_continuous : Continuous airyV :=
  continuous_iff_continuousAt.mpr fun x => (airyV_hasDerivAt x).continuousAt

lemma airyDV_ne_zero_of_airyV_zero {α : ℝ} (hα : airyV α = 0) : airyDV α ≠ 0 := by
  intro hα'
  have hu1 : ∀ x, HasDerivAt airyNorm (airyDNorm x) x := airyNorm_hasDerivAt
  have hu2 : ∀ x, HasDerivAt airyDNorm (x * airyNorm x) x := airyDNorm_hasDerivAt
  have hz0 : airyNorm (-α) = 0 := hα
  have hz0' : airyDNorm (-α) = 0 := by unfold airyDV at hα'; linarith
  have h0 := (airy_ode_unique hu1 hu2 hz0 hz0' 0).1
  rw [airyNorm_zero] at h0
  norm_num at h0

theorem airyV_consecutive_zero_sep {α β R : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβR : β ≤ R)
    (hzα : airyV α = 0) (hzβ : airyV β = 0) (hno : ∀ x ∈ Ioo α β, airyV x ≠ 0) :
    Real.pi / Real.sqrt R ≤ β - α := by
  have hRpos : 0 < R := by linarith
  have hsqR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos

  have hmid : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have hsign_const : (∀ x ∈ Ioo α β, 0 < airyV x) ∨ (∀ x ∈ Ioo α β, airyV x < 0) := by
    rcases lt_or_gt_of_ne (hno _ hmid) with hneg | hpos
    · right
      intro x hx
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hgt
      · exact hno x hx h0.symm
      · rcases le_total x ((α + β) / 2) with hle | hle
        · have hivt := intermediate_value_Icc' hle airyV_continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Icc (airyV ((α + β) / 2)) (airyV x) := ⟨hneg.le, hgt.le⟩
          rcases hivt h0mem with ⟨c, hc, hvc⟩
          exact hno c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hmid.2⟩ hvc
        · have hivt := intermediate_value_Icc hle airyV_continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Icc (airyV ((α + β) / 2)) (airyV x) := ⟨hneg.le, hgt.le⟩
          rcases hivt h0mem with ⟨c, hc, hvc⟩
          exact hno c ⟨lt_of_lt_of_le hmid.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hvc
    · left
      intro x hx
      by_contra hle'
      push Not at hle'
      rcases eq_or_lt_of_le hle' with h0 | hlt
      · exact hno x hx h0
      · rcases le_total x ((α + β) / 2) with hle | hle
        · have hivt := intermediate_value_Icc hle airyV_continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Icc (airyV x) (airyV ((α + β) / 2)) := ⟨hlt.le, hpos.le⟩
          rcases hivt h0mem with ⟨c, hc, hvc⟩
          exact hno c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hmid.2⟩ hvc
        · have hivt := intermediate_value_Icc' hle airyV_continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Icc (airyV x) (airyV ((α + β) / 2)) := ⟨hlt.le, hpos.le⟩
          rcases hivt h0mem with ⟨c, hc, hvc⟩
          exact hno c ⟨lt_of_lt_of_le hmid.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hvc
  obtain ⟨s, hs_pos⟩ : ∃ s : ℝ, ∀ x ∈ Ioo α β, 0 < s * airyV x := by
    rcases hsign_const with h | h
    · exact ⟨1, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, fun x hx => by linarith [h x hx]⟩
  by_contra hlt
  push Not at hlt
  let ω : ℝ := Real.pi / (β - α)
  have hω_gt : Real.sqrt R < ω := by
    dsimp only [ω]
    rw [lt_div_iff₀ hsqR] at hlt
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hωsq : R < ω ^ 2 := by
    have := mul_lt_mul hω_gt hω_gt.le hsqR (by linarith)
    rwa [Real.mul_self_sqrt hRpos.le, ← sq] at this
  let u : ℝ → ℝ := fun t => s * airyV t
  let u' : ℝ → ℝ := fun t => s * airyDV t
  let w : ℝ → ℝ := fun t => Real.sin (ω * (t - α))
  let w' : ℝ → ℝ := fun t => ω * Real.cos (ω * (t - α))
  let W : ℝ → ℝ := fun t => u' t * w t - u t * w' t
  have hW_deriv : ∀ t, HasDerivAt W ((ω ^ 2 - t) * u t * w t) t := fun t => by
    have hu1 : HasDerivAt u (u' t) t := (airyV_hasDerivAt t).const_mul s
    have hu2 : HasDerivAt u' (-t * u t) t := by
      convert (airyDV_hasDerivAt t).const_mul s using 1; dsimp only [u]; ring
    have hlin : HasDerivAt (fun x => ω * (x - α)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const α).const_mul ω
    have hw1 : HasDerivAt w (w' t) t := by
      convert hlin.sin using 1; dsimp only [w']; ring
    have hw2 : HasDerivAt w' (-(ω ^ 2) * w t) t := by
      convert (hlin.cos.const_mul ω) using 1; dsimp only [w]; ring
    convert (hu2.fun_mul hw1).fun_sub (hu1.fun_mul hw2) using 1
    ring
  have hW_mono : StrictMonoOn W (Icc α β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc α β)
      (fun t _ => (hW_deriv t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hW_deriv t).deriv]
    have h1 : 0 < ω ^ 2 - t := by linarith [ht.2]
    have h2 : 0 < u t := hs_pos t ht
    have harg1 : 0 < ω * (t - α) := mul_pos (div_pos Real.pi_pos (by linarith)) (by linarith [ht.1])
    have harg2 : ω * (t - α) < Real.pi := by
      dsimp only [ω]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos, ht.2]
    have h3 : 0 < w t := Real.sin_pos_of_pos_of_lt_pi harg1 harg2
    positivity
  have hW_lt : W α < W β := hW_mono ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ hαβ
  have hWα : W α = 0 := by simp [W, u, w, hzα]
  have hWβ : W β = 0 := by
    have harg : ω * (β - α) = Real.pi := div_mul_cancel₀ Real.pi (by linarith)
    simp [W, u, w, hzβ, harg]
  linarith

theorem airyV_zero_sep {α β R : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβR : β ≤ R)
    (hzα : airyV α = 0) (hzβ : airyV β = 0) :
    Real.pi / Real.sqrt R ≤ β - α := by

  have hne := airyDV_ne_zero_of_airyV_zero hzα

  obtain ⟨δ, hδ_pos, hδ_nz⟩ : ∃ δ > 0, ∀ t ∈ Ioo α (α + δ), airyV t ≠ 0 := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt α)
    have hball := Metric.tendsto_nhds.mp hlim (|airyDV α| / 2) (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    rcases hball with ⟨δ, hδ, hδ_spec⟩
    refine ⟨δ, hδ, fun t ht hvt => ?_⟩
    have hdist : dist t α < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
    have hspec := hδ_spec hdist (show t ∈ ({α}ᶜ : Set ℝ) from ne_of_gt ht.1)
    simp only [slope_def_field, hvt, hzα, sub_self, zero_div, dist_zero_left, Real.norm_eq_abs] at hspec
    linarith [abs_pos.mpr hne]
  let S : Set ℝ := {t ∈ Icc (min (α + δ / 2) β) β | airyV t = 0}
  have hS_ne : S.Nonempty := ⟨β, ⟨⟨min_le_right _ _, le_rfl⟩, hzβ⟩⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_singleton.preimage airyV_continuous)
  have hS_bdd : BddBelow S := ⟨min (α + δ / 2) β, fun t ht => ht.1.1⟩
  let β₁ : ℝ := sInf S
  have hβ₁_mem : β₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hβ₁_gt : α < β₁ := lt_of_lt_of_le (lt_min (by linarith) hαβ) hβ₁_mem.1.1
  have hβ₁_le : β₁ ≤ β := hβ₁_mem.1.2
  have hno : ∀ t ∈ Ioo α β₁, airyV t ≠ 0 := fun t ht hvt => by
    by_cases h1 : t < α + δ / 2
    · exact hδ_nz t ⟨ht.1, by linarith⟩ hvt
    · push Not at h1
      have ht_mem : t ∈ S := ⟨⟨le_trans (min_le_left _ _) h1, le_trans ht.2.le hβ₁_le⟩, hvt⟩
      have := csInf_le hS_bdd ht_mem
      linarith [ht.2]
  have hsep := airyV_consecutive_zero_sep hα hβ₁_gt (le_trans hβ₁_le hβR) hzα hβ₁_mem.2 hno
  linarith

theorem airyV_pos_on_zero_one : ∀ x ∈ Icc (0 : ℝ) 1, 0 < airyV x := by
  by_contra hall
  push Not at hall
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | airyV x ≤ 0}
  have hS_ne : S.Nonempty := by rcases hall with ⟨x, hx, hle⟩; exact ⟨x, hx, hle⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Iic.preimage airyV_continuous)
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  let α : ℝ := sInf S
  have hα_mem : α ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_mem.1.1 with h0 | hgt
    · exfalso; have := hα_mem.2; rw [← h0, airyV, neg_zero, airyNorm_zero] at this; norm_num at this
    · exact hgt
  have hpos_before : ∀ t ∈ Ico (0 : ℝ) α, 0 < airyV t := fun t ht => by
    by_contra hle; push Not at hle
    have := csInf_le hS_bdd ⟨⟨ht.1, le_trans ht.2.le hα_mem.1.2⟩, hle⟩
    linarith [ht.2]
  have hα_zero : airyV α = 0 := by
    refine le_antisymm hα_mem.2 ?_
    have hlim : Tendsto airyV (𝓝[<] α) (𝓝 (airyV α)) :=
      airyV_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    refine (eventually_gt_nhds hα_pos).mono fun t ht hlt => (hpos_before t ⟨ht.le, hlt⟩).le
  have hDV_nonpos : airyDV α ≤ 0 := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt α)).mono_left
      (nhdsWithin_mono α (show Iio α ⊆ {α}ᶜ from fun t ht => ne_of_lt ht))
    refine le_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    refine (eventually_gt_nhds hα_pos).mono fun t ht hlt => ?_
    rw [slope_def_field, hα_zero, sub_zero]
    have hlt' : t < α := hlt
    exact div_nonpos_of_nonneg_of_nonpos (hpos_before t ⟨ht.le, hlt'⟩).le (by linarith)
  let W : ℝ → ℝ := fun t => airyDV t * Real.cos t + airyV t * Real.sin t
  have hW_deriv : ∀ t, HasDerivAt W ((1 - t) * airyV t * Real.cos t) t := fun t => by
    have h1 := (airyDV_hasDerivAt t).fun_mul (Real.hasDerivAt_cos t)
    have h2 := (airyV_hasDerivAt t).fun_mul (Real.hasDerivAt_sin t)
    convert h1.fun_add h2 using 1; ring
  have hW_mono : MonotoneOn W (Icc 0 α) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
      (fun t _ => (hW_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hW_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hW_deriv t).deriv]
    have h1 : 0 ≤ 1 - t := by linarith [ht.2, hα_mem.1.2]
    have h2 : 0 ≤ airyV t := (hpos_before t ⟨ht.1.le, ht.2⟩).le
    have h3 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, ht.1],
      by linarith [Real.pi_gt_three, ht.2, hα_mem.1.2]⟩
    positivity
  have hW0_le : W 0 ≤ W α := hW_mono ⟨le_rfl, hα_pos.le⟩ ⟨hα_pos.le, le_rfl⟩ hα_pos.le
  have hW0 : W 0 = airyGamma := by
    simp [W, airyDV, airyDNorm_zero, airyV, airyNorm_zero]
  have hWα : W α ≤ 0 := by
    simp only [W, hα_zero, zero_mul, add_zero]
    have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three, hα_pos], by linarith [Real.pi_gt_three, hα_mem.1.2]⟩
    exact mul_nonpos_of_nonpos_of_nonneg hDV_nonpos hcos.le
  linarith [airyGamma_bounds.1]

private lemma exists_sign_after_zero {α b : ℝ} (hαb : α < b) (hz : airyV α = 0) :
    (0 < airyDV α → ∃ t ∈ Ioo α b, 0 < airyV t) ∧
    (airyDV α < 0 → ∃ t ∈ Ioo α b, airyV t < 0) := by
  have hlim := (hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt α)).mono_left
    (nhdsWithin_mono α (show Ioi α ⊆ {α}ᶜ from fun t ht => ne_of_gt ht))
  constructor
  · intro hpos
    have hev := (hlim.eventually (eventually_gt_nhds hpos)).and
      (eventually_nhdsWithin_of_forall (s := Ioi α) fun t ht => ht)
    have hev2 := hev.and (nhdsWithin_le_nhds (eventually_lt_nhds hαb))
    rcases hev2.exists with ⟨t, ⟨hsl, hgt⟩, hlt⟩
    have hgt' : α < t := hgt
    rw [slope_def_field, hz, sub_zero, div_pos_iff_of_pos_right (by linarith : 0 < t - α)] at hsl
    exact ⟨t, ⟨hgt', hlt⟩, hsl⟩
  · intro hneg
    have hev := (hlim.eventually (eventually_lt_nhds hneg)).and
      (eventually_nhdsWithin_of_forall (s := Ioi α) fun t ht => ht)
    have hev2 := hev.and (nhdsWithin_le_nhds (eventually_lt_nhds hαb))
    rcases hev2.exists with ⟨t, ⟨hsl, hgt⟩, hlt⟩
    have hgt' : α < t := hgt
    rw [slope_def_field, hz, sub_zero, div_neg_iff] at hsl
    rcases hsl with ⟨_, hbad⟩ | ⟨hvt, _⟩
    · linarith
    · exact ⟨t, ⟨hgt', hlt⟩, hvt⟩

theorem airyV_pos_on_2338 : ∀ x ∈ Icc (0 : ℝ) (2338 / 1000 : ℝ), 0 < airyV x := by
  by_contra hall
  push Not at hall
  let R1 : ℝ := 2338 / 1000
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) R1 | airyV x ≤ 0}
  have hS_ne : S.Nonempty := by rcases hall with ⟨x, hx, hle⟩; exact ⟨x, hx, hle⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage airyV_continuous)
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  let α : ℝ := sInf S
  have hα_mem : α ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hα_gt1 : 1 < α := by
    by_contra hle; push Not at hle
    linarith [airyV_pos_on_zero_one α ⟨hα_mem.1.1, hle⟩, hα_mem.2]
  have hα_lt : α < R1 := by
    rcases eq_or_lt_of_le hα_mem.1.2 with hEq | hlt
    · exfalso; have := hα_mem.2; rw [hEq] at this
      unfold airyV at this; dsimp only [R1] at this; linarith [airyNorm_neg_2338_pos]
    · exact hlt
  have hpos_before : ∀ t ∈ Ico (0 : ℝ) α, 0 < airyV t := fun t ht => by
    by_contra hle; push Not at hle
    have := csInf_le hS_bdd ⟨⟨ht.1, le_trans ht.2.le hα_mem.1.2⟩, hle⟩
    linarith [ht.2]
  have hα_zero : airyV α = 0 := by
    refine le_antisymm hα_mem.2 ?_
    have hlim : Tendsto airyV (𝓝[<] α) (𝓝 (airyV α)) :=
      airyV_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    refine (eventually_gt_nhds (by linarith : (0 : ℝ) < α)).mono fun t ht hlt =>
      (hpos_before t ⟨ht.le, hlt⟩).le
  have hDV_neg : airyDV α < 0 := by
    have hnonpos : airyDV α ≤ 0 := by
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt α)).mono_left
        (nhdsWithin_mono α (show Iio α ⊆ {α}ᶜ from fun t ht => ne_of_lt ht))
      refine le_of_tendsto hlim ?_
      rw [eventually_nhdsWithin_iff]
      refine (eventually_gt_nhds (by linarith : (0 : ℝ) < α)).mono fun t ht hlt => ?_
      have hlt' : t < α := hlt
      rw [slope_def_field, hα_zero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hpos_before t ⟨ht.le, hlt'⟩).le (by linarith)
    exact lt_of_le_of_ne hnonpos (airyDV_ne_zero_of_airyV_zero hα_zero)
  obtain ⟨t₀, ht₀_mem, ht₀_neg⟩ := (exists_sign_after_zero hα_lt hα_zero).2 hDV_neg
  have hivt := intermediate_value_Icc ht₀_mem.2.le airyV_continuous.continuousOn
  have h0mem : (0 : ℝ) ∈ Icc (airyV t₀) (airyV R1) := ⟨ht₀_neg.le, airyNorm_neg_2338_pos.le⟩
  rcases hivt h0mem with ⟨β, hβ_mem, hβ_zero⟩
  have hsep := airyV_zero_sep (by linarith) (lt_of_lt_of_le ht₀_mem.1 hβ_mem.1) hβ_mem.2 hα_zero hβ_zero
  have hsq : Real.sqrt R1 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [R1]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv : (3 / 2 : ℝ) < Real.pi / Real.sqrt R1 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num [R1]))]
    nlinarith
  have hgap : β - α < 1338 / 1000 := by dsimp only [R1] at hβ_mem; linarith [hβ_mem.2, hα_gt1]
  linarith

theorem airyNorm_first_two_zeros :
    ∃ a₁ a₂ : ℝ,
      (2338 / 1000 : ℝ) < a₁ ∧
      a₁ < (40879 / 10000 : ℝ) ∧
      (40879 / 10000 : ℝ) < a₂ ∧
      airyNorm (-a₁) = 0 ∧
      airyNorm (-a₂) = 0 ∧
      (∀ x ∈ Ico (0 : ℝ) a₁, 0 < airyNorm (-x)) ∧
      (∀ x ∈ Ioo a₁ a₂, airyNorm (-x) < 0) := by
  let R1 : ℝ := 2338 / 1000
  let R2 : ℝ := 40879 / 10000

  let S1 : Set ℝ := {x ∈ Icc R1 R2 | airyV x ≤ 0}
  have hS1_ne : S1.Nonempty := ⟨R2, ⟨⟨by norm_num [R1, R2], le_rfl⟩, airyNorm_neg_40879_neg.le⟩⟩
  have hS1_closed : IsClosed S1 := isClosed_Icc.inter (isClosed_Iic.preimage airyV_continuous)
  have hS1_bdd : BddBelow S1 := ⟨R1, fun t ht => ht.1.1⟩
  let a₁ : ℝ := sInf S1
  have ha₁_mem : a₁ ∈ S1 := hS1_closed.csInf_mem hS1_ne hS1_bdd
  have ha₁_gt : R1 < a₁ := by
    rcases eq_or_lt_of_le ha₁_mem.1.1 with hEq | hgt
    · exfalso; have := ha₁_mem.2; rw [← hEq] at this
      unfold airyV at this; dsimp only [R1] at this; linarith [airyNorm_neg_2338_pos]
    · exact hgt
  have ha₁_lt : a₁ < R2 := by
    rcases eq_or_lt_of_le ha₁_mem.1.2 with hEq | hlt
    · exfalso
      have hlim : Tendsto airyV (𝓝[<] R2) (𝓝 (airyV R2)) :=
        airyV_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev := (hlim.eventually (eventually_lt_nhds airyNorm_neg_40879_neg)).and
        (nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num [R1, R2] : R1 < R2)))
      have hev2 := hev.and (eventually_nhdsWithin_of_forall (s := Iio R2) fun t ht => ht)
      rcases hev2.exists with ⟨t, ⟨hvt, hgt1⟩, hlt2⟩
      have hle : a₁ ≤ t := csInf_le hS1_bdd ⟨⟨hgt1.le, hlt2.le⟩, hvt.le⟩
      have ht_lt : t < R2 := hlt2
      linarith
    · exact hlt
  have hpos_before_a₁ : ∀ x ∈ Ico (0 : ℝ) a₁, 0 < airyV x := fun x hx => by
    by_cases hx1 : x ≤ R1
    · exact airyV_pos_on_2338 x ⟨hx.1, hx1⟩
    · push Not at hx1
      by_contra hle; push Not at hle
      have := csInf_le hS1_bdd ⟨⟨hx1.le, le_trans hx.2.le ha₁_mem.1.2⟩, hle⟩
      linarith [hx.2]
  have ha₁_zero : airyV a₁ = 0 := by
    refine le_antisymm ha₁_mem.2 ?_
    have hlim : Tendsto airyV (𝓝[<] a₁) (𝓝 (airyV a₁)) :=
      airyV_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    refine (eventually_gt_nhds (by linarith [show (0 : ℝ) < R1 by norm_num [R1]] : (0 : ℝ) < a₁)).mono
      fun t ht hlt => (hpos_before_a₁ t ⟨ht.le, hlt⟩).le

  have hDV_a₁_neg : airyDV a₁ < 0 := by
    have hnonpos : airyDV a₁ ≤ 0 := by
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt a₁)).mono_left
        (nhdsWithin_mono a₁ (show Iio a₁ ⊆ {a₁}ᶜ from fun t ht => ne_of_lt ht))
      refine le_of_tendsto hlim ?_
      rw [eventually_nhdsWithin_iff]
      refine (eventually_gt_nhds (by linarith [show (0 : ℝ) < R1 by norm_num [R1]] : (0 : ℝ) < a₁)).mono
        fun t ht hlt => ?_
      have hlt' : t < a₁ := hlt
      rw [slope_def_field, ha₁_zero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hpos_before_a₁ t ⟨ht.le, hlt'⟩).le (by linarith)
    exact lt_of_le_of_ne hnonpos (airyDV_ne_zero_of_airyV_zero ha₁_zero)
  have hneg_on_a₁_R2 : ∀ x ∈ Ioc a₁ R2, airyV x < 0 := by
    by_contra hall
    push Not at hall

    obtain ⟨δ, hδ_pos, hδ_lt, hδ_neg⟩ :
        ∃ δ > 0, a₁ + δ < R2 ∧ ∀ t ∈ Ioo a₁ (a₁ + δ), airyV t < 0 := by
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt a₁)).mono_left
        (nhdsWithin_mono a₁ (show Ioi a₁ ⊆ {a₁}ᶜ from fun t ht => ne_of_gt ht))
      have hev := Metric.tendsto_nhds.mp hlim (-airyDV a₁ / 2) (by linarith)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ₀, hδ₀, hspec⟩
      let δ := min (δ₀ / 2) ((R2 - a₁) / 2)
      have hδp : 0 < δ := lt_min (by linarith only [hδ₀]) (div_pos (sub_pos.mpr ha₁_lt) (by norm_num))
      refine ⟨δ, hδp, by dsimp only [δ]; linarith [min_le_right (δ₀ / 2) ((R2 - a₁) / 2)], fun t ht => ?_⟩
      have hdist : dist t a₁ < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
        have hle1 := min_le_left (δ₀ / 2) ((R2 - a₁) / 2)
        have ht2 : t < a₁ + min (δ₀ / 2) ((R2 - a₁) / 2) := ht.2
        linarith [hδ₀]
      have hsl := hspec hdist ht.1
      rw [Real.dist_eq, slope_def_field, ha₁_zero, sub_zero] at hsl
      have hup : airyV t / (t - a₁) < 0 := by linarith [(abs_lt.mp hsl).2]
      exact (div_neg_iff.mp hup).resolve_left (fun h => by linarith [h.2, ht.1]) |>.1
    let S₂ : Set ℝ := {x ∈ Icc (a₁ + δ / 2) R2 | 0 ≤ airyV x}
    have hS₂_ne : S₂.Nonempty := by
      rcases hall with ⟨x, hx, hxnn⟩
      have hxge : a₁ + δ / 2 ≤ x := by
        by_contra hlt; push Not at hlt
        linarith [hδ_neg x ⟨hx.1, by linarith⟩]
      exact ⟨x, ⟨hxge, hx.2⟩, hxnn⟩
    have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_Ici.preimage airyV_continuous)
    have hS₂_bdd : BddBelow S₂ := ⟨a₁ + δ / 2, fun t ht => ht.1.1⟩
    let α₂ : ℝ := sInf S₂
    have hα₂_mem : α₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
    have hα₂_gt : a₁ < α₂ := by linarith [hα₂_mem.1.1]
    have hα₂_lt : α₂ < R2 := by
      rcases eq_or_lt_of_le hα₂_mem.1.2 with hEq | hlt
      · exfalso; have := hα₂_mem.2; rw [hEq] at this; unfold airyV at this; linarith [airyNorm_neg_40879_neg]
      · exact hlt
    have hneg_before : ∀ t ∈ Ioo a₁ α₂, airyV t < 0 := fun t ht => by
      by_cases ht1 : t < a₁ + δ / 2
      · exact hδ_neg t ⟨ht.1, by linarith⟩
      · push Not at ht1
        by_contra hge; push Not at hge
        have := csInf_le hS₂_bdd ⟨⟨ht1, le_trans ht.2.le hα₂_mem.1.2⟩, hge⟩
        linarith [ht.2]
    have hα₂_zero : airyV α₂ = 0 := by
      refine le_antisymm ?_ hα₂_mem.2
      have hlim : Tendsto airyV (𝓝[<] α₂) (𝓝 (airyV α₂)) :=
        airyV_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      rw [eventually_nhdsWithin_iff]
      refine (eventually_gt_nhds hα₂_gt).mono fun t ht hlt => (hneg_before t ⟨ht, hlt⟩).le
    have hDV_α₂_pos : 0 < airyDV α₂ := by
      have hnonneg : 0 ≤ airyDV α₂ := by
        have hlim := (hasDerivAt_iff_tendsto_slope.mp (airyV_hasDerivAt α₂)).mono_left
          (nhdsWithin_mono α₂ (show Iio α₂ ⊆ {α₂}ᶜ from fun t ht => ne_of_lt ht))
        refine ge_of_tendsto hlim ?_
        rw [eventually_nhdsWithin_iff]
        refine (eventually_gt_nhds hα₂_gt).mono fun t ht hlt => ?_
        have hlt' : t < α₂ := hlt
        rw [slope_def_field, hα₂_zero, sub_zero]
        exact div_nonneg_of_nonpos (hneg_before t ⟨ht, hlt'⟩).le (by linarith)
      exact lt_of_le_of_ne hnonneg (airyDV_ne_zero_of_airyV_zero hα₂_zero).symm
    obtain ⟨t₁, ht₁_mem, ht₁_pos⟩ := (exists_sign_after_zero hα₂_lt hα₂_zero).1 hDV_α₂_pos
    have hivt := intermediate_value_Icc' ht₁_mem.2.le airyV_continuous.continuousOn
    rcases hivt ⟨airyNorm_neg_40879_neg.le, ht₁_pos.le⟩ with ⟨α₃, hα₃_mem, hα₃_zero⟩
    have ha₁_nn : 0 ≤ a₁ := by dsimp only [R1] at ha₁_gt; linarith
    have hsep1 := airyV_zero_sep ha₁_nn hα₂_gt hα₂_mem.1.2 ha₁_zero hα₂_zero
    have hsep2 := airyV_zero_sep (by linarith) (lt_of_lt_of_le ht₁_mem.1 hα₃_mem.1) hα₃_mem.2 hα₂_zero hα₃_zero
    have hsq : Real.sqrt R2 < 21 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [R2]
    have hdiv : (10 / 7 : ℝ) < Real.pi / Real.sqrt R2 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num [R2]))]
      nlinarith [Real.pi_gt_three]
    have hgap : α₃ - a₁ < R2 - R1 := by linarith [hα₃_mem.2, ha₁_gt]
    dsimp only [R1, R2] at hgap
    linarith

  have hex_pos : ∃ x ∈ Icc R2 (R2 + Real.pi / 2), 0 ≤ airyV x := by
    by_contra hall
    push Not at hall
    let u : ℝ → ℝ := fun t => -airyV t
    let u' : ℝ → ℝ := fun t => -airyDV t
    let w : ℝ → ℝ := fun t => Real.sin (2 * (t - R2))
    let w' : ℝ → ℝ := fun t => 2 * Real.cos (2 * (t - R2))
    let W : ℝ → ℝ := fun t => u' t * w t - u t * w' t
    have hW_deriv : ∀ t, HasDerivAt W ((4 - t) * u t * w t) t := fun t => by
      have hu1 : HasDerivAt u (u' t) t := (airyV_hasDerivAt t).neg
      have hu2 : HasDerivAt u' (-t * u t) t := by
        convert (airyDV_hasDerivAt t).neg using 1; dsimp only [u]; ring
      have hlin : HasDerivAt (fun x => 2 * (x - R2)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const R2).const_mul 2
      have hw1 : HasDerivAt w (w' t) t := by convert hlin.sin using 1; dsimp only [w']; ring
      have hw2 : HasDerivAt w' (-4 * w t) t := by convert (hlin.cos.const_mul 2) using 1; dsimp only [w]; ring
      convert (hu2.fun_mul hw1).fun_sub (hu1.fun_mul hw2) using 1; ring
    have hW_anti : StrictAntiOn W (Icc R2 (R2 + Real.pi / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t _ => (hW_deriv t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hW_deriv t).deriv]
      have h1 : 4 - t < 0 := by dsimp only [R2] at ht; linarith [ht.1]
      have h2 : 0 < u t := by dsimp only [u]; linarith [hall t ⟨ht.1.le, ht.2.le⟩]
      have h3 : 0 < w t := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) (sub_pos.mpr ht.1))
        (by
          have hsub : t - R2 < Real.pi / 2 := sub_lt_iff_lt_add'.mpr ht.2
          calc 2 * (t - R2) < 2 * (Real.pi / 2) := mul_lt_mul_of_pos_left hsub (by norm_num)
            _ = Real.pi := by ring)
      nlinarith [mul_pos h2 h3]
    have hlt := hW_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by linarith [Real.pi_pos])
    have hW_left : W R2 < 0 := by
      have hu : 0 < u R2 := by dsimp only [u]; unfold airyV; linarith [airyNorm_neg_40879_neg]
      simp [W, w, w']; linarith
    have hW_right : 0 < W (R2 + Real.pi / 2) := by
      have hu : 0 < u (R2 + Real.pi / 2) := by
        dsimp only [u]; linarith [hall (R2 + Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩]
      have harg : 2 * (R2 + Real.pi / 2 - R2) = Real.pi := by ring
      dsimp only [W, w, w']
      rw [harg, Real.sin_pi, Real.cos_pi]
      linarith
    linarith
  let S2 : Set ℝ := {x ∈ Icc R2 (R2 + Real.pi / 2) | 0 ≤ airyV x}
  have hS2_ne : S2.Nonempty := by rcases hex_pos with ⟨x, hx, hnn⟩; exact ⟨x, hx, hnn⟩
  have hS2_closed : IsClosed S2 := isClosed_Icc.inter (isClosed_Ici.preimage airyV_continuous)
  have hS2_bdd : BddBelow S2 := ⟨R2, fun t ht => ht.1.1⟩
  let a₂ : ℝ := sInf S2
  have ha₂_mem : a₂ ∈ S2 := hS2_closed.csInf_mem hS2_ne hS2_bdd
  have ha₂_gt : R2 < a₂ := by
    rcases eq_or_lt_of_le ha₂_mem.1.1 with hEq | hgt
    · exfalso; have := ha₂_mem.2; rw [← hEq] at this; unfold airyV at this; linarith [airyNorm_neg_40879_neg]
    · exact hgt
  have hneg_between : ∀ x ∈ Ioo a₁ a₂, airyV x < 0 := fun x hx => by
    by_cases hx2 : x ≤ R2
    · exact hneg_on_a₁_R2 x ⟨hx.1, hx2⟩
    · push Not at hx2
      by_contra hge; push Not at hge
      have := csInf_le hS2_bdd ⟨⟨hx2.le, le_trans hx.2.le ha₂_mem.1.2⟩, hge⟩
      linarith [hx.2]
  have ha₂_zero : airyV a₂ = 0 := by
    refine le_antisymm ?_ ha₂_mem.2
    have hlim : Tendsto airyV (𝓝[<] a₂) (𝓝 (airyV a₂)) :=
      airyV_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    refine (eventually_gt_nhds (lt_trans ha₁_lt ha₂_gt)).mono fun t ht hlt =>
      (hneg_between t ⟨ht, hlt⟩).le
  exact ⟨a₁, a₂, ha₁_gt, ha₁_lt, ha₂_gt, ha₁_zero, ha₂_zero, hpos_before_a₁, hneg_between⟩

end YMMassGap.Bending.GaussCost.Airy
