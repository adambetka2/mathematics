module

public import Gromov.Quantum.Propagation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace Gromov.Quantum.Cone

def Symbols (p q : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → (2 - 2*cos (L*p)) * q^(18*L) ≤ 1

theorem detect {p : ℝ} (hp : 0 < p) (hu : p ≤ π) :
    ∃ L : ℕ, 0 < L ∧ π/2 ≤ L*p ∧ L*p ≤ π := by
  by_cases h : π/2 ≤ p
  · exact ⟨1,by decide,by simpa,by simpa⟩
  let L := ⌈π/2/p⌉₊
  have ha : π/2 ≤ L*p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hb : (L:ℝ) < π/2/p+1 := Nat.ceil_lt_add_one (by positivity)
  have hc := mul_lt_mul_of_pos_right hb hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne',one_mul] at hc
  refine ⟨L,?_,ha, by linarith⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_mul] at ha
  linarith [pi_pos]

variable {p q : ℝ}

theorem Symbols.half (a : Symbols p q) (hq : 0 ≤ q) (hp : p ≠ 0) (hu : |p| ≤ π) :
    ∃ L : ℕ, 0 < L ∧ L*|p| ≤ π ∧ q^(18*L) ≤ 1/2 := by
  obtain ⟨L,hl,hr,hb⟩ := detect (abs_pos.mpr hp) hu
  have hc : cos (L*p) ≤ 0 := by
    have hh := cos_nonpos_of_pi_div_two_le_of_le hr (by linarith only [hb, pi_pos])
    have he : (L:ℝ)*|p| = |(L:ℝ)*p| := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ L by positivity)]
    rwa [he, cos_abs] at hh
  refine ⟨L, hl,hb,?_⟩
  linarith only [a L hl, mul_nonpos_of_nonpos_of_nonneg hc
    (pow_nonneg hq (18*L))]

theorem Symbols.loss (a : Symbols p q) (hq : 0 ≤ q) (hu : q ≤ 1) (hp : |p| ≤ π) :
    |p| ≤ 36 * π * (1-q) := by
  by_cases hz : p = 0
  · rw [hz, abs_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  obtain ⟨L,hl,hb,hr⟩ := a.half hq hz hp
  have ha := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) (18*L)
  rw [show 1+(q-1)=q by ring, Nat.cast_mul, Nat.cast_ofNat] at ha
  have hh : 1 ≤ 36 * L * (1-q) := by linarith only [ha, hr]
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg p),
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)]

theorem Symbols.energy (a : Symbols p q) (hq : 0 < q) (hu : q ≤ 1) (hp : |p| ≤ π) :
    log 2 / (18 * π) * |p| ≤ -log q := by
  by_cases hz : p = 0
  · rw [hz, abs_zero, mul_zero]
    exact neg_nonneg.mpr (log_nonpos hq.le hu)
  obtain ⟨L,hl,hb,hr⟩ := a.half hq.le hz hp
  have hh := log_le_log (pow_pos hq _) hr
  rw [log_pow, log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), log_one,
      Nat.cast_mul, Nat.cast_ofNat] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 18*π)]
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg p),
    mul_le_mul_of_nonneg_right hb (neg_nonneg.mpr (log_nonpos hq.le hu))]

theorem chord (p : ℝ) : √(2-2*cos p) ≤ |p| := by
  have he := sin_sq_eq_half_sub (p/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  rw [show 2-2*cos p = (2 * sin (p/2))^2 by linarith only [he],
    sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |sin (p/2)| ≤ |p/2| := abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith

theorem Symbols.correction (a : Symbols p q) (hq : 0 ≤ q) (hu : q ≤ 1) (hp : |p| ≤ π)
    (N : ℕ) :
    √(2-2*cos p) * (∑ j ∈ Finset.range N, q^j) ≤ 36*π ∧
    √(2-2*cos p) * q^N ≤ 36*π / ((N:ℝ)+1) := by
  have h (n : ℕ) : √(2-2*cos p) * (∑ j ∈ Finset.range n, q^j) ≤ 36*π := by
    refine le_trans (mul_le_mul_of_nonneg_right ((chord p).trans (a.loss hq hu hp))
      (Finset.sum_nonneg fun j _ => pow_nonneg hq j)) ?_
    rw [mul_assoc, mul_neg_geom_sum]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (pow_nonneg hq n))
  refine ⟨h N, ?_⟩
  have he : ((N:ℝ)+1) * q^N ≤ ∑ j ∈ Finset.range (N+1), q^j := by
    simpa using (Finset.sum_le_sum (s := Finset.range (N+1)) (f := fun _ => q^N)
      (g := fun j => q^j) fun j hj => pow_le_pow_of_le_one hq hu
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ)+1), mul_assoc, mul_comm (q^N)]
  exact (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans (h (N+1))

def SymbolsAt (s : ℕ) (p q : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → (2 - 2 * cos (L * p)) * q ^ (2 * (s + 2) * L) ≤ 8 * stepBound s

theorem SymbolsAt.decay {s : ℕ} (a : SymbolsAt s p q) (hq : 0 ≤ q) (hp : p ≠ 0) (hu : |p| ≤ π) :
    ∃ L : ℕ, 0 < L ∧ L * |p| ≤ π ∧ q ^ (2 * (s + 2) * L) ≤ 4 * stepBound s := by
  obtain ⟨L, hl, hr, hb⟩ := detect (abs_pos.mpr hp) hu
  have hc : cos (L * p) ≤ 0 := by
    have hh := cos_nonpos_of_pi_div_two_le_of_le hr (by linarith only [hb, pi_pos])
    have he : (L : ℝ) * |p| = |(L : ℝ) * p| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ L by positivity)]
    rwa [he, cos_abs] at hh
  refine ⟨L, hl, hb, ?_⟩
  linarith only [a L hl, mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hq (2 * (s + 2) * L))]

theorem SymbolsAt.energy {s : ℕ}
    (a : SymbolsAt s p q) (hq : 0 < q) (hu : q ≤ 1) (hp : |p| ≤ π) :
    log ((4 * stepBound s)⁻¹) / ((2 * (s + 2) : ℕ) * π) * |p| ≤ -log q := by
  by_cases hz : p = 0
  · rw [hz, abs_zero, mul_zero]
    exact neg_nonneg.mpr (log_nonpos hq.le hu)
  obtain ⟨L, hl, hb, hr⟩ := a.decay hq.le hz hp
  have hh := log_le_log (pow_pos hq _) hr
  have h4pos : 0 < 4 * stepBound s := mul_pos (by norm_num) (stepBound_pos s)
  rw [log_pow, Nat.cast_mul] at hh
  rw [log_inv]
  have hden : 0 < ((2 * (s + 2) : ℕ) : ℝ) * π := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hneg : 0 ≤ -log q := neg_nonneg.mpr (log_nonpos hq.le hu)
  have h1 : -log (4 * stepBound s) * |p| ≤ (((2 * (s + 2) : ℕ) : ℝ) * L * (-log q)) * |p| := by
    have hstep : -log (4 * stepBound s) ≤ ((2 * (s + 2) : ℕ) : ℝ) * L * (-log q) := by linarith
    exact mul_le_mul_of_nonneg_right hstep (abs_nonneg p)
  have h2 : (((2 * (s + 2) : ℕ) : ℝ) * (-log q)) * (L * |p|) ≤
      (((2 * (s + 2) : ℕ) : ℝ) * (-log q)) * π :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  linarith only [h1, h2]

theorem SymbolsAt.energy_opt (a : SymbolsAt 5 p q) (hq : 0 < q) (hu : q ≤ 1) (hp : |p| ≤ π) :
    log (11664 / 3125) / (14 * π) * |p| ≤ -log q := by
  have h4 : 4 * stepBound 5 = 3125 / 11664 := by unfold stepBound; norm_num
  have hinv : (4 * stepBound 5)⁻¹ = 11664 / 3125 := by rw [h4]; norm_num
  have h := a.energy hq hu hp
  simpa only [hinv, show ((2 * (5 + 2) : ℕ) : ℝ) = 14 by norm_num] using h

theorem SymbolsAt.energy_s3 (a : SymbolsAt 3 p q) (hq : 0 < q) (hu : q ≤ 1) (hp : |p| ≤ π) :
    log (64 / 27) / (10 * π) * |p| ≤ -log q := by
  have h4 : 4 * stepBound 3 = 27 / 64 := by unfold stepBound; norm_num
  have hinv : (4 * stepBound 3)⁻¹ = 64 / 27 := by rw [h4]; norm_num
  have h := a.energy hq hu hp
  simpa only [hinv, show ((2 * (3 + 2) : ℕ) : ℝ) = 10 by norm_num] using h

theorem SymbolsAt.loss_s3 (a : SymbolsAt 3 p q) (hq : 0 ≤ q) (hu : q ≤ 1) (hp : |p| ≤ π) :
    |p| ≤ 640 / 37 * π * (1 - q) := by
  by_cases hz : p = 0
  · rw [hz, abs_zero]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  obtain ⟨L, _, hb, hr⟩ := a.decay hq hz hp
  have h4 : 4 * stepBound 3 = 27 / 64 := by unfold stepBound; norm_num
  rw [h4] at hr
  have ha := one_add_mul_le_pow (show -2 ≤ q - 1 by linarith) (2 * (3 + 2) * L)
  rw [show 1 + (q - 1) = q by ring, show 2 * (3 + 2) = 10 by decide,
    Nat.cast_mul, Nat.cast_ofNat] at ha
  have hh : 37 / 64 ≤ 10 * (L : ℝ) * (1 - q) := by linarith only [ha, hr]
  have hmul := mul_le_mul_of_nonneg_left hh (abs_nonneg p)
  have hb' := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)
  linarith only [hmul, hb']

end Gromov.Quantum.Cone
