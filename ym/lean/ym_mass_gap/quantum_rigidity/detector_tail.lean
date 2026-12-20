module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A weak continuous spectral tail can defeat any finite decay screen

The spectral measure is a unit atom at energy one plus density ε on
[0,1]. It gives exactly the Gaussian control's correlations in
ym/notes/wightman/detector-coupling.md, including the removable value at zero.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology
namespace YMMassGap.DetectorTail

def signal (ε : ℝ) (n : ℕ) :=
  exp (-(n:ℝ)) + ε * ∫ x in (0:ℝ)..1, exp (-(n:ℝ)*x)

theorem initial (ε : ℝ) : signal ε 0 = 1+ε := by simp [signal]

theorem formula (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    signal ε n = exp (-(n:ℝ)) + ε * (1-exp (-(n:ℝ))) / n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold signal
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hn'),
    integral_exp, mul_zero, mul_one, exp_zero, smul_eq_mul]
  field_simp
  ring

theorem positive {ε : ℝ} (h : 0 ≤ ε) (n : ℕ) : 0 < signal ε n := by
  unfold signal
  apply add_pos_of_pos_of_nonneg (exp_pos _)
  apply mul_nonneg h
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => (exp_pos _).le

theorem scaled (ε : ℝ) :
    Tendsto (fun n : ℕ => n * signal ε n) atTop (𝓝 ε) := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp nat
  have b := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp nat
  simp only [Function.comp_def, pow_one, pow_zero, one_mul] at a b
  have l := a.add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub b).const_mul ε)
  rw [sub_zero, mul_one, zero_add] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [formula ε hn]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem vanishes (ε : ℝ) : Tendsto (signal ε) atTop (𝓝 0) := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (scaled ε).mul (tendsto_inv_atTop_zero.comp nat)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

theorem no_rate {ε q : ℝ} (he : 0 < ε) (hq : q < 1) :
    ∀ᶠ n in atTop, q * signal ε n < signal ε (n+1) := by
  have a := ((scaled ε).comp (tendsto_add_atTop_nat 1)).sub
    ((vanishes ε).comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at a
  have b := (scaled ε).const_mul q
  filter_upwards [b.eventually_lt a (by nlinarith : q*ε < ε)] with n hn
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hn
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hn]

/-- Every finite list of times can pass the same rate test even though
the detector eventually fails *each* positive exponential rate. -/
theorem deceptive (N : ℕ) {q δ : ℝ} (hq : exp (-1) < q) (hd : 0 < δ) :
    ∃ ε ∈ Set.Ioo (0:ℝ) δ, (∀ n ≤ N, signal ε (n+1) < q * signal ε n) ∧
      ∀ r : ℝ, r < 1 → ∀ᶠ n in atTop, r * signal ε n < signal ε (n+1) := by
  have cont (n : ℕ) : Continuous (fun ε => signal ε n) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hits : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ n ∈ Finset.range (N+1),
      signal ε (n+1) < q * signal ε n := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    have t : signal 0 (n+1) < q*signal 0 n := by
      simp only [signal, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      rw [neg_add_rev, exp_add]
      exact mul_lt_mul_of_pos_right hq (exp_pos _)
    exact ((cont (n+1)).continuousAt.eventually_lt
      (continuous_const.mul (cont n)).continuousAt t).filter_mono nhdsWithin_le_nhds
  have above : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have below : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  obtain ⟨ε,hε,hpos,hsmall⟩ := (hits.and (above.and below)).exists
  exact ⟨ε, ⟨hpos,hsmall⟩, fun n hn => hε n (Finset.mem_range.mpr (by omega)),
    fun _ hr => no_rate hpos hr⟩

theorem strict {ε : ℝ} (h : 0 ≤ ε) : StrictAnti (signal ε) := by
  intro m n hmn
  have lt : -(n:ℝ) < -(m:ℝ) := neg_lt_neg (by exact_mod_cast hmn)
  apply add_lt_add_of_lt_of_le (exp_lt_exp.mpr lt)
  apply mul_le_mul_of_nonneg_left _ h
  have hi (a : ℝ) : IntervalIntegrable (fun x => exp (a*x)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  apply intervalIntegral.integral_mono_on zero_le_one (hi _) (hi _)
  exact fun _ hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_right lt.le hx.1)

end YMMassGap.DetectorTail
