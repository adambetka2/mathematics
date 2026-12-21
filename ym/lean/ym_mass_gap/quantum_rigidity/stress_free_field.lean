module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Free-field stress-pair check and vacuum prediction identities (`docs/ym/status.md`)

Formalizes:
1. The prediction difference bounds `(1 - r_n)^2 ≤ J_n ≤ 1 - r_n`, threshold rate
   inversion `c_* ≥ -log (1 - √ε)`, and the explicit `ε = 0.01` threshold check from
   `docs/ym/status.md` ("What the vacuum must predict").
2. The four-dimensional Euclidean free-field reflection matrix `R = I - 2 x xᵀ / |x|²`,
   the field-strength covariance `K_{ab,cd}(x) = |x|⁻⁴ (R_{ac} R_{bd} - R_{ad} R_{bc})`,
   the exact Wick contraction `C(t, s) = (3 (t² + s²)² - 16 t² s²) / (t² + s²)⁶`,
   the exact differenced stress reading `D(t) = 2 C(t, 0) - C(t, 1) - C(t, -1)`,
   its strict positivity, exact `56 t⁻¹⁰ - 252 t⁻¹² + O(t⁻¹⁴)` asymptotics,
   the step-cost limit `t log(D(t) / D(t + 1)) → 10`, and the three reported
   numerical ratios at `n = 0, 10, 100000`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Topology
namespace YMMassGap.StressFreeField

section Prediction

/-- Monotonicity (`D₂ ≤ D₁ ≤ D₀`) and log-convexity (`D₁² ≤ D₀ D₂`) squeeze the
normalized second difference `J = 1 - 2 D₁/D₀ + D₂/D₀` between `(1 - r)²` and `1 - r`,
where `r = D₁ / D₀`. -/
theorem prediction_bounds {D₀ D₁ D₂ : ℝ} (h₀ : 0 < D₀) (h₁₂ : D₂ ≤ D₁)
    (hconv : D₁ ^ 2 ≤ D₀ * D₂) :
    let r := D₁ / D₀
    let J := 1 - 2 * (D₁ / D₀) + D₂ / D₀
    (1 - r) ^ 2 ≤ J ∧ J ≤ 1 - r := by
  intro r J
  have h1 : r ^ 2 ≤ D₂ / D₀ := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos h₀) h₀]
    nlinarith
  have h2 : D₂ / D₀ ≤ r := div_le_div_of_nonneg_right h₁₂ h₀.le
  constructor
  · dsimp [J]
    nlinarith
  · dsimp [J]
    linarith

/-- Any lower bound `ε ≤ (1 - exp(-c_*))²` with `0 < ε < 1` and `0 ≤ c_*` yields the
sharp threshold rate `-log (1 - √ε) ≤ c_*`. -/
theorem prediction_threshold_rate {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hJ : ε ≤ (1 - Real.exp (-c)) ^ 2) :
    -Real.log (1 - Real.sqrt ε) ≤ c := by
  have hsq : Real.sqrt ε ≤ 1 - Real.exp (-c) := by
    have hnonneg : 0 ≤ 1 - Real.exp (-c) := by
      have : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have := Real.sqrt_le_sqrt hJ
    rwa [Real.sqrt_sq hnonneg] at this
  have hsqrt1 : Real.sqrt ε < 1 := by
    calc Real.sqrt ε < Real.sqrt 1 := Real.sqrt_lt_sqrt hε0.le hε1
    _ = 1 := Real.sqrt_one
  have hexp : Real.exp (-c) ≤ 1 - Real.sqrt ε := by linarith
  have hlog := Real.log_le_log (Real.exp_pos (-c)) hexp
  rw [Real.log_exp] at hlog
  linarith

/-- Explicit threshold check in `docs/ym/status.md`: at `ε = 0.01`, the implied mass bound
`-log (1 - √0.01) / 2 = -log (9/10) / 2` lies in `(0.05268, 0.05269)`. -/
theorem prediction_example_001 :
    (5268 : ℝ) / 100000 < -Real.log (1 - Real.sqrt ((1 : ℝ) / 100)) / 2 ∧
    -Real.log (1 - Real.sqrt ((1 : ℝ) / 100)) / 2 < (5269 : ℝ) / 100000 := by
  have hsqrt : Real.sqrt ((1 : ℝ) / 100) = (1 : ℝ) / 10 := by
    rw [show ((1 : ℝ) / 100) = ((1 : ℝ) / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have h9 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  rw [h9]
  -- Use `exp (-2 * a) > 9/10 > exp (-2 * b)` via `Real.exp_bound`
  have hlo : (9 : ℝ) / 10 < Real.exp (-(10536 : ℝ) / 100000) := by
    have h1 := Real.exp_bound (x := -(10536 : ℝ) / 100000) (n := 5) (by norm_num) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h1
    have h2 := (abs_sub_le_iff.mp h1).2
    norm_num [Nat.factorial] at h2 ⊢
    linarith
  have hhi : Real.exp (-(10538 : ℝ) / 100000) < (9 : ℝ) / 10 := by
    have h1 := Real.exp_bound (x := -(10538 : ℝ) / 100000) (n := 5) (by norm_num) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h1
    have h2 := (abs_sub_le_iff.mp h1).1
    norm_num [Nat.factorial] at h2 ⊢
    linarith
  have hlog_lt : Real.log ((9 : ℝ) / 10) < -(10536 : ℝ) / 100000 := by
    have := Real.log_lt_log (by norm_num) hlo
    rwa [Real.log_exp] at this
  have hlog_gt : -(10538 : ℝ) / 100000 < Real.log ((9 : ℝ) / 10) := by
    have := Real.log_lt_log (Real.exp_pos _) hhi
    rwa [Real.log_exp] at this
  constructor <;> linarith

end Prediction

section FreeField

abbrev Vec4 := Fin 4 → ℝ

def normSq (x : Vec4) : ℝ := ∑ i : Fin 4, x i ^ 2

/-- Reflection matrix `R(x) = I - 2 x xᵀ / |x|²`. -/
def reflection (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => (if a = b then (1 : ℝ) else 0) - 2 * x a * x b / normSq x

theorem reflection_symm (x : Vec4) : (reflection x)ᵀ = reflection x := by
  ext a b
  simp only [transpose_apply, reflection, of_apply, eq_comm]
  ring

theorem reflection_sq (x : Vec4) (hx : normSq x ≠ 0) :
    reflection x * reflection x = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hns : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = normSq x := by
    simp [normSq, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, reflection] <;> field_simp [hx] <;> rw [← hns] <;> ring

/-- Field-strength covariance `K_{ab,cd}(x) = |x|⁻⁴ (R_{ac} R_{bd} - R_{ad} R_{bc})`. -/
def fieldCov (x : Vec4) (a b c d : Fin 4) : ℝ :=
  (normSq x)⁻¹ ^ 2 * (reflection x a c * reflection x b d - reflection x a d * reflection x b c)

theorem fieldCov_antisymm_left (x : Vec4) (a b c d : Fin 4) :
    fieldCov x b a c d = -fieldCov x a b c d := by
  simp only [fieldCov]
  ring

theorem fieldCov_antisymm_right (x : Vec4) (a b c d : Fin 4) :
    fieldCov x a b d c = -fieldCov x a b c d := by
  simp only [fieldCov]
  ring

theorem fieldCov_symm (x : Vec4) (a b c d : Fin 4) :
    fieldCov x c d a b = fieldCov x a b c d := by
  have h := fun i j => congrFun (congrFun (reflection_symm x) i) j
  simp only [transpose_apply] at h
  simp only [fieldCov, h a c, h b d, h a d, h b c]
  ring

/-- Energy-density sign `s_{ab}` for ordered pairs `a < b`: `+1` for temporal pairs (`a = 0`),
`-1` for spatial pairs (`a > 0`). -/
def energySign (a _b : Fin 4) : ℝ := if a = 0 then 1 else -1

/-- The six ordered index pairs `a < b` in four Euclidean dimensions. -/
def orderedPairs : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Wick contraction `C(x) = (1/2) ∑_{a<b} ∑_{c<d} s_{ab} s_{cd} K_{ab,cd}(x)²`. -/
def wickStress (x : Vec4) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ orderedPairs, ∑ q ∈ orderedPairs,
    energySign p.1 p.2 * energySign q.1 q.2 * (fieldCov x p.1 p.2 q.1 q.2) ^ 2

/-- Closed-form two-point stress correlation `C(t, s) = (3 (t² + s²)² - 16 t² s²) / (t² + s²)⁶`. -/
def C (t s : ℝ) : ℝ :=
  (3 * (t ^ 2 + s ^ 2) ^ 2 - 16 * t ^ 2 * s ^ 2) / (t ^ 2 + s ^ 2) ^ 6

/-- Exact evaluation of the 4D Euclidean Wick contraction at `x = (t, s, 0, 0)`. -/
theorem wickStress_eq_C {t s : ℝ} (h : t ^ 2 + s ^ 2 ≠ 0) :
    wickStress ![t, s, 0, 0] = C t s := by
  have hns : normSq ![t, s, 0, 0] = t ^ 2 + s ^ 2 := by
    simp [normSq, Fin.sum_univ_four]
  have hns0 : normSq ![t, s, 0, 0] ≠ 0 := hns ▸ h
  have hpairs : orderedPairs =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  unfold wickStress C
  rw [hpairs]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton,
    and_false, false_and, energySign, ↓reduceIte, fieldCov, reflection, of_apply,
    hns, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [h]
  ring

/-- Differenced stress reading `D(t) = 2 C(t, 0) - C(t, 1) - C(t, -1)` (so `D_n = D (n + 2)`). -/
def D (t : ℝ) : ℝ := 2 * C t 0 - C t 1 - C t (-1)

/-- Exact rational closed form for `D(t)`. -/
theorem D_eq {t : ℝ} (ht : t ≠ 0) :
    D t = (56 * t ^ 10 + 84 * t ^ 8 + 120 * t ^ 6 + 90 * t ^ 4 + 36 * t ^ 2 + 6) /
      (t ^ 8 * (t ^ 2 + 1) ^ 6) := by
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  unfold D C
  field_simp [ht, h1]
  ring

/-- Strict positivity of `D(t)` for every `t > 0`. -/
theorem D_pos {t : ℝ} (ht : 0 < t) : 0 < D t := by
  rw [D_eq ht.ne']
  positivity

/-- Exact identity for the `O(t⁻¹²)` defect `56 - t¹⁰ D(t)`. -/
theorem D_defect {t : ℝ} (ht : t ≠ 0) :
    56 - t ^ 10 * D t =
      (252 * t ^ 10 + 720 * t ^ 8 + 1030 * t ^ 6 + 804 * t ^ 4 + 330 * t ^ 2 + 56) /
        (t ^ 2 + 1) ^ 6 := by
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  rw [D_eq ht]
  field_simp [ht, h1]
  ring

/-- Explicit two-sided `O(t⁻¹²)` envelope for `t ≥ 1`: `56 - 3192 / t² ≤ t¹⁰ D(t) < 56`. -/
theorem D_asymptotic_bounds {t : ℝ} (ht : 1 ≤ t) :
    56 - 3192 / t ^ 2 ≤ t ^ 10 * D t ∧ t ^ 10 * D t < 56 := by
  have ht0 : 0 < t := by linarith
  have hd := D_defect ht0.ne'
  constructor
  · have hnum : 252 * t ^ 10 + 720 * t ^ 8 + 1030 * t ^ 6 + 804 * t ^ 4 + 330 * t ^ 2 + 56 ≤
        3192 * t ^ 10 := by
      have h2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
      have h6 : t ^ 4 ≤ t ^ 6 := by nlinarith
      have h8 : t ^ 6 ≤ t ^ 8 := by nlinarith
      have h10 : t ^ 8 ≤ t ^ 10 := by nlinarith
      nlinarith
    have hden : t ^ 12 ≤ (t ^ 2 + 1) ^ 6 := by
      have : t ^ 2 ≤ t ^ 2 + 1 := by linarith
      calc t ^ 12 = (t ^ 2) ^ 6 := by ring
      _ ≤ (t ^ 2 + 1) ^ 6 := pow_le_pow_left₀ (by positivity) this 6
    have hfrac : (252 * t ^ 10 + 720 * t ^ 8 + 1030 * t ^ 6 + 804 * t ^ 4 + 330 * t ^ 2 + 56) /
        (t ^ 2 + 1) ^ 6 ≤ 3192 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (252 * t ^ 10 + 720 * t ^ 8 + 1030 * t ^ 6 + 804 * t ^ 4 + 330 * t ^ 2 + 56) * t ^ 2
          ≤ (3192 * t ^ 10) * t ^ 2 := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 3192 * t ^ 12 := by ring
        _ ≤ 3192 * (t ^ 2 + 1) ^ 6 := mul_le_mul_of_nonneg_left hden (by norm_num)
    linarith
  · have hpos : 0 < 56 - t ^ 10 * D t := by
      rw [hd]
      positivity
    linarith

/-- Leading asymptotic `t¹⁰ D(t) → 56` as `t → ∞`. -/
theorem D_tendsto : Tendsto (fun t : ℝ => t ^ 10 * D t) atTop (𝓝 56) := by
  have hpow2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h0 : Tendsto (fun t : ℝ => (56 : ℝ) - 3192 / t ^ 2) atTop (𝓝 56) := by
    simpa using (tendsto_const_nhds (x := (56 : ℝ))).sub
      ((tendsto_const_nhds (x := (3192 : ℝ))).div_atTop hpow2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (D_asymptotic_bounds ht).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (D_asymptotic_bounds ht).2.le

/-- Second-order asymptotic `t² (56 - t¹⁰ D(t)) → 252` as `t → ∞`. -/
theorem D_second_order_tendsto :
    Tendsto (fun t : ℝ => t ^ 2 * (56 - t ^ 10 * D t)) atTop (𝓝 252) := by
  have heq : ∀ᶠ t : ℝ in atTop,
      t ^ 2 * (56 - t ^ 10 * D t) =
        (252 + 720 / t ^ 2 + 1030 / t ^ 4 + 804 / t ^ 6 + 330 / t ^ 8 + 56 / t ^ 10) /
          (1 + 1 / t ^ 2) ^ 6 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : t ≠ 0 := by linarith
    have h1 : t ^ 2 + 1 ≠ 0 := by positivity
    rw [D_defect ht0]
    field_simp [ht0, h1]
  rw [tendsto_congr' heq]
  have hp : ∀ k : ℕ, k ≠ 0 → Tendsto (fun t : ℝ => (1 : ℝ) / t ^ k) atTop (𝓝 0) := fun k hk =>
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_pow_atTop hk : Tendsto (fun t : ℝ => t ^ k) atTop atTop)
  have hnum : Tendsto
      (fun t : ℝ => (252 : ℝ) + 720 / t ^ 2 + 1030 / t ^ 4 + 804 / t ^ 6 + 330 / t ^ 8 + 56 / t ^ 10)
      atTop (𝓝 252) := by
    have h2 : Tendsto (fun t : ℝ => (720 : ℝ) / t ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (720 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
    have h4 : Tendsto (fun t : ℝ => (1030 : ℝ) / t ^ 4) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1030 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0) : Tendsto (fun t : ℝ => t ^ 4) atTop atTop)
    have h6 : Tendsto (fun t : ℝ => (804 : ℝ) / t ^ 6) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (804 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 6 ≠ 0) : Tendsto (fun t : ℝ => t ^ 6) atTop atTop)
    have h8 : Tendsto (fun t : ℝ => (330 : ℝ) / t ^ 8) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (330 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 8 ≠ 0) : Tendsto (fun t : ℝ => t ^ 8) atTop atTop)
    have h10 : Tendsto (fun t : ℝ => (56 : ℝ) / t ^ 10) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (56 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 10 ≠ 0) : Tendsto (fun t : ℝ => t ^ 10) atTop atTop)
    simpa using (((((tendsto_const_nhds (x := (252 : ℝ))).add h2).add h4).add h6).add h8).add h10
  have hden : Tendsto (fun t : ℝ => (1 + (1 : ℝ) / t ^ 2) ^ 6) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hp 2 (by norm_num))
    simpa using h1.pow 6
  have hdiv : Tendsto (fun t : ℝ =>
      ((252 : ℝ) + 720 / t ^ 2 + 1030 / t ^ 4 + 804 / t ^ 6 + 330 / t ^ 8 + 56 / t ^ 10) /
        (1 + (1 : ℝ) / t ^ 2) ^ 6) atTop (𝓝 (252 / 1)) :=
    hnum.div hden one_ne_zero
  simpa using hdiv

/-- One-step cost `c(t) = log (D(t) / D(t + 1))` satisfies `t * c(t) → 10` as `t → ∞`. -/
theorem cost_tendsto :
    Tendsto (fun t : ℝ => t * Real.log (D t / D (t + 1))) atTop (𝓝 10) := by
  -- Write D(t)/D(t+1) = ((t+1)/t)^10 * ((t^10 D(t)) / ((t+1)^10 D(t+1)))
  -- so t * log(D(t)/D(t+1)) = 10 * t * log(1 + 1/t) + t * log((t^10 D(t)) / ((t+1)^10 D(t+1))).
  have hsplit : ∀ᶠ t : ℝ in atTop,
      t * Real.log (D t / D (t + 1)) =
        10 * (t * Real.log (1 + 1 / t)) +
          t * Real.log ((t ^ 10 * D t) / ((t + 1) ^ 10 * D (t + 1))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < t + 1 := by linarith
    have hDt : 0 < D t := D_pos ht0
    have hDt1 : 0 < D (t + 1) := D_pos ht1
    have h1 : D t / D (t + 1) =
        (1 + 1 / t) ^ 10 * ((t ^ 10 * D t) / ((t + 1) ^ 10 * D (t + 1))) := by
      field_simp [ht0.ne', ht1.ne', hDt1.ne']
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [tendsto_congr' hsplit]
  -- Part 1: t * log(1 + 1/t) → 1 using (1/t) / (1 + 1/t) ≤ log(1 + 1/t) ≤ 1/t
  have hpart1 : Tendsto (fun t : ℝ => t * Real.log (1 + 1 / t)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun t : ℝ => t / (t + 1)) atTop (𝓝 1) := by
      have heq : ∀ᶠ t : ℝ in atTop, t / (t + 1) = 1 / (1 + 1 / t) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : t ≠ 0 := by linarith
        field_simp [ht0]
      rw [tendsto_congr' heq]
      have hden1 : Tendsto (fun t : ℝ => (1 : ℝ) + 1 / t) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      have hdiv1 : Tendsto (fun t : ℝ => (1 : ℝ) / (1 + 1 / t)) atTop (𝓝 (1 / (1 + 0))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hden1 (by norm_num)
      simpa using hdiv1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hsub := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / t) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hsub ht0.le
      refine le_trans ?_ hmul
      have hsimp : t * (1 - (1 + 1 / t)⁻¹) = t / (t + 1) := by
        field_simp [ht0.ne']
        ring
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hle := Real.log_le_sub_one_of_pos (x := 1 + 1 / t) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hle ht0.le
      refine hmul.trans ?_
      have : t * (1 + 1 / t - 1) = 1 := by field_simp [ht0.ne']; ring
      linarith
  -- Part 2: t * log((t^10 D(t)) / ((t+1)^10 D(t+1))) → 0 since the ratio is 1 + O(1/t^2)
  have hpart2 : Tendsto (fun t : ℝ => t * Real.log ((t ^ 10 * D t) / ((t + 1) ^ 10 * D (t + 1))))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ => (1 : ℝ) * (6384 / (28 * t))) atTop (𝓝 0) := by
      have h28 : Tendsto (fun t : ℝ => (28 : ℝ) * t) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 28) tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).mul
        ((tendsto_const_nhds (x := (6384 : ℝ))).div_atTop h28)
    have hlower : Tendsto (fun t : ℝ => -((1 : ℝ) * (6384 / (28 * t)))) atTop (𝓝 0) := by
      simpa using hupper.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (12 : ℝ)] with t ht
      have ht1 : 1 ≤ t := by linarith
      have ht1' : 1 ≤ t + 1 := by linarith
      have ht0 : 0 < t := by linarith
      have hbt := D_asymptotic_bounds ht1
      have hbt1 := D_asymptotic_bounds ht1'
      have hDt_lo : (28 : ℝ) ≤ t ^ 10 * D t := by
        have : 3192 / t ^ 2 ≤ 28 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith [hbt.1]
      have hDt1_lo : (28 : ℝ) ≤ (t + 1) ^ 10 * D (t + 1) := by
        have : 3192 / (t + 1) ^ 2 ≤ 28 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith [hbt1.1]
      set a := t ^ 10 * D t
      set b := (t + 1) ^ 10 * D (t + 1)
      have ha : 0 < a := by linarith
      have hb : 0 < b := by linarith
      have hlog := Real.one_sub_inv_le_log_of_pos (x := a / b) (div_pos ha hb)
      have hinv : 1 - (a / b)⁻¹ = (a - b) / a := by field_simp [ha.ne', hb.ne']
      rw [hinv] at hlog
      have hdiff : -(3192 / t ^ 2) ≤ a - b := by
        have : 0 ≤ 3192 / (t + 1) ^ 2 := by positivity
        linarith [hbt.1, hbt1.2]
      have hbound : -(6384 / (28 * t ^ 2)) ≤ (a - b) / a := by
        calc -(6384 / (28 * t ^ 2)) ≤ -(3192 / t ^ 2) / 28 := by
              have : (0 : ℝ) < t ^ 2 := by positivity
              field_simp [this.ne']
              nlinarith
          _ ≤ -(3192 / t ^ 2) / a := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hDt_lo
          _ ≤ (a - b) / a := div_le_div_of_nonneg_right hdiff ha.le
      have hmul := mul_le_mul_of_nonneg_left (hbound.trans hlog) ht0.le
      refine le_trans ?_ hmul
      field_simp [ht0.ne']
      ring_nf
      linarith
    · filter_upwards [eventually_ge_atTop (12 : ℝ)] with t ht
      have ht1 : 1 ≤ t := by linarith
      have ht1' : 1 ≤ t + 1 := by linarith
      have ht0 : 0 < t := by linarith
      have hbt := D_asymptotic_bounds ht1
      have hbt1 := D_asymptotic_bounds ht1'
      have hDt1_lo : (28 : ℝ) ≤ (t + 1) ^ 10 * D (t + 1) := by
        have : 3192 / (t + 1) ^ 2 ≤ 28 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith [hbt1.1]
      set a := t ^ 10 * D t
      set b := (t + 1) ^ 10 * D (t + 1)
      have ha : 0 < a := by
        have : 3192 / t ^ 2 ≤ 28 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith [hbt.1]
      have hb : 0 < b := by linarith
      have hlog := Real.log_le_sub_one_of_pos (x := a / b) (div_pos ha hb)
      have hsub : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
      rw [hsub] at hlog
      have hdiff : a - b ≤ 3192 / (t + 1) ^ 2 := by linarith [hbt.2, hbt1.1]
      have hdiff' : a - b ≤ 3192 / t ^ 2 := by
        refine hdiff.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
        nlinarith
      have hbound : (a - b) / b ≤ 6384 / (28 * t ^ 2) := by
        calc (a - b) / b ≤ (3192 / t ^ 2) / b := div_le_div_of_nonneg_right hdiff' hb.le
          _ ≤ (3192 / t ^ 2) / 28 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hDt1_lo
          _ ≤ 6384 / (28 * t ^ 2) := by
              have : (0 : ℝ) < t ^ 2 := by positivity
              field_simp [this.ne']
              nlinarith
      have hmul := mul_le_mul_of_nonneg_left (hlog.trans hbound) ht0.le
      refine hmul.trans ?_
      field_simp [ht0.ne']
      ring_nf
      linarith
  simpa using (tendsto_const_nhds.mul hpart1).add hpart2

/-- Exact numerical checks reported in `docs/ym/status.md` (`n = 0, 10, 100000`, `t = n + 2`):
`D(3)/D(2) ∈ (0.02734, 0.02736)`, `D(13)/D(12) ∈ (0.45118, 0.45120)`,
and `D(100003)/D(100002) ∈ (0.99989, 0.99991)`. -/
theorem ratio_checks :
    ((2734 : ℝ) / 100000 < D 3 / D 2 ∧ D 3 / D 2 < (2736 : ℝ) / 100000) ∧
    ((45118 : ℝ) / 100000 < D 13 / D 12 ∧ D 13 / D 12 < (45120 : ℝ) / 100000) ∧
    ((99989 : ℝ) / 100000 < D 100003 / D 100002 ∧ D 100003 / D 100002 < (99991 : ℝ) / 100000) := by
  have h2 : D 2 = (56 * 2 ^ 10 + 84 * 2 ^ 8 + 120 * 2 ^ 6 + 90 * 2 ^ 4 + 36 * 2 ^ 2 + 6) /
      (2 ^ 8 * (2 ^ 2 + 1) ^ 6) := D_eq (by norm_num)
  have h3 : D 3 = (56 * 3 ^ 10 + 84 * 3 ^ 8 + 120 * 3 ^ 6 + 90 * 3 ^ 4 + 36 * 3 ^ 2 + 6) /
      (3 ^ 8 * (3 ^ 2 + 1) ^ 6) := D_eq (by norm_num)
  have h12 : D 12 = (56 * 12 ^ 10 + 84 * 12 ^ 8 + 120 * 12 ^ 6 + 90 * 12 ^ 4 + 36 * 12 ^ 2 + 6) /
      (12 ^ 8 * (12 ^ 2 + 1) ^ 6) := D_eq (by norm_num)
  have h13 : D 13 = (56 * 13 ^ 10 + 84 * 13 ^ 8 + 120 * 13 ^ 6 + 90 * 13 ^ 4 + 36 * 13 ^ 2 + 6) /
      (13 ^ 8 * (13 ^ 2 + 1) ^ 6) := D_eq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, h3]; norm_num
  · rw [h12, h13]; norm_num
  · -- At t = 100002, use the exact asymptotic envelope D_asymptotic_bounds
    have hlo := D_asymptotic_bounds (t := (100002 : ℝ)) (by norm_num)
    have hhi := D_asymptotic_bounds (t := (100003 : ℝ)) (by norm_num)
    have hD2 : 0 < D 100002 := D_pos (by norm_num)
    have hD2_lt : D 100002 < 56 / (100002 : ℝ) ^ 10 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [hlo.2]
    have hD2_gt : (56 - 3192 / (100002 : ℝ) ^ 2) / (100002 : ℝ) ^ 10 ≤ D 100002 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hlo.1]
    have hD3_lt : D 100003 < 56 / (100003 : ℝ) ^ 10 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [hhi.2]
    have hD3_gt : (56 - 3192 / (100003 : ℝ) ^ 2) / (100003 : ℝ) ^ 10 ≤ D 100003 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hhi.1]
    constructor
    · rw [lt_div_iff₀ hD2]
      calc (99989 : ℝ) / 100000 * D 100002
          < (99989 : ℝ) / 100000 * (56 / (100002 : ℝ) ^ 10) :=
            mul_lt_mul_of_pos_left hD2_lt (by norm_num)
        _ ≤ (56 - 3192 / (100003 : ℝ) ^ 2) / (100003 : ℝ) ^ 10 := by norm_num
        _ ≤ D 100003 := hD3_gt
    · rw [div_lt_iff₀ hD2]
      calc D 100003 < 56 / (100003 : ℝ) ^ 10 := hD3_lt
        _ ≤ (99991 : ℝ) / 100000 * ((56 - 3192 / (100002 : ℝ) ^ 2) / (100002 : ℝ) ^ 10) := by
            norm_num
        _ ≤ (99991 : ℝ) / 100000 * D 100002 := mul_le_mul_of_nonneg_left hD2_gt (by norm_num)

end FreeField

end YMMassGap.StressFreeField
