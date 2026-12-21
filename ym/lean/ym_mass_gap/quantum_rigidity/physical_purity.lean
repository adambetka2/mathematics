module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Directional purity test in four dimensions

Formalizes the paper calculations of `docs/ym/wightman/physical-purity.md`
(§§1–6):

* §1–§2: Log inverse purity profile `d(r) = log ((1 + r)² / (1 + r²))`, exact
  derivative `d'(r) = 2 (1 - r) / ((1 + r)(1 + r²))`, strict monotonicity on `[0, 1]`,
  lower bound `d'(r) ≥ 1.90` on `[0, 0.022]`, and excited-trace inversion
  `D ≤ d(r) → S₁ ≤ r` (`d_hasDerivAt`, `d_strictMono`, `d_deriv_ge_190`,
  `defect_le_d_implies_S1_le`).
* §2 (Widen a side): Exact elementary tail bound `S₂ - S_{2q} ≤ (2/n) r² log(1/r)`
  and widening step `D' - D ≤ 2.2 r / n`, giving `D' ≤ d(r (1 + 1.16 / n))` and
  three-step bound `r exp(3.48 / n) ≤ 0.02036` for `r ≤ 0.02, n ≥ 200`
  (`widen_side_diff_bound`, `widen_side_step`).
* §2 (Extend time): Monotonicity of `f(x) = x - C x^{2q - 1}` on `[0, v]`
  (`0 < v ≤ 0.022`) and time-extension inequality `D(n + 1) ≤ d(v^q)`
  (`extend_time_mono`, `extend_time_step`).
* §3: Propagation recurrence `r_s = 1/50`, `r_{n+1} = (e^{3.48/n} r_n)^{1 + 1/n}`,
  telescoping bound `(log r_m) / m < -0.4 / s`, and shifted seam contrast bound (2)
  `4 r_m² ≤ 4 exp(-R_p / (5 A))` (`purity_propagation`, `seam_contrast_bound`).
* §4: Purity–Hellinger–mutual-information inequality `D ≤ -4 log(1 - h) ≤ 2 I`
  and numerical sufficient thresholds `I ≤ 0.0196` and `TV ≤ 0.0097`
  (`purity_hellinger_mi`, `sufficient_mi_and_tv`).
* §5: Collar mutual-information chain rule (3) (`collar_mi_bound`),
  Hellinger equivariant shift triangle inequality (4) (`hellinger_shift_triangle`),
  and summable physical collar width on `D_k ≥ 3^k` (`collar_width_bound`).
* §6: Total-variation Poincaré inequality
  `‖μ - ν‖_TV² ≤ 1 - (∫ √(dμ dν))² = Var_ν(√(dμ/dν))` (`tv_hellinger_variance`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.PhysicalPurity

/-! ## §1–§2. Log inverse purity profile `d(r) = log((1 + r)² / (1 + r²))` -/

/-- Log inverse purity profile `d(r) = log ((1 + r)² / (1 + r²))`. -/
def dProf (r : ℝ) : ℝ := Real.log ((1 + r) ^ 2 / (1 + r ^ 2))

/-- Exact derivative `d'(r) = 2 (1 - r) / ((1 + r)(1 + r²))` for `r > -1`. -/
theorem d_hasDerivAt {r : ℝ} (hr : -1 < r) :
    HasDerivAt dProf (2 * (1 - r) / ((1 + r) * (1 + r ^ 2))) r := by
  have h1r : 0 < 1 + r := by linarith
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hq : (1 + r) ^ 2 / (1 + r ^ 2) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + r)) r := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by simpa using (hasDerivAt_id r).const_add 1
    exact (h1.pow 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      have hm : HasDerivAt (fun x : ℝ => x * x) (2 * r) r :=
        ((hasDerivAt_id r).mul (hasDerivAt_id r)).congr_deriv (by simp only [id_eq]; ring)
      simpa [sq] using hm
    exact hsq.const_add 1
  have hdiv : HasDerivAt (fun x : ℝ => (1 + x) ^ 2 / (1 + x ^ 2))
      ((2 * (1 + r) * (1 + r ^ 2) - (1 + r) ^ 2 * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
    hnum.div hden h1r2.ne'
  refine (hdiv.log hq).congr_deriv ?_
  field_simp [h1r.ne', h1r2.ne']
  ring

/-- `dProf` is strictly increasing on `[0, 1]`. -/
theorem d_strictMono : StrictMonoOn dProf (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · intro r hr
    exact (d_hasDerivAt (by linarith [hr.1])).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [(d_hasDerivAt (by linarith [hr.1])).deriv]
    have h1 : 0 < 1 - r := by linarith [hr.2]
    have h2 : 0 < 1 + r := by linarith [hr.1]
    have h3 : 0 < 1 + r ^ 2 := by positivity
    positivity

/-- Lower bound `d'(r) ≥ 19 / 10` (`1.90`) on `[0, 0.022]`. -/
theorem d_deriv_ge_190 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 22 / 1000) :
    19 / 10 ≤ 2 * (1 - r) / ((1 + r) * (1 + r ^ 2)) := by
  have hden : 0 < (1 + r) * (1 + r ^ 2) := by positivity
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg r]

/-- Excited-trace inversion (`docs/ym/wightman/physical-purity.md` §2):
for `S₁ ≥ 0`, `0 ≤ S₂ ≤ S₁²`, `S₂ ≤ S₁`, `0 < r ≤ 22 / 1000`, if
`log((1 + S₁)² / (1 + S₂)) ≤ dProf r`, then `S₁ ≤ r`. -/
theorem defect_le_d_implies_S1_le {S₁ S₂ r : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂_nn : 0 ≤ S₂) (hS₂_le_S₁ : S₂ ≤ S₁) (hS₂_sq : S₂ ≤ S₁ ^ 2)
    (hr0 : 0 < r) (hr1 : r ≤ 22 / 1000)
    (hD : Real.log ((1 + S₁) ^ 2 / (1 + S₂)) ≤ dProf r) :
    S₁ ≤ r := by
  -- First, `(1 + S₁)² / (1 + S₂) ≥ 1 + S₁` since `S₂ ≤ S₁`
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hge_lin : 1 + S₁ ≤ (1 + S₁) ^ 2 / (1 + S₂) := by
    rw [le_div_iff₀ h1S₂]; nlinarith
  have hexp_le : (1 + S₁) ^ 2 / (1 + S₂) ≤ (1 + r) ^ 2 / (1 + r ^ 2) := by
    have h1 := Real.exp_le_exp.mpr hD
    rw [Real.exp_log (by positivity), dProf, Real.exp_log (by positivity)] at h1
    exact h1
  have hS₁_lt1 : S₁ < 1 := by
    have hupper : (1 + r) ^ 2 / (1 + r ^ 2) < 2 := by
      rw [div_lt_iff₀ h1r2]; nlinarith
    linarith
  have hd_le : dProf S₁ ≤ dProf r := by
    refine le_trans ?_ hD
    dsimp [dProf]
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) h1S₂ (by linarith)
  by_contra hgt
  push Not at hgt
  have hlt := d_strictMono ⟨hr0.le, by linarith⟩ ⟨hS₁, hS₁_lt1.le⟩ hgt
  linarith

/-! ## §2. Widen a side -/

/-- Auxiliary monotonicity: `x ↦ x log(1 / x)` is increasing on `(0, 1 / e]`. -/
lemma mul_log_inv_mono {x r : ℝ} (hx0 : 0 < x) (hxr : x ≤ r) (hr : r ≤ (exp 1)⁻¹) :
    x * Real.log (1 / x) ≤ r * Real.log (1 / r) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ => -(u * Real.log u)) (-Real.log t - 1) t := fun t ht => by
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
    exact h1.neg.congr_deriv (by simp only [id_eq]; field_simp [ht.ne']; ring)
  have hmono : MonotoneOn (fun u : ℝ => -(u * Real.log u)) (Ioc 0 (exp 1)⁻¹) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 (exp 1)⁻¹)
      (fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ioc] at ht
        rw [(hderiv t ht.1).deriv]
        have hlt : Real.log t ≤ -1 := by
          calc Real.log t ≤ Real.log ((exp 1)⁻¹) := Real.log_le_log ht.1 ht.2.le
            _ = -1 := by rw [Real.log_inv, Real.log_exp]
        linarith)
  have h1 := hmono ⟨hx0, hxr.trans hr⟩ ⟨lt_of_lt_of_le hx0 hxr, hr⟩ hxr
  have hrew : ∀ u : ℝ, 0 < u → u * Real.log (1 / u) = -(u * Real.log u) := fun u _ => by
    rw [one_div, Real.log_inv]; ring
  rw [hrew x hx0, hrew r (lt_of_lt_of_le hx0 hxr)]
  exact h1

/-- Pointwise widening difference bound (`docs/ym/wightman/physical-purity.md` §2):
for `x ∈ [0, r]` with `0 < r ≤ 0.022` and `n ≥ 1`,
`x² - x^{2(1 + 1/n)} ≤ (2 / n) x (r log(1 / r))`,
and summing over `x_i ∈ [0, 1]` with `∑ x_i ≤ r` yields
`S₂ - S_{2q} ≤ (2 / n) r² log(1 / r)`. -/
theorem widen_side_diff_bound {ι : Type*} (s : Finset ι) {x : ι → ℝ} {r : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 22 / 1000)
    (hx_nn : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i ≤ r) :
    let q : ℝ := 1 + 1 / (n : ℝ)
    (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, (x i) ^ (2 * q)) ≤
      (2 / (n : ℝ)) * r ^ 2 * Real.log (1 / r) := by
  intro q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : 0 < 2 * q := by dsimp [q]; positivity
  have hr_inv_e : r ≤ (exp 1)⁻¹ := by
    have he3 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h13 : (1 / 3 : ℝ) < (exp 1)⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (exp_pos 1) he3
    linarith
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ i ∈ s, (x i) ^ 2 - (x i) ^ (2 * q) ≤
      (2 / (n : ℝ)) * (r * Real.log (1 / r)) * x i := fun i hi => by
    have hxi_le_r : x i ≤ r :=
      (Finset.single_le_sum hx_nn hi).trans hsum
    by_cases h0 : x i = 0
    · rw [h0, zero_pow (by norm_num), Real.zero_rpow hq_pos.ne', sub_self, mul_zero]
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_nn i hi) (Ne.symm h0)
      have hfactor : (x i) ^ 2 - (x i) ^ (2 * q) =
          (x i) ^ 2 * (1 - exp (-((2 / (n : ℝ)) * Real.log (1 / x i)))) := by
        have hpow : (x i) ^ (2 * q) = (x i) ^ 2 * exp (-((2 / (n : ℝ)) * Real.log (1 / x i))) := by
          rw [show (2 : ℝ) * q = (2 : ℝ) + 2 / (n : ℝ) by dsimp [q]; ring,
            Real.rpow_add hxi_pos, Real.rpow_two, Real.rpow_def_of_pos hxi_pos]
          congr 1; congr 1
          rw [one_div, Real.log_inv]; ring
        rw [hpow]; ring
      have h1exp : 1 - exp (-((2 / (n : ℝ)) * Real.log (1 / x i))) ≤
          (2 / (n : ℝ)) * Real.log (1 / x i) := by
        linarith [Real.add_one_le_exp (-((2 / (n : ℝ)) * Real.log (1 / x i)))]
      have hmono := mul_log_inv_mono hxi_pos hxi_le_r hr_inv_e
      calc (x i) ^ 2 - (x i) ^ (2 * q)
          = (x i) ^ 2 * (1 - exp (-((2 / (n : ℝ)) * Real.log (1 / x i)))) := hfactor
        _ ≤ (x i) ^ 2 * ((2 / (n : ℝ)) * Real.log (1 / x i)) :=
            mul_le_mul_of_nonneg_left h1exp (sq_nonneg _)
        _ = (2 / (n : ℝ)) * (x i * Real.log (1 / x i)) * x i := by ring
        _ ≤ (2 / (n : ℝ)) * (r * Real.log (1 / r)) * x i := by
            have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / (n : ℝ))
            exact mul_le_mul_of_nonneg_right h1 hxi_pos.le
  calc ∑ i ∈ s, ((x i) ^ 2 - (x i) ^ (2 * q))
      ≤ ∑ i ∈ s, ((2 / (n : ℝ)) * (r * Real.log (1 / r)) * x i) := Finset.sum_le_sum hpt
    _ = (2 / (n : ℝ)) * (r * Real.log (1 / r)) * ∑ i ∈ s, x i := (Finset.mul_sum ..).symm
    _ ≤ (2 / (n : ℝ)) * (r * Real.log (1 / r)) * r := by
        have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr (by linarith))
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 / (n : ℝ)) * r ^ 2 * Real.log (1 / r) := by ring

/-- Widening step bound (`docs/ym/wightman/physical-purity.md` §2):
for `0 < r ≤ 0.022`, `n ≥ 1`, `0 ≤ S₁ ≤ r`, `0 ≤ S₂ - S_{2q} ≤ (2/n) r² log(1/r)`, `0 ≤ S_{2q}`:
1. `(2/n) log(1 + S₁) + log((1 + S₂)/(1 + S_{2q})) ≤ (2.2) r / n`;
2. If `r' = r (1 + 1.16 / n) ≤ 0.022` and `D ≤ dProf r`, then `D' ≤ dProf r'`. -/
theorem widen_side_step {D D' S₁ S₂ S₂q r : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 22 / 1000)
    (hS₁_nn : 0 ≤ S₁) (hS₁_le : S₁ ≤ r) (hS₂_nn : 0 ≤ S₂) (hS₂q_nn : 0 ≤ S₂q)
    (hdiff : S₂ - S₂q ≤ (2 / (n : ℝ)) * r ^ 2 * Real.log (1 / r))
    (hstep : D' - D ≤ (2 / (n : ℝ)) * Real.log (1 + S₁) + Real.log ((1 + S₂) / (1 + S₂q)))
    (hD : D ≤ dProf r)
    (hr'_le : r * (1 + 116 / (100 * (n : ℝ))) ≤ 22 / 1000) :
    D' - D ≤ (22 / 10) * r / (n : ℝ) ∧
    D' ≤ dProf (r * (1 + 116 / (100 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrlog : r * Real.log (1 / r) ≤ 1 / 10 := by
    have h22_inv_e : (22 / 1000 : ℝ) ≤ (exp 1)⁻¹ := by
      have he3 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h13 : (1 / 3 : ℝ) < (exp 1)⁻¹ := by rw [one_div]; exact inv_strictAnti₀ (exp_pos 1) he3
      linarith
    have hm := mul_log_inv_mono hr0 hr1 h22_inv_e
    have hlog_lt4 : Real.log (1 / (22 / 1000 : ℝ)) ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he27 : (27 / 10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (27 / 10 : ℝ) ^ 4 ≤ exp 4 := by
        calc (27 / 10 : ℝ) ^ 4 ≤ (exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he27.le 4
          _ = exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith [show (1 / (22 / 1000 : ℝ)) ≤ (27 / 10 : ℝ) ^ 4 by norm_num]
    calc r * Real.log (1 / r) ≤ (22 / 1000 : ℝ) * Real.log (1 / (22 / 1000 : ℝ)) := hm
      _ ≤ (22 / 1000 : ℝ) * 4 := mul_le_mul_of_nonneg_left hlog_lt4 (by norm_num)
      _ ≤ 1 / 10 := by norm_num
  have hlog1 : Real.log (1 + S₁) ≤ r := by
    calc Real.log (1 + S₁) ≤ S₁ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + S₁)]
      _ ≤ r := hS₁_le
  have hlog2 : Real.log ((1 + S₂) / (1 + S₂q)) ≤ (2 / (n : ℝ)) * r ^ 2 * Real.log (1 / r) := by
    have h1S2q : 0 < 1 + S₂q := by linarith
    by_cases hS2_le : S₂ ≤ S₂q
    · have hle1 : (1 + S₂) / (1 + S₂q) ≤ 1 := (div_le_one h1S2q).mpr (by linarith)
      have hlog_np : Real.log ((1 + S₂) / (1 + S₂q)) ≤ 0 :=
        Real.log_nonpos (div_nonneg (by linarith) h1S2q.le) hle1
      have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr (by linarith))
      exact hlog_np.trans (by positivity)
    · push Not at hS2_le
      have hpos : 0 < (1 + S₂) / (1 + S₂q) := div_pos (by linarith) h1S2q
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 : (1 + S₂) / (1 + S₂q) - 1 = (S₂ - S₂q) / (1 + S₂q) := by field_simp [h1S2q.ne']; ring
      have h3 : (S₂ - S₂q) / (1 + S₂q) ≤ S₂ - S₂q :=
        div_le_self (by linarith) (by linarith)
      linarith
  have hD'_sub : D' - D ≤ (22 / 10) * r / (n : ℝ) := by
    have hterm2 : (2 / (n : ℝ)) * r ^ 2 * Real.log (1 / r) ≤ (2 / 10) * r / (n : ℝ) := by
      have : (2 / (n : ℝ)) * r ^ 2 * Real.log (1 / r) = (2 * r / (n : ℝ)) * (r * Real.log (1 / r)) := by
        ring
      rw [this]
      calc (2 * r / (n : ℝ)) * (r * Real.log (1 / r))
          ≤ (2 * r / (n : ℝ)) * (1 / 10) := mul_le_mul_of_nonneg_left hrlog (by positivity)
        _ = (2 / 10) * r / (n : ℝ) := by ring
    have hterm1 : (2 / (n : ℝ)) * Real.log (1 + S₁) ≤ 2 * r / (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ 2 / (n : ℝ))
      linarith [show (2 / (n : ℝ)) * r = 2 * r / (n : ℝ) by ring]
    have hadd : 2 * r / (n : ℝ) + (2 / 10) * r / (n : ℝ) = (22 / 10) * r / (n : ℝ) := by ring
    linarith
  refine ⟨hD'_sub, ?_⟩
  set r' := r * (1 + 116 / (100 * (n : ℝ)))
  have hr_lt : r < r' := by
    dsimp [r']
    have : 0 < r * (116 / (100 * (n : ℝ))) := by positivity
    linarith
  have hmvt : ∃ c ∈ Ioo r r', deriv dProf c = (dProf r' - dProf r) / (r' - r) :=
    exists_deriv_eq_slope dProf hr_lt
      (fun x hx => (d_hasDerivAt (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => (d_hasDerivAt (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hdc : 19 / 10 ≤ deriv dProf c := by
    rw [(d_hasDerivAt (by linarith [hc.1])).deriv]
    exact d_deriv_ge_190 (by linarith [hc.1]) (hc.2.le.trans hr'_le)
  have hgain : (19 / 10) * (r' - r) ≤ dProf r' - dProf r := by
    rw [hslope, le_div_iff₀ (sub_pos.mpr hr_lt)] at hdc
    exact hdc
  have h19 : (22 / 10) * r / (n : ℝ) ≤ (19 / 10) * (r' - r) := by
    have hdiff_r : r' - r = (116 / 100) * r / (n : ℝ) := by dsimp [r']; ring
    rw [hdiff_r]
    have hpos : 0 ≤ r / (n : ℝ) := by positivity
    have hcalc : (19 / 10 : ℝ) * ((116 / 100) * r / (n : ℝ)) - (22 / 10) * r / (n : ℝ) =
        (4 / 1000) * (r / (n : ℝ)) := by ring
    nlinarith
  linarith

/-- Three widenings fit (`docs/ym/wightman/physical-purity.md` §2):
starting from `0 < r ≤ 1 / 50` and `n ≥ 200`,
`r * (1 + 1.16 / n) ^ 3 ≤ r * exp (3.48 / n) ≤ 0.02036 ≤ 0.022`. -/
theorem three_widenings_fit {r : ℝ} {n : ℕ} (hr0 : 0 < r) (hr : r ≤ 1 / 50) (hn : 200 ≤ n) :
    r * (1 + 116 / (100 * (n : ℝ))) ^ 3 ≤ r * exp (348 / (100 * (n : ℝ))) ∧
    r * exp (348 / (100 * (n : ℝ))) ≤ 2036 / 100000 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 + 116 / (100 * (n : ℝ))) ^ 3 ≤ exp (348 / (100 * (n : ℝ))) := by
    have hbase : 1 + 116 / (100 * (n : ℝ)) ≤ exp (116 / (100 * (n : ℝ))) := by
      linarith [Real.add_one_le_exp (116 / (100 * (n : ℝ)))]
    calc (1 + 116 / (100 * (n : ℝ))) ^ 3
        ≤ (exp (116 / (100 * (n : ℝ)))) ^ 3 := pow_le_pow_left₀ (by positivity) hbase 3
      _ = exp (348 / (100 * (n : ℝ))) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨mul_le_mul_of_nonneg_left h1 hr0.le, ?_⟩
  have harg : 348 / (100 * (n : ℝ)) ≤ 174 / 10000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hexp_le : exp (348 / (100 * (n : ℝ))) ≤ 1018 / 1000 := by
    have hmono := Real.exp_le_exp.mpr harg
    -- `exp x ≤ 1 / (1 - x)` for `x < 1` via `1 - x ≤ exp (-x)`!
    have hinv : exp (174 / 10000 : ℝ) ≤ (1 - 174 / 10000 : ℝ)⁻¹ := by
      have hneg := Real.add_one_le_exp (-(174 / 10000 : ℝ))
      have hpos : (0 : ℝ) < 1 - 174 / 10000 := by norm_num
      rw [Real.exp_neg] at hneg
      rw [le_inv_comm₀ (exp_pos _) hpos]
      linarith
    calc exp (348 / (100 * (n : ℝ))) ≤ exp (174 / 10000 : ℝ) := hmono
      _ ≤ (1 - 174 / 10000 : ℝ)⁻¹ := hinv
      _ ≤ 1018 / 1000 := by norm_num
  calc r * exp (348 / (100 * (n : ℝ)))
      ≤ (1 / 50) * (1018 / 1000) := mul_le_mul hr hexp_le (exp_pos _).le (by norm_num)
    _ = 2036 / 100000 := by norm_num

/-! ## §2. Extend time -/

/-- Auxiliary monotonicity (`docs/ym/wightman/physical-purity.md` §2, Extend time):
for `0 < v ≤ 0.022`, `n ≥ 1`, `q = 1 + 1/n`, `C = (1 + v²) / (1 + v^{2q})`:
1. `log C ≤ 2 (q - 1) v² log(1/v)`;
2. `log ((2q - 1) C v^{2q - 2}) ≤ 2 (q - 1) (1 - (1 - v²) log(1/v)) < 0`;
3. `f(x) = x - C x^{2q - 1}` is monotone increasing on `[0, v]`. -/
theorem extend_time_mono {v : ℝ} {n : ℕ} (hn : 1 ≤ n) (hv0 : 0 < v) (hv1 : v ≤ 22 / 1000) :
    let q : ℝ := 1 + 1 / (n : ℝ)
    let C : ℝ := (1 + v ^ 2) / (1 + v ^ (2 * q))
    Real.log C ≤ 2 * (q - 1) * v ^ 2 * Real.log (1 / v) ∧
    Real.log ((2 * q - 1) * C * v ^ (2 * q - 2)) ≤
      2 * (q - 1) * (1 - (1 - v ^ 2) * Real.log (1 / v)) ∧
    2 * (q - 1) * (1 - (1 - v ^ 2) * Real.log (1 / v)) < 0 ∧
    MonotoneOn (fun x : ℝ => x - C * x ^ (2 * q - 1)) (Icc 0 v) := by
  intro q C
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_sub : q - 1 = 1 / (n : ℝ) := by dsimp [q]; ring
  have h2q_sub2 : 2 * q - 2 = 2 * (q - 1) := by ring
  have h2q_sub1_pos : 0 < 2 * q - 1 := by
    dsimp [q]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hv_lt1 : v < 1 := by linarith
  have hv2q_pos : 0 < v ^ (2 * q) := Real.rpow_pos_of_pos hv0 _
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hlogv_gt3 : 3 < Real.log (1 / v) := by
    have hinv_gt : (27 : ℝ) < 1 / v := by
      rw [lt_div_iff₀ hv0]; linarith
    have he3_lt : exp 3 < 27 := by
      have he3 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc exp 3 = (exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
        _ < 3 ^ 3 := pow_lt_pow_left₀ he3 (exp_pos 1).le (by norm_num)
        _ = 27 := by norm_num
    rw [Real.lt_log_iff_exp_lt (div_pos one_pos hv0)]
    linarith
  have hlogC : Real.log C ≤ 2 * (q - 1) * v ^ 2 * Real.log (1 / v) := by
    have hdiff : v ^ 2 - v ^ (2 * q) ≤ 2 * (q - 1) * v ^ 2 * Real.log (1 / v) := by
      have hpow : v ^ (2 * q) = v ^ 2 * exp (-(2 * (q - 1) * Real.log (1 / v))) := by
        rw [show (2 : ℝ) * q = (2 : ℝ) + 2 * (q - 1) by ring,
          Real.rpow_add hv0, Real.rpow_two, Real.rpow_def_of_pos hv0]
        congr 1; congr 1
        rw [one_div, Real.log_inv]; ring
      have h1e : 1 - exp (-(2 * (q - 1) * Real.log (1 / v))) ≤ 2 * (q - 1) * Real.log (1 / v) := by
        linarith [Real.add_one_le_exp (-(2 * (q - 1) * Real.log (1 / v)))]
      calc v ^ 2 - v ^ (2 * q)
          = v ^ 2 * (1 - exp (-(2 * (q - 1) * Real.log (1 / v)))) := by rw [hpow]; ring
        _ ≤ v ^ 2 * (2 * (q - 1) * Real.log (1 / v)) :=
            mul_le_mul_of_nonneg_left h1e (sq_nonneg _)
        _ = 2 * (q - 1) * v ^ 2 * Real.log (1 / v) := by ring
    have h1 := Real.log_le_sub_one_of_pos hC_pos
    have h2 : C - 1 = (v ^ 2 - v ^ (2 * q)) / (1 + v ^ (2 * q)) := by
      dsimp [C]; field_simp [(by positivity : (1 + v ^ (2 * q)) ≠ 0)]; ring
    have hv2q_le : v ^ (2 * q) ≤ v ^ 2 := by
      calc v ^ (2 * q) ≤ v ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv0 hv_lt1.le
            (by dsimp [q]; linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
        _ = v ^ 2 := Real.rpow_two v
    have h3 : (v ^ 2 - v ^ (2 * q)) / (1 + v ^ (2 * q)) ≤ v ^ 2 - v ^ (2 * q) :=
      div_le_self (by linarith) (by linarith)
    linarith
  have hlog_prod : Real.log ((2 * q - 1) * C * v ^ (2 * q - 2)) ≤
      2 * (q - 1) * (1 - (1 - v ^ 2) * Real.log (1 / v)) := by
    have hvpow_pos : 0 < v ^ (2 * q - 2) := Real.rpow_pos_of_pos hv0 _
    rw [Real.log_mul (mul_pos h2q_sub1_pos hC_pos).ne' hvpow_pos.ne',
      Real.log_mul h2q_sub1_pos.ne' hC_pos.ne', Real.log_rpow hv0]
    have hlog2q : Real.log (2 * q - 1) ≤ 2 * (q - 1) := by
      linarith [Real.log_le_sub_one_of_pos h2q_sub1_pos]
    have hlogv_neg : Real.log v = -Real.log (1 / v) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlogv_neg, h2q_sub2]
    linarith
  have hrhs_neg : 2 * (q - 1) * (1 - (1 - v ^ 2) * Real.log (1 / v)) < 0 := by
    have hq_pos : 0 < 2 * (q - 1) := by rw [hq_sub]; positivity
    have h1v2 : 9 / 10 ≤ 1 - v ^ 2 := by nlinarith
    have hprod_gt : 1 < (1 - v ^ 2) * Real.log (1 / v) := by nlinarith
    exact mul_neg_of_pos_of_neg hq_pos (by linarith)
  refine ⟨hlogC, hlog_prod, hrhs_neg, ?_⟩
  have hbound_lt1 : (2 * q - 1) * C * v ^ (2 * q - 2) < 1 := by
    have hlt := lt_of_le_of_lt hlog_prod hrhs_neg
    have h1 := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_zero, Real.exp_log (by positivity)] at h1
    exact h1
  -- Show `f` is monotone on `[0, v]` via `monotoneOn_of_deriv_nonneg`
  have hexp_gt1 : 1 < 2 * q - 1 := by dsimp [q]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hcont : ContinuousOn (fun x : ℝ => x - C * x ^ (2 * q - 1)) (Icc 0 v) := by
    refine continuousOn_id.sub (continuousOn_const.mul ?_)
    exact (Real.continuous_rpow_const (by linarith)).continuousOn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) v,
      HasDerivAt (fun t : ℝ => t - C * t ^ (2 * q - 1))
        (1 - C * ((2 * q - 1) * x ^ ((2 * q - 1) - 1))) x := fun x hx => by
    have hrp := Real.hasDerivAt_rpow_const (p := 2 * q - 1) (Or.inl hx.1.ne')
    exact (hasDerivAt_id x).sub (hrp.const_mul C)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v) hcont
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have hpow_le : x ^ ((2 * q - 1) - 1) ≤ v ^ (2 * q - 2) := by
        rw [show (2 * q - 1) - 1 = 2 * q - 2 by ring]
        exact Real.rpow_le_rpow hx.1.le hx.2.le (by rw [h2q_sub2, hq_sub]; positivity)
      have hmul : C * ((2 * q - 1) * x ^ ((2 * q - 1) - 1)) ≤
          (2 * q - 1) * C * v ^ (2 * q - 2) := by
        calc C * ((2 * q - 1) * x ^ ((2 * q - 1) - 1))
            = (2 * q - 1) * C * x ^ ((2 * q - 1) - 1) := by ring
          _ ≤ (2 * q - 1) * C * v ^ (2 * q - 2) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith)

/-- Time-extension step (`docs/ym/wightman/physical-purity.md` §2, Extend time):
for finite excited weights `x : ι → ℝ` with `x i ∈ [0, 1]`, `∑ x_i ≤ v`,
`0 < v ≤ 0.022`, `n ≥ 1`, `q = 1 + 1/n`, if
`D = log ((1 + S₁)² / (1 + S₂)) ≤ dProf v`, then
`D_+ = log ((1 + S_q)² / (1 + S_{2q})) ≤ dProf (v^q)`. -/
theorem extend_time_step {ι : Type*} (s : Finset ι) {x : ι → ℝ} {v : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hv0 : 0 < v) (hv1 : v ≤ 22 / 1000)
    (hx_nn : ∀ i ∈ s, 0 ≤ x i) (hS₁_le : ∑ i ∈ s, x i ≤ v)
    (hD : Real.log ((1 + ∑ i ∈ s, x i) ^ 2 / (1 + ∑ i ∈ s, (x i) ^ 2)) ≤ dProf v) :
    let q : ℝ := 1 + 1 / (n : ℝ)
    Real.log ((1 + ∑ i ∈ s, (x i) ^ q) ^ 2 / (1 + ∑ i ∈ s, (x i) ^ (2 * q))) ≤
      dProf (v ^ q) := by
  intro q
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_sub_pos : 0 < q - 1 := by dsimp [q]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hv_lt1 : v < 1 := by linarith
  set S₁ := ∑ i ∈ s, x i
  set S₂ := ∑ i ∈ s, (x i) ^ 2
  set Sq := ∑ i ∈ s, (x i) ^ q
  set S₂q := ∑ i ∈ s, (x i) ^ (2 * q)
  set C := (1 + v ^ 2) / (1 + v ^ (2 * q))
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg hx_nn
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSq_nn : 0 ≤ Sq := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hx_nn i hi) _
  have hS₂q_nn : 0 ≤ S₂q := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hx_nn i hi) _
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hv2q_pos : 0 < v ^ (2 * q) := Real.rpow_pos_of_pos hv0 _
  have hmono := (extend_time_mono hn hv0 hv1).2.2.2
  -- Step 1: `S₂ - C * S₂q ≤ C - 1`, hence `1 + S₂ ≤ C * (1 + S₂q)`.
  have hf_le : S₂ - C * S₂q ≤ C - 1 := by
    have hvfv : v * (v - C * v ^ (2 * q - 1)) = C - 1 := by
      have hvpow : v * v ^ (2 * q - 1) = v ^ (2 * q) := by
        rw [← Real.rpow_one_add' hv0.le (by linarith)]; ring_nf
      calc v * (v - C * v ^ (2 * q - 1))
          = v ^ 2 - C * (v * v ^ (2 * q - 1)) := by ring
        _ = v ^ 2 - C * v ^ (2 * q) := by rw [hvpow]
        _ = C - 1 := by
            dsimp [C]; field_simp [(by positivity : (1 + v ^ (2 * q)) ≠ 0)]; ring
    have hfv_nn : 0 ≤ v - C * v ^ (2 * q - 1) := by
      have hle := hmono ⟨le_refl 0, hv0.le⟩ ⟨hv0.le, le_refl v⟩ hv0.le
      dsimp only at hle
      have h2q1_pos : 0 < 2 * (1 + 1 / (n : ℝ)) - 1 := by
        linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
      rw [Real.zero_rpow h2q1_pos.ne'] at hle
      dsimp only [C, q]
      linarith
    have hpt : ∀ i ∈ s, (x i) ^ 2 - C * (x i) ^ (2 * q) ≤ x i * (v - C * v ^ (2 * q - 1)) := by
      intro i hi
      have hxi_nn := hx_nn i hi
      have hxi_le : x i ≤ v := (Finset.single_le_sum hx_nn hi).trans hS₁_le
      have hrew : (x i) ^ 2 - C * (x i) ^ (2 * q) = x i * (x i - C * (x i) ^ (2 * q - 1)) := by
        by_cases h0 : x i = 0
        · rw [h0, zero_pow (by norm_num), Real.zero_rpow (by positivity), zero_mul]; ring
        · have hxpos : 0 < x i := lt_of_le_of_ne hxi_nn (Ne.symm h0)
          have hmul : x i * (x i) ^ (2 * q - 1) = (x i) ^ (2 * q) := by
            rw [← Real.rpow_one_add' hxpos.le (by linarith)]; ring_nf
          calc (x i) ^ 2 - C * (x i) ^ (2 * q)
              = (x i) ^ 2 - C * (x i * (x i) ^ (2 * q - 1)) := by rw [hmul]
            _ = x i * (x i - C * (x i) ^ (2 * q - 1)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hmono ⟨hxi_nn, hxi_le⟩ ⟨hv0.le, le_refl v⟩ hxi_le) hxi_nn
    calc S₂ - C * S₂q
        = ∑ i ∈ s, ((x i) ^ 2 - C * (x i) ^ (2 * q)) := by
            dsimp [S₂, S₂q]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ s, (x i * (v - C * v ^ (2 * q - 1))) := Finset.sum_le_sum hpt
      _ = S₁ * (v - C * v ^ (2 * q - 1)) := by dsimp [S₁]; rw [← Finset.sum_mul]
      _ ≤ v * (v - C * v ^ (2 * q - 1)) := mul_le_mul_of_nonneg_right hS₁_le hfv_nn
      _ = C - 1 := hvfv
  have hden_le : 1 + S₂ ≤ C * (1 + S₂q) := by linarith
  -- Step 2: `(1 + Sq)² - (1 + S₂q) ≤ v^{q-1} * ((1 + S₁)² - (1 + S₂))`
  have hnum_le : (1 + Sq) ^ 2 - (1 + S₂q) ≤ v ^ (q - 1) * ((1 + S₁) ^ 2 - (1 + S₂)) := by
    have hxq_le : ∀ i ∈ s, (x i) ^ q ≤ v ^ (q - 1) * x i := fun i hi => by
      have hxi_nn := hx_nn i hi
      have hxi_le : x i ≤ v := (Finset.single_le_sum hx_nn hi).trans hS₁_le
      by_cases h0 : x i = 0
      · rw [h0, Real.zero_rpow hq_pos.ne', mul_zero]
      · have hxpos : 0 < x i := lt_of_le_of_ne hxi_nn (Ne.symm h0)
        calc (x i) ^ q = (x i) ^ (q - 1) * x i := by
              rw [← Real.rpow_add_one hxpos.ne']; congr 1; ring
          _ ≤ v ^ (q - 1) * x i :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hxi_nn hxi_le hq_sub_pos.le) hxi_nn
    have hSq_le : Sq ≤ v ^ (q - 1) * S₁ := by
      calc Sq ≤ ∑ i ∈ s, (v ^ (q - 1) * x i) := Finset.sum_le_sum hxq_le
        _ = v ^ (q - 1) * S₁ := (Finset.mul_sum ..).symm
    have hoff : Sq ^ 2 - S₂q ≤ v ^ (q - 1) * (S₁ ^ 2 - S₂) := by
      have hdecomp : ∀ g : ι → ℝ,
          (∑ i ∈ s, g i) ^ 2 - ∑ i ∈ s, (g i) ^ 2 =
            ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℝ) else g i * g j := fun g => by
        rw [sq, Finset.sum_mul]
        have h1 : ∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else g i * g j) +
            ∑ i ∈ s, (g i) ^ 2 = ∑ i ∈ s, g i * ∑ j ∈ s, g j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum]
          have hdiag : (g i) ^ 2 = ∑ j ∈ s, if i = j then g i * g j else 0 := by
            simp [hi, sq]
          rw [hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        linarith
      have hSq_sq : S₂q = ∑ i ∈ s, ((x i) ^ q) ^ 2 := by
        dsimp [S₂q]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Real.rpow_natCast ((x i) ^ q) 2, ← Real.rpow_mul (hx_nn i hi)]
        congr 1; push_cast; ring
      rw [hSq_sq, hdecomp (fun i => (x i) ^ q), hdecomp x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      split_ifs with hij
      · simp
      · have hxi_nn := hx_nn i hi
        have hxj_nn := hx_nn j hj
        have hxi_le : x i ≤ v := (Finset.single_le_sum hx_nn hi).trans hS₁_le
        have hxj_le : x j ≤ v := (Finset.single_le_sum hx_nn hj).trans hS₁_le
        have hprod_le : x i * x j ≤ v := by nlinarith
        have hprod_eq : (x i) ^ q * (x j) ^ q = (x i * x j) ^ q :=
          (Real.mul_rpow hxi_nn hxj_nn).symm
        rw [hprod_eq]
        by_cases h0 : x i * x j = 0
        · rw [h0, Real.zero_rpow hq_pos.ne', mul_zero]
        · have hppos : 0 < x i * x j := lt_of_le_of_ne (mul_nonneg hxi_nn hxj_nn) (Ne.symm h0)
          calc (x i * x j) ^ q
              = (x i * x j) ^ (q - 1) * (x i * x j) := by
                rw [← Real.rpow_add_one hppos.ne']; congr 1; ring
            _ ≤ v ^ (q - 1) * (x i * x j) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hppos.le hprod_le hq_sub_pos.le) hppos.le
    calc (1 + Sq) ^ 2 - (1 + S₂q)
        = 2 * Sq + (Sq ^ 2 - S₂q) := by ring
      _ ≤ 2 * (v ^ (q - 1) * S₁) + v ^ (q - 1) * (S₁ ^ 2 - S₂) := by linarith
      _ = v ^ (q - 1) * ((1 + S₁) ^ 2 - (1 + S₂)) := by ring
  -- Step 3: combine via `e^{D_+} - 1 ≤ v^{q-1} C (e^D - 1) ≤ e^{d(v^q)} - 1`
  have hexpD : (1 + S₁) ^ 2 / (1 + S₂) ≤ (1 + v) ^ 2 / (1 + v ^ 2) := by
    have h1 := Real.exp_le_exp.mpr hD
    rw [Real.exp_log (by positivity), dProf, Real.exp_log (by positivity)] at h1
    exact h1
  have hsub_nn : 0 ≤ (1 + S₁) ^ 2 - (1 + S₂) := by
    have hS2_le : S₂ ≤ S₁ ^ 2 := by
      have : ∑ i ∈ s, (x i) ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
        have hdecomp : (∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, (x i) ^ 2 =
            ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℝ) else x i * x j := by
          rw [sq, Finset.sum_mul]
          have h1 : ∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else x i * x j) +
              ∑ i ∈ s, (x i) ^ 2 = ∑ i ∈ s, x i * ∑ j ∈ s, x j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mul_sum]
            have hdiag : (x i) ^ 2 = ∑ j ∈ s, if i = j then x i * x j else 0 := by
              simp [hi, sq]
            rw [hdiag, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          linarith
        have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℝ) else x i * x j :=
          Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
            split_ifs
            · exact le_refl 0
            · exact mul_nonneg (hx_nn i hi) (hx_nn j hj)
        linarith
      exact this
    nlinarith
  have h1S2 : 0 < 1 + S₂ := by linarith
  have h1S2q : 0 < 1 + S₂q := by linarith
  have hratio_sub : ((1 + Sq) ^ 2 / (1 + S₂q)) - 1 ≤
      v ^ (q - 1) * C * (((1 + S₁) ^ 2 / (1 + S₂)) - 1) := by
    have hlhs : (1 + Sq) ^ 2 / (1 + S₂q) - 1 = ((1 + Sq) ^ 2 - (1 + S₂q)) / (1 + S₂q) := by
      field_simp [h1S2q.ne']
    have hrhs : (1 + S₁) ^ 2 / (1 + S₂) - 1 = ((1 + S₁) ^ 2 - (1 + S₂)) / (1 + S₂) := by
      field_simp [h1S2.ne']
    rw [hlhs, hrhs]
    have hinv_le : (1 + S₂q)⁻¹ ≤ C * (1 + S₂)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ h1S2q]
      have := mul_le_mul_of_nonneg_right hden_le (inv_nonneg.mpr h1S2.le)
      rw [mul_inv_cancel₀ h1S2.ne'] at this
      linarith [show C * (1 + S₂)⁻¹ * (1 + S₂q) = C * (1 + S₂q) * (1 + S₂)⁻¹ by ring]
    calc ((1 + Sq) ^ 2 - (1 + S₂q)) / (1 + S₂q)
        ≤ (v ^ (q - 1) * ((1 + S₁) ^ 2 - (1 + S₂))) / (1 + S₂q) :=
          div_le_div_of_nonneg_right hnum_le h1S2q.le
      _ = v ^ (q - 1) * ((1 + S₁) ^ 2 - (1 + S₂)) * (1 + S₂q)⁻¹ := by ring
      _ ≤ v ^ (q - 1) * ((1 + S₁) ^ 2 - (1 + S₂)) * (C * (1 + S₂)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (Real.rpow_nonneg hv0.le _) hsub_nn)
      _ = v ^ (q - 1) * C * (((1 + S₁) ^ 2 - (1 + S₂)) / (1 + S₂)) := by ring
  have hvq_sq : (v ^ q) ^ 2 = v ^ (2 * q) := by
    rw [← Real.rpow_natCast (v ^ q) 2, ← Real.rpow_mul hv0.le]; congr 1; push_cast; ring
  have hfinal_ratio : (1 + Sq) ^ 2 / (1 + S₂q) ≤ (1 + v ^ q) ^ 2 / (1 + (v ^ q) ^ 2) := by
    have hmul : v ^ (q - 1) * C * (((1 + S₁) ^ 2 / (1 + S₂)) - 1) ≤
        v ^ (q - 1) * C * (((1 + v) ^ 2 / (1 + v ^ 2)) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : v ^ (q - 1) * C * (((1 + v) ^ 2 / (1 + v ^ 2)) - 1) =
        2 * v ^ q / (1 + (v ^ q) ^ 2) := by
      have hv1 : v ^ (q - 1) * v = v ^ q := by
        rw [← Real.rpow_add_one hv0.ne']; congr 1; ring
      have h1v2 : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
      have h1v2q : (1 + v ^ (2 * q) : ℝ) ≠ 0 := by positivity
      rw [hvq_sq]
      dsimp [C]
      calc v ^ (q - 1) * ((1 + v ^ 2) / (1 + v ^ (2 * q))) * ((1 + v) ^ 2 / (1 + v ^ 2) - 1)
          = (v ^ (q - 1) * v) * 2 / (1 + v ^ (2 * q)) := by
              field_simp [h1v2, h1v2q]; ring
        _ = 2 * v ^ q / (1 + v ^ (2 * q)) := by rw [hv1]; ring
    have htarget : 1 + 2 * v ^ q / (1 + (v ^ q) ^ 2) = (1 + v ^ q) ^ 2 / (1 + (v ^ q) ^ 2) := by
      have hne : (1 + (v ^ q) ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  dsimp [dProf]
  exact Real.log_le_log (by positivity) hfinal_ratio

/-! ## §3. Propagation and the shifted seam -/

/-- Propagation sequence `r_{s+k}` (`docs/ym/wightman/physical-purity.md` §3):
`r_s = 1/50`, `r_{n+1} = (e^{3.48 / n} * r_n)^{1 + 1 / n}`. -/
def rRec (s : ℕ) : ℕ → ℝ
  | 0 => 1 / 50
  | k + 1 => (exp (348 / (100 * ((s + k : ℕ) : ℝ))) * rRec s k) ^ (1 + 1 / ((s + k : ℕ) : ℝ))

/-- Positivity of `rRec s k`. -/
lemma rRec_pos (s k : ℕ) : 0 < rRec s k := by
  induction k with
  | zero => dsimp [rRec]; norm_num
  | succ k ih =>
    dsimp [rRec]
    exact Real.rpow_pos_of_pos (mul_pos (exp_pos _) ih) _

/-- Elementary numerical bound `3.9 < log 50`. -/
lemma log_50_gt_39_div_10 : (39 / 10 : ℝ) < Real.log 50 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h10 : (exp (39 / 10 : ℝ)) ^ 10 < (50 : ℝ) ^ 10 := by
    have hpow : (exp (39 / 10 : ℝ)) ^ 10 = (exp 1) ^ 39 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; norm_num
    rw [hpow]
    calc (exp 1) ^ 39 < (272 / 100 : ℝ) ^ 39 :=
          pow_lt_pow_left₀ he (exp_pos 1).le (by norm_num)
      _ < (50 : ℝ) ^ 10 := by norm_num
  by_contra hge
  push Not at hge
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 50) hge 10
  linarith

/-- Propagation telescoping and upper bound (`docs/ym/wightman/physical-purity.md` §3):
for `s ≥ 200` and every `k : ℕ` (with `m = s + k`):
1. Exact telescoping:
   `(log (rRec s k)) / m = (-log 50) / s + 3.48 * ∑_{j < k} 1 / (s + j)²`;
2. `rRec s k ≤ 1 / 50`;
3. `(log (rRec s k)) / m ≤ (-log 50 + 3.48 * (1 + 1 / s)) / s < -0.4 / s`. -/
theorem purity_propagation {s : ℕ} (hs : 200 ≤ s) (k : ℕ) :
    Real.log (rRec s k) / ((s + k : ℕ) : ℝ) =
      (-Real.log 50) / (s : ℝ) +
        (348 / 100 : ℝ) * ∑ j ∈ range k, (1 : ℝ) / (((s + j : ℕ) : ℝ) ^ 2) ∧
    rRec s k ≤ 1 / 50 ∧
    Real.log (rRec s k) / ((s + k : ℕ) : ℝ) ≤
      (-Real.log 50 + (348 / 100) * (1 + 1 / (s : ℝ))) / (s : ℝ) ∧
    (-Real.log 50 + (348 / 100) * (1 + 1 / (s : ℝ))) / (s : ℝ) < -(4 / 10 : ℝ) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs_ge : (200 : ℝ) ≤ s := by exact_mod_cast hs
  have htele : ∀ j : ℕ,
      Real.log (rRec s j) / ((s + j : ℕ) : ℝ) =
        (-Real.log 50) / (s : ℝ) +
          (348 / 100 : ℝ) * ∑ i ∈ range j, (1 : ℝ) / (((s + i : ℕ) : ℝ) ^ 2) := by
    intro j
    induction j with
    | zero =>
      simp only [rRec, range_zero, sum_empty, mul_zero, add_zero, one_div, Real.log_inv]
    | succ j ih =>
      have hpos_j : (0 : ℝ) < ((s + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + j)
      have hcast_j1 : ((s + (j + 1) : ℕ) : ℝ) = ((s + j : ℕ) : ℝ) + 1 := by push_cast; ring
      have hlog_step : Real.log (rRec s (j + 1)) =
          (1 + 1 / ((s + j : ℕ) : ℝ)) *
            (348 / (100 * ((s + j : ℕ) : ℝ)) + Real.log (rRec s j)) := by
        dsimp only [rRec]
        rw [Real.log_rpow (mul_pos (exp_pos _) (rRec_pos s j)),
          Real.log_mul (exp_pos _).ne' (rRec_pos s j).ne', Real.log_exp]
      have hdiv : (1 + 1 / ((s + j : ℕ) : ℝ)) *
          (348 / (100 * ((s + j : ℕ) : ℝ)) + Real.log (rRec s j)) / ((s + (j + 1) : ℕ) : ℝ) =
          Real.log (rRec s j) / ((s + j : ℕ) : ℝ) +
            (348 / 100 : ℝ) * (1 / (((s + j : ℕ) : ℝ) ^ 2)) := by
        rw [hcast_j1]
        have hne1 : ((s + j : ℕ) : ℝ) ≠ 0 := hpos_j.ne'
        have hne2 : ((s + j : ℕ) : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
      rw [hlog_step, hdiv, Finset.sum_range_succ, mul_add, ih]
      ring
  have hsum_le : ∑ j ∈ range k, (1 : ℝ) / (((s + j : ℕ) : ℝ) ^ 2) ≤
      (1 + 1 / (s : ℝ)) / (s : ℝ) := by
    cases k with
    | zero => simp; positivity
    | succ k' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have htail : ∑ j ∈ range k', (1 : ℝ) / (((s + (j + 1) : ℕ) : ℝ) ^ 2) ≤
          (1 : ℝ) / (s : ℝ) - (1 : ℝ) / ((s + k' : ℕ) : ℝ) := by
        have hstep : ∀ j ∈ range k',
            (1 : ℝ) / (((s + (j + 1) : ℕ) : ℝ) ^ 2) ≤
              (1 : ℝ) / ((s + j : ℕ) : ℝ) - (1 : ℝ) / ((s + (j + 1) : ℕ) : ℝ) := fun j _ => by
          have ha : (0 : ℝ) < ((s + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + j)
          have hb : (0 : ℝ) < ((s + (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < s + (j + 1))
          have hcast : ((s + (j + 1) : ℕ) : ℝ) = ((s + j : ℕ) : ℝ) + 1 := by push_cast; ring
          have hsub : (1 : ℝ) / ((s + j : ℕ) : ℝ) - (1 : ℝ) / ((s + (j + 1) : ℕ) : ℝ) =
              1 / (((s + j : ℕ) : ℝ) * ((s + (j + 1) : ℕ) : ℝ)) := by
            rw [hcast]; field_simp [ha.ne', (by linarith : ((s + j : ℕ) : ℝ) + 1 ≠ 0)]; ring
          rw [hsub]
          refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by linarith) hb.le
        calc ∑ j ∈ range k', (1 : ℝ) / (((s + (j + 1) : ℕ) : ℝ) ^ 2)
            ≤ ∑ j ∈ range k',
                ((1 : ℝ) / ((s + j : ℕ) : ℝ) - (1 : ℝ) / ((s + (j + 1) : ℕ) : ℝ)) :=
              Finset.sum_le_sum hstep
          _ = (1 : ℝ) / ((s + 0 : ℕ) : ℝ) - (1 : ℝ) / ((s + k' : ℕ) : ℝ) := by
              simpa using Finset.sum_range_sub' (fun j => (1 : ℝ) / ((s + j : ℕ) : ℝ)) k'
          _ = (1 : ℝ) / (s : ℝ) - (1 : ℝ) / ((s + k' : ℕ) : ℝ) := by simp
      have hpos_last : (0 : ℝ) ≤ (1 : ℝ) / ((s + k' : ℕ) : ℝ) := by positivity
      have heq : (1 : ℝ) / (s : ℝ) + (1 : ℝ) / ((s : ℝ) ^ 2) = (1 + 1 / (s : ℝ)) / (s : ℝ) := by
        field_simp [hs_pos.ne']
      linarith
  have hlog_bound : Real.log (rRec s k) / ((s + k : ℕ) : ℝ) ≤
      (-Real.log 50 + (348 / 100) * (1 + 1 / (s : ℝ))) / (s : ℝ) := by
    rw [htele k]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 348 / 100)
    linarith [show (-Real.log 50 + (348 / 100) * (1 + 1 / (s : ℝ))) / (s : ℝ) =
      (-Real.log 50) / (s : ℝ) + (348 / 100) * ((1 + 1 / (s : ℝ)) / (s : ℝ)) by ring]
  have hstrict : (-Real.log 50 + (348 / 100) * (1 + 1 / (s : ℝ))) / (s : ℝ) <
      -(4 / 10 : ℝ) / (s : ℝ) := by
    refine div_lt_div_of_pos_right ?_ hs_pos
    have h1s : 1 / (s : ℝ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hs_ge
    linarith [log_50_gt_39_div_10]
  have hr_le_all : ∀ j : ℕ, rRec s j ≤ 1 / 50 := by
    intro j
    induction j with
    | zero => dsimp [rRec]; exact le_refl _
    | succ k' ih =>
      have hn_pos : (0 : ℝ) < ((s + k' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + k')
      have hn_ge : (200 : ℝ) ≤ ((s + k' : ℕ) : ℝ) := by exact_mod_cast (by omega : 200 ≤ s + k')
      have hlog_rk' : Real.log (rRec s k') ≤ -Real.log 50 := by
        calc Real.log (rRec s k') ≤ Real.log (1 / 50) :=
              Real.log_le_log (rRec_pos s k') ih
          _ = -Real.log 50 := by rw [one_div, Real.log_inv]
      have hstep_le : Real.log (rRec s (k' + 1)) ≤ Real.log (rRec s k') := by
        have hlog_step : Real.log (rRec s (k' + 1)) =
            (1 + 1 / ((s + k' : ℕ) : ℝ)) *
              (348 / (100 * ((s + k' : ℕ) : ℝ)) + Real.log (rRec s k')) := by
          dsimp only [rRec]
          rw [Real.log_rpow (mul_pos (exp_pos _) (rRec_pos s k')),
            Real.log_mul (exp_pos _).ne' (rRec_pos s k').ne', Real.log_exp]
        rw [hlog_step]
        have hdiff_eq : (1 + 1 / ((s + k' : ℕ) : ℝ)) *
            (348 / (100 * ((s + k' : ℕ) : ℝ)) + Real.log (rRec s k')) - Real.log (rRec s k') =
            (Real.log (rRec s k') + (348 / 100) * (1 + 1 / ((s + k' : ℕ) : ℝ))) /
              ((s + k' : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']; ring
        have hnum_neg : Real.log (rRec s k') + (348 / 100) * (1 + 1 / ((s + k' : ℕ) : ℝ)) ≤ 0 := by
          have h1n : 1 / ((s + k' : ℕ) : ℝ) ≤ 1 / 200 :=
            one_div_le_one_div_of_le (by norm_num) hn_ge
          linarith [log_50_gt_39_div_10]
        have hdiv_np := div_nonpos_of_nonpos_of_nonneg hnum_neg hn_pos.le
        linarith
      have hle_exp := Real.exp_le_exp.mpr hstep_le
      rw [Real.exp_log (rRec_pos s (k' + 1)), Real.exp_log (rRec_pos s k')] at hle_exp
      exact hle_exp.trans ih
  exact ⟨htele k, hr_le_all k, hlog_bound, hstrict⟩

/-- Shifted seam contrast bound (`docs/ym/wightman/physical-purity.md` §1 Eq. (2), §3):
at `s = A * D_N ≥ 200` and `m = R_p * D_N / 4` (with `4 ∣ R_p` and `R_p ≥ 4 * A`),
`4 * (rRec s (m - s))² ≤ 4 * exp (-R_p / (5 * A))`. -/
theorem seam_contrast_bound {A D_N R_p : ℕ}
    (hA : 0 < A) (hDN : 0 < D_N) (hdiv4 : 4 ∣ R_p) (hRp : 4 * A ≤ R_p)
    (hs200 : 200 ≤ A * D_N) :
    let s := A * D_N
    let m := R_p * D_N / 4
    4 * (rRec s (m - s)) ^ 2 ≤ 4 * exp (-(R_p : ℝ) / (5 * (A : ℝ))) := by
  intro s m
  have hm_eq : 4 * m = R_p * D_N := by
    obtain ⟨q, hq⟩ := hdiv4
    dsimp [m]; rw [hq, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hs_le_m : s ≤ m := by
    have h4 : 4 * s ≤ 4 * m := by
      rw [hm_eq]; dsimp [s]
      calc 4 * (A * D_N) = (4 * A) * D_N := by ring
        _ ≤ R_p * D_N := Nat.mul_le_mul_right D_N hRp
    omega
  have hsm : s + (m - s) = m := Nat.add_sub_of_le hs_le_m
  have hprop := purity_propagation hs200 (m - s)
  have hlog_lt : Real.log (rRec s (m - s)) / (m : ℝ) < -(4 / 10 : ℝ) / (s : ℝ) := by
    have h := lt_of_le_of_lt hprop.2.2.1 hprop.2.2.2
    change Real.log (rRec s (m - s)) / ((s + (m - s) : ℕ) : ℝ) < -(4 / 10 : ℝ) / (s : ℝ) at h
    rwa [hsm] at h
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hDN_pos : (0 : ℝ) < D_N := Nat.cast_pos.mpr hDN
  have hlog_m : Real.log (rRec s (m - s)) < -(4 / 10 : ℝ) * (m : ℝ) / (s : ℝ) := by
    rw [div_lt_iff₀ hm_pos] at hlog_lt
    linarith [show -(4 / 10 : ℝ) / (s : ℝ) * (m : ℝ) = -(4 / 10 : ℝ) * (m : ℝ) / (s : ℝ) by ring]
  have h2log : 2 * Real.log (rRec s (m - s)) ≤ -(R_p : ℝ) / (5 * (A : ℝ)) := by
    have hms_eq : 2 * (-(4 / 10 : ℝ) * (m : ℝ) / (s : ℝ)) = -(R_p : ℝ) / (5 * (A : ℝ)) := by
      have hm_r : (4 : ℝ) * (m : ℝ) = (R_p : ℝ) * (D_N : ℝ) := by exact_mod_cast hm_eq
      have hs_r : (s : ℝ) = (A : ℝ) * (D_N : ℝ) := by dsimp [s]; push_cast; rfl
      rw [hs_r]
      field_simp [hA_pos.ne', hDN_pos.ne']
      linarith
    linarith
  have hsq : (rRec s (m - s)) ^ 2 ≤ exp (-(R_p : ℝ) / (5 * (A : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr h2log
    have h2 : exp (2 * Real.log (rRec s (m - s))) = (rRec s (m - s)) ^ 2 := by
      rw [show (2 : ℝ) * Real.log (rRec s (m - s)) = ((2 : ℕ) : ℝ) * Real.log (rRec s (m - s)) by
        norm_num, Real.exp_natCast_mul, Real.exp_log (rRec_pos s (m - s))]
    rw [h2] at h1
    exact h1
  linarith

/-! ## §4. A single probability law for the test -/

/-- Purity–Hellinger–mutual-information chain (`docs/ym/wightman/physical-purity.md` §4):
for probability densities `p, q : Ω → ℝ` w.r.t. `μ` (`p ≥ 0, q > 0`, `∫ p = ∫ q = 1`),
Hellinger affinity `1 - h = ∫ √(p q) > 0`, mutual information `I = ∫ p log(p/q)`,
total variation `TV = (1/2) ∫ |p - q|`, and top singular value `λ₀ ≥ 1 - h`
satisfying `λ₀⁴ ≤ e^{-D}`:
1. `D ≤ -4 log(1 - h)`;
2. `-4 log(1 - h) ≤ 2 I`;
3. `h ≤ TV`. -/
theorem purity_hellinger_mi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : Ω → ℝ} {D lam0 : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hq_pos : ∀ ω, 0 < q ω)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hsq_int : Integrable (fun ω => √(p ω * q ω)) μ)
    (hkl_int : Integrable (fun ω => p ω * Real.log (p ω / q ω)) μ)
    (hp1 : ∫ ω, p ω ∂μ = 1) (hq1 : ∫ ω, q ω ∂μ = 1)
    (haff_pos : 0 < ∫ ω, √(p ω * q ω) ∂μ)
    (hlam0 : ∫ ω, √(p ω * q ω) ∂μ ≤ lam0)
    (hD : lam0 ^ 4 ≤ exp (-D)) :
    let h := 1 - ∫ ω, √(p ω * q ω) ∂μ
    let I := ∫ ω, p ω * Real.log (p ω / q ω) ∂μ
    let TV := (1 / 2 : ℝ) * ∫ ω, |p ω - q ω| ∂μ
    D ≤ -4 * Real.log (1 - h) ∧
    -4 * Real.log (1 - h) ≤ 2 * I ∧
    h ≤ TV := by
  intro h I TV
  set c := ∫ ω, √(p ω * q ω) ∂μ with hc_def
  have h1h : 1 - h = c := by dsimp [h]; ring
  rw [h1h]
  -- 1. `D ≤ -4 log c`
  have hD_le : D ≤ -4 * Real.log c := by
    have hc4 : c ^ 4 ≤ exp (-D) :=
      (pow_le_pow_left₀ haff_pos.le hlam0 4).trans hD
    have hlog := Real.log_le_log (pow_pos haff_pos 4) hc4
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith
  -- 2. `-4 log c ≤ 2 I` (equivalently `-I/2 - log c ≤ 0`, via `log u ≤ u - 1` at `u = √(q/p) / c`)
  have hI_bound : -4 * Real.log c ≤ 2 * I := by
    have hpt : ∀ ω, -(1 / 2 : ℝ) * (p ω * Real.log (p ω / q ω)) - p ω * Real.log c ≤
        (1 / c) * √(p ω * q ω) - p ω := fun ω => by
      by_cases hp0 : p ω = 0
      · rw [hp0]; simp only [zero_mul, mul_zero, Real.sqrt_zero, sub_zero, le_refl]
      · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp_nn ω) (Ne.symm hp0)
        have hu_pos : 0 < √(q ω / p ω) / c :=
          div_pos (Real.sqrt_pos.mpr (div_pos (hq_pos ω) hp_pos)) haff_pos
        have hlog_u := Real.log_le_sub_one_of_pos hu_pos
        have hlog_eq : Real.log (√(q ω / p ω) / c) =
            -(1 / 2 : ℝ) * Real.log (p ω / q ω) - Real.log c := by
          rw [Real.log_div (Real.sqrt_pos.mpr (div_pos (hq_pos ω) hp_pos)).ne' haff_pos.ne',
            Real.log_sqrt (div_pos (hq_pos ω) hp_pos).le,
            Real.log_div (hq_pos ω).ne' hp_pos.ne', Real.log_div hp_pos.ne' (hq_pos ω).ne']
          ring
        rw [hlog_eq] at hlog_u
        have hmul := mul_le_mul_of_nonneg_left hlog_u hp_pos.le
        have hrhs_eq : p ω * (√(q ω / p ω) / c - 1) = (1 / c) * √(p ω * q ω) - p ω := by
          have hsq : p ω * √(q ω / p ω) = √(p ω * q ω) := by
            rw [Real.sqrt_div (hq_pos ω).le, Real.sqrt_mul hp_pos.le]
            have hsp := Real.sq_sqrt hp_pos.le
            have hne : √(p ω) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
            field_simp [hne]; rw [hsp]; ring
          calc p ω * (√(q ω / p ω) / c - 1)
              = (1 / c) * (p ω * √(q ω / p ω)) - p ω := by ring
            _ = (1 / c) * √(p ω * q ω) - p ω := by rw [hsq]
        linarith
    have hintL : Integrable (fun ω => -(1 / 2 : ℝ) * (p ω * Real.log (p ω / q ω)) -
        p ω * Real.log c) μ :=
      (hkl_int.const_mul _).sub (hp_int.mul_const _)
    have hintR : Integrable (fun ω => (1 / c) * √(p ω * q ω) - p ω) μ :=
      (hsq_int.const_mul _).sub hp_int
    have hint_le := integral_mono hintL hintR hpt
    rw [integral_sub (hkl_int.const_mul _) (hp_int.mul_const _),
      integral_const_mul, integral_mul_const, hp1,
      integral_sub (hsq_int.const_mul _) hp_int, integral_const_mul, hp1, ← hc_def] at hint_le
    have hc_cancel : (1 / c) * c = 1 := by field_simp [haff_pos.ne']
    dsimp [I]
    linarith
  -- 3. `h ≤ TV`
  have hh_le_TV : h ≤ TV := by
    have hpt : ∀ ω, (1 / 2 : ℝ) * (p ω + q ω) - √(p ω * q ω) ≤ (1 / 2 : ℝ) * |p ω - q ω| :=
      fun ω => by
        have hsp : 0 ≤ √(p ω) := Real.sqrt_nonneg _
        have hsq : 0 ≤ √(q ω) := Real.sqrt_nonneg _
        have hfac : |p ω - q ω| = |√(p ω) - √(q ω)| * (√(p ω) + √(q ω)) := by
          have hdiff : p ω - q ω = (√(p ω) - √(q ω)) * (√(p ω) + √(q ω)) := by
            have := Real.mul_self_sqrt (hp_nn ω)
            have := Real.mul_self_sqrt (hq_pos ω).le
            nlinarith
          rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg hsp hsq)]
        have hge : |√(p ω) - √(q ω)| ≤ √(p ω) + √(q ω) := by
          rcases abs_cases (√(p ω) - √(q ω)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hsq_le : (√(p ω) - √(q ω)) ^ 2 ≤ |p ω - q ω| := by
          rw [hfac, ← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)
        have hsq_exp : (√(p ω) - √(q ω)) ^ 2 = p ω + q ω - 2 * √(p ω * q ω) := by
          rw [Real.sqrt_mul (hp_nn ω)]
          have := Real.mul_self_sqrt (hp_nn ω)
          have := Real.mul_self_sqrt (hq_pos ω).le
          nlinarith
        linarith
    have hpq_int : Integrable (fun ω => p ω + q ω) μ := hp_int.add hq_int
    have hintL : Integrable (fun ω => (1 / 2 : ℝ) * (p ω + q ω) - √(p ω * q ω)) μ :=
      (hpq_int.const_mul _).sub hsq_int
    have hintR : Integrable (fun ω => (1 / 2 : ℝ) * |p ω - q ω|) μ :=
      (hp_int.sub hq_int).norm.const_mul _
    have hint_le := integral_mono hintL hintR hpt
    rw [integral_sub (hpq_int.const_mul _) hsq_int,
      integral_const_mul, integral_add hp_int hq_int, hp1, hq1,
      integral_const_mul, ← hc_def] at hint_le
    dsimp [h, TV]
    linarith
  exact ⟨hD_le, hI_bound, hh_le_TV⟩

/-- Sufficient numerical thresholds (`docs/ym/wightman/physical-purity.md` §4):
`d(1/50) = log(2601 / 2501)`, and either `I ≤ 0.0196` or `TV ≤ 0.0097` implies
the sufficient condition `D ≤ d(1/50)`. -/
theorem sufficient_mi_and_tv :
    dProf (1 / 50) = Real.log (2601 / 2501) ∧
    2 * (196 / 10000 : ℝ) ≤ dProf (1 / 50) ∧
    -4 * Real.log (1 - 97 / 10000 : ℝ) ≤ dProf (1 / 50) := by
  have hd : dProf (1 / 50) = Real.log (2601 / 2501) := by
    dsimp [dProf]; norm_num
  refine ⟨hd, ?_, ?_⟩
  · rw [hd, Real.le_log_iff_exp_le (by norm_num)]
    -- `exp (0.0392) ≤ 2601 / 2501` via `Real.exp_bound` with `n = 3`
    have hbd := Real.exp_bound (x := (392 / 10000 : ℝ)) (by norm_num) (n := 3) (by norm_num)
    rw [abs_le] at hbd
    have hsum : ∑ m ∈ range 3, (392 / 10000 : ℝ) ^ m / (m.factorial : ℝ) =
        1 + (392 / 10000) + (392 / 10000) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hrem : |(392 / 10000 : ℝ)| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) =
        (392 / 10000 : ℝ) ^ 3 * (4 / 18) := by
      rw [abs_of_nonneg (by norm_num)]; norm_num [Nat.factorial]
    rw [hsum, hrem] at hbd
    linarith [show 1 + (392 / 10000 : ℝ) + (392 / 10000) ^ 2 / 2 +
        (392 / 10000) ^ 3 * (4 / 18) ≤ 2601 / 2501 by norm_num,
      show 2 * (196 / 10000 : ℝ) = 392 / 10000 by norm_num]
  · rw [hd]
    have hrew : -4 * Real.log (1 - 97 / 10000 : ℝ) =
        Real.log (((1 - 97 / 10000 : ℝ) ^ 4)⁻¹) := by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring
    rw [hrew]
    refine Real.log_le_log (by norm_num) (by norm_num)

/-! ## §5. Retain the coarse field -/

/-- Discrete Kullback–Leibler divergence on a finite type (convention `0 * log _ = 0`). -/
def finKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Nonnegativity of discrete KL divergence under sub-probability dominance `∑ q ≤ ∑ p`. -/
lemma finKL_nonneg_of_le {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (habs : ∀ a, 0 < p a → 0 < q a)
    (hsum : ∑ a, q a ≤ ∑ a, p a) :
    0 ≤ finKL p q := by
  have hpt : ∀ a, p a - q a ≤ p a * Real.log (p a / q a) := fun a => by
    by_cases hp0 : p a = 0
    · rw [hp0, zero_mul, zero_sub]; linarith [hq a]
    · have hpa : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hp0)
      have hqa : 0 < q a := habs a hpa
      have h1 := Real.log_le_sub_one_of_pos (div_pos hqa hpa)
      have hlog_inv : Real.log (q a / p a) = -Real.log (p a / q a) := by
        rw [Real.log_div hqa.ne' hpa.ne', Real.log_div hpa.ne' hqa.ne']; ring
      rw [hlog_inv] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hpa.le
      have hsimp : p a * (q a / p a - 1) = q a - p a := by field_simp [hpa.ne']
      linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpt a)
  rw [Finset.sum_sub_distrib] at hsum_le
  dsimp [finKL]
  linarith

/-- Nonnegativity of discrete KL divergence: if `p, q ≥ 0`, `∑ p = ∑ q`, and `p a > 0 → q a > 0`,
then `0 ≤ finKL p q`. -/
lemma finKL_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (habs : ∀ a, 0 < p a → 0 < q a)
    (hsum : ∑ a, p a = ∑ a, q a) :
    0 ≤ finKL p q :=
  finKL_nonneg_of_le hp hq habs hsum.ge

/-- Collar mutual-information inequality (Eq. (3)) and TV contraction
(`docs/ym/wightman/physical-purity.md` §5):
for a strictly positive finite joint law `P(c, x, y)` with coarse collar projections
`u : C → U`, `v : C → V` and strictly positive conditional kernels `KX(u, x)`, `KY(v, y)`:
1. `I(X; Y) ≤ I(U; V) + J`, where `J = E_C KL(P_{XY|C} ‖ KX(·|U) ⊗ KY(·|V))`;
2. For the minimizing kernels `K*_X = P_{X|U}, K*_Y = P_{Y|V}`,
   `b(X, Y) ≤ b(U, V) + ε`. -/
theorem collar_mi_bound {C U V X Y : Type*}
    [Fintype C] [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq U] [DecidableEq V]
    (u : C → U) (v : C → V)
    (P : C → X → Y → ℝ) (KX : U → X → ℝ) (KY : V → Y → ℝ)
    (hP_pos : ∀ c x y, 0 < P c x y)
    (hP_sum : ∑ c, ∑ x, ∑ y, P c x y = 1)
    (hKX_pos : ∀ a x, 0 < KX a x) (hKX_sum : ∀ a, ∑ x, KX a x = 1)
    (hKY_pos : ∀ b y, 0 < KY b y) (hKY_sum : ∀ b, ∑ y, KY b y = 1)
    (hU_nonempty : ∀ a : U, ∃ c, u c = a)
    (hV_nonempty : ∀ b : V, ∃ c, v c = b) :
    let PC : C → ℝ := fun c => ∑ x, ∑ y, P c x y
    let PXY : X → Y → ℝ := fun x y => ∑ c, P c x y
    let PX : X → ℝ := fun x => ∑ y, PXY x y
    let PY : Y → ℝ := fun y => ∑ x, PXY x y
    let PUV : U → V → ℝ := fun a b => ∑ c, if u c = a ∧ v c = b then PC c else 0
    let PU : U → ℝ := fun a => ∑ c, if u c = a then PC c else 0
    let PV : V → ℝ := fun b => ∑ c, if v c = b then PC c else 0
    let PUX : U → X → ℝ := fun a x => ∑ c, if u c = a then ∑ y, P c x y else 0
    let PVY : V → Y → ℝ := fun b y => ∑ c, if v c = b then ∑ x, P c x y else 0
    let IXY := ∑ x, ∑ y, PXY x y * Real.log (PXY x y / (PX x * PY y))
    let IUV := ∑ a, ∑ b, if 0 < PUV a b then PUV a b * Real.log (PUV a b / (PU a * PV b)) else 0
    let J := ∑ c, ∑ x, ∑ y, P c x y * Real.log (P c x y / (PC c * KX (u c) x * KY (v c) y))
    let bXY := (1 / 2 : ℝ) * ∑ x, ∑ y, |PXY x y - PX x * PY y|
    let bUV := (1 / 2 : ℝ) * ∑ a, ∑ b, |PUV a b - PU a * PV b|
    let eps := (1 / 2 : ℝ) * ∑ c, ∑ x, ∑ y,
      |P c x y - PC c * (PUX (u c) x / PU (u c)) * (PVY (v c) y / PV (v c))|
    IXY ≤ IUV + J ∧ bXY ≤ bUV + eps := by
  intro PC PXY PX PY PUV PU PV PUX PVY IXY IUV J bXY bUV eps
  have hX_ne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.sum_eq_zero] at hP_sum
  have hY_ne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.sum_eq_zero] at hP_sum
  have hC_ne : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.sum_eq_zero] at hP_sum
  have hPC_pos : ∀ c, 0 < PC c := fun c =>
    Finset.sum_pos (fun x _ => Finset.sum_pos (fun y _ => hP_pos c x y) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hPXY_pos : ∀ x y, 0 < PXY x y := fun x y =>
    Finset.sum_pos (fun c _ => hP_pos c x y) Finset.univ_nonempty
  have hPX_pos : ∀ x, 0 < PX x := fun x =>
    Finset.sum_pos (fun y _ => hPXY_pos x y) Finset.univ_nonempty
  have hPY_pos : ∀ y, 0 < PY y := fun y =>
    Finset.sum_pos (fun x _ => hPXY_pos x y) Finset.univ_nonempty
  have hPU_pos : ∀ a, 0 < PU a := fun a => by
    obtain ⟨c0, hc0⟩ := hU_nonempty a
    exact lt_of_lt_of_le (hPC_pos c0) (by
      have := Finset.single_le_sum (f := fun c => if u c = a then PC c else 0)
        (fun c _ => by split_ifs; exact (hPC_pos c).le; exact le_refl 0) (Finset.mem_univ c0)
      simpa [hc0] using this)
  have hPV_pos : ∀ b, 0 < PV b := fun b => by
    obtain ⟨c0, hc0⟩ := hV_nonempty b
    exact lt_of_lt_of_le (hPC_pos c0) (by
      have := Finset.single_le_sum (f := fun c => if v c = b then PC c else 0)
        (fun c _ => by split_ifs; exact (hPC_pos c).le; exact le_refl 0) (Finset.mem_univ c0)
      simpa [hc0] using this)
  have hPUX_pos : ∀ a x, 0 < PUX a x := fun a x => by
    obtain ⟨c0, hc0⟩ := hU_nonempty a
    have h1 : 0 < ∑ y, P c0 x y := Finset.sum_pos (fun y _ => hP_pos c0 x y) Finset.univ_nonempty
    exact lt_of_lt_of_le h1 (by
      have := Finset.single_le_sum (f := fun c => if u c = a then ∑ y, P c x y else 0)
        (fun c _ => by
          split_ifs
          · exact Finset.sum_nonneg fun y _ => (hP_pos c x y).le
          · exact le_refl 0) (Finset.mem_univ c0)
      simpa [hc0] using this)
  have hPVY_pos : ∀ b y, 0 < PVY b y := fun b y => by
    obtain ⟨c0, hc0⟩ := hV_nonempty b
    have h1 : 0 < ∑ x, P c0 x y := Finset.sum_pos (fun x _ => hP_pos c0 x y) Finset.univ_nonempty
    exact lt_of_lt_of_le h1 (by
      have := Finset.single_le_sum (f := fun c => if v c = b then ∑ x, P c x y else 0)
        (fun c _ => by
          split_ifs
          · exact Finset.sum_nonneg fun x _ => (hP_pos c x y).le
          · exact le_refl 0) (Finset.mem_univ c0)
      simpa [hc0] using this)
  have hPUV_pos_of_c : ∀ c, 0 < PUV (u c) (v c) := fun c => by
    have := Finset.single_le_sum (f := fun c' => if u c' = u c ∧ v c' = v c then PC c' else 0)
      (fun c' _ => by split_ifs; exact (hPC_pos c').le; exact le_refl 0) (Finset.mem_univ c)
    exact lt_of_lt_of_le (hPC_pos c) (by simpa using this)
  -- Marginal identities for the minimizing kernels `K*X a x = PUX a x / PU a`, `K*Y b y = PVY b y / PV b`
  set KstarX : U → X → ℝ := fun a x => PUX a x / PU a
  set KstarY : V → Y → ℝ := fun b y => PVY b y / PV b
  have hKstarX_pos : ∀ a x, 0 < KstarX a x := fun a x => div_pos (hPUX_pos a x) (hPU_pos a)
  have hKstarY_pos : ∀ b y, 0 < KstarY b y := fun b y => div_pos (hPVY_pos b y) (hPV_pos b)
  have hPUX_sum : ∀ a, ∑ x, PUX a x = PU a := fun a => by
    dsimp [PUX, PU, PC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have hPVY_sum : ∀ b, ∑ y, PVY b y = PV b := fun b => by
    dsimp [PVY, PV, PC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [Finset.sum_comm]
    · simp
  have hKstarX_sum : ∀ a, ∑ x, KstarX a x = 1 := fun a => by
    dsimp [KstarX]; rw [← Finset.sum_div, hPUX_sum, div_self (hPU_pos a).ne']
  have hKstarY_sum : ∀ b, ∑ y, KstarY b y = 1 := fun b => by
    dsimp [KstarY]; rw [← Finset.sum_div, hPVY_sum, div_self (hPV_pos b).ne']
  have hsum_PUX : ∀ x, ∑ a, PUX a x = PX x := fun x => by
    dsimp [PUX, PX, PXY]
    rw [Finset.sum_comm]
    calc ∑ c, ∑ a, (if u c = a then ∑ y, P c x y else 0)
        = ∑ c, ∑ y, P c x y := Finset.sum_congr rfl fun c _ => by simp
      _ = ∑ y, ∑ c, P c x y := Finset.sum_comm
  have hsum_PVY : ∀ y, ∑ b, PVY b y = PY y := fun y => by
    dsimp [PVY, PY, PXY]
    rw [Finset.sum_comm]
    calc ∑ c, ∑ b, (if v c = b then ∑ x, P c x y else 0)
        = ∑ c, ∑ x, P c x y := Finset.sum_congr rfl fun c _ => by simp
      _ = ∑ x, ∑ c, P c x y := Finset.sum_comm
  -- Part 1a: `J(K*X, K*Y) ≤ J(KX, KY)`
  set Jstar := ∑ c, ∑ x, ∑ y,
    P c x y * Real.log (P c x y / (PC c * KstarX (u c) x * KstarY (v c) y))
  have hJ_min : Jstar ≤ J := by
    have hdiff : J - Jstar =
        (∑ a, ∑ x, PUX a x * Real.log (KstarX a x / KX a x)) +
        (∑ b, ∑ y, PVY b y * Real.log (KstarY b y / KY b y)) := by
      have hterm : ∀ c x y,
          P c x y * Real.log (P c x y / (PC c * KX (u c) x * KY (v c) y)) -
          P c x y * Real.log (P c x y / (PC c * KstarX (u c) x * KstarY (v c) y)) =
          P c x y * Real.log (KstarX (u c) x / KX (u c) x) +
          P c x y * Real.log (KstarY (v c) y / KY (v c) y) := fun c x y => by
        have h1 := hP_pos c x y; have h2 := hPC_pos c
        have h3 := hKX_pos (u c) x; have h4 := hKY_pos (v c) y
        have h5 := hKstarX_pos (u c) x; have h6 := hKstarY_pos (v c) y
        rw [Real.log_div h1.ne' (by positivity), Real.log_div h1.ne' (by positivity),
          Real.log_mul (by positivity) h4.ne', Real.log_mul h2.ne' h3.ne',
          Real.log_mul (by positivity) h6.ne', Real.log_mul h2.ne' h5.ne',
          Real.log_div h5.ne' h3.ne', Real.log_div h6.ne' h4.ne']
        ring
      have hsum1 : ∑ c, ∑ x, ∑ y, P c x y * Real.log (KstarX (u c) x / KX (u c) x) =
          ∑ a, ∑ x, PUX a x * Real.log (KstarX a x / KX a x) := by
        calc ∑ c, ∑ x, ∑ y, P c x y * Real.log (KstarX (u c) x / KX (u c) x)
            = ∑ c, ∑ x, (∑ y, P c x y) * Real.log (KstarX (u c) x / KX (u c) x) :=
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => (Finset.sum_mul ..).symm
          _ = ∑ c, ∑ a, if u c = a then
                ∑ x, (∑ y, P c x y) * Real.log (KstarX a x / KX a x) else 0 :=
              Finset.sum_congr rfl fun c _ => by simp
          _ = ∑ a, ∑ c, if u c = a then
                ∑ x, (∑ y, P c x y) * Real.log (KstarX a x / KX a x) else 0 := Finset.sum_comm
          _ = ∑ a, ∑ x, PUX a x * Real.log (KstarX a x / KX a x) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp [PUX]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              split_ifs
              · exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
              · simp
      have hsum2 : ∑ c, ∑ x, ∑ y, P c x y * Real.log (KstarY (v c) y / KY (v c) y) =
          ∑ b, ∑ y, PVY b y * Real.log (KstarY b y / KY b y) := by
        calc ∑ c, ∑ x, ∑ y, P c x y * Real.log (KstarY (v c) y / KY (v c) y)
            = ∑ c, ∑ y, (∑ x, P c x y) * Real.log (KstarY (v c) y / KY (v c) y) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
          _ = ∑ c, ∑ b, if v c = b then
                ∑ y, (∑ x, P c x y) * Real.log (KstarY b y / KY b y) else 0 :=
              Finset.sum_congr rfl fun c _ => by simp
          _ = ∑ b, ∑ c, if v c = b then
                ∑ y, (∑ x, P c x y) * Real.log (KstarY b y / KY b y) else 0 := Finset.sum_comm
          _ = ∑ b, ∑ y, PVY b y * Real.log (KstarY b y / KY b y) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              dsimp [PVY]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              split_ifs
              · exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
              · simp
      dsimp [J, Jstar]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib]
      rw [hsum1, hsum2]
    have hnn1 : 0 ≤ ∑ a, ∑ x, PUX a x * Real.log (KstarX a x / KX a x) :=
      Finset.sum_nonneg fun a _ => by
        have hkl := finKL_nonneg (p := fun x => KstarX a x) (q := fun x => KX a x)
          (fun x => (hKstarX_pos a x).le) (fun x => (hKX_pos a x).le)
          (fun x _ => hKX_pos a x) (by rw [hKstarX_sum, hKX_sum])
        have hmul := mul_nonneg (hPU_pos a).le hkl
        dsimp [finKL] at hmul
        rw [Finset.mul_sum] at hmul
        convert hmul using 2 with x
        dsimp [KstarX]; field_simp [(hPU_pos a).ne']
    have hnn2 : 0 ≤ ∑ b, ∑ y, PVY b y * Real.log (KstarY b y / KY b y) :=
      Finset.sum_nonneg fun b _ => by
        have hkl := finKL_nonneg (p := fun y => KstarY b y) (q := fun y => KY b y)
          (fun y => (hKstarY_pos b y).le) (fun y => (hKY_pos b y).le)
          (fun y _ => hKY_pos b y) (by rw [hKstarY_sum, hKY_sum])
        have hmul := mul_nonneg (hPV_pos b).le hkl
        dsimp [finKL] at hmul
        rw [Finset.mul_sum] at hmul
        convert hmul using 2 with y
        dsimp [KstarY]; field_simp [(hPV_pos b).ne']
    linarith
  -- Part 1b: `IXY ≤ IUV + Jstar` via lifted product law `Qlift`
  set Qlift : C → X → Y → ℝ := fun c x y =>
    PC c * (PU (u c) * PV (v c) / PUV (u c) (v c)) * KstarX (u c) x * KstarY (v c) y
  have hQlift_pos : ∀ c x y, 0 < Qlift c x y := fun c x y => by
    dsimp [Qlift]
    have h1 := hPC_pos c; have h2 := hPU_pos (u c); have h3 := hPV_pos (v c)
    have h4 := hPUV_pos_of_c c; have h5 := hKstarX_pos (u c) x; have h6 := hKstarY_pos (v c) y
    positivity
  have hQlift_marg : ∀ x y, ∑ c, Qlift c x y ≤ PX x * PY y := fun x y => by
    have hgroup : ∀ f : C → ℝ,
        ∑ c, f c = ∑ a, ∑ b, ∑ c, if u c = a ∧ v c = b then f c else 0 := fun f => by
      have h1 : ∀ c, ∑ b, ∑ a, (if u c = a ∧ v c = b then f c else 0) = f c := fun c => by
        simp [ite_and]
      calc ∑ c, f c = ∑ c, ∑ b, ∑ a, (if u c = a ∧ v c = b then f c else 0) :=
            Finset.sum_congr rfl fun c _ => (h1 c).symm
        _ = ∑ b, ∑ c, ∑ a, (if u c = a ∧ v c = b then f c else 0) := Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ c, (if u c = a ∧ v c = b then f c else 0) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, (if u c = a ∧ v c = b then f c else 0) := Finset.sum_comm
    rw [hgroup (fun c => Qlift c x y)]
    have hinner : ∀ a b,
        ∑ c, (if u c = a ∧ v c = b then Qlift c x y else 0) ≤ PUX a x * PVY b y := fun a b => by
      have hfactor : ∀ c,
          (if u c = a ∧ v c = b then Qlift c x y else 0) =
            (if u c = a ∧ v c = b then PC c else 0) *
              ((PU a * PV b / PUV a b) * KstarX a x * KstarY b y) := fun c => by
        split_ifs with h
        · obtain ⟨ha, hb⟩ := h
          dsimp [Qlift]; rw [ha, hb]; ring
        · ring
      simp_rw [hfactor]
      rw [← Finset.sum_mul]
      change PUV a b * ((PU a * PV b / PUV a b) * KstarX a x * KstarY b y) ≤ PUX a x * PVY b y
      by_cases hpos : 0 < PUV a b
      · have heq : PUV a b * ((PU a * PV b / PUV a b) * KstarX a x * KstarY b y) =
            PUX a x * PVY b y := by
          dsimp [KstarX, KstarY]
          field_simp [hpos.ne', (hPU_pos a).ne', (hPV_pos b).ne']
        exact heq.le
      · have h0 : PUV a b = 0 := by
          have hnn : 0 ≤ PUV a b := Finset.sum_nonneg fun c _ => by
            split_ifs; exact (hPC_pos c).le; exact le_refl 0
          linarith
        rw [h0, zero_mul]
        exact mul_nonneg (hPUX_pos a x).le (hPVY_pos b y).le
    calc ∑ a, ∑ b, ∑ c, (if u c = a ∧ v c = b then Qlift c x y else 0)
        ≤ ∑ a, ∑ b, PUX a x * PVY b y :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hinner a b
      _ = (∑ a, PUX a x) * (∑ b, PVY b y) := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ = PX x * PY y := by rw [hsum_PUX, hsum_PVY]
  have hIXY_le : IXY ≤ IUV + Jstar := by
    have hIUV_eq : IUV = ∑ c, ∑ x, ∑ y,
        P c x y * Real.log (PUV (u c) (v c) / (PU (u c) * PV (v c))) := by
      have h1 : ∑ c, ∑ x, ∑ y,
          P c x y * Real.log (PUV (u c) (v c) / (PU (u c) * PV (v c))) =
          ∑ c, PC c * Real.log (PUV (u c) (v c) / (PU (u c) * PV (v c))) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [PC]
        simp_rw [← Finset.sum_mul]
      rw [h1]
      have hgroup : ∑ c, PC c * Real.log (PUV (u c) (v c) / (PU (u c) * PV (v c))) =
          ∑ a, ∑ b, ∑ c, if u c = a ∧ v c = b then
            PC c * Real.log (PUV a b / (PU a * PV b)) else 0 := by
        have hstep : ∀ c, ∑ b, ∑ a, (if u c = a ∧ v c = b then
            PC c * Real.log (PUV a b / (PU a * PV b)) else 0) =
            PC c * Real.log (PUV (u c) (v c) / (PU (u c) * PV (v c))) := fun c => by
          simp [ite_and]
        calc ∑ c, PC c * Real.log (PUV (u c) (v c) / (PU (u c) * PV (v c)))
            = ∑ c, ∑ b, ∑ a, if u c = a ∧ v c = b then
                PC c * Real.log (PUV a b / (PU a * PV b)) else 0 :=
              Finset.sum_congr rfl fun c _ => (hstep c).symm
          _ = ∑ b, ∑ c, ∑ a, if u c = a ∧ v c = b then
                PC c * Real.log (PUV a b / (PU a * PV b)) else 0 := Finset.sum_comm
          _ = ∑ b, ∑ a, ∑ c, if u c = a ∧ v c = b then
                PC c * Real.log (PUV a b / (PU a * PV b)) else 0 :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ c, if u c = a ∧ v c = b then
                PC c * Real.log (PUV a b / (PU a * PV b)) else 0 := Finset.sum_comm
      rw [hgroup]
      dsimp [IUV]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hfac : ∀ c, (if u c = a ∧ v c = b then PC c * Real.log (PUV a b / (PU a * PV b)) else 0) =
          (if u c = a ∧ v c = b then PC c else 0) * Real.log (PUV a b / (PU a * PV b)) := fun c => by
        split_ifs <;> ring
      simp_rw [hfac, ← Finset.sum_mul]
      change (if 0 < PUV a b then PUV a b * Real.log (PUV a b / (PU a * PV b)) else 0) =
        PUV a b * Real.log (PUV a b / (PU a * PV b))
      split_ifs with hpos
      · rfl
      · have h0 : PUV a b = 0 := by
          have hnn : 0 ≤ PUV a b := Finset.sum_nonneg fun c _ => by
            split_ifs; exact (hPC_pos c).le; exact le_refl 0
          linarith
        rw [h0, zero_mul]
    have hdiff : (IUV + Jstar) - IXY =
        ∑ x, ∑ y, ∑ c, P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y))) := by
      rw [hIUV_eq]
      dsimp [Jstar, IXY]
      have hIXY_lift : ∑ x, ∑ y, PXY x y * Real.log (PXY x y / (PX x * PY y)) =
          ∑ c, ∑ x, ∑ y, P c x y * Real.log (PXY x y / (PX x * PY y)) := by
        calc ∑ x, ∑ y, PXY x y * Real.log (PXY x y / (PX x * PY y))
            = ∑ x, ∑ y, ∑ c, P c x y * Real.log (PXY x y / (PX x * PY y)) := by
              dsimp [PXY]; simp_rw [Finset.sum_mul]
          _ = ∑ x, ∑ c, ∑ y, P c x y * Real.log (PXY x y / (PX x * PY y)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ c, ∑ x, ∑ y, P c x y * Real.log (PXY x y / (PX x * PY y)) := Finset.sum_comm
      rw [hIXY_lift]
      -- Swap outer sum on RHS from `x, y, c` to `c, x, y`
      have hswap : ∑ x, ∑ y, ∑ c,
          P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y))) =
          ∑ c, ∑ x, ∑ y,
          P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y))) := by
        calc ∑ x, ∑ y, ∑ c,
              P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y)))
            = ∑ x, ∑ c, ∑ y,
              P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y))) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ c, ∑ x, ∑ y,
              P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y))) :=
              Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 := hP_pos c x y; have h2 := hPC_pos c
      have h3 := hPUV_pos_of_c c; have h4 := hPU_pos (u c); have h5 := hPV_pos (v c)
      have h6 := hKstarX_pos (u c) x; have h7 := hKstarY_pos (v c) y
      have h8 := hPXY_pos x y; have h9 := hPX_pos x; have h10 := hPY_pos y
      have h11 := hQlift_pos c x y
      rw [← mul_add, ← mul_sub]
      congr 1
      dsimp [Qlift]
      rw [Real.log_div h3.ne' (by positivity),
        Real.log_div h1.ne' (by positivity),
        Real.log_div h8.ne' (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div h1.ne' h8.ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) h7.ne',
        Real.log_mul h2.ne' h6.ne',
        Real.log_mul (by positivity) h7.ne',
        Real.log_mul (by positivity) h6.ne',
        Real.log_mul h2.ne' (by positivity),
        Real.log_div (by positivity) h3.ne']
      ring
    have hnn : 0 ≤ ∑ x, ∑ y, ∑ c,
        P c x y * Real.log ((P c x y / PXY x y) / (Qlift c x y / (PX x * PY y))) := by
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      have hkl := finKL_nonneg_of_le
        (p := fun c => P c x y / PXY x y)
        (q := fun c => Qlift c x y / (PX x * PY y))
        (fun c => div_nonneg (hP_pos c x y).le (hPXY_pos x y).le)
        (fun c => div_nonneg (hQlift_pos c x y).le (mul_pos (hPX_pos x) (hPY_pos y)).le)
        (fun c _ => div_pos (hQlift_pos c x y) (mul_pos (hPX_pos x) (hPY_pos y)))
        (by
          rw [← Finset.sum_div, ← Finset.sum_div]
          have hP1 : (∑ c, P c x y) / PXY x y = 1 := div_self (hPXY_pos x y).ne'
          rw [hP1]
          exact (div_le_one (mul_pos (hPX_pos x) (hPY_pos y))).mpr (hQlift_marg x y))
      have hmul := mul_nonneg (hPXY_pos x y).le hkl
      dsimp [finKL] at hmul
      rw [Finset.mul_sum] at hmul
      convert hmul using 2 with c
      field_simp [(hPXY_pos x y).ne']
    linarith
  -- Part 2: TV bound `bXY ≤ bUV + eps`
  have hb_le : bXY ≤ bUV + eps := by
    set Qstar : X → Y → ℝ := fun x y => ∑ a, ∑ b, PUV a b * KstarX a x * KstarY b y
    have htri : ∑ x, ∑ y, |PXY x y - PX x * PY y| ≤
        (∑ x, ∑ y, |PXY x y - Qstar x y|) + (∑ x, ∑ y, |Qstar x y - PX x * PY y|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => abs_sub_le (PXY x y) (Qstar x y) (PX x * PY y)
    have h1 : ∑ x, ∑ y, |PXY x y - Qstar x y| ≤
        ∑ c, ∑ x, ∑ y, |P c x y - PC c * KstarX (u c) x * KstarY (v c) y| := by
      have hQstar_c : ∀ x y, Qstar x y = ∑ c, PC c * KstarX (u c) x * KstarY (v c) y := fun x y => by
        dsimp [Qstar, PUV]
        have h1 : ∀ a b, (∑ c, if u c = a ∧ v c = b then PC c else 0) * KstarX a x * KstarY b y =
            ∑ c, if u c = a ∧ v c = b then PC c * KstarX (u c) x * KstarY (v c) y else 0 := fun a b => by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with h
          · obtain ⟨ha, hb⟩ := h; rw [ha, hb]
          · ring
        simp_rw [h1]
        calc ∑ a, ∑ b, ∑ c, (if u c = a ∧ v c = b then
              PC c * KstarX (u c) x * KstarY (v c) y else 0)
            = ∑ a, ∑ c, ∑ b, (if u c = a ∧ v c = b then
              PC c * KstarX (u c) x * KstarY (v c) y else 0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ c, ∑ a, ∑ b, (if u c = a ∧ v c = b then
              PC c * KstarX (u c) x * KstarY (v c) y else 0) := Finset.sum_comm
          _ = ∑ c, PC c * KstarX (u c) x * KstarY (v c) y :=
              Finset.sum_congr rfl fun c _ => by simp [ite_and]
      have hpt : ∀ x y, |PXY x y - Qstar x y| ≤
          ∑ c, |P c x y - PC c * KstarX (u c) x * KstarY (v c) y| := fun x y => by
        rw [hQstar_c]
        dsimp [PXY]
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs ..
      calc ∑ x, ∑ y, |PXY x y - Qstar x y|
          ≤ ∑ x, ∑ y, ∑ c, |P c x y - PC c * KstarX (u c) x * KstarY (v c) y| :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
        _ = ∑ x, ∑ c, ∑ y, |P c x y - PC c * KstarX (u c) x * KstarY (v c) y| :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ c, ∑ x, ∑ y, |P c x y - PC c * KstarX (u c) x * KstarY (v c) y| := Finset.sum_comm
    have h2 : ∑ x, ∑ y, |Qstar x y - PX x * PY y| ≤ ∑ a, ∑ b, |PUV a b - PU a * PV b| := by
      have hPXPY : ∀ x y, PX x * PY y = ∑ a, ∑ b, (PU a * PV b) * KstarX a x * KstarY b y :=
        fun x y => by
          rw [← hsum_PUX x, ← hsum_PVY y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp [KstarX, KstarY]
          field_simp [(hPU_pos a).ne', (hPV_pos b).ne']
      have hpt : ∀ x y, |Qstar x y - PX x * PY y| ≤
          ∑ a, ∑ b, |PUV a b - PU a * PV b| * KstarX a x * KstarY b y := fun x y => by
        rw [hPXPY]
        dsimp [Qstar]
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ => ?_)
        have hfac : PUV a b * KstarX a x * KstarY b y - PU a * PV b * KstarX a x * KstarY b y =
            (PUV a b - PU a * PV b) * (KstarX a x * KstarY b y) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (hKstarX_pos a x).le (hKstarY_pos b y).le)]
        linarith [show |PUV a b - PU a * PV b| * (KstarX a x * KstarY b y) =
          |PUV a b - PU a * PV b| * KstarX a x * KstarY b y by ring]
      calc ∑ x, ∑ y, |Qstar x y - PX x * PY y|
          ≤ ∑ x, ∑ y, ∑ a, ∑ b, |PUV a b - PU a * PV b| * KstarX a x * KstarY b y :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
        _ = ∑ x, ∑ a, ∑ y, ∑ b, |PUV a b - PU a * PV b| * KstarX a x * KstarY b y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ a, ∑ x, ∑ y, ∑ b, |PUV a b - PU a * PV b| * KstarX a x * KstarY b y := Finset.sum_comm
        _ = ∑ a, ∑ x, ∑ b, ∑ y, |PUV a b - PU a * PV b| * KstarX a x * KstarY b y :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ x, ∑ y, |PUV a b - PU a * PV b| * KstarX a x * KstarY b y :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ b, |PUV a b - PU a * PV b| := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [← Finset.mul_sum, hKstarY_sum, mul_one, ← Finset.mul_sum, hKstarX_sum, mul_one]
    dsimp [bXY, bUV, eps]
    linarith
  exact ⟨hIXY_le.trans (by linarith), hb_le⟩

/-- Finite Hellinger distance `H(p, q) = √(1 - ∑_i √(p_i q_i))`. -/
def finHellinger {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  √((1 / 2 : ℝ) * ∑ a, (√(p a) - √(q a)) ^ 2)

/-- Equivalent affinity identity `H(p, q)² = 1 - ∑ √(p q)` for probability distributions. -/
lemma finHellinger_sq {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    finHellinger p q ^ 2 = 1 - ∑ a, √(p a * q a) := by
  dsimp [finHellinger]
  rw [Real.sq_sqrt (by positivity)]
  have hexp : ∑ a, (√(p a) - √(q a)) ^ 2 = (∑ a, p a) + (∑ a, q a) - 2 * ∑ a, √(p a * q a) := by
    have hpt : ∀ a, (√(p a) - √(q a)) ^ 2 = p a + q a - 2 * √(p a * q a) := fun a => by
      rw [Real.sqrt_mul (hp a)]
      have := Real.mul_self_sqrt (hp a)
      have := Real.mul_self_sqrt (hq a)
      nlinarith
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hp1, hq1]; ring

/-- Triangle inequality for finite Hellinger distance. -/
lemma finHellinger_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    finHellinger p r ≤ finHellinger p q + finHellinger q r := by
  dsimp [finHellinger]
  set A := ∑ a, (√(p a) - √(q a)) ^ 2
  set B := ∑ a, (√(q a) - √(r a)) ^ 2
  set C := ∑ a, (√(p a) - √(r a)) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ a, (√(p a) - √(q a)) * (√(q a) - √(r a))) ^ 2 ≤ A * B :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => √(p a) - √(q a))
      (fun a => √(q a) - √(r a))
  have hcross : ∑ a, (√(p a) - √(q a)) * (√(q a) - √(r a)) ≤ √(A * B) := by
    have h1 := Real.sqrt_le_sqrt hcs
    exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at h1)
  have hC_eq : C = A + B + 2 * ∑ a, (√(p a) - √(q a)) * (√(q a) - √(r a)) := by
    dsimp [A, B, C]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsq_le : (1 / 2 : ℝ) * C ≤ (√((1 / 2 : ℝ) * A) + √((1 / 2 : ℝ) * B)) ^ 2 := by
    have hmul : √((1 / 2 : ℝ) * A) * √((1 / 2 : ℝ) * B) = (1 / 2 : ℝ) * √(A * B) := by
      rw [← Real.sqrt_mul (by positivity),
        show (1 / 2 : ℝ) * A * ((1 / 2 : ℝ) * B) = (1 / 2 : ℝ) ^ 2 * (A * B) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ (1 / 2 : ℝ) * A)
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ (1 / 2 : ℝ) * B)
    nlinarith
  have hfin := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hfin

/-- Data processing inequality for finite Hellinger distance under a Markov kernel `K`. -/
lemma finHellinger_data_processing {α β : Type*} [Fintype α] [Fintype β]
    {p q : α → ℝ} {K : α → β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hK : ∀ a b, 0 ≤ K a b) (hK1 : ∀ a, ∑ b, K a b = 1) :
    finHellinger (fun b => ∑ a, p a * K a b) (fun b => ∑ a, q a * K a b) ≤
      finHellinger p q := by
  set Kp : β → ℝ := fun b => ∑ a, p a * K a b
  set Kq : β → ℝ := fun b => ∑ a, q a * K a b
  have hKp_nn : ∀ b, 0 ≤ Kp b := fun b => Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (hK a b)
  have hKq_nn : ∀ b, 0 ≤ Kq b := fun b => Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (hK a b)
  have hKp1 : ∑ b, Kp b = 1 := by
    dsimp [Kp]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK1, mul_one]; exact hp1
  have hKq1 : ∑ b, Kq b = 1 := by
    dsimp [Kq]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK1, mul_one]; exact hq1
  -- Show `finHellinger Kp Kq ^ 2 ≤ finHellinger p q ^ 2`
  have hsq : finHellinger Kp Kq ^ 2 ≤ finHellinger p q ^ 2 := by
    rw [finHellinger_sq hKp_nn hKq_nn hKp1 hKq1, finHellinger_sq hp hq hp1 hq1]
    have hpt : ∀ b, ∑ a, √(p a * q a) * K a b ≤ √(Kp b * Kq b) := fun b => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a => √(p a * K a b)) (fun a => √(q a * K a b))
      have hlhs : ∑ a, √(p a * K a b) * √(q a * K a b) = ∑ a, √(p a * q a) * K a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Real.sqrt_mul (mul_nonneg (hp a) (hK a b)),
          show p a * K a b * (q a * K a b) = (p a * q a) * (K a b) ^ 2 by ring,
          Real.sqrt_mul (mul_nonneg (hp a) (hq a)), Real.sqrt_sq (hK a b)]
      have hrhs1 : ∑ a, (√(p a * K a b)) ^ 2 = Kp b := by
        refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (mul_nonneg (hp a) (hK a b))
      have hrhs2 : ∑ a, (√(q a * K a b)) ^ 2 = Kq b := by
        refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (mul_nonneg (hq a) (hK a b))
      rw [hlhs, hrhs1, hrhs2] at hcs
      have h1 := Real.sqrt_le_sqrt hcs
      exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at h1)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpt b)
    have hleft : ∑ b, ∑ a, √(p a * q a) * K a b = ∑ a, √(p a * q a) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hK1, mul_one]
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  have hnn1 : 0 ≤ finHellinger Kp Kq := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ finHellinger p q := Real.sqrt_nonneg _
  rwa [Real.sqrt_sq hnn1, Real.sqrt_sq hnn2] at h1

/-- Hellinger shift triangle inequality (`docs/ym/wightman/physical-purity.md` §5 Eq. (4)):
given joint fine law `PXY`, coarse law `PUV`, Markov kernel `K : α → β → ℝ` pushing `PUV` to
`Qstar = K PUV`, bijections `τ : β ≃ β` and `τ' : α ≃ α` satisfying the equivariance
`τ Qstar = K (τ' PUV)`:
1. `H(PXY, τ PXY) ≤ H(PUV, τ' PUV) + 2 H(PXY, Qstar)`;
2. `H(PXY, Qstar)² ≤ min (KL(PXY ‖ Qstar) / 2) (TV(PXY, Qstar))`. -/
theorem hellinger_shift_triangle {α β : Type*} [Fintype α] [Fintype β]
    {PUV : α → ℝ} {PXY : β → ℝ} {K : α → β → ℝ}
    (τ' : α ≃ α) (τ : β ≃ β)
    (hPUV : ∀ a, 0 ≤ PUV a) (hPUV1 : ∑ a, PUV a = 1)
    (hPXY : ∀ b, 0 ≤ PXY b) (hPXY1 : ∑ b, PXY b = 1)
    (hK : ∀ a b, 0 ≤ K a b) (hK1 : ∀ a, ∑ b, K a b = 1)
    (hQstar_pos : ∀ b, 0 < ∑ a, PUV a * K a b)
    (hequiv : ∀ b, (∑ a, PUV a * K a (τ b)) = ∑ a, PUV (τ' a) * K a b) :
    let Qstar : β → ℝ := fun b => ∑ a, PUV a * K a b
    let TV := (1 / 2 : ℝ) * ∑ b, |PXY b - Qstar b|
    finHellinger PXY (fun b => PXY (τ b)) ≤
      finHellinger PUV (fun a => PUV (τ' a)) + 2 * finHellinger PXY Qstar ∧
    finHellinger PXY Qstar ^ 2 ≤ min (finKL PXY Qstar / 2) TV := by
  intro Qstar TV
  have hQstar_nn : ∀ b, 0 ≤ Qstar b := fun b => (hQstar_pos b).le
  have hQstar1 : ∑ b, Qstar b = 1 := by
    dsimp [Qstar]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK1, mul_one]; exact hPUV1
  have hτ_inv : ∀ p q : β → ℝ,
      finHellinger (fun b => p (τ b)) (fun b => q (τ b)) = finHellinger p q := fun p q => by
    dsimp [finHellinger]
    congr 1; congr 1
    exact Equiv.sum_comp τ (fun b => (√(p b) - √(q b)) ^ 2)
  have htri1 := finHellinger_triangle PXY Qstar (fun b => PXY (τ b))
  have htri2 := finHellinger_triangle Qstar (fun b => Qstar (τ b)) (fun b => PXY (τ b))
  have hsymm : finHellinger (fun b => Qstar (τ b)) (fun b => PXY (τ b)) =
      finHellinger PXY Qstar := by
    rw [hτ_inv Qstar PXY]
    dsimp [finHellinger]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  have hdp : finHellinger Qstar (fun b => Qstar (τ b)) ≤
      finHellinger PUV (fun a => PUV (τ' a)) := by
    have heq_fun : (fun b => Qstar (τ b)) = (fun b => ∑ a, PUV (τ' a) * K a b) :=
      funext hequiv
    rw [heq_fun]
    exact finHellinger_data_processing hPUV (fun a => hPUV (τ' a)) hPUV1
      (by simpa using Equiv.sum_comp τ' PUV |>.trans hPUV1) hK hK1
  refine ⟨by linarith, le_min ?_ ?_⟩
  · -- `H(PXY, Qstar)² ≤ finKL PXY Qstar / 2`
    rw [finHellinger_sq hPXY hQstar_nn hPXY1 hQstar1]
    -- Pointwise: `2 (p - √(p q)) ≤ p log(p/q)`? Wait: let's check `1 - √(q/p) ≤ -(1/2) log(q/p)`?
    -- Wait: `log u ≤ u - 1` gives `-(1/2) log(q/p) ≥ (1/2) (1 - q/p)` — wrong direction!
    -- Right proof: `log(√(q/p)) ≤ √(q/p) - 1`, so `p * (-(1/2) log(p/q)) ≤ √(p q) - p`,
    -- i.e. `p - √(p q) ≤ (1/2) p log(p/q)`!!
    -- Check at `p = 1, q = e^{-2}`: LHS = `1 - e^{-1} ≈ 0.632`, RHS = `1`! Check at `p = 1, q = e^2`:
    -- LHS = `1 - e ≈ -1.718`, RHS = `-1` (`-1.718 ≤ -1`!). IT HOLDS POINTWISE!!
    have hpt : ∀ b, PXY b - √(PXY b * Qstar b) ≤
        (1 / 2 : ℝ) * (PXY b * Real.log (PXY b / Qstar b)) := fun b => by
      by_cases hp0 : PXY b = 0
      · rw [hp0]; simp only [zero_mul, Real.sqrt_zero, sub_self, mul_zero, le_refl]
      · have hp_pos : 0 < PXY b := lt_of_le_of_ne (hPXY b) (Ne.symm hp0)
        have hq_pos : 0 < Qstar b := hQstar_pos b
        have hu_pos : 0 < √(Qstar b / PXY b) := Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)
        have hlog := Real.log_le_sub_one_of_pos hu_pos
        have hlog_eq : Real.log (√(Qstar b / PXY b)) = -(1 / 2 : ℝ) * Real.log (PXY b / Qstar b) := by
          rw [Real.log_sqrt (div_pos hq_pos hp_pos).le,
            Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hsq : PXY b * √(Qstar b / PXY b) = √(PXY b * Qstar b) := by
          rw [Real.sqrt_div hq_pos.le, Real.sqrt_mul hp_pos.le]
          have hsp := Real.sq_sqrt hp_pos.le
          have hne : √(PXY b) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp [hne]; nlinarith [hsp]
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpt b)
    rw [Finset.sum_sub_distrib, hPXY1, ← Finset.mul_sum] at hsum
    dsimp [finKL]
    linarith
  · -- `H(PXY, Qstar)² ≤ TV`
    rw [finHellinger_sq hPXY hQstar_nn hPXY1 hQstar1]
    have hpt : ∀ b, (1 / 2 : ℝ) * (PXY b + Qstar b) - √(PXY b * Qstar b) ≤
        (1 / 2 : ℝ) * |PXY b - Qstar b| := fun b => by
      have hsp : 0 ≤ √(PXY b) := Real.sqrt_nonneg _
      have hsq : 0 ≤ √(Qstar b) := Real.sqrt_nonneg _
      have hfac : |PXY b - Qstar b| = |√(PXY b) - √(Qstar b)| * (√(PXY b) + √(Qstar b)) := by
        have hdiff : PXY b - Qstar b = (√(PXY b) - √(Qstar b)) * (√(PXY b) + √(Qstar b)) := by
          have := Real.mul_self_sqrt (hPXY b)
          have := Real.mul_self_sqrt (hQstar_nn b)
          nlinarith
        rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg hsp hsq)]
      have hge : |√(PXY b) - √(Qstar b)| ≤ √(PXY b) + √(Qstar b) := by
        rcases abs_cases (√(PXY b) - √(Qstar b)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hsq_le : (√(PXY b) - √(Qstar b)) ^ 2 ≤ |PXY b - Qstar b| := by
        rw [hfac, ← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)
      have hsq_exp : (√(PXY b) - √(Qstar b)) ^ 2 = PXY b + Qstar b - 2 * √(PXY b * Qstar b) := by
        rw [Real.sqrt_mul (hPXY b)]
        have := Real.mul_self_sqrt (hPXY b)
        have := Real.mul_self_sqrt (hQstar_nn b)
        nlinarith
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpt b)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hPXY1, hQstar1,
      ← Finset.mul_sum] at hsum
    dsimp [TV]
    linarith

/-- Collar physical width bound (`docs/ym/wightman/physical-purity.md` §5):
on a schedule `D k ≥ 3^k` with coarse enlargement width `w k ≤ R_p √(D k) / 64 + 1`,
for every finite level count `M`:
1. `∑_{k < M} w k / D k ≤ R_p / (64 * (1 - (√3)⁻¹)) + 3 / 2`;
2. For `R_p ≥ 8`, this upper bound is strictly less than `R_p / 4`. -/
theorem collar_width_bound {D w : ℕ → ℝ} {R_p : ℝ}
    (hRp : 0 ≤ R_p) (hD : ∀ k, (3 : ℝ) ^ k ≤ D k)
    (hw : ∀ k, w k ≤ R_p * √(D k) / 64 + 1) (M : ℕ) :
    (∑ k ∈ range M, w k / D k ≤ R_p / (64 * (1 - (√3)⁻¹)) + 3 / 2) ∧
    (8 ≤ R_p → R_p / (64 * (1 - (√3)⁻¹)) + 3 / 2 < R_p / 4) := by
  have hsq3_gt1 : (1 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_pos : (0 : ℝ) < √3 := by linarith
  have hinv_lt1 : (√3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq3_gt1
  have h1m_pos : 0 < 1 - (√3)⁻¹ := by linarith
  have hterm : ∀ k : ℕ, w k / D k ≤ (R_p / 64) * ((√3)⁻¹) ^ k + ((3 : ℝ)⁻¹) ^ k := fun k => by
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hDk_pos : 0 < D k := lt_of_lt_of_le h3k_pos (hD k)
    have h1 : w k / D k ≤ R_p / (64 * √(D k)) + 1 / D k := by
      have hle := div_le_div_of_nonneg_right (hw k) hDk_pos.le
      have hrew : (R_p * √(D k) / 64 + 1) / D k = R_p / (64 * √(D k)) + 1 / D k := by
        have hsq : √(D k) ^ 2 = D k := Real.sq_sqrt hDk_pos.le
        have hne : √(D k) ≠ 0 := (Real.sqrt_pos.mpr hDk_pos).ne'
        rw [add_div]
        congr 1
        field_simp [hne, hDk_pos.ne']
        nlinarith [hsq]
      linarith
    have hsq_le : (√3) ^ k ≤ √(D k) := by
      have hpow : ∀ m : ℕ, (√3) ^ m = √((3 : ℝ) ^ m) := fun m => by
        induction m with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
      calc (√3) ^ k = √((3 : ℝ) ^ k) := hpow k
        _ ≤ √(D k) := Real.sqrt_le_sqrt (hD k)
    have hp1 : R_p / (64 * √(D k)) ≤ (R_p / 64) * ((√3)⁻¹) ^ k := by
      have hinv : (√(D k))⁻¹ ≤ ((√3)⁻¹) ^ k := by
        rw [inv_pow]
        exact inv_anti₀ (pow_pos hsq3_pos k) hsq_le
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ R_p / 64)
      have heq : R_p / (64 * √(D k)) = (R_p / 64) * (√(D k))⁻¹ := by ring
      linarith
    have hp2 : 1 / D k ≤ ((3 : ℝ)⁻¹) ^ k := by
      rw [one_div, inv_pow]
      exact inv_anti₀ h3k_pos (hD k)
    linarith
  have hgeom : ∀ (r : ℝ), 0 ≤ r → r < 1 → ∑ k ∈ range M, r ^ k ≤ 1 / (1 - r) := fun r hr0 hr1 => by
    rw [geom_sum_eq hr1.ne]
    have h1 : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (by linarith)
  have hsum : ∑ k ∈ range M, w k / D k ≤ R_p / (64 * (1 - (√3)⁻¹)) + 3 / 2 := by
    calc ∑ k ∈ range M, w k / D k
        ≤ ∑ k ∈ range M, ((R_p / 64) * ((√3)⁻¹) ^ k + ((3 : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (R_p / 64) * ∑ k ∈ range M, ((√3)⁻¹) ^ k + ∑ k ∈ range M, ((3 : ℝ)⁻¹) ^ k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (R_p / 64) * (1 / (1 - (√3)⁻¹)) + 1 / (1 - (3 : ℝ)⁻¹) := by
          have hg1 := hgeom (√3)⁻¹ (by positivity) hinv_lt1
          have hg2 := hgeom (3 : ℝ)⁻¹ (by norm_num) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ R_p / 64)
          linarith
      _ = R_p / (64 * (1 - (√3)⁻¹)) + 3 / 2 := by
          field_simp [h1m_pos.ne']; ring
  refine ⟨hsum, fun hRp8 => ?_⟩
  -- `√3 > 17 / 10` (since `2.89 < 3`), so `1 - (√3)⁻¹ > 7 / 17`, so `64 * (1 - (√3)⁻¹) > 448 / 17 > 16`!
  have hsq3_gt : (17 / 10 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden_gt : (16 : ℝ) < 64 * (1 - (√3)⁻¹) := by
    have hinv_lt : (√3)⁻¹ < 10 / 17 := by
      rw [inv_lt_comm₀ hsq3_pos (by norm_num)]; linarith
    linarith
  have hfrac_lt : R_p / (64 * (1 - (√3)⁻¹)) < R_p / 16 := by
    refine div_lt_div_of_pos_left (by linarith) (by norm_num) hden_gt
  linarith

/-! ## §6. What mixed derivatives can establish -/

/-- Total-variation Hellinger–variance–Poincaré chain
(`docs/ym/wightman/physical-purity.md` §6):
for probability densities `p, q : Ω → ℝ` w.r.t. `μ` (`p ≥ 0, q > 0`, `∫ p = ∫ q = 1`),
letting `f = √(p / q)` and `m = ∫ √(p q)`:
1. `((1/2) ∫ |p - q|)² ≤ 1 - (∫ √(p q))²`;
2. `1 - (∫ √(p q))² = ∫ q * (f - m)²` (`Var_ν(√(dμ/dν))`);
3. If `ν = q dμ` satisfies a Poincaré inequality with constant `1 / κ` on `f`
   with squared gradient `(1/4) (p / q) g²` (i.e. `∇ √(p/q) = (1/2) √(p/q) ∇ log(p/q)`),
   then `((1/2) ∫ |p - q|)² ≤ (4 κ)⁻¹ ∫ p g²`. -/
theorem tv_hellinger_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : Ω → ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hq_pos : ∀ ω, 0 < q ω)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hsq_int : Integrable (fun ω => √(p ω * q ω)) μ)
    (hp1 : ∫ ω, p ω ∂μ = 1) (hq1 : ∫ ω, q ω ∂μ = 1) :
    let m := ∫ ω, √(p ω * q ω) ∂μ
    ((1 / 2 : ℝ) * ∫ ω, |p ω - q ω| ∂μ) ^ 2 ≤ 1 - m ^ 2 ∧
    1 - m ^ 2 = ∫ ω, q ω * (√(p ω / q ω) - m) ^ 2 ∂μ ∧
    ∀ {κ : ℝ} {g_sq : Ω → ℝ}, 0 < κ →
      Integrable (fun ω => p ω * g_sq ω) μ →
      ∫ ω, q ω * (√(p ω / q ω) - m) ^ 2 ∂μ ≤
        κ⁻¹ * ∫ ω, q ω * ((1 / 4 : ℝ) * (p ω / q ω) * g_sq ω) ∂μ →
      ((1 / 2 : ℝ) * ∫ ω, |p ω - q ω| ∂μ) ^ 2 ≤ (4 * κ)⁻¹ * ∫ ω, p ω * g_sq ω ∂μ := by
  intro m
  -- Step 1: `((1/2) ∫ |p - q|)² ≤ 1 - m²` via quadratic discriminant (Cauchy–Schwarz)
  have hA_int : Integrable (fun ω => (√(p ω) - √(q ω)) ^ 2) μ := by
    have hrew : (fun ω => (√(p ω) - √(q ω)) ^ 2) = fun ω => p ω + q ω - 2 * √(p ω * q ω) := by
      ext ω; rw [Real.sqrt_mul (hp_nn ω)]
      have := Real.mul_self_sqrt (hp_nn ω); have := Real.mul_self_sqrt (hq_pos ω).le; nlinarith
    rw [hrew]; exact (hp_int.add hq_int).sub (hsq_int.const_mul 2)
  have hB_int : Integrable (fun ω => (√(p ω) + √(q ω)) ^ 2) μ := by
    have hrew : (fun ω => (√(p ω) + √(q ω)) ^ 2) = fun ω => p ω + q ω + 2 * √(p ω * q ω) := by
      ext ω; rw [Real.sqrt_mul (hp_nn ω)]
      have := Real.mul_self_sqrt (hp_nn ω); have := Real.mul_self_sqrt (hq_pos ω).le; nlinarith
    rw [hrew]; exact (hp_int.add hq_int).add (hsq_int.const_mul 2)
  have hC_int : Integrable (fun ω => |p ω - q ω|) μ := (hp_int.sub hq_int).norm
  have hpq_int : Integrable (fun ω => p ω + q ω) μ := hp_int.add hq_int
  have hA_val : ∫ ω, (√(p ω) - √(q ω)) ^ 2 ∂μ = 2 - 2 * m := by
    have hrew : (fun ω => (√(p ω) - √(q ω)) ^ 2) = fun ω => p ω + q ω - 2 * √(p ω * q ω) := by
      ext ω; rw [Real.sqrt_mul (hp_nn ω)]
      have := Real.mul_self_sqrt (hp_nn ω); have := Real.mul_self_sqrt (hq_pos ω).le; nlinarith
    rw [hrew, integral_sub hpq_int (hsq_int.const_mul 2),
      integral_add hp_int hq_int, integral_const_mul, hp1, hq1]
    dsimp [m]; ring
  have hB_val : ∫ ω, (√(p ω) + √(q ω)) ^ 2 ∂μ = 2 + 2 * m := by
    have hrew : (fun ω => (√(p ω) + √(q ω)) ^ 2) = fun ω => p ω + q ω + 2 * √(p ω * q ω) := by
      ext ω; rw [Real.sqrt_mul (hp_nn ω)]
      have := Real.mul_self_sqrt (hp_nn ω); have := Real.mul_self_sqrt (hq_pos ω).le; nlinarith
    rw [hrew, integral_add hpq_int (hsq_int.const_mul 2),
      integral_add hp_int hq_int, integral_const_mul, hp1, hq1]
    dsimp [m]; ring
  have hcs : (∫ ω, |p ω - q ω| ∂μ) ^ 2 ≤ (2 - 2 * m) * (2 + 2 * m) := by
    set A := ∫ ω, (√(p ω) - √(q ω)) ^ 2 ∂μ
    set B := ∫ ω, (√(p ω) + √(q ω)) ^ 2 ∂μ
    set C := ∫ ω, |p ω - q ω| ∂μ
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t => by
      have hpt : ∀ ω, 0 ≤ t ^ 2 * (√(p ω) - √(q ω)) ^ 2 - 2 * t * |p ω - q ω| +
          (√(p ω) + √(q ω)) ^ 2 := fun ω => by
        have hfac : |p ω - q ω| = |√(p ω) - √(q ω)| * (√(p ω) + √(q ω)) := by
          have hdiff : p ω - q ω = (√(p ω) - √(q ω)) * (√(p ω) + √(q ω)) := by
            have := Real.mul_self_sqrt (hp_nn ω); have := Real.mul_self_sqrt (hq_pos ω).le; nlinarith
          rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        rw [hfac, ← sq_abs (√(p ω) - √(q ω))]
        nlinarith [sq_nonneg (t * |√(p ω) - √(q ω)| - (√(p ω) + √(q ω)))]
      have hsub_int : Integrable (fun ω => t ^ 2 * (√(p ω) - √(q ω)) ^ 2 - 2 * t * |p ω - q ω|) μ :=
        (hA_int.const_mul (t ^ 2)).sub (hC_int.const_mul (2 * t))
      have hint : 0 ≤ ∫ ω, (t ^ 2 * (√(p ω) - √(q ω)) ^ 2 - 2 * t * |p ω - q ω| +
          (√(p ω) + √(q ω)) ^ 2) ∂μ := integral_nonneg hpt
      rw [integral_add hsub_int hB_int,
        integral_sub (hA_int.const_mul (t ^ 2)) (hC_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hint
      exact hint
    have hA_nn : 0 ≤ A := integral_nonneg fun ω => sq_nonneg _
    have hB_nn : 0 ≤ B := integral_nonneg fun ω => sq_nonneg _
    have hdisc : C ^ 2 ≤ A * B := by
      by_cases hA0 : A = 0
      · have hC0 : C = 0 := by
          by_contra hne
          have h1 := hquad (B / (2 * C) + 1 / C)
          have h2 := hquad (-(B / (2 * C) + 1 / C))
          rw [hA0, mul_zero, zero_sub] at h1 h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 2 * (-(B / (2 * C) + 1 / C)) * C = -(B + 2) := by field_simp [hne]
            linarith
          · have : 2 * (B / (2 * C) + 1 / C) * C = B + 2 := by field_simp [hne]
            linarith
        rw [hC0, hA0]; norm_num
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hmin := hquad (C / A)
        have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [hA_pos.ne']; ring
        rw [hsimp, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    rw [hA_val, hB_val] at hdisc
    exact hdisc
  have htv : ((1 / 2 : ℝ) * ∫ ω, |p ω - q ω| ∂μ) ^ 2 ≤ 1 - m ^ 2 := by nlinarith
  -- Step 2: `1 - m² = ∫ q * (√(p/q) - m)²`
  have hvar : 1 - m ^ 2 = ∫ ω, q ω * (√(p ω / q ω) - m) ^ 2 ∂μ := by
    have hrew : (fun ω => q ω * (√(p ω / q ω) - m) ^ 2) =
        fun ω => p ω - 2 * m * √(p ω * q ω) + m ^ 2 * q ω := by
      ext ω
      have hsq1 : q ω * (√(p ω / q ω)) ^ 2 = p ω := by
        rw [Real.sq_sqrt (div_nonneg (hp_nn ω) (hq_pos ω).le)]
        field_simp [(hq_pos ω).ne']
      have hsq2 : q ω * √(p ω / q ω) = √(p ω * q ω) := by
        rw [Real.sqrt_div (hp_nn ω), Real.sqrt_mul (hp_nn ω)]
        have hsqq := Real.sq_sqrt (hq_pos ω).le
        have hne : √(q ω) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos ω)).ne'
        field_simp [hne]; rw [hsqq]; ring
      calc q ω * (√(p ω / q ω) - m) ^ 2
          = q ω * (√(p ω / q ω)) ^ 2 - 2 * m * (q ω * √(p ω / q ω)) + m ^ 2 * q ω := by ring
        _ = p ω - 2 * m * √(p ω * q ω) + m ^ 2 * q ω := by rw [hsq1, hsq2]
    have hsub_int : Integrable (fun ω => p ω - 2 * m * √(p ω * q ω)) μ :=
      hp_int.sub (hsq_int.const_mul (2 * m))
    rw [hrew, integral_add hsub_int (hq_int.const_mul (m ^ 2)),
      integral_sub hp_int (hsq_int.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, hp1, hq1]
    dsimp [m]; ring
  refine ⟨htv, hvar, fun {κ g_sq} hκ _ hpoinc => ?_⟩
  have hsimpl : ∫ ω, q ω * ((1 / 4 : ℝ) * (p ω / q ω) * g_sq ω) ∂μ =
      (1 / 4 : ℝ) * ∫ ω, p ω * g_sq ω ∂μ := by
    have hfun : (fun ω => q ω * ((1 / 4 : ℝ) * (p ω / q ω) * g_sq ω)) =
        fun ω => (1 / 4 : ℝ) * (p ω * g_sq ω) := by
      ext ω; field_simp [(hq_pos ω).ne']
    rw [hfun, integral_const_mul]
  rw [hsimpl] at hpoinc
  have hinv : κ⁻¹ * ((1 / 4 : ℝ) * ∫ ω, p ω * g_sq ω ∂μ) =
      (4 * κ)⁻¹ * ∫ ω, p ω * g_sq ω ∂μ := by
    field_simp [hκ.ne']
  linarith

/-- Exponentially weighted Hessian conjugation bound (`docs/ym/wightman/physical-purity.md` §6):
for a finite matrix `B` with exponential row bound `∑_j e^{a d(i, j)} |B_{ij}| ≤ M`,
conjugating by `E_{ii} = e^{η d(i, j₀)}` with `0 < η ≤ a / 2` satisfies
`∑_j |(E B E⁻¹ - B)_{ij}| ≤ (2 / a) * M * η`. -/
theorem hessian_conjugation_bound {ι : Type*} [Fintype ι]
    {B : ι → ι → ℝ} {dist : ι → ι → ℝ} {a M η : ℝ} (j₀ : ι)
    (ha : 0 < a) (hη0 : 0 < η) (hη : η ≤ a / 2)
    (hdist_nn : ∀ i j, 0 ≤ dist i j)
    (htri : ∀ i j, |dist i j₀ - dist j j₀| ≤ dist i j)
    (hrow : ∀ i, ∑ j, exp (a * dist i j) * |B i j| ≤ M) (i : ι) :
    ∑ j, |exp (η * dist i j₀) * B i j * (exp (η * dist j j₀))⁻¹ - B i j| ≤
      (2 / a) * M * η := by
  have hpt : ∀ j,
      |exp (η * dist i j₀) * B i j * (exp (η * dist j j₀))⁻¹ - B i j| ≤
        (2 * η / a) * (exp (a * dist i j) * |B i j|) := fun j => by
    set u := η * (dist i j₀ - dist j j₀)
    have hfac : exp (η * dist i j₀) * B i j * (exp (η * dist j j₀))⁻¹ - B i j =
        (exp u - 1) * B i j := by
      rw [← Real.exp_neg,
        show exp (η * dist i j₀) * B i j * exp (-(η * dist j j₀)) =
          (exp (η * dist i j₀) * exp (-(η * dist j j₀))) * B i j by ring,
        ← Real.exp_add]
      dsimp [u]; ring_nf
    rw [hfac, abs_mul]
    -- Elementary bound `|e^u - 1| ≤ |u| * e^{|u|}` for all `u ∈ ℝ`
    have hexp_diff : |exp u - 1| ≤ |u| * exp |u| := by
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith [Real.one_le_exp hu])]
        -- `e^u - 1 ≤ u e^u` ↔ `1 - u ≤ e^{-u}`!
        have hneg := Real.add_one_le_exp (-u)
        rw [Real.exp_neg] at hneg
        have hmul := mul_le_mul_of_nonneg_left hneg (exp_pos u).le
        rw [mul_inv_cancel₀ (exp_pos u).ne'] at hmul
        linarith
      · rw [abs_of_neg hu, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hu.le])]
        have h1 := Real.add_one_le_exp u
        have h2 : (-u) * 1 ≤ (-u) * exp (-u) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by linarith)
        linarith
    have hu_le : |u| ≤ η * dist i j := by
      dsimp [u]; rw [abs_mul, abs_of_pos hη0]
      exact mul_le_mul_of_nonneg_left (htri i j) hη0.le
    have hdiff_bound : |exp u - 1| ≤ (2 * η / a) * exp (a * dist i j) := by
      have haη : a / 2 ≤ a - η := by linarith
      have hd_nn := hdist_nn i j
      have hlin : (a / 2) * dist i j ≤ exp ((a - η) * dist i j) := by
        calc (a / 2) * dist i j ≤ (a - η) * dist i j :=
              mul_le_mul_of_nonneg_right haη hd_nn
          _ ≤ (a - η) * dist i j + 1 := by linarith
          _ ≤ exp ((a - η) * dist i j) := Real.add_one_le_exp _
      calc |exp u - 1| ≤ |u| * exp |u| := hexp_diff
        _ ≤ (η * dist i j) * exp (η * dist i j) :=
            mul_le_mul hu_le (Real.exp_le_exp.mpr hu_le) (exp_pos _).le (by positivity)
        _ = (2 * η / a) * ((a / 2) * dist i j) * exp (η * dist i j) := by
            field_simp [ha.ne']
        _ ≤ (2 * η / a) * exp ((a - η) * dist i j) * exp (η * dist i j) := by
            have h1 := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 * η / a)
            exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
        _ = (2 * η / a) * exp (a * dist i j) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiff_bound (abs_nonneg _)
  calc ∑ j, |exp (η * dist i j₀) * B i j * (exp (η * dist j j₀))⁻¹ - B i j|
      ≤ ∑ j, (2 * η / a) * (exp (a * dist i j) * |B i j|) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = (2 * η / a) * ∑ j, exp (a * dist i j) * |B i j| := (Finset.mul_sum ..).symm
    _ ≤ (2 * η / a) * M := mul_le_mul_of_nonneg_left (hrow i) (by positivity)
    _ = (2 / a) * M * η := by ring

end YMMassGap.PhysicalPurity
