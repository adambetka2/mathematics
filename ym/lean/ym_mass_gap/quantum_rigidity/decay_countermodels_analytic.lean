module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Decay Countermodels, SU(3) Saddle Maxwell Contrast, and Positive-Time Crossing Obstruction

Formal verification of the paper calculations in:
- `docs/ym/wightman/decay-countermodels.md` (finite transfer partition `Z_* = 1 + 2 q / (1 - q)²`,
  contrast asymptote `9! / (3 Z_* t^{10})`, invariant-mass ratio `2/5` giving `4/t`,
  `9 arctan(1/3) < π`, polynomial split `P_+ - P_-`, logarithmic UV profile limit
  `r⁸ log²(1/r) ∫₀¹ α r^{-8 + α} dα → 1`, 4D scalar Abel inversion
  `∫_v^y √(y - s) / √(s - v) ds = π (y - v) / 2` and convexity of `(√y - m)_+^{d - 1}`,
  and alternating binomial parity matching `∑ (-1)^k C(K, k) P(k) = 0`)
- `docs/ym/wightman/decay-su3-saddle.md` (4D Maxwell exterior-square reflection signed sum
  `8(1 - 2 t² / |z|²)² - 2`, exact contrast `2 (C(t, 0) - C(t, 1)) ~ 56 d / (π⁴ t^{10})`,
  periodic discrete Helmholtz Green function `g_k(j)`, and pressure cancellation `40 d log β`)
- `docs/ym/wightman/positive-time.md` (excluded-band spectral gap from `f_j ≤ q^j f_0`, and
  crossing slope obstruction `limsup b_t^* / log t ≤ σ`)
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset Real Filter Topology

namespace YMMassGap.DecayCountermodelsAnalytic

/-! ## §1. Finite Transfer Partition & Invariant-Mass Contrast Ratio (`decay-countermodels.md`) -/

/-- Finite transfer countermodel partition function and contrast ratios
(`docs/ym/wightman/decay-countermodels.md`):
1. Exact arithmetico-geometric sum: for `q ≠ 1` and `N : ℕ`,
   `1 + 2 ∑_{k=1}^N k q^k = 1 + 2 q (1 - (N + 1) q^N + N q^{N + 1}) / (1 - q)²`,
   converging to `1 + 2 q / (1 - q)²` as `N → ∞` for `0 ≤ q < 1`;
2. Exact interval integrals `∫₀¹ u² du = 1/3`, `∫₀¹ u² (1 - u²) du = 2/15`, ratio `= 2/5`,
   giving contrast coefficient `(2 / Z_*) (1 / 2) (∫₀¹ u² du) (9!) / t^{10} = 9! / (3 Z_* t^{10})`
   and invariant-mass ratio `((10! / t^{11}) ∫₀¹ u² (1 - u²) du) / ((9! / t^{10}) ∫₀¹ u² du) = 4 / t`;
3. `9 * arctan (1 / 3) < π`. -/
theorem finite_transfer_partition_and_mass_ratio :
    (∀ {q : ℝ} (N : ℕ), q ≠ 1 →
      1 + 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * q ^ k =
        1 + 2 * q * (1 - ((N : ℝ) + 1) * q ^ N + (N : ℝ) * q ^ (N + 1)) / (1 - q) ^ 2) ∧
    (∀ {q : ℝ}, 0 ≤ q → q < 1 →
      Tendsto (fun N : ℕ => 1 + 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * q ^ k) atTop
        (𝓝 (1 + 2 * q / (1 - q) ^ 2))) ∧
    ((∫ u in (0 : ℝ)..1, u ^ 2) = 1 / 3 ∧
     (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u ^ 2)) = 2 / 15 ∧
     (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u ^ 2)) / (∫ u in (0 : ℝ)..1, u ^ 2) = 2 / 5) ∧
    (∀ {Z_star t : ℝ}, Z_star ≠ 0 → t ≠ 0 →
      (2 / Z_star) * (1 / 2) * (∫ u in (0 : ℝ)..1, u ^ 2) * (Nat.factorial 9 : ℝ) / t ^ 10 =
        (Nat.factorial 9 : ℝ) / (3 * Z_star * t ^ 10) ∧
      ((Nat.factorial 10 : ℝ) / t ^ 11 * (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u ^ 2))) /
        ((Nat.factorial 9 : ℝ) / t ^ 10 * (∫ u in (0 : ℝ)..1, u ^ 2)) = 4 / t) ∧
    (9 * Real.arctan (1 / 3) < Real.pi) := by
  have hsum : ∀ {q : ℝ} (N : ℕ), q ≠ 1 →
      1 + 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * q ^ k =
        1 + 2 * q * (1 - ((N : ℝ) + 1) * q ^ N + (N : ℝ) * q ^ (N + 1)) / (1 - q) ^ 2 := by
    intro q N hq
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
    have hind : ∀ n : ℕ, (1 - q) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * q ^ k =
        q * (1 - ((n : ℝ) + 1) * q ^ n + (n : ℝ) * q ^ (n + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
        push_cast
        ring
    rw [eq_comm, add_left_cancel_iff]
    rw [div_eq_iff (pow_ne_zero 2 h1q)]
    have := hind N
    linarith
  have hi1 : (∫ u in (0 : ℝ)..1, u ^ 2) = 1 / 3 := by
    rw [integral_pow]; norm_num
  have hi2 : (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u ^ 2)) = 2 / 15 := by
    have hrew : (fun u : ℝ => u ^ 2 * (1 - u ^ 2)) = fun u => u ^ 2 - u ^ 4 := by
      ext u; ring
    rw [hrew, intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 1)
      ((continuous_pow 4).intervalIntegrable 0 1), integral_pow, integral_pow]
    norm_num
  refine ⟨hsum, ?_, ⟨hi1, hi2, by rw [hi1, hi2]; norm_num⟩, ?_, ?_⟩
  · intro q hq0 hq1
    have hq_ne : q ≠ 1 := ne_of_lt hq1
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne.symm
    have hfun : (fun N : ℕ => 1 + 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * q ^ k) =
        fun N : ℕ => 1 + 2 * q * (1 - ((N : ℝ) + 1) * q ^ N + (N : ℝ) * q ^ (N + 1)) / (1 - q) ^ 2 :=
      funext fun N => hsum N hq_ne
    rw [hfun]
    have hNq : Tendsto (fun N : ℕ => (N : ℝ) * q ^ N) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) hq0 hq1
      simpa using h1
    have hqN : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hN1q : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * q ^ N) atTop (𝓝 0) := by
      have : (fun N : ℕ => ((N : ℝ) + 1) * q ^ N) = fun (N : ℕ) => (N : ℝ) * q ^ N + q ^ N := by
        ext N; ring
      rw [this]
      simpa using hNq.add hqN
    have hNq1 : Tendsto (fun N : ℕ => (N : ℝ) * q ^ (N + 1)) atTop (𝓝 0) := by
      have : (fun N : ℕ => (N : ℝ) * q ^ (N + 1)) = fun (N : ℕ) => ((N : ℝ) * q ^ N) * q := by
        ext N; rw [pow_succ]; ring
      rw [this]
      simpa using hNq.mul_const q
    have hnum : Tendsto (fun N : ℕ => 1 - ((N : ℝ) + 1) * q ^ N + (N : ℝ) * q ^ (N + 1)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hN1q).add hNq1
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := 2 * q)).mul hnum).div_const ((1 - q) ^ 2)))
    simpa [mul_one] using hlim
  · intro Z_star t hZ ht
    rw [hi1, hi2]
    refine ⟨by field_simp [hZ, ht], ?_⟩
    have hfac : (Nat.factorial 10 : ℝ) = 10 * (Nat.factorial 9 : ℝ) := by
      norm_cast
    have hfac9 : (Nat.factorial 9 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 9)
    rw [hfac]
    field_simp [ht, hfac9]
    ring
  · -- `arctan x ≤ x` for `x ≥ 0` since `(x - arctan x)' = 1 - 1 / (1 + x²) ≥ 0`
    have harctan : Real.arctan (1 / 3) ≤ 1 / 3 := by
      let f : ℝ → ℝ := fun x => x - Real.arctan x
      have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 - 1 / (1 + x ^ 2)) x := fun x =>
        (hasDerivAt_id x).fun_sub (Real.hasDerivAt_arctan x)
      have hmono : Monotone f :=
        monotone_of_deriv_nonneg (fun x => (hf_deriv x).differentiableAt) (fun x => by
          rw [(hf_deriv x).deriv]
          have h1 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
          linarith)
      have h0 := hmono (by norm_num : (0 : ℝ) ≤ 1 / 3)
      simp [f] at h0; linarith
    linarith [Real.pi_gt_three]

/-! ## §2. Polynomial Split & Logarithmic Ultraviolet Profile (`decay-countermodels.md`) -/

/-- Polynomial split matching finitely many positive times and logarithmic UV limit
(`docs/ym/wightman/decay-countermodels.md`):
1. For any finite list of positive times `t : Fin m → ℝ`, gap `a > 0`, and integer `b ≥ 1`,
   splitting `P(z) = (1 - z)^b ∏_i (1 - e^{a t_i} z)` into `P_+` and `P_-` by coefficient sign yields
   two polynomials with nonnegative coefficients, `P_+(z) - P_-(z) = P(z)`, `P_+(e^{-a t_i}) = P_-(e^{-a t_i})`,
   `P_+(1) = P_-(1) ≥ 1`, `P_+(0) = 1`, and `P_-(0) = 0`.
2. For every `r ∈ (0, 1)`,
   `r^8 * (log (1 / r))^2 * ∫_{0}^{1} α * r^(-8 + α) dα = 1 - (1 + log (1 / r)) * r`,
   which tends to `1` as `r → 0⁺`. -/
theorem polynomial_split_and_log_profile {m : ℕ} (t : Fin m → ℝ) {a : ℝ} {b : ℕ} (hb : 1 ≤ b) :
    (∃ P_pos P_neg : Polynomial ℝ,
      (∀ k, 0 ≤ P_pos.coeff k) ∧
      (∀ k, 0 ≤ P_neg.coeff k) ∧
      (∀ z : ℝ, P_pos.eval z - P_neg.eval z =
        (1 - z) ^ b * ∏ i : Fin m, (1 - Real.exp (a * t i) * z)) ∧
      (∀ i : Fin m, P_pos.eval (Real.exp (-(a * t i))) = P_neg.eval (Real.exp (-(a * t i)))) ∧
      P_pos.eval 1 = P_neg.eval 1 ∧ 1 ≤ P_pos.eval 1 ∧
      P_pos.eval 0 = 1 ∧ P_neg.eval 0 = 0) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 * (∫ α in (0 : ℝ)..1, α * r ^ (-8 + α)) =
        1 - (1 + Real.log (1 / r)) * r) ∧
    Tendsto (fun r : ℝ => 1 - (1 + Real.log (1 / r)) * r) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Construct `P = (1 - X)^b * ∏_i (1 - e^{a t_i} X)` and split coefficients
    let P : Polynomial ℝ :=
      (1 - Polynomial.X) ^ b * ∏ i : Fin m, (1 - Polynomial.C (Real.exp (a * t i)) * Polynomial.X)
    let P_pos : Polynomial ℝ :=
      ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (max (P.coeff k) 0)
    let P_neg : Polynomial ℝ :=
      ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (max (-P.coeff k) 0)
    have hcoeff_pos : ∀ k, P_pos.coeff k = max (P.coeff k) 0 := fun k => by
      dsimp [P_pos]
      change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (max (P.coeff j) 0)) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
      split_ifs with hk
      · rfl
      · have hgt : P.natDegree < k := by simp only [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; simp
    have hcoeff_neg : ∀ k, P_neg.coeff k = max (-P.coeff k) 0 := fun k => by
      dsimp [P_neg]
      change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (max (-P.coeff j) 0)) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
      split_ifs with hk
      · rfl
      · have hgt : P.natDegree < k := by simp only [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; simp
    have hsub_poly : P_pos - P_neg = P := by
      ext k
      rw [Polynomial.coeff_sub, hcoeff_pos k, hcoeff_neg k]
      rcases le_total (P.coeff k) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hPeval : ∀ z : ℝ, P.eval z = (1 - z) ^ b * ∏ i : Fin m, (1 - Real.exp (a * t i) * z) := fun z => by
      dsimp [P]
      change Polynomial.evalRingHom z _ = _
      rw [map_mul, map_pow, map_prod]
      simp [Polynomial.coe_evalRingHom]
    have hdiff : ∀ z : ℝ, P_pos.eval z - P_neg.eval z =
        (1 - z) ^ b * ∏ i : Fin m, (1 - Real.exp (a * t i) * z) := fun z => by
      rw [← Polynomial.eval_sub, hsub_poly, hPeval]
    have hP0 : P.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hPeval 0]
      simp
    have hpos0 : P_pos.eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff_pos 0, hP0]; norm_num
    have hneg0 : P_neg.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff_neg 0, hP0]; norm_num
    have h1_eq : P_pos.eval 1 = P_neg.eval 1 := by
      have h := hdiff 1
      rw [sub_self, zero_pow (by omega : b ≠ 0), zero_mul] at h
      linarith
    have hpos1_ge1 : 1 ≤ P_pos.eval 1 := by
      dsimp [P_pos]
      change 1 ≤ Polynomial.evalRingHom 1 _
      rw [map_sum]
      have hmem : 0 ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hle := Finset.single_le_sum (f := fun k => Polynomial.evalRingHom 1 (Polynomial.monomial k (max (P.coeff k) 0)))
        (fun k _ => by simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]) hmem
      simpa [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, hP0] using hle
    refine ⟨P_pos, P_neg, fun k => by rw [hcoeff_pos]; exact le_max_right _ _,
      fun k => by rw [hcoeff_neg]; exact le_max_right _ _, hdiff, ?_, h1_eq, hpos1_ge1, hpos0, hneg0⟩
    intro i
    have h := hdiff (Real.exp (-(a * t i)))
    have hfac0 : 1 - Real.exp (a * t i) * Real.exp (-(a * t i)) = 0 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self]
    have hprod0 : ∏ j : Fin m, (1 - Real.exp (a * t j) * Real.exp (-(a * t i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hfac0
    rw [hprod0, mul_zero] at h
    linarith
  · intro r hr0 hr1
    set L := Real.log (1 / r)
    have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hr0 hr1)
    have hr_exp : ∀ α : ℝ, r ^ (-8 + α) = r ^ (-8 : ℝ) * Real.exp (-L * α) := fun α => by
      rw [Real.rpow_add hr0]
      congr 1
      rw [Real.rpow_def_of_pos hr0]
      congr 1
      have hlog : Real.log r = -L := by dsimp [L]; rw [one_div, Real.log_inv, neg_neg]
      rw [hlog]
    have hrew : (fun α : ℝ => α * r ^ (-8 + α)) = fun α => r ^ (-8 : ℝ) * (α * Real.exp (-L * α)) := by
      ext α; rw [hr_exp α]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    -- Compute `∫₀¹ α e^{-L α} dα = (1 - (1 + L) r) / L²` via FTC
    let F : ℝ → ℝ := fun α => -Real.exp (-L * α) * (L * α + 1) / L ^ 2
    have hF_deriv : ∀ α : ℝ, HasDerivAt F (α * Real.exp (-L * α)) α := fun α => by
      have he : HasDerivAt (fun x => Real.exp (-L * x)) (-L * Real.exp (-L * α)) α := by
        have hlin : HasDerivAt (fun x => -L * x) (-L) α := by simpa using (hasDerivAt_id α).const_mul (-L)
        simpa [mul_comm] using hlin.exp
      have hlin : HasDerivAt (fun x => L * x + 1) L α := by
        simpa using ((hasDerivAt_id α).const_mul L).add_const 1
      have hprod := (he.fun_neg.mul hlin).div_const (L ^ 2)
      exact hprod.congr_deriv (by field_simp [hL_pos.ne']; ring)
    have hint_cont : Continuous (fun α : ℝ => α * Real.exp (-L * α)) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hF_deriv α)
      (hint_cont.intervalIntegrable 0 1)
    have hexp_L : Real.exp (-L) = r := by
      dsimp [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hr0]
    have hval : F 1 - F 0 = (1 - (1 + L) * r) / L ^ 2 := by
      dsimp [F]
      simp only [mul_one, mul_zero, zero_add, Real.exp_zero, hexp_L]
      ring
    rw [hftc, hval]
    have hr8 : r ^ 8 * r ^ (-8 : ℝ) = 1 := by
      rw [← Real.rpow_natCast r 8, ← Real.rpow_add hr0]
      norm_num
    calc r ^ 8 * L ^ 2 * (r ^ (-8 : ℝ) * ((1 - (1 + L) * r) / L ^ 2))
        = (r ^ 8 * r ^ (-8 : ℝ)) * (L ^ 2 / L ^ 2) * (1 - (1 + L) * r) := by ring
      _ = 1 - (1 + L) * r := by rw [hr8, div_self (pow_ne_zero 2 hL_pos.ne')]; ring
  · -- Limit `1 - (1 + log(1/r)) * r → 1` as `r → 0⁺` via `0 ≤ -r log r ≤ 2 √r` on `(0, 1]`
    have hlog_lim : Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun r : ℝ => 2 * √r) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ => 2 * √r) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ => 2 * √r) := by fun_prop
          simpa using hc.tendsto 0
        exact tendsto_nhdsWithin_of_tendsto_nhds h0
      have hsq_neg : Tendsto (fun r : ℝ => -(2 * √r)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsq.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsq_neg tendsto_const_nhds ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
        have hsr : 0 < √r := Real.sqrt_pos.mpr hr.1
        have hlog_sr : Real.log (1 / √r) ≤ 1 / √r := by
          have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsr)
          linarith
        have hlog_r : -Real.log r = 2 * Real.log (1 / √r) := by
          rw [one_div, Real.log_inv, Real.log_sqrt hr.1.le]; ring
        have h1 : -Real.log r ≤ 2 / √r := by
          have : 2 * (1 / √r) = 2 / √r := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hr.1.le
        have hcan : r * (2 / √r) = 2 * √r := by
          have : r = √r * √r := (Real.mul_self_sqrt hr.1.le).symm
          conv_lhs => arg 1; rw [this]
          field_simp [hsr.ne']
        linarith
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
        exact mul_nonpos_of_nonneg_of_nonpos hr.1.le (Real.log_nonpos hr.1.le hr.2.le)
    have hrew : (fun r : ℝ => 1 - (1 + Real.log (1 / r)) * r) =
        fun r => 1 - r + r * Real.log r := by
      ext r; rw [one_div, Real.log_inv]; ring
    rw [hrew]
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).add hlog_lim

/-! ## §3. 4D Relativistic Scalar Abel Inversion & Convexity (`decay-countermodels.md`) -/

/-- Exact Abel beta integral and convexity of the 4D relativistic scalar threshold profile
(`docs/ym/wightman/decay-countermodels.md`):
1. For any `v < y`, `∫ s in v..y, √(y - s) / √(s - v) = π * (y - v) / 2`;
2. For `d ≥ 7`, `m ≥ 0`, and `y > m²`, `f(y) = (√y - m)^(d - 1)` has second derivative
   `((d - 1) / 4) * (√y - m)^(d - 3) * y^(-3/2) * ((d - 3) * √y + m) > 0`. -/
theorem relativistic_scalar_abel_and_convexity :
    (∀ {v y : ℝ}, v < y →
      (∫ s in v..y, √(y - s) / √(s - v)) = Real.pi * (y - v) / 2) ∧
    (∀ {d : ℕ} {m y : ℝ}, 7 ≤ d → 0 ≤ m → m ^ 2 < y →
      let f : ℝ → ℝ := fun x => (√x - m) ^ (d - 1)
      let f' : ℝ → ℝ := fun x => ((d - 1 : ℝ) / 2) * (√x - m) ^ (d - 2) * (√x)⁻¹
      let f'' : ℝ → ℝ := fun x =>
        ((d - 1 : ℝ) / 4) * (√x - m) ^ (d - 3) * (√x)⁻¹ ^ 3 * (((d : ℝ) - 3) * √x + m)
      HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ 0 < f'' y) := by
  refine ⟨?_, ?_⟩
  · intro v y hvy
    have hL : 0 < y - v := sub_pos.mpr hvy
    -- Explicit antiderivative `F(s) = √((y - s)(s - v)) - ((y - v)/2) * arcsin ((y + v - 2 s)/(y - v))`
    let F : ℝ → ℝ := fun s =>
      √((y - s) * (s - v)) - ((y - v) / 2) * Real.arcsin ((y + v - 2 * s) / (y - v))
    have hF_deriv : ∀ s ∈ Set.Ioo v y, HasDerivAt F (√(y - s) / √(s - v)) s := fun s hs => by
      have hys : 0 < y - s := sub_pos.mpr hs.2
      have hsv : 0 < s - v := sub_pos.mpr hs.1
      have hprod_pos : 0 < (y - s) * (s - v) := mul_pos hys hsv
      have hpoly : HasDerivAt (fun x => (y - x) * (x - v)) (y + v - 2 * s) s := by
        have h1 : HasDerivAt (fun x => y - x) (-1) s := by
          simpa using (hasDerivAt_const s y).fun_sub (hasDerivAt_id s)
        have h2 : HasDerivAt (fun x => x - v) 1 s := by
          simpa using (hasDerivAt_id s).sub_const v
        exact (h1.mul h2).congr_deriv (by ring)
      have hsqrt_at : ∀ {z : ℝ}, 0 < z → HasDerivAt Real.sqrt ((2 * √z)⁻¹) z := fun {z} hz => by
        have h0 := Real.hasDerivAt_rpow_const (x := z) (p := (1 / 2 : ℝ)) (Or.inl hz.ne')
        have hfun : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := by ext x; exact (Real.sqrt_eq_rpow x).symm
        rw [hfun] at h0
        refine h0.congr_deriv ?_
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hz).ne']
      have hsqrt_d : HasDerivAt (fun x => √((y - x) * (x - v)))
          ((y + v - 2 * s) / (2 * √((y - s) * (s - v)))) s :=
        ((hsqrt_at hprod_pos).comp s hpoly).congr_deriv (by ring)
      have hu_d : HasDerivAt (fun x => (y + v - 2 * x) / (y - v)) (-2 / (y - v)) s := by
        have h1 : HasDerivAt (fun x => y + v - 2 * x) (-2) s := by
          have h2 : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
          simpa using (hasDerivAt_const s (y + v)).fun_sub h2
        exact h1.div_const (y - v)
      set u := (y + v - 2 * s) / (y - v)
      have h1mu2 : 1 - u ^ 2 = 4 * ((y - s) * (s - v)) / (y - v) ^ 2 := by
        dsimp [u]; field_simp [hL.ne']; ring
      have hu_lt1 : -1 < u ∧ u < 1 := by
        dsimp [u]
        constructor
        · rw [lt_div_iff₀ hL]; linarith [hs.2]
        · rw [div_lt_iff₀ hL]; linarith [hs.1]
      have harcsin_d : HasDerivAt (fun x => Real.arcsin ((y + v - 2 * x) / (y - v)))
          ((-2 / (y - v)) / √(1 - u ^ 2)) s := by
        have h0 := Real.hasDerivAt_arcsin hu_lt1.1.ne' hu_lt1.2.ne
        have hc := h0.comp s hu_d
        exact hc.congr_deriv (by ring)
      have hsqrt_u : √(1 - u ^ 2) = 2 * √((y - s) * (s - v)) / (y - v) := by
        rw [h1mu2, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_sq hL.le]
      have hcomb := hsqrt_d.fun_sub (harcsin_d.const_mul ((y - v) / 2))
      refine hcomb.congr_deriv ?_
      rw [hsqrt_u]
      have hsp_ne : √((y - s) * (s - v)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
      have hys_ne : √(y - s) ≠ 0 := (Real.sqrt_pos.mpr hys).ne'
      have hsv_ne : √(s - v) ≠ 0 := (Real.sqrt_pos.mpr hsv).ne'
      have hsmul : √((y - s) * (s - v)) = √(y - s) * √(s - v) := Real.sqrt_mul hys.le (s - v)
      have hsq_ys : √(y - s) ^ 2 = y - s := Real.sq_sqrt hys.le
      rw [hsmul]
      field_simp [hL.ne', hys_ne, hsv_ne]
      nlinarith [hsq_ys]
    have hF_cont : ContinuousOn F (Set.Icc v y) := by
      dsimp [F]; fun_prop
    -- Integrability of `s ↦ √(y - s) / √(s - v)` on `v..y` (dominated by `√(y - v) * (s - v)^(-1/2)`)
    have hint : IntervalIntegrable (fun s => √(y - s) / √(s - v)) MeasureTheory.volume v y := by
      have hbase : IntervalIntegrable (fun s : ℝ => (s - v) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume v y := by
        have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y - v)
          (r := -(1 / 2 : ℝ)) (by norm_num)
        have hcomp := h0.comp_sub_right v
        simpa [sub_self] using hcomp
      have hdom := hbase.const_mul (√(y - v))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvy.le] at hdom ⊢
      refine hdom.mono' ?_ ?_
      · exact (((measurable_const.sub measurable_id).sqrt).div
          ((measurable_id.sub measurable_const).sqrt)).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
        have hsv_pos : 0 < s - v := sub_pos.mpr hs.1
        have hys_nn : 0 ≤ y - s := sub_nonneg.mpr hs.2
        have hys_le : y - s ≤ y - v := by linarith [hs.1]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        calc √(y - s) / √(s - v)
            ≤ √(y - v) / √(s - v) := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hys_le) (Real.sqrt_nonneg _)
          _ = √(y - v) * (s - v) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg hsv_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvy.le hF_cont hF_deriv hint
    rw [hftc]
    have hFy : F y = Real.pi * (y - v) / 4 := by
      dsimp [F]
      have harg : (y + v - 2 * y) / (y - v) = -1 := by field_simp [hL.ne']; ring
      rw [sub_self, zero_mul, Real.sqrt_zero, zero_sub, harg, Real.arcsin_neg_one]
      ring
    have hFv : F v = -(Real.pi * (y - v) / 4) := by
      dsimp [F]
      have harg : (y + v - 2 * v) / (y - v) = 1 := by field_simp [hL.ne']; ring
      rw [sub_self, mul_zero, Real.sqrt_zero, zero_sub, harg, Real.arcsin_one]
      ring
    linarith
  · intro d m y hd hm hmy f f' f''
    have hy_pos : 0 < y := lt_of_le_of_lt (sq_nonneg m) hmy
    have hsy_pos : 0 < √y := Real.sqrt_pos.mpr hy_pos
    have hsy_gt_m : m < √y := by
      have := Real.sqrt_lt_sqrt (sq_nonneg m) hmy
      rwa [Real.sqrt_sq hm] at this
    have hdiff_pos : 0 < √y - m := sub_pos.mpr hsy_gt_m
    have hsqrt_d : HasDerivAt (fun x => √x) ((2 * √y)⁻¹) y := by
      have h0 := Real.hasDerivAt_rpow_const (x := y) (p := (1 / 2 : ℝ)) (Or.inl hy_pos.ne')
      have hfun : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := by ext x; exact (Real.sqrt_eq_rpow x).symm
      rw [hfun] at h0
      refine h0.congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hy_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [hsy_pos.ne']
    have hsub_d : HasDerivAt (fun x => √x - m) ((2 * √y)⁻¹) y := hsqrt_d.sub_const m
    have hd1 : HasDerivAt f (f' y) y := by
      have hp := hsub_d.pow (d - 1)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hsub2 : d - 1 - 1 = d - 2 := by omega
      rw [hsub2, hcast] at hp
      exact hp.congr_deriv (by dsimp [f']; ring)
    have hd2 : HasDerivAt f' (f'' y) y := by
      have hpow_d : HasDerivAt (fun x => (√x - m) ^ (d - 2))
          (((d - 2 : ℕ) : ℝ) * (√y - m) ^ (d - 2 - 1) * (2 * √y)⁻¹) y := hsub_d.pow (d - 2)
      have hinv_d : HasDerivAt (fun x => (√x)⁻¹) (-((2 * √y)⁻¹) / (√y) ^ 2) y :=
        hsqrt_d.inv hsy_pos.ne'
      have hmul := (hpow_d.const_mul (((d : ℝ) - 1) / 2)).mul hinv_d
      refine hmul.congr_deriv ?_
      have hcast2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
      have hsub3 : d - 2 - 1 = d - 3 := by omega
      have hpow_split : (√y - m) ^ (d - 2) = (√y - m) ^ (d - 3) * (√y - m) := by
        rw [← pow_succ, show d - 3 + 1 = d - 2 by omega]
      rw [hcast2, hsub3, hpow_split]
      dsimp [f'']
      field_simp [hsy_pos.ne']
      ring
    have hpos : 0 < f'' y := by
      dsimp [f'']
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hd3_pos : (0 : ℝ) < (d : ℝ) - 3 := by
        have : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      positivity
    exact ⟨hd1, hd2, hpos⟩

/-! ## §4. Alternating Binomial Parity Matching (`decay-countermodels.md`) -/

/-- Alternating binomial finite-difference annihilation (`docs/ym/wightman/decay-countermodels.md`):
for every `K : ℕ` and every polynomial `P : Polynomial ℝ` with `P = 0 ∨ P.natDegree < K`,
`∑ k ∈ Finset.range (K + 1), (-1)^k * C(K, k) * P.eval k = 0`.
In particular, for every integer `m < K`, `∑_{k=0}^K (-1)^k C(K, k) k^m = 0`. -/
theorem alternating_binomial_parity_matching :
    (∀ (K : ℕ) (P : Polynomial ℝ), (P = 0 ∨ P.natDegree < K) →
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * P.eval (k : ℝ) = 0) ∧
    (∀ {K m : ℕ}, m < K →
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * (k : ℝ) ^ m = 0) := by
  have hpoly : ∀ (K : ℕ) (P : Polynomial ℝ), (P = 0 ∨ P.natDegree < K) →
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * P.eval (k : ℝ) = 0 := by
    intro K
    induction K with
    | zero =>
      intro P hP
      rcases hP with rfl | hlt
      · simp
      · omega
    | succ K ih =>
      intro P hP
      -- Define forward difference `Q(X) = P(X) - P(X + 1)`
      let Q : Polynomial ℝ := P - P.comp (Polynomial.X + 1)
      -- First prove the Pascal identity rewrite:
      -- `∑_{k=0}^{K+1} (-1)^k C(K+1, k) P(k) = ∑_{k=0}^K (-1)^k C(K, k) Q(k)`
      have hpascal : ∑ k ∈ Finset.range (K + 2), (-1 : ℝ) ^ k * (Nat.choose (K + 1) k : ℝ) * P.eval (k : ℝ) =
          ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * Q.eval (k : ℝ) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, one_mul,
          Nat.cast_zero]
        have hstep : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * (Nat.choose (K + 1) (k + 1) : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) =
            (-1 : ℝ) ^ (k + 1) * (Nat.choose K (k + 1) : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) -
            (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) := fun k => by
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        simp_rw [hstep, Finset.sum_sub_distrib]
        have hpart1 : ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ (k + 1) * (Nat.choose K (k + 1) : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) +
            P.eval 0 = ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * P.eval (k : ℝ) := by
          have h1 := Finset.sum_range_succ'
            (fun k => (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * P.eval (k : ℝ)) (K + 1)
          have h2 := Finset.sum_range_succ
            (fun k => (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) * P.eval (k : ℝ)) (K + 1)
          have hchoose0 : Nat.choose K (K + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self K)
          simp only [hchoose0, Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, Nat.choose_zero_right,
            Nat.cast_one, one_mul, Nat.cast_zero] at h1 h2
          linarith
        have hQeval : ∀ k : ℕ, Q.eval (k : ℝ) = P.eval (k : ℝ) - P.eval ((k + 1 : ℕ) : ℝ) := fun k => by
          dsimp [Q]; simp [Polynomial.eval_sub, Polynomial.eval_comp, Nat.cast_add, Nat.cast_one]
        simp_rw [hQeval, mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [hpascal]
      apply ih Q
      rcases hP with rfl | hdeg
      · left; simp [Q]
      · by_cases hQ0 : Q = 0
        · exact Or.inl hQ0
        · right
          -- Show `Q.natDegree < K` because leading term of `P(X)` cancels leading term of `P(X + 1)`
          by_cases hPdeg0 : P.natDegree = 0
          · exfalso; apply hQ0
            dsimp [Q]
            rw [Polynomial.eq_C_of_natDegree_eq_zero hPdeg0]
            simp
          · have hlt : Q.natDegree < P.natDegree := by
              apply Polynomial.natDegree_lt_iff_degree_lt hQ0 |>.mpr
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              have hm_ge : P.natDegree ≤ m := by exact_mod_cast hm
              -- For `m ≥ P.natDegree`, `(P.comp (X + 1)).coeff m = P.coeff m`
              have hcomp_coeff : (P.comp (Polynomial.X + 1)).coeff m = P.coeff m := by
                rw [Polynomial.comp_eq_sum_left]
                change Polynomial.lcoeff ℝ m (∑ b ∈ P.support, Polynomial.C (P.coeff b) * (Polynomial.X + 1) ^ b) = _
                rw [map_sum]
                simp only [Polynomial.lcoeff_apply]
                have hX1_deg : (Polynomial.X + 1 : Polynomial ℝ).natDegree = 1 := by
                  rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from (Polynomial.C_1).symm,
                    Polynomial.natDegree_X_add_C]
                have hm1 : (Polynomial.X + 1 : Polynomial ℝ).Monic := by
                  rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from (Polynomial.C_1).symm]
                  exact Polynomial.monic_X_add_C 1
                by_cases hmeq : m = P.natDegree
                · subst hmeq
                  rw [Finset.sum_eq_single P.natDegree]
                  · simp only [Polynomial.coeff_C_mul]
                    have hmonic : ((Polynomial.X + 1 : Polynomial ℝ) ^ P.natDegree).coeff P.natDegree = 1 := by
                      have hm2 := hm1.pow P.natDegree
                      have hnd : ((Polynomial.X + 1 : Polynomial ℝ) ^ P.natDegree).natDegree = P.natDegree := by
                        rw [hm1.natDegree_pow, hX1_deg, mul_one]
                      have hlc := hm2.leadingCoeff
                      rw [Polynomial.leadingCoeff, hnd] at hlc
                      exact hlc
                    rw [hmonic, mul_one]
                  · intro b hb hne
                    have hblt : b < P.natDegree :=
                      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp b hb) hne
                    rw [Polynomial.coeff_C_mul]
                    have hzero : ((Polynomial.X + 1 : Polynomial ℝ) ^ b).coeff P.natDegree = 0 := by
                      apply Polynomial.coeff_eq_zero_of_natDegree_lt
                      rw [hm1.natDegree_pow, hX1_deg, mul_one]
                      exact hblt
                    rw [hzero, mul_zero]
                  · intro hnot
                    rw [Polynomial.notMem_support_iff.mp hnot]
                    simp
                · have hgt : P.natDegree < m := lt_of_le_of_ne hm_ge (Ne.symm hmeq)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                  refine Finset.sum_eq_zero fun b hb => ?_
                  have hblt : b < m := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp b hb) hgt
                  rw [Polynomial.coeff_C_mul]
                  have hzero : ((Polynomial.X + 1 : Polynomial ℝ) ^ b).coeff m = 0 := by
                    apply Polynomial.coeff_eq_zero_of_natDegree_lt
                    rw [hm1.natDegree_pow, hX1_deg, mul_one]
                    exact hblt
                  rw [hzero, mul_zero]
              change P.coeff m - (P.comp (Polynomial.X + 1)).coeff m = 0
              rw [hcomp_coeff, sub_self]
            omega
  refine ⟨hpoly, fun {K m} hm => ?_⟩
  have h := hpoly K (Polynomial.X ^ m) (Or.inr (by simpa using hm))
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using h

/-! ## §5. SU(3) Saddle Maxwell Contrast, Discrete Helmholtz & Pressure (`decay-su3-saddle.md`) -/

/-- Exact 4D free Maxwell exterior-square reflection sum, contrast asymptote `56 d / (π⁴ t^{10})`,
periodic discrete Helmholtz Green function `g_k(j)`, and pressure cancellation `40 d log β`
(`docs/ym/wightman/decay-su3-saddle.md`):
1. For `z = (t, x, 0, 0)` with `r² = t² + x² > 0` and reflection `R = I - 2 z zᵀ / r²`,
   the exterior-square signed Frobenius sum over the 6 oriented coordinate planes equals
   `8 (1 - 2 t² / r²)² - 2`;
2. With `C(t, x) = (4 d / (π⁴ (t² + x²)⁴)) ((1 - 2 t² / (t² + x²))² - 1 / 4)`,
   `t^{10} * 2 * (C(t, 0) - C(t, 1)) → 56 * d / π⁴` as `t → +∞`;
3. For `ω > 0`, `M ≥ 2`, `g(j) = (e^{-j ω} + e^{-(M - j) ω}) / (2 sinh ω (1 - e^{-M ω}))`:
   `-g(j - 1) + 2 cosh ω g(j) - g(j + 1) = 0` for `0 < j < M` and
   `-g(M - 1) + 2 cosh ω g(0) - g(1) = 1`;
4. Extensive pressure cancellation:
   `81 (c₀ (2 L)⁴ + (d / 2) log β) - (c₀ (6 L)⁴ + (d / 2) log β) = 40 d log β`. -/
theorem su3_saddle_maxwell_helmholtz_and_pressure :
    (∀ {t x : ℝ}, t ^ 2 + x ^ 2 ≠ 0 →
      let r2 := t ^ 2 + x ^ 2
      let z : Fin 4 → ℝ := ![t, x, 0, 0]
      let R : Fin 4 → Fin 4 → ℝ := fun i j => (if i = j then 1 else 0) - 2 * z i * z j / r2
      let planes : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
      let sgn : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
      let K : Fin 6 → Fin 6 → ℝ := fun a b =>
        R (planes a).1 (planes b).1 * R (planes a).2 (planes b).2 -
        R (planes a).1 (planes b).2 * R (planes a).2 (planes b).1
      ∑ a : Fin 6, ∑ b : Fin 6, sgn a * sgn b * (K a b) ^ 2 =
        8 * (1 - 2 * t ^ 2 / r2) ^ 2 - 2) ∧
    (∀ d : ℝ,
      let C : ℝ → ℝ → ℝ := fun t x =>
        4 * d / (Real.pi ^ 4 * (t ^ 2 + x ^ 2) ^ 4) * ((1 - 2 * t ^ 2 / (t ^ 2 + x ^ 2)) ^ 2 - 1 / 4)
      Tendsto (fun t : ℝ => t ^ 10 * (2 * (C t 0 - C t 1))) atTop (𝓝 (56 * d / Real.pi ^ 4))) ∧
    (∀ {ω : ℝ} {M : ℕ}, 0 < ω → 2 ≤ M →
      let g : ℕ → ℝ := fun j =>
        (Real.exp (-(j : ℝ) * ω) + Real.exp (-((M : ℝ) - (j : ℝ)) * ω)) /
          (2 * Real.sinh ω * (1 - Real.exp (-(M : ℝ) * ω)))
      (∀ j : ℕ, 1 ≤ j → j < M → -g (j - 1) + 2 * Real.cosh ω * g j - g (j + 1) = 0) ∧
      (-g (M - 1) + 2 * Real.cosh ω * g 0 - g 1 = 1)) ∧
    (∀ c₀ L d β : ℝ,
      81 * (c₀ * (2 * L) ^ 4 + (d / 2) * Real.log β) -
        (c₀ * (6 * L) ^ 4 + (d / 2) * Real.log β) = 40 * d * Real.log β) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ => by ring⟩
  · intro t x hr2 r2 z R planes sgn K
    simp only [Fin.sum_univ_six, K, sgn, planes, R, z, r2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    norm_num
    field_simp [hr2]
    ring
  · intro d C
    -- Express `t^{10} * 2 * (C t 0 - C t 1)` explicitly in terms of `u = t^{-2} → 0`
    have hev : ∀ᶠ t : ℝ in atTop,
        t ^ 10 * (2 * (C t 0 - C t 1)) =
          (4 * d / Real.pi ^ 4) *
            ((14 + 21 * (t ^ 2)⁻¹ + 30 * ((t ^ 2)⁻¹) ^ 2 + (45 / 2) * ((t ^ 2)⁻¹) ^ 3 +
              9 * ((t ^ 2)⁻¹) ^ 4 + (3 / 2) * ((t ^ 2)⁻¹) ^ 5) /
              (1 + (t ^ 2)⁻¹) ^ 6) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ht_ne : t ≠ 0 := ht.ne'
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
      have ht2p1 : t ^ 2 + 1 ≠ 0 := by positivity
      have h1u : 1 + (t ^ 2)⁻¹ ≠ 0 := by positivity
      dsimp [C]
      field_simp [ht_ne, ht2_pos.ne', ht2p1, h1u, Real.pi_ne_zero]
      ring
    rw [tendsto_congr' hev]
    have hu : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hnum : Tendsto (fun t : ℝ =>
        14 + 21 * (t ^ 2)⁻¹ + 30 * ((t ^ 2)⁻¹) ^ 2 + (45 / 2) * ((t ^ 2)⁻¹) ^ 3 +
        9 * ((t ^ 2)⁻¹) ^ 4 + (3 / 2) * ((t ^ 2)⁻¹) ^ 5) atTop (𝓝 14) := by
      have h2 := hu.pow 2; have h3 := hu.pow 3; have h4 := hu.pow 4; have h5 := hu.pow 5
      simpa using (((((tendsto_const_nhds (x := (14 : ℝ))).add (hu.const_mul 21)).add
        (h2.const_mul 30)).add (h3.const_mul (45 / 2))).add (h4.const_mul 9)).add (h5.const_mul (3 / 2))
    have hden : Tendsto (fun t : ℝ => (1 + (t ^ 2)⁻¹) ^ 6) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu).pow 6
    have hlim := (hnum.div hden one_ne_zero).const_mul (4 * d / Real.pi ^ 4)
    have htarget : (4 * d / Real.pi ^ 4) * (14 / 1) = 56 * d / Real.pi ^ 4 := by ring
    rwa [htarget] at hlim
  · intro ω M hω hM g
    have hsinh_pos : 0 < Real.sinh ω := Real.sinh_pos_iff.mpr hω
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hexp_lt1 : Real.exp (-(M : ℝ) * ω) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hden_ne : 2 * Real.sinh ω * (1 - Real.exp (-(M : ℝ) * ω)) ≠ 0 := by
      have : 0 < 1 - Real.exp (-(M : ℝ) * ω) := by linarith
      positivity
    have hcosh_eq : 2 * Real.cosh ω = Real.exp ω + Real.exp (-ω) := by
      rw [Real.cosh_eq]; ring
    have hsinh_eq : 2 * Real.sinh ω = Real.exp ω - Real.exp (-ω) := by
      rw [Real.sinh_eq]; ring
    refine ⟨?_, ?_⟩
    · intro j hj1 hjM
      dsimp [g]
      have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
      have hjp1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hjm1, hjp1, show -((j : ℝ) - 1) * ω = -(j : ℝ) * ω + ω by ring,
        show -((M : ℝ) - ((j : ℝ) - 1)) * ω = -((M : ℝ) - (j : ℝ)) * ω + (-ω) by ring,
        show -((j : ℝ) + 1) * ω = -(j : ℝ) * ω + (-ω) by ring,
        show -((M : ℝ) - ((j : ℝ) + 1)) * ω = -((M : ℝ) - (j : ℝ)) * ω + ω by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      field_simp [hden_ne]
      rw [hcosh_eq]; ring
    · dsimp [g]
      have hMm1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hMm1, Nat.cast_zero, Nat.cast_one, neg_zero, zero_mul, Real.exp_zero, sub_zero,
        show -((M : ℝ) - 1) * ω = -(M : ℝ) * ω + ω by ring,
        show -((M : ℝ) - ((M : ℝ) - 1)) * ω = -ω by ring,
        show -(1 : ℝ) * ω = -ω by ring,
        Real.exp_add]
      -- Wait: simplify the numerator of `-g(M-1) + 2 cosh ω g(0) - g(1)`
      have hnum : -(Real.exp (-(M : ℝ) * ω) * Real.exp ω + Real.exp (-ω)) +
          2 * Real.cosh ω * (1 + Real.exp (-(M : ℝ) * ω)) -
          (Real.exp (-ω) + Real.exp (-(M : ℝ) * ω) * Real.exp ω) =
          2 * Real.sinh ω * (1 - Real.exp (-(M : ℝ) * ω)) := by
        rw [hcosh_eq, hsinh_eq]; ring
      rw [← neg_div, ← mul_div_assoc, ← add_div, ← sub_div, div_eq_one_iff_eq hden_ne]
      exact hnum

/-! ## §6. Positive-Time Excluded Band & Crossing Slope Obstruction (`positive-time.md`) -/

/-- Positive-time excluded-band spectral gap and crossing slope obstruction
(`docs/ym/wightman/positive-time.md`):
1. Excluded band: if `0 < q < 1`, `h > 0`, `f : ℕ → ℝ` satisfies `f j ≤ q^j * f 0` for all `j`,
   and `w * e^{-j h E} * (1 - e^{-h E}) ≤ f j` for all `j` with `0 < E < log(1 / q) / h`, then `w ≤ 0`.
2. Crossing slope obstruction: if `σ > 0`, `η > 0`, `D : ℕ → ℝ` is strictly increasing to `+∞`
   with `log (D N) / log (D (N - 1)) → 1`, `b : ℕ → ℝ` satisfies `b N / log (D N) → σ`, and
   `t : ℕ → ℝ` satisfies `t k → +∞` with `b_star k / log (t k) ≥ σ + η`, then choosing
   `γ = η / (2 * σ) > 0` and minimal `N_k` with `D (N_k) ≥ (t k)^(1 + γ)` gives
   eventually `b (N_k) < b_star k` AND `t k / D (N_k) → 0`. -/
theorem positive_time_excluded_band_and_slope :
    (∀ {q h E w : ℝ} (f : ℕ → ℝ),
      0 < q → q < 1 → 0 < h → 0 < E → E < Real.log (1 / q) / h →
      (∀ j : ℕ, f j ≤ q ^ j * f 0) →
      (∀ j : ℕ, w * Real.exp (-(j : ℝ) * h * E) * (1 - Real.exp (-h * E)) ≤ f j) →
      w ≤ 0) ∧
    (∀ {σ η : ℝ} (D b : ℕ → ℝ) (t b_star : ℕ → ℝ),
      0 < σ → 0 < η →
      (∀ N, 1 < D N) →
      StrictMono D →
      Tendsto D atTop atTop →
      Tendsto (fun N : ℕ => Real.log (D (N + 1)) / Real.log (D N)) atTop (𝓝 1) →
      Tendsto (fun N : ℕ => b N / Real.log (D N)) atTop (𝓝 σ) →
      Tendsto t atTop atTop →
      (∀ k, 1 < t k) →
      (∀ k, σ + η ≤ b_star k / Real.log (t k)) →
      ∃ N_seq : ℕ → ℕ,
        (∀ᶠ k in atTop, b (N_seq k) < b_star k) ∧
        Tendsto (fun k => t k / D (N_seq k)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · intro q h E w f hq0 hq1 hh hE0 hE_lt hdecay hlo
    by_contra hw
    push Not at hw
    have hEh_lt : h * E < Real.log (1 / q) := by
      rwa [lt_div_iff₀ hh, mul_comm] at hE_lt
    have hexp_gt : q < Real.exp (-h * E) := by
      have h1 : Real.exp (h * E) < 1 / q := by
        calc Real.exp (h * E) < Real.exp (Real.log (1 / q)) := Real.exp_lt_exp.mpr hEh_lt
          _ = 1 / q := Real.exp_log (one_div_pos.mpr hq0)
      rw [show -h * E = -(h * E) by ring, Real.exp_neg, ← one_div]
      have hpos : 0 < Real.exp (h * E) := Real.exp_pos _
      rw [lt_div_iff₀ hpos]
      rw [lt_div_iff₀ hq0] at h1
      linarith
    have hratio_gt1 : 1 < Real.exp (-h * E) / q := (one_lt_div hq0).mpr hexp_gt
    have hc_pos : 0 < w * (1 - Real.exp (-h * E)) := by
      have hlt1 : Real.exp (-h * E) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact mul_pos hw (by linarith)
    have hbound : ∀ j : ℕ, w * (1 - Real.exp (-h * E)) * (Real.exp (-h * E) / q) ^ j ≤ f 0 := fun j => by
      have h1 := (hlo j).trans (hdecay j)
      have hexp_j : Real.exp (-(j : ℝ) * h * E) = (Real.exp (-h * E)) ^ j := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hexp_j] at h1
      rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hq0 j)]
      linarith
    have hlim : Tendsto (fun j : ℕ => w * (1 - Real.exp (-h * E)) * (Real.exp (-h * E) / q) ^ j)
        atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hratio_gt1).const_mul_atTop hc_pos
    rcases (Filter.tendsto_atTop.mp hlim (f 0 + 1)).exists with ⟨j, hj⟩
    linarith [hbound j]
  · intro σ η D b t b_star hσ hη hD1 hD_mono hD_top hD_gentle hb_lim ht_top ht1 hb_star
    set γ : ℝ := η / (2 * σ)
    have hγ_pos : 0 < γ := by positivity
    -- Choose `N_seq k` as the least `N` with `D N ≥ (t k)^(1 + γ)`
    have hexists : ∀ k : ℕ, ∃ N : ℕ, (t k) ^ (1 + γ) ≤ D N := fun k =>
      (Filter.tendsto_atTop.mp hD_top ((t k) ^ (1 + γ))).exists
    classical
    let N_seq : ℕ → ℕ := fun k => Nat.find (hexists k)
    have hN_ge : ∀ k, (t k) ^ (1 + γ) ≤ D (N_seq k) := fun k => Nat.find_spec (hexists k)
    have hN_min : ∀ k, 0 < N_seq k → D (N_seq k - 1) < (t k) ^ (1 + γ) := fun k hpos => by
      by_contra h
      push Not at h
      exact Nat.find_min (hexists k) (Nat.sub_lt hpos one_pos) h
    -- Show `N_seq k → ∞`
    have hN_top : Tendsto N_seq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hpow_top : Tendsto (fun k => (t k) ^ (1 + γ)) atTop atTop :=
        (tendsto_rpow_atTop (by positivity : 0 < 1 + γ)).comp ht_top
      filter_upwards [Filter.tendsto_atTop.mp hpow_top (D M + 1)] with k hk
      by_contra hlt
      push Not at hlt
      have hle : D (N_seq k) ≤ D M := hD_mono.monotone hlt.le
      linarith [hN_ge k]
    refine ⟨N_seq, ?_, ?_⟩
    · -- Show eventually `b (N_seq k) < b_star k`
      -- Since `(1 + γ) * σ = σ + η / 2 < σ + η`, pick `ε₁, ε₂` small enough
      have hprod_lt : (1 + γ) * σ < σ + η := by
        dsimp [γ]; field_simp [hσ.ne']; linarith
      -- Use `log D(N_k) / log D(N_k - 1) → 1` and `b(N_k) / log D(N_k) → σ`
      have hN_gt0 : ∀ᶠ k in atTop, 1 ≤ N_seq k := Filter.tendsto_atTop.mp hN_top 1
      have hN_sub_top : Tendsto (fun k => N_seq k - 1) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro M
        filter_upwards [Filter.tendsto_atTop.mp hN_top (M + 1)] with k hk
        omega
      -- Choose `δ > 0` with `(σ + δ) * (1 + δ) * (1 + γ) < σ + η`
      have hcont_lim : Tendsto (fun x : ℝ => (σ + x) * (1 + x) * (1 + γ)) (𝓝 0) (𝓝 ((1 + γ) * σ)) := by
        have h1 : Continuous (fun x : ℝ => (σ + x) * (1 + x) * (1 + γ)) := by fun_prop
        simpa [add_zero, mul_one, mul_comm] using h1.tendsto 0
      have hδ_ev := (tendsto_order.mp hcont_lim).2 (σ + η) hprod_lt
      rw [Metric.eventually_nhds_iff] at hδ_ev
      rcases hδ_ev with ⟨r, hr_pos, hr_prop⟩
      set δ := r / 2
      have hδ_pos : 0 < δ := half_pos hr_pos
      have hδ_lt : (σ + δ) * (1 + δ) * (1 + γ) < σ + η := by
        apply hr_prop
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp [δ]; linarith
      have hb_ev : ∀ᶠ k in atTop, b (N_seq k) / Real.log (D (N_seq k)) < σ + δ :=
        hN_top.eventually ((tendsto_order.mp hb_lim).2 (σ + δ) (by linarith))
      have hratio_ev : ∀ᶠ k in atTop,
          Real.log (D (N_seq k - 1 + 1)) / Real.log (D (N_seq k - 1)) < 1 + δ :=
        hN_sub_top.eventually ((tendsto_order.mp hD_gentle).2 (1 + δ) (by linarith))
      filter_upwards [hN_gt0, hb_ev, hratio_ev] with k hk1 hbk hratk
      have hsucc : N_seq k - 1 + 1 = N_seq k := Nat.sub_add_cancel hk1
      rw [hsucc] at hratk
      have hlog_t : 0 < Real.log (t k) := Real.log_pos (ht1 k)
      have hlog_DN : 0 < Real.log (D (N_seq k)) := Real.log_pos (hD1 (N_seq k))
      have hlog_DNm1 : 0 < Real.log (D (N_seq k - 1)) := Real.log_pos (hD1 (N_seq k - 1))
      have hDNm1_lt : Real.log (D (N_seq k - 1)) < (1 + γ) * Real.log (t k) := by
        have hlt := hN_min k hk1
        have hDpos : 0 < D (N_seq k - 1) := lt_trans zero_lt_one (hD1 _)
        have htpos : 0 < t k := lt_trans zero_lt_one (ht1 k)
        calc Real.log (D (N_seq k - 1))
            < Real.log ((t k) ^ (1 + γ)) := Real.log_lt_log hDpos hlt
          _ = (1 + γ) * Real.log (t k) := Real.log_rpow htpos (1 + γ)
      have hlog_DN_lt : Real.log (D (N_seq k)) < (1 + δ) * ((1 + γ) * Real.log (t k)) := by
        have h1 : Real.log (D (N_seq k)) < (1 + δ) * Real.log (D (N_seq k - 1)) :=
          (div_lt_iff₀ hlog_DNm1).mp hratk
        have h2 : (1 + δ) * Real.log (D (N_seq k - 1)) < (1 + δ) * ((1 + γ) * Real.log (t k)) :=
          mul_lt_mul_of_pos_left hDNm1_lt (by linarith)
        exact lt_trans h1 h2
      have hbk_lt : b (N_seq k) < (σ + δ) * Real.log (D (N_seq k)) :=
        (div_lt_iff₀ hlog_DN).mp hbk
      have hbstar_ge : (σ + η) * Real.log (t k) ≤ b_star k :=
        (le_div_iff₀ hlog_t).mp (hb_star k)
      have h1 : (σ + δ) * Real.log (D (N_seq k)) < (σ + δ) * ((1 + δ) * ((1 + γ) * Real.log (t k))) :=
        mul_lt_mul_of_pos_left hlog_DN_lt (by linarith)
      have h2 : (σ + δ) * ((1 + δ) * ((1 + γ) * Real.log (t k))) < (σ + η) * Real.log (t k) := by
        have := mul_lt_mul_of_pos_right hδ_lt hlog_t
        linarith
      linarith
    · -- Show `t k / D (N_seq k) → 0` via `0 ≤ t k / D (N_seq k) ≤ (t k)^(-γ) → 0`
      have hupper : Tendsto (fun k => (t k) ^ (-γ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hγ_pos).comp ht_top
      refine squeeze_zero (fun k => div_nonneg (lt_trans zero_lt_one (ht1 k)).le
        (lt_trans zero_lt_one (hD1 (N_seq k))).le) (fun k => ?_) hupper
      have ht_pos : 0 < t k := lt_trans zero_lt_one (ht1 k)
      have hD_pos : 0 < D (N_seq k) := lt_trans zero_lt_one (hD1 (N_seq k))
      have hpow_pos : 0 < (t k) ^ (1 + γ) := Real.rpow_pos_of_pos ht_pos _
      calc t k / D (N_seq k)
          ≤ t k / (t k) ^ (1 + γ) := div_le_div_of_nonneg_left ht_pos.le hpow_pos (hN_ge k)
        _ = (t k) ^ (-γ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (t k)]
            rw [← Real.rpow_sub ht_pos]; congr 1; ring

end YMMassGap.DecayCountermodelsAnalytic
