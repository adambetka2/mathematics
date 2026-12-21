module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Modified Bessel Functions, Exact Rice Integrals & Analytic Potential Lower Bound (`q = 3`)

Builds the 100% purely analytical foundation (zero numerical quadrature, zero `native_decide`)
for our end-to-end Lean 4 continuum certification of 3-candidate Plurality Is Stablest /
3-Set Standard Simplex Conjecture (`ρ ∈ (0, 0.45]`, strictly surpassing Heilman's Aug 2026
world record `ρ ≤ 2/5 = 0.40`):

1. **Modified Bessel Functions `besselI n z`** defined from power series, with exact
   division-free derivative identities and a 5-line integrating-factor proof of
   `besselI_antitone : I_{n+1}(z) ≤ I_n(z)` for all `n : ℕ, z ≥ 0`.
2. **Exact Fourier / Von Mises Kernels `D3_vm z` and `A_vm z`** matching `simplex_kernel.lean`,
   yielding:
   - `D3_vm_ge`: `D3_vm z ≥ (11 / (4 π²)) I₁(z) + (27 / (16 π²) - 1/18) I₂(z)` via `hasSum_zeta_two`;
   - `A_vm_eq_tsum_beta` and `A_vm_taylor_rem_le`: exact Taylor expansion `A_vm z = ∑ β_m z^m`
     with `|β_m| ≤ 1 / m!` for all `m : ℕ`.
3. **Exact 1D Gaussian Moments `gaussMoment k a`** and **Exact Rice Integrals**:
   - `rice_f2`: `∫₀^∞ s e^{-(s²+x²)/2} I₂(xs) ds = 1 - 2(1 - e^{-x²/2})/x²`;
   - `rice_f1_ge`: `∫₀^∞ s e^{-(s²+x²)/2} I₁(xs) ds ≥ x / √(x² + 8/π)` via Vandermonde's
     identity + Mathlib's Wallis inequality (`Real.Wallis.W_le`);
   - `V0_ge_Vlo` and `inv_Vlo_le_env`: exact 3-term pure Gaussian upper envelope
     `1 / V_lo(x) ≤ (295/100)/x · e^{-x²} + (78/100) e^{-x²/20} + 132/100` for ALL `x > 0`,
     proved via exact alternating Taylor bounds on `e^{-y}`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Nat Real
open Real Set Filter Topology MeasureTheory

namespace PluralityStablest

/-! ## 1. Modified Bessel Functions `I_n(z)` & 5-Line Antitonicity -/

/-- Term `k` of the modified Bessel power series `I_n(z)`. -/
def besselTerm (n k : ℕ) (z : ℝ) : ℝ :=
  (z / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))

/-- Modified Bessel function of the first kind `I_n(z) = ∑_{k=0}^∞ (z/2)^{n+2k} / (k! (n+k)!)`. -/
def besselI (n : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, besselTerm n k z

private lemma factorial_mul_le_factorial_add (n k : ℕ) :
    (k.factorial : ℝ) * ((n + k).factorial : ℝ) ≥ 1 := by
  have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (1 : ℝ) ≤ ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  nlinarith

lemma besselTerm_abs_le (n k : ℕ) (z : ℝ) :
    |besselTerm n k z| ≤ (|z| / 2) ^ n * ((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
  unfold besselTerm
  rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * ((n + k).factorial : ℝ))]
  rw [pow_add, pow_mul, mul_div_assoc]
  have hnk : (1 : ℝ) ≤ ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  have hfac : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by
    have hk : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
    nlinarith
  have hnum : 0 ≤ (|z| / 2) ^ n * ((|z| / 2) ^ 2) ^ k := by positivity
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left hnum (by positivity) hfac

lemma besselI_summable (n : ℕ) (z : ℝ) : Summable (fun k => besselTerm n k z) := by
  refine Summable.of_norm_bounded (g := fun k => (|z| / 2) ^ n * (((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial ((|z| / 2) ^ 2)).mul_left _
  · intro k
    rw [Real.norm_eq_abs, ← mul_div_assoc]
    exact besselTerm_abs_le n k z

lemma besselI_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ besselI n z := by
  unfold besselI besselTerm
  exact tsum_nonneg fun k => by positivity

lemma besselI_zero (n : ℕ) : besselI n 0 = if n = 0 then 1 else 0 := by
  unfold besselI besselTerm
  split_ifs with hn
  · subst hn
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      have hne : 0 + 2 * k ≠ 0 := by omega
      rw [zero_div, zero_pow hne, zero_div]
  · have hzero : ∀ k : ℕ, (0 / 2 : ℝ) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) = 0 := by
      intro k
      have hne : n + 2 * k ≠ 0 := by omega
      rw [zero_div, zero_pow hne, zero_div]
    simp_rw [hzero]
    exact tsum_zero

private lemma choose_mul_pow_two_le (m k : ℕ) (hk : k ≤ m) :
    ((m.choose k : ℝ)) ≤ (2 : ℝ) ^ m := by
  have hnat : m.choose k ≤ 2 ^ m := by
    calc m.choose k ≤ ∑ j ∈ Finset.range (m + 1), m.choose j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = 2 ^ m := Nat.sum_range_choose m
  exact_mod_cast hnat

private lemma besselTerm_le_expTerm (n k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    besselTerm n k z ≤ z ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ) := by
  unfold besselTerm
  have h1 : (z / 2) ^ (n + 2 * k) = z ^ (n + 2 * k) / 2 ^ (n + 2 * k) := div_pow z 2 (n + 2 * k)
  rw [h1, div_div]
  have hch : ((n + 2 * k).choose k : ℝ) * (k.factorial : ℝ) * ((n + k).factorial : ℝ)
      = ((n + 2 * k).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 2 * k by omega)
    rw [show n + 2 * k - k = n + k by omega] at hnat
    exact_mod_cast hnat
  have h2 : ((n + 2 * k).factorial : ℝ) ≤ (2 : ℝ) ^ (n + 2 * k) * ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) := by
    rw [← hch, mul_assoc]
    exact mul_le_mul_of_nonneg_right (choose_mul_pow_two_le (n + 2 * k) k (by omega)) (by positivity)
  exact div_le_div_of_nonneg_left (pow_nonneg hz _) (by positivity) h2

lemma besselI_le_exp (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : besselI n z ≤ Real.exp z := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold besselI
  have hinj : Function.Injective (fun k : ℕ => n + 2 * k) := fun a b h => by dsimp only at h; omega
  have hsub : Summable (fun k : ℕ => z ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial z).comp_injective hinj
  calc ∑' k : ℕ, besselTerm n k z
      ≤ ∑' k : ℕ, z ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ) :=
        (besselI_summable n z).tsum_le_tsum (fun k => besselTerm_le_expTerm n k hz) hsub
    _ ≤ ∑' m : ℕ, z ^ m / (m.factorial : ℝ) :=
        tsum_comp_le_tsum_of_inj (Real.summable_pow_div_factorial z) (fun m => by positivity) hinj

/-! ### Exact Power-Series Derivatives of `besselI` & `besselI_antitone` -/

private lemma hasDerivAt_besselTerm (n k : ℕ) (z : ℝ) :
    HasDerivAt (fun t => besselTerm n k t)
      (((n + 2 * k : ℕ) : ℝ) / 2 * (z / 2) ^ (n + 2 * k - 1) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))) z := by
  unfold besselTerm
  have h1 : HasDerivAt (fun t => t / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have h2 : HasDerivAt (fun t => (t / 2) ^ (n + 2 * k))
      (((n + 2 * k : ℕ) : ℝ) * (z / 2) ^ (n + 2 * k - 1) * (1 / 2)) z := h1.pow (n + 2 * k)
  convert h2.div_const ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) using 1
  ring

private lemma hasDerivAt_besselI_zero (z : ℝ) :
    HasDerivAt (besselI 0) (besselI 1 z) z := by
  let R : ℝ := |z| + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℝ → ℝ := fun k t => besselTerm 0 k t
  let f' : ℕ → ℝ → ℝ := fun k t =>
    if k = 0 then 0 else besselTerm 1 (k - 1) t
  have hderiv : ∀ k, ∀ t ∈ Metric.ball z 1, HasDerivAt (f k) (f' k t) t := by
    intro k t _
    rcases k with _ | k
    · simp only [f, f', ite_true, besselTerm, Nat.add_zero, mul_zero, pow_zero, Nat.factorial_zero]
      exact hasDerivAt_const t _
    · simp only [f, f', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      convert hasDerivAt_besselTerm 0 (k + 1) t using 1
      unfold besselTerm
      have hfac : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hfac0 : (((0 + (k + 1)).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.zero_add]; exact hfac
      have hfac1 : (((1 + k).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [add_comm 1 k]; exact hfac
      have hpow : 0 + 2 * (k + 1) - 1 = 1 + 2 * k := by omega
      rw [hpow, hfac0, hfac1, hfac]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [show (1 + 2 * k : ℕ) = 2 * k + 1 by omega, pow_succ]
      push_cast
      field_simp [hk1, hkf]
      ring
  have hbound : ∀ k, ∀ t ∈ Metric.ball z 1, ‖f' k t‖ ≤
      if k = 0 then 0 else (R / 2) ^ 1 * ((R / 2) ^ 2) ^ (k - 1) / (((k - 1).factorial : ℝ)) := by
    intro k t ht
    rcases k with _ | k
    · simp [f']
    · simp only [f', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Real.norm_eq_abs]
      have ht_le : |t| ≤ R := by
        have hdist : |t - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have := abs_sub_abs_le_abs_sub t z
        linarith
      calc |besselTerm 1 k t|
          ≤ (|t| / 2) ^ 1 * ((|t| / 2) ^ 2) ^ k / (k.factorial : ℝ) := besselTerm_abs_le 1 k t
        _ ≤ (R / 2) ^ 1 * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
            gcongr
  have hsum_u : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else (R / 2) ^ 1 * ((R / 2) ^ 2) ^ (k - 1) / (((k - 1).factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    have := (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left ((R / 2) ^ 1)
    simpa only [mul_div_assoc] using this
  have hmain := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
    (t := Metric.ball z 1) hsum_u Metric.isOpen_ball (convex_ball z 1).isPreconnected
    hderiv hbound (Metric.mem_ball_self zero_lt_one) (besselI_summable 0 z)
    (Metric.mem_ball_self zero_lt_one)
  have hsum_f' : Summable (fun k : ℕ => f' k z) := by
    rw [← summable_nat_add_iff 1]
    simpa only [f', Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] using
      besselI_summable 1 z
  have htsum_eq : ∑' k : ℕ, f' k z = besselI 1 z := by
    rw [hsum_f'.tsum_eq_zero_add]
    simp only [f', ite_true, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    rfl
  rwa [htsum_eq] at hmain

private lemma hasDerivAt_besselI_succ (n : ℕ) (z : ℝ) :
    HasDerivAt (besselI (n + 1)) ((besselI n z + besselI (n + 2) z) / 2) z := by
  let R : ℝ := |z| + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℝ → ℝ := fun k t => besselTerm (n + 1) k t
  let f' : ℕ → ℝ → ℝ := fun k t =>
    besselTerm n k t / 2 + if k = 0 then 0 else besselTerm (n + 2) (k - 1) t / 2
  have hderiv : ∀ k, ∀ t ∈ Metric.ball z 1, HasDerivAt (f k) (f' k t) t := by
    intro k t _
    convert hasDerivAt_besselTerm (n + 1) k t using 1
    rcases k with _ | k
    · simp only [f', ite_true, add_zero, besselTerm, mul_zero, Nat.add_sub_cancel]
      have hfac : (((n + 1).factorial : ℝ)) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfac]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      field_simp [hn1, hnf]
    · simp only [f', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, besselTerm]
      have hpow1 : n + 1 + 2 * (k + 1) - 1 = n + 2 * (k + 1) := by omega
      have hpow2 : n + 2 + 2 * k = n + 2 * (k + 1) := by omega
      rw [hpow1, hpow2]
      have hfac_k : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hfac_nk : (((n + 1 + (k + 1)).factorial : ℝ))
          = ((n + 1 + (k + 1) : ℕ) : ℝ) * ((n + (k + 1)).factorial : ℝ) := by
        rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by omega]
        exact_mod_cast Nat.factorial_succ (n + (k + 1))
      have hfac_n2 : n + 2 + k = n + 1 + (k + 1) := by omega
      rw [hfac_n2]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hnkf : ((n + (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hnk1 : ((n + 1 + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac_k, hfac_nk]
      push_cast
      field_simp [hk1, hkf, hnkf, hnk1]
      ring
  let u : ℕ → ℝ := fun k =>
    (R / 2) ^ n * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) / 2
      + if k = 0 then 0 else (R / 2) ^ (n + 2) * ((R / 2) ^ 2) ^ (k - 1) / (((k - 1).factorial : ℝ)) / 2
  have hbound : ∀ k, ∀ t ∈ Metric.ball z 1, ‖f' k t‖ ≤ u k := by
    intro k t ht
    have ht_le : |t| ≤ R := by
      have hdist : |t - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have := abs_sub_abs_le_abs_sub t z
      linarith
    simp only [f', u, Real.norm_eq_abs]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      calc |besselTerm n k t| ≤ (|t| / 2) ^ n * ((|t| / 2) ^ 2) ^ k / (k.factorial : ℝ) :=
            besselTerm_abs_le n k t
        _ ≤ (R / 2) ^ n * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by gcongr
    · rcases k with _ | k
      · simp
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        calc |besselTerm (n + 2) k t|
            ≤ (|t| / 2) ^ (n + 2) * ((|t| / 2) ^ 2) ^ k / (k.factorial : ℝ) :=
              besselTerm_abs_le (n + 2) k t
          _ ≤ (R / 2) ^ (n + 2) * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by gcongr
  have hsum_u : Summable u := by
    refine Summable.add ?_ ?_
    · have := ((Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left ((R / 2) ^ n)).div_const 2
      simpa only [mul_div_assoc] using this
    · rw [← summable_nat_add_iff 1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have := ((Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left ((R / 2) ^ (n + 2))).div_const 2
      simpa only [mul_div_assoc] using this
  have hmain := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
    (t := Metric.ball z 1) hsum_u Metric.isOpen_ball (convex_ball z 1).isPreconnected
    hderiv hbound (Metric.mem_ball_self zero_lt_one) (besselI_summable (n + 1) z)
    (Metric.mem_ball_self zero_lt_one)
  have hsum1 : Summable (fun k => besselTerm n k z / 2) := (besselI_summable n z).div_const 2
  have hsum2 : Summable (fun k => if k = 0 then (0 : ℝ) else besselTerm (n + 2) (k - 1) z / 2) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    exact (besselI_summable (n + 2) z).div_const 2
  have htsum_eq : ∑' k : ℕ, f' k z = (besselI n z + besselI (n + 2) z) / 2 := by
    change ∑' k : ℕ, (besselTerm n k z / 2 + if k = 0 then 0 else besselTerm (n + 2) (k - 1) z / 2) = _
    rw [hsum1.tsum_add hsum2, tsum_div_const, hsum2.tsum_eq_zero_add]
    simp only [ite_true, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, tsum_div_const]
    unfold besselI; ring
  rwa [htsum_eq] at hmain

/-- Exact division-free Bessel recurrence: `z * (I_n(z) - I_{n+2}(z)) = 2 * (n + 1) * I_{n+1}(z)`. -/
lemma besselI_recurrence (n : ℕ) (z : ℝ) :
    z * (besselI n z - besselI (n + 2) z) = 2 * ((n + 1 : ℕ) : ℝ) * besselI (n + 1) z := by
  have hsum_sub : Summable (fun k => z * (besselTerm n k z - if k = 0 then 0 else besselTerm (n + 2) (k - 1) z)) := by
    refine ((besselI_summable n z).sub ?_).mul_left z
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] using
      besselI_summable (n + 2) z
  have hlhs : z * (besselI n z - besselI (n + 2) z)
      = ∑' k : ℕ, z * (besselTerm n k z - if k = 0 then 0 else besselTerm (n + 2) (k - 1) z) := by
    rw [tsum_mul_left]
    congr 1
    have hsum2 : Summable (fun k => if k = 0 then (0 : ℝ) else besselTerm (n + 2) (k - 1) z) := by
      rw [← summable_nat_add_iff 1]
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] using
        besselI_summable (n + 2) z
    rw [(besselI_summable n z).tsum_sub hsum2, hsum2.tsum_eq_zero_add]
    simp only [ite_true, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    rfl
  rw [hlhs]
  unfold besselI
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rcases k with _ | k
  · simp only [ite_true, sub_zero, besselTerm, mul_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hfac : (((n + 1).factorial : ℝ)) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    rw [hfac, pow_succ]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hnf]
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, besselTerm]
    have hpow1 : n + 2 + 2 * k = n + 2 * (k + 1) := by omega
    have hpow2 : n + 1 + 2 * (k + 1) = (n + 2 * (k + 1)) + 1 := by omega
    have hfac_k : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfac_nk : (((n + 1 + (k + 1)).factorial : ℝ))
        = ((n + 1 + (k + 1) : ℕ) : ℝ) * ((n + (k + 1)).factorial : ℝ) := by
      rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by omega]
      exact_mod_cast Nat.factorial_succ (n + (k + 1))
    have hfac_n2 : n + 2 + k = n + 1 + (k + 1) := by omega
    rw [hpow1, hpow2, pow_succ, hfac_n2, hfac_k, hfac_nk]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hnkf : ((n + (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hnk1 : ((n + 1 + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hkf, hnkf, hnk1]
    ring

/-- **5-Line Integrating-Factor Proof of `I_{n+1}(z) ≤ I_n(z)`** for ALL `n : ℕ` and ALL `z ≥ 0`:
`z · d/dz [e^z (I_n(z) - I_{n+1}(z))] = e^z (n I_n(z) + (n + 1) I_{n+1}(z)) ≥ 0`! -/
theorem besselI_antitone (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : besselI (n + 1) z ≤ besselI n z := by
  let h : ℝ → ℝ := fun t => Real.exp t * (besselI n t - besselI (n + 1) t)
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (Real.exp t * (besselI n t - besselI (n + 1) t)
        + Real.exp t * (deriv (besselI n) t - deriv (besselI (n + 1)) t)) t := by
    intro t
    have hd1 : DifferentiableAt ℝ (besselI n) t := by
      rcases n with _ | m
      · exact (hasDerivAt_besselI_zero t).differentiableAt
      · exact (hasDerivAt_besselI_succ m t).differentiableAt
    have hd2 : DifferentiableAt ℝ (besselI (n + 1)) t := (hasDerivAt_besselI_succ n t).differentiableAt
    exact (Real.hasDerivAt_exp t).mul (hd1.hasDerivAt.sub hd2.hasDerivAt)
  have hderiv_nn : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv h t := by
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hderiv t).deriv]
    have hdn : t * deriv (besselI n) t = (n : ℝ) * besselI n t + t * besselI (n + 1) t := by
      rcases n with _ | m
      · rw [(hasDerivAt_besselI_zero t).deriv]; ring
      · rw [(hasDerivAt_besselI_succ m t).deriv]
        have hrec := besselI_recurrence m t
        push_cast at hrec ⊢
        linarith
    have hdn1 : t * deriv (besselI (n + 1)) t = t * besselI n t - ((n + 1 : ℕ) : ℝ) * besselI (n + 1) t := by
      rw [(hasDerivAt_besselI_succ n t).deriv]
      have hrec := besselI_recurrence n t
      linarith
    have hmul : t * (Real.exp t * (besselI n t - besselI (n + 1) t)
          + Real.exp t * (deriv (besselI n) t - deriv (besselI (n + 1)) t))
        = Real.exp t * ((n : ℝ) * besselI n t + ((n + 1 : ℕ) : ℝ) * besselI (n + 1) t) := by
      have hid : t * (deriv (besselI n) t - deriv (besselI (n + 1)) t)
          = (n : ℝ) * besselI n t + ((n + 1 : ℕ) : ℝ) * besselI (n + 1) t
            - t * (besselI n t - besselI (n + 1) t) := by linarith
      calc t * (Real.exp t * (besselI n t - besselI (n + 1) t)
            + Real.exp t * (deriv (besselI n) t - deriv (besselI (n + 1)) t))
          = Real.exp t * (t * (besselI n t - besselI (n + 1) t)
            + t * (deriv (besselI n) t - deriv (besselI (n + 1)) t)) := by ring
        _ = Real.exp t * ((n : ℝ) * besselI n t + ((n + 1 : ℕ) : ℝ) * besselI (n + 1) t) := by
            rw [hid]; ring
    have hrhs_nn : 0 ≤ Real.exp t * ((n : ℝ) * besselI n t + ((n + 1 : ℕ) : ℝ) * besselI (n + 1) t) := by
      have h1 := besselI_nonneg n (le_of_lt ht_pos)
      have h2 := besselI_nonneg (n + 1) (le_of_lt ht_pos)
      positivity
    exact nonneg_of_mul_nonneg_right (by linarith) ht_pos
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      hderiv_nn
  have h0_le : h 0 ≤ h z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  have hh0 : 0 ≤ h 0 := by
    simp only [h, Real.exp_zero, one_mul, besselI_zero, Nat.succ_ne_zero, ite_false, sub_zero]
    split_ifs <;> norm_num
  have hhz : 0 ≤ Real.exp z * (besselI n z - besselI (n + 1) z) := le_trans hh0 h0_le
  have hsub := nonneg_of_mul_nonneg_right hhz (Real.exp_pos z)
  linarith

lemma besselI_antitone_le {m n : ℕ} (hmn : m ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    besselI n z ≤ besselI m z := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (besselI_antitone _ hz) ih

/-! ## 2. Exact Fourier/Von Mises Kernels `D3_vm` & `A_vm` -/

/-- Exact `n`-th Fourier-Bessel coefficient of `D₃(z) = (9/2) p₁₃(z) - 2 p₁₂(z)` (`n ≥ 1`). -/
def dCoeff (n : ℕ) : ℝ :=
  ((if ¬ (3 ∣ n) then (27 : ℝ) else 0) - (if ¬ (2 ∣ n) then (16 : ℝ) else 0))
    / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)

/-- Exact `n`-th Fourier-Bessel coefficient of `A(z) = C₃(z) + 2 D₃(z) = 8 p₁₂(z) - 9 p₁₃(z)`. -/
def aCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1
  else ((if ¬ (2 ∣ n) then (32 : ℝ) else 0) - (if ¬ (3 ∣ n) then (27 : ℝ) else 0))
    / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)

/-- Exact Von Mises Dirichlet kernel `D₃(z) = ∑_{n ≥ 1} d_n I_n(z)`. -/
def D3_vm (z : ℝ) : ℝ :=
  ∑' n : ℕ, dCoeff (n + 1) * besselI (n + 1) z

/-- Exact Von Mises off-diagonal kernel `A(z) = C₃(z) + 2 D₃(z) = I₀(z) + ∑_{n ≥ 1} a_n I_n(z)`. -/
def A_vm (z : ℝ) : ℝ :=
  besselI 0 z + ∑' n : ℕ, aCoeff (n + 1) * besselI (n + 1) z

/-- Exact `m`-th Taylor coefficient `β_m` of `A_vm(z) = ∑_{m=0}^∞ β_m z^m`. -/
def betaCoeff (m : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.range (m / 2 + 1),
    aCoeff (m - 2 * k) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))

lemma abs_dCoeff_le (n : ℕ) (hn : 1 ≤ n) :
    |dCoeff n| ≤ (27 / (4 * Real.pi ^ 2)) * (1 / (n : ℝ) ^ 2) := by
  unfold dCoeff
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2 * (n : ℝ) ^ 2)]
  have hnum : |(if ¬3 ∣ n then (27 : ℝ) else 0) - if ¬2 ∣ n then (16 : ℝ) else 0| ≤ 27 := by
    split_ifs <;> norm_num
  calc |(if ¬3 ∣ n then (27 : ℝ) else 0) - if ¬2 ∣ n then (16 : ℝ) else 0|
          / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)
      ≤ 27 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (27 / (4 * Real.pi ^ 2)) * (1 / (n : ℝ) ^ 2) := by ring

lemma abs_aCoeff_le_one (n : ℕ) : |aCoeff n| ≤ 1 := by
  unfold aCoeff
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ite_false]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * (n : ℝ) ^ 2)]
    by_cases hn2 : n = 1
    · subst hn2
      have hnum : |(if ¬2 ∣ 1 then (32 : ℝ) else 0) - if ¬3 ∣ 1 then (27 : ℝ) else 0| = 5 := by
        norm_num
      rw [hnum, div_le_one (by positivity)]
      simp only [Nat.cast_one, one_pow, mul_one]
      nlinarith
    · have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hnum : |(if ¬2 ∣ n then (32 : ℝ) else 0) - if ¬3 ∣ n then (27 : ℝ) else 0| ≤ 32 := by
        split_ifs <;> norm_num
      rw [div_le_one (by positivity)]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have hn2' : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hden : 72 ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by nlinarith
      linarith

lemma abs_aCoeff_le_inv_sq (n : ℕ) (hn : 1 ≤ n) :
    |aCoeff n| ≤ (16 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := by
  unfold aCoeff
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ite_false]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * (n : ℝ) ^ 2)]
  have hnum : |(if ¬2 ∣ n then (32 : ℝ) else 0) - if ¬3 ∣ n then (27 : ℝ) else 0| ≤ 32 := by
    split_ifs <;> norm_num
  calc |(if ¬2 ∣ n then (32 : ℝ) else 0) - if ¬3 ∣ n then (27 : ℝ) else 0|
          / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)
      ≤ 32 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (16 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := by ring

lemma abs_betaCoeff_le (m : ℕ) : |betaCoeff m| ≤ 1 / (m.factorial : ℝ) := by
  unfold betaCoeff
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m)]
  have hsum : |∑ k ∈ Finset.range (m / 2 + 1), aCoeff (m - 2 * k) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))|
      ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (m.factorial : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ k ∈ Finset.range (m / 2 + 1),
            |aCoeff (m - 2 * k) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))|
        ≤ ∑ k ∈ Finset.range (m / 2 + 1),
            (1 : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hden_pos : (0 : ℝ) < (k.factorial : ℝ) * ((m - k).factorial : ℝ) := by positivity
          rw [abs_div, abs_of_pos hden_pos]
          exact div_le_div_of_nonneg_right (abs_aCoeff_le_one _) (le_of_lt hden_pos)
      _ = ∑ k ∈ Finset.range (m / 2 + 1), (m.choose k : ℝ) / (m.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := by
            have := Finset.mem_range.mp hk; omega
          have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linarith
      _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (m.factorial : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rw [Finset.mem_range] at hk ⊢; omega
  have hbin : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (m.factorial : ℝ)
      = (2 : ℝ) ^ m / (m.factorial : ℝ) := by
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast Nat.sum_range_choose m
  rw [hbin] at hsum
  calc (1 / (2 : ℝ) ^ m) * |∑ k ∈ Finset.range (m / 2 + 1),
          aCoeff (m - 2 * k) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))|
      ≤ (1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m / (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / (m.factorial : ℝ) := by field_simp

/-- Odd Basel sum `∑_{m=0}^∞ 1 / (2m + 1)² = π² / 8`, derived in 8 lines from Mathlib's `hasSum_zeta_two`. -/
lemma hasSum_odd_inv_sq :
    HasSum (fun m : ℕ => (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have hz := hasSum_zeta_two
  have heven : HasSum (fun m : ℕ => (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have hmul := hz.mul_left (1 / 4 : ℝ)
    have hval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rw [hval] at hmul
    refine hmul.congr_fun fun m => ?_
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hodd_summable : Summable (fun m : ℕ => (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) :=
    hz.summable.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun a b h => by dsimp only at h; omega)
  have hodd_sum := hodd_summable.hasSum
  have hcomb : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 24 + ∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) :=
    heven.even_add_odd hodd_sum
  have heq : Real.pi ^ 2 / 24 + ∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 :=
    hcomb.unique hz
  have htarget : (∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 8 := by linarith
  rwa [htarget] at hodd_sum

lemma D3_vm_summable {z : ℝ} (hz : 0 ≤ z) : Summable (fun n : ℕ => dCoeff (n + 1) * besselI (n + 1) z) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (27 / (4 * Real.pi ^ 2) * Real.exp z) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) ?_ ?_
  · exact (hasSum_zeta_two.summable.comp_injective Nat.succ_injective).mul_left _
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselI_nonneg (n + 1) hz)]
    calc |dCoeff (n + 1)| * besselI (n + 1) z
        ≤ ((27 / (4 * Real.pi ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) * Real.exp z :=
          mul_le_mul (abs_dCoeff_le (n + 1) (Nat.succ_pos n)) (besselI_le_exp (n + 1) hz)
            (besselI_nonneg _ hz) (by positivity)
      _ = (27 / (4 * Real.pi ^ 2) * Real.exp z) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- **Exact Pointwise Lower Bound on `D₃(z)`**: for ALL `z ≥ 0`,
`D₃(z) ≥ (11 / (4π²)) I₁(z) + (27 / (16π²) - 1/18) I₂(z)`!
Proof: `d_n < 0` ONLY for odd multiples of 3 (`n = 6m + 3`), where `∑ |d_{6m+3}| = 1/18`
(exact from `hasSum_odd_inv_sq`) and `I_{6m+3}(z) ≤ I₂(z)` (by `besselI_antitone`)! -/
theorem D3_vm_ge {z : ℝ} (hz : 0 ≤ z) :
    (11 / (4 * Real.pi ^ 2)) * besselI 1 z + (27 / (16 * Real.pi ^ 2) - 1 / 18) * besselI 2 z
      ≤ D3_vm z := by
  unfold D3_vm
  -- Split off n = 0 (index 1) and n = 1 (index 2):
  have hs0 := D3_vm_summable hz
  rw [hs0.tsum_eq_zero_add]
  have hs1 : Summable (fun n : ℕ => dCoeff (n + 2) * besselI (n + 2) z) :=
    hs0.comp_injective Nat.succ_injective
  rw [hs1.tsum_eq_zero_add]
  have hd1 : dCoeff 1 = 11 / (4 * Real.pi ^ 2) := by unfold dCoeff; norm_num
  have hd2 : dCoeff 2 = 27 / (16 * Real.pi ^ 2) := by unfold dCoeff; norm_num; ring
  rw [hd1, hd2]
  -- Now bound the tail ∑_{n ≥ 0} dCoeff (n + 3) * I_{n+3}(z) ≥ -(1/18) * I_2(z)!
  have hs2 : Summable (fun n : ℕ => dCoeff (n + 3) * besselI (n + 3) z) :=
    hs1.comp_injective Nat.succ_injective
  -- Define negative-only lower bound function g(n) = min(dCoeff (n + 3), 0) * I_2(z)
  let negPart : ℕ → ℝ := fun n =>
    if (3 ∣ (n + 3)) ∧ ¬ (2 ∣ (n + 3)) then -(16 : ℝ) / (4 * Real.pi ^ 2 * ((n + 3 : ℕ) : ℝ) ^ 2) else 0
  have hneg_le : ∀ n : ℕ, negPart n * besselI 2 z ≤ dCoeff (n + 3) * besselI (n + 3) z := by
    intro n
    by_cases h3 : 3 ∣ (n + 3)
    · by_cases h2 : 2 ∣ (n + 3)
      · have hd : dCoeff (n + 3) = 0 := by unfold dCoeff; simp [h3, h2]
        have hnp : negPart n = 0 := by
          have hc : ¬ (3 ∣ (n + 3) ∧ ¬ 2 ∣ (n + 3)) := by tauto
          simp only [negPart, hc, ite_false]
        rw [hnp, hd]; simp
      · have hd : dCoeff (n + 3) = -(16 : ℝ) / (4 * Real.pi ^ 2 * ((n + 3 : ℕ) : ℝ) ^ 2) := by
          unfold dCoeff; simp [h3, h2]
        have hnp : negPart n = -(16 : ℝ) / (4 * Real.pi ^ 2 * ((n + 3 : ℕ) : ℝ) ^ 2) := by
          dsimp only [negPart]
          rw [ite_eq_left_iff]
          intro h; exact absurd ⟨h3, h2⟩ h
        rw [hnp, hd]
        have hI : besselI (n + 3) z ≤ besselI 2 z := besselI_antitone_le (by omega) hz
        have hcoef_neg : -(16 : ℝ) / (4 * Real.pi ^ 2 * ((n + 3 : ℕ) : ℝ) ^ 2) ≤ 0 := by
          have : 0 ≤ (16 : ℝ) / (4 * Real.pi ^ 2 * ((n + 3 : ℕ) : ℝ) ^ 2) := by positivity
          rw [neg_div]; linarith
        exact mul_le_mul_of_nonpos_left hI hcoef_neg
    · simp only [negPart, h3, false_and, ite_false, zero_mul]
      have hd_nn : 0 ≤ dCoeff (n + 3) := by
        unfold dCoeff
        simp only [h3, not_false_eq_true, ite_true]
        split_ifs <;> positivity
      exact mul_nonneg hd_nn (besselI_nonneg (n + 3) hz)
  have hsum_neg : HasSum (fun n : ℕ => negPart n) (-(1 / 18 : ℝ)) := by
    -- Biject nonzero support of negPart onto m ↦ 6*m (so n + 3 = 6*m + 3 = 3 * (2*m + 1))!
    have hodd := hasSum_odd_inv_sq.mul_left (-(4 : ℝ) / (9 * Real.pi ^ 2))
    have hval : (-(4 : ℝ) / (9 * Real.pi ^ 2)) * (Real.pi ^ 2 / 8) = -(1 / 18 : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]; ring
    rw [hval] at hodd
    have hcomp : HasSum (fun m : ℕ => negPart (6 * m)) (-(1 / 18 : ℝ)) := by
      refine hodd.congr_fun fun m => ?_
      have h3 : 3 ∣ (6 * m + 3) := ⟨2 * m + 1, by omega⟩
      have h2 : ¬ (2 ∣ (6 * m + 3)) := by omega
      simp only [negPart, h3, h2, not_false_eq_true, and_self, ite_true]
      have heq : ((6 * m + 3 : ℕ) : ℝ) = 3 * ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpi, hm]; ring
    have hinj6 : Function.Injective (fun m : ℕ => 6 * m) := fun a b h => by dsimp only at h; omega
    refine (hinj6.hasSum_iff ?_).mp hcomp
    intro n hn
    simp only [Set.mem_range, not_exists] at hn
    simp only [negPart]
    split_ifs with hc
    · exfalso
      rcases hc with ⟨⟨q, hq⟩, h2⟩
      have hq_odd : q % 2 = 1 := by omega
      exact hn (q / 2) (by omega)
    · rfl
  have htail_ge : -(1 / 18 : ℝ) * besselI 2 z ≤ ∑' n : ℕ, dCoeff (n + 3) * besselI (n + 3) z := by
    have hmul := hsum_neg.mul_right (besselI 2 z)
    rw [← hmul.tsum_eq]
    exact hmul.summable.tsum_le_tsum hneg_le hs2
  linarith

/-! ### Exact Power Series of `A_vm(z)` & Remainder Bound -/

lemma A_vm_eq_tsum_beta (z : ℝ) : A_vm z = ∑' m : ℕ, betaCoeff m * z ^ m := by
  -- Both sides equal the absolutely convergent double sum ∑_{(n, k) : ℕ × ℕ} aCoeff n * besselTerm n k z!
  let F : ℕ × ℕ → ℝ := fun p => aCoeff p.1 * besselTerm p.1 p.2 z
  have hF_sum : Summable F := by
    -- Reindex by m = p.1 + 2 * p.2 to prove summability cleanly!
    have hdom : Summable (fun p : ℕ × ℕ => (|z| / 2) ^ (p.1 + 2 * p.2) / ((p.2.factorial : ℝ) * ((p.1 + p.2).factorial : ℝ))) := by
      -- For each fixed m, there are ≤ m + 1 pairs (n, k) with n + 2k = m, and each term ≤ |z|^m / m!
      -- Even simpler: compare with product (|z|/2)^n / n! * ((|z|/2)^2)^k / k! since (n+k)! ≥ n! * k! ? No, (n+k)! ≥ n!
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
        ((Real.summable_pow_div_factorial (|z| / 2)).mul_of_nonneg
          (Real.summable_pow_div_factorial ((|z| / 2) ^ 2))
          (fun _ => by positivity) (fun _ => by positivity))
      rw [pow_add, pow_mul, ← mul_div_mul_comm]
      have hfac : (p.1.factorial : ℝ) * (p.2.factorial : ℝ) ≤ (p.2.factorial : ℝ) * ((p.1 + p.2).factorial : ℝ) := by
        have hle : p.1.factorial ≤ (p.1 + p.2).factorial := Nat.factorial_le (Nat.le_add_right p.1 p.2)
        have hle' : (p.1.factorial : ℝ) ≤ ((p.1 + p.2).factorial : ℝ) := by exact_mod_cast hle
        nlinarith [show (0 : ℝ) ≤ (p.2.factorial : ℝ) by positivity]
      have hnum_nn : 0 ≤ (|z| / 2) ^ p.1 * ((|z| / 2) ^ 2) ^ p.2 := by positivity
      have hden_pos : 0 < (p.1.factorial : ℝ) * (p.2.factorial : ℝ) := by positivity
      exact div_le_div_of_nonneg_left hnum_nn hden_pos hfac
    refine Summable.of_norm_bounded hdom fun p => ?_
    simp only [F, Real.norm_eq_abs, abs_mul]
    calc |aCoeff p.1| * |besselTerm p.1 p.2 z|
        ≤ 1 * |besselTerm p.1 p.2 z| := mul_le_mul_of_nonneg_right (abs_aCoeff_le_one p.1) (abs_nonneg _)
      _ = (|z| / 2) ^ (p.1 + 2 * p.2) / ((p.2.factorial : ℝ) * ((p.1 + p.2).factorial : ℝ)) := by
          rw [one_mul]; unfold besselTerm
          rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by positivity : 0 < (p.2.factorial : ℝ) * ((p.1 + p.2).factorial : ℝ))]
  -- LHS: sum over p.1 first
  have hLHS : ∑' p : ℕ × ℕ, F p = A_vm z := by
    rw [hF_sum.tsum_prod]
    have h0 : aCoeff 0 = 1 := by simp [aCoeff]
    have hsum_n : Summable (fun n => ∑' k, F (n, k)) := by
      refine Summable.of_norm_bounded
        ((Real.summable_pow_div_factorial (|z| / 2)).mul_right (Real.exp ((|z| / 2) ^ 2))) fun n => ?_
      have hfeq : ∑' k, F (n, k) = aCoeff n * besselI n z := by
        simp only [F, tsum_mul_left]; rfl
      rw [hfeq, Real.norm_eq_abs, abs_mul]
      have hI_le : |besselI n z| ≤ ((|z| / 2) ^ n / (n.factorial : ℝ)) * Real.exp ((|z| / 2) ^ 2) := by
        calc |besselI n z|
            ≤ ∑' k, |besselTerm n k z| := by
              unfold besselI
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (besselI_summable n z).norm
          _ ≤ ∑' k, ((|z| / 2) ^ n / (n.factorial : ℝ)) * (((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
              refine (besselI_summable n z).abs.tsum_le_tsum (fun k => ?_)
                ((Real.summable_pow_div_factorial ((|z| / 2) ^ 2)).mul_left _)
              unfold besselTerm
              rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * ((n + k).factorial : ℝ)),
                  pow_add, pow_mul, ← mul_div_mul_comm]
              have hfac : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by
                have hle : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
                  exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
                nlinarith [show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity]
              have hnum_nn : 0 ≤ (|z| / 2) ^ n * ((|z| / 2) ^ 2) ^ k := by positivity
              have hden_pos : 0 < (n.factorial : ℝ) * (k.factorial : ℝ) := by positivity
              exact div_le_div_of_nonneg_left hnum_nn hden_pos hfac
          _ = ((|z| / 2) ^ n / (n.factorial : ℝ)) * Real.exp ((|z| / 2) ^ 2) := by
              rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      calc |aCoeff n| * |besselI n z| ≤ 1 * (((|z| / 2) ^ n / (n.factorial : ℝ)) * Real.exp ((|z| / 2) ^ 2)) :=
            mul_le_mul (abs_aCoeff_le_one n) hI_le (abs_nonneg _) zero_le_one
        _ = _ := by ring
    rw [hsum_n.tsum_eq_zero_add]
    unfold A_vm besselI
    congr 1
    · simp only [F, h0, one_mul]
    · refine tsum_congr fun n => ?_
      simp only [F, tsum_mul_left]
  -- RHS: explicit bijection e : (Σ m : ℕ, Fin (m / 2 + 1)) ≃ ℕ × ℕ (zero isDefEq overhead!)
  have hRHS : ∑' p : ℕ × ℕ, F p = ∑' m : ℕ, betaCoeff m * z ^ m := by
    let e : (Σ m : ℕ, Fin (m / 2 + 1)) ≃ ℕ × ℕ :=
      { toFun := fun x => (x.1 - 2 * x.2.val, x.2.val)
        invFun := fun p => ⟨p.1 + 2 * p.2, ⟨p.2, by omega⟩⟩
        left_inv := fun ⟨m, ⟨k, hk⟩⟩ => by
          refine Sigma.ext (by dsimp only; omega) ?_
          exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
        right_inv := fun ⟨n, k⟩ => Prod.ext (by dsimp only; omega) rfl }
    have hF_sig : Summable (fun x : Σ m : ℕ, Fin (m / 2 + 1) => F (e x)) :=
      (e.summable_iff (f := F)).mpr hF_sum
    rw [← Equiv.tsum_eq e F, hF_sig.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    refine tsum_congr fun m => ?_
    rw [tsum_fintype]
    change ∑ b : Fin (m / 2 + 1), F (m - 2 * b.val, b.val) = betaCoeff m * z ^ m
    rw [Fin.sum_univ_eq_sum_range (fun k => F (m - 2 * k, k))]
    unfold betaCoeff
    rw [mul_assoc, mul_comm _ (z ^ m), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : 2 * k ≤ m := by have := Finset.mem_range.mp hk; omega
    simp only [F, besselTerm, show m - 2 * k + 2 * k = m by omega, show m - 2 * k + k = m - k by omega]
    rw [div_pow]; ring
  rw [← hLHS, hRHS]

/-- **Exact Remainder Bound on `A_vm(z)`**: for ALL `M : ℕ` and ALL `z ≥ 0`,
`|A_vm(z) - ∑_{m < M} β_m z^m| ≤ ∑'_{j=0}^∞ z^{M+j} / (M+j)!`! -/
theorem A_vm_taylor_rem_le (M : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |A_vm z - ∑ m ∈ Finset.range M, betaCoeff m * z ^ m|
      ≤ ∑' j : ℕ, z ^ (M + j) / ((M + j).factorial : ℝ) := by
  have hsum_beta : Summable (fun m : ℕ => betaCoeff m * z ^ m) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial z) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz m)]
    calc |betaCoeff m| * z ^ m ≤ (1 / (m.factorial : ℝ)) * z ^ m :=
          mul_le_mul_of_nonneg_right (abs_betaCoeff_le m) (pow_nonneg hz m)
      _ = z ^ m / (m.factorial : ℝ) := by ring
  rw [A_vm_eq_tsum_beta z, ← hsum_beta.sum_add_tsum_nat_add M, add_sub_cancel_left]
  have hsum_tail : Summable (fun j : ℕ => z ^ (M + j) / ((M + j).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial z).comp_injective (fun a b h => by omega)
  have hsum_shift : Summable (fun j : ℕ => betaCoeff (j + M) * z ^ (j + M)) :=
    hsum_beta.comp_injective (fun a b h => by omega)
  calc |∑' j : ℕ, betaCoeff (j + M) * z ^ (j + M)|
      ≤ ∑' j : ℕ, |betaCoeff (j + M) * z ^ (j + M)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_shift.norm
    _ ≤ ∑' j : ℕ, z ^ (M + j) / ((M + j).factorial : ℝ) := by
        refine hsum_shift.abs.tsum_le_tsum (fun j => ?_) hsum_tail
        rw [abs_mul, abs_of_nonneg (pow_nonneg hz _), add_comm j M]
        calc |betaCoeff (M + j)| * z ^ (M + j)
            ≤ (1 / ((M + j).factorial : ℝ)) * z ^ (M + j) :=
              mul_le_mul_of_nonneg_right (abs_betaCoeff_le (M + j)) (pow_nonneg hz _)
          _ = z ^ (M + j) / ((M + j).factorial : ℝ) := by ring

/-! ## 3. Exact 1D Gaussian Moments & Rice Integrals `f₁(x), f₂(x)` -/

/-- Exact 1D Gaussian moment `M_k(a) = ∫₀^∞ r^k e^{-a r²} dr`. -/
def gaussMoment (k : ℕ) (a : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-a * r ^ 2)

lemma integrableOn_gaussMoment (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-a * r ^ 2)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ (k : ℝ) * Real.exp (-a * r ^ 2)) (Set.Ioi 0) :=
    (integrable_rpow_mul_exp_neg_mul_sq ha (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])).integrableOn
  exact h1.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi

lemma gaussMoment_zero {a : ℝ} :
    gaussMoment 0 a = Real.sqrt (Real.pi / a) / 2 := by
  unfold gaussMoment
  simp only [pow_zero, one_mul]
  exact integral_gaussian_Ioi a

lemma gaussMoment_one {a : ℝ} (ha : 0 < a) :
    gaussMoment 1 a = 1 / (2 * a) := by
  unfold gaussMoment
  simp only [pow_one]
  let F : ℝ → ℝ := fun r => -Real.exp (-a * r ^ 2) / (2 * a)
  have hF_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (r * Real.exp (-a * r ^ 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun t => -a * t ^ 2) (-2 * a * r) r := by
      have := ((hasDerivAt_pow 2 r).const_mul (-a))
      convert this using 1; ring
    have h2 : HasDerivAt (fun t => Real.exp (-a * t ^ 2)) (Real.exp (-a * r ^ 2) * (-2 * a * r)) r :=
      h1.exp
    convert (h2.neg.div_const (2 * a)) using 1
    field_simp [ne_of_gt ha]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ => Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsq
      simpa only [neg_mul] using hmul
    simpa only [F, neg_zero, zero_div] using hexp.neg.div_const (2 * a)
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    unfold F; fun_prop
  have hint1 : IntegrableOn (fun r : ℝ => r * Real.exp (-a * r ^ 2)) (Set.Ioi 0) := by
    simpa only [pow_one] using integrableOn_gaussMoment 1 ha
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hint1 hF_top
  rw [hint]
  simp only [F, sq, mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg]

lemma gaussMoment_add_two (k : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussMoment (k + 2) a = ((k + 1 : ℕ) : ℝ) / (2 * a) * gaussMoment k a := by
  unfold gaussMoment
  let F : ℝ → ℝ := fun r => -r ^ (k + 1) * Real.exp (-a * r ^ 2) / (2 * a)
  let g : ℝ → ℝ := fun r => r ^ (k + 2) * Real.exp (-a * r ^ 2)
    - ((k + 1 : ℕ) : ℝ) / (2 * a) * (r ^ k * Real.exp (-a * r ^ 2))
  have hF_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (g r) r := by
    intro r _
    have hp : HasDerivAt (fun t => -t ^ (k + 1)) (-(((k + 1 : ℕ) : ℝ) * r ^ k)) r := by
      convert (hasDerivAt_pow (k + 1) r).neg using 1
      simp only [Nat.add_sub_cancel]
    have he : HasDerivAt (fun t => Real.exp (-a * t ^ 2)) (Real.exp (-a * r ^ 2) * (-2 * a * r)) r := by
      have h1 : HasDerivAt (fun t => -a * t ^ 2) (-2 * a * r) r := by
        convert (hasDerivAt_pow 2 r).const_mul (-a) using 1; ring
      exact h1.exp
    convert (hp.mul he).div_const (2 * a) using 1
    simp only [g, pow_succ]
    field_simp [ne_of_gt ha]; ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (k + 1) * Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
      have hlo := isLittleO_pow_exp_atTop (n := k + 1)
      have h2 : Tendsto (fun x : ℝ => x ^ (k + 1) * Real.exp (-x)) atTop (𝓝 0) := by
        have := hlo.tendsto_div_nhds_zero
        refine this.congr fun x => ?_
        rw [Real.exp_neg, div_eq_mul_inv]
      -- Wait: for r ≥ 1, r^2 ≥ r, so a * r^2 ≥ a * r!
      refine squeeze_zero_norm' (a := fun r => r ^ (k + 1) * Real.exp (-a * r)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [Real.norm_of_nonneg (by positivity)]
        have hr2 : r ≤ r ^ 2 := by nlinarith
        have hle : -a * r ^ 2 ≤ -a * r := by nlinarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      · have hcomp := h2.comp (Tendsto.const_mul_atTop ha tendsto_id)
        have hscale := hcomp.div_const (a ^ (k + 1))
        rw [zero_div] at hscale
        refine hscale.congr fun r => ?_
        dsimp only [Function.comp_def, id_eq]
        rw [mul_pow, neg_mul]
        have ha_pow : a ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (ne_of_gt ha)
        field_simp [ha_pow]
    have hneg := (h1.neg).div_const (2 * a)
    simp only [neg_zero, zero_div] at hneg
    refine hneg.congr fun r => by simp only [F]; ring
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    unfold F; fun_prop
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_gaussMoment (k + 2) ha).sub ((integrableOn_gaussMoment k ha).const_mul _)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hg_int hF_top
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hint
  have hsub : ∫ r in Set.Ioi (0 : ℝ), g r
      = (∫ r in Set.Ioi (0 : ℝ), r ^ (k + 2) * Real.exp (-a * r ^ 2))
        - ((k + 1 : ℕ) : ℝ) / (2 * a) * (∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-a * r ^ 2)) := by
    dsimp only [g]
    rw [integral_sub (integrableOn_gaussMoment (k + 2) ha) ((integrableOn_gaussMoment k ha).const_mul _),
        integral_const_mul]
  linarith

lemma gaussMoment_odd (m : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussMoment (2 * m + 1) a = (m.factorial : ℝ) / (2 * a ^ (m + 1)) := by
  induction m with
  | zero => simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, pow_one]; exact gaussMoment_one ha
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, gaussMoment_add_two (2 * m + 1) ha, ih]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [ne_of_gt ha]; ring

lemma gaussMoment_even (m : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussMoment (2 * m) a = ((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ))
      * Real.sqrt (Real.pi / a) / (2 * a ^ m) := by
  induction m with
  | zero => simp [gaussMoment_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, gaussMoment_add_two (2 * m) ha, ih]
    have hfac2 : ((2 * m + 2).factorial : ℝ)
        = ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac2, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have ham : a ^ m ≠ 0 := by positivity
    field_simp [ne_of_gt ha, h4, hmf, hm1, ham]; ring

/-- **Exact Rice Integral `f₂(x)`**: for all `x > 0`,
`∫₀^∞ s e^{-(s² + x²)/2} I₂(x s) ds = 1 - 2 (1 - e^{-x²/2}) / x²`. -/
theorem rice_f2 {x : ℝ} (hx : 0 < x) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s ^ 2 + x ^ 2) / 2) * besselI 2 (x * s)
      = 1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2 := by
  let term : ℕ → ℝ → ℝ := fun k s =>
    Real.exp (-x ^ 2 / 2) * ((x / 2) ^ (2 + 2 * k) / ((k.factorial : ℝ) * ((2 + k).factorial : ℝ)))
      * (s ^ (2 * (k + 1) + 1) * Real.exp (-(1 / 2 : ℝ) * s ^ 2))
  have hpoint : ∀ s : ℝ, s * Real.exp (-(s ^ 2 + x ^ 2) / 2) * besselI 2 (x * s) = ∑' k, term k s := by
    intro s
    unfold besselI
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold besselTerm term
    have hexp : Real.exp (-(s ^ 2 + x ^ 2) / 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, show x * s / 2 = (x / 2) * s by ring, mul_pow,
        show 2 * (k + 1) + 1 = (2 + 2 * k) + 1 by omega, pow_succ]
    ring
  simp_rw [hpoint]
  have hint_k : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioi 0) := fun k =>
    (integrableOn_gaussMoment (2 * (k + 1) + 1) (by norm_num)).const_mul _
  have hval_k : ∀ k : ℕ, ∫ s in Set.Ioi (0 : ℝ), term k s
      = Real.exp (-x ^ 2 / 2) * (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * (x ^ 2 / 2) ^ (k + 1)) := by
    intro k
    dsimp only [term]
    rw [integral_const_mul]
    change _ * gaussMoment (2 * (k + 1) + 1) (1 / 2) = _
    rw [gaussMoment_odd (k + 1) (by norm_num)]
    have hfac_k1 : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hpow2 : 2 + 2 * k = 2 * (k + 1) := by omega
    have hadd2 : 2 + k = k + 2 := by omega
    rw [hfac_k1, hadd2, hpow2, pow_mul, div_pow, div_pow, div_pow, div_pow, one_pow]
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have h2k2 : ((2 : ℝ) ^ 2) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
      rw [sq, mul_pow]
    have h2k_pow : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [h2k2, h2k_pow]
    field_simp [hkf, hk2, h2k]
  have hsum_int : Summable (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), ‖term k s‖) := by
    have heq : (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), ‖term k s‖)
        = (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), term k s) := by
      funext k
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [Real.norm_of_nonneg]
      dsimp only [term]
      have hs0 : 0 ≤ s := le_of_lt hs
      positivity
    rw [heq]
    simp_rw [hval_k]
    refine Summable.mul_left _ ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial (x ^ 2 / 2)).comp_injective Nat.succ_injective)
    have hle : ((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) ≤ 1 / (((k + 1).factorial : ℝ)) := by
      rw [Nat.factorial_succ (k + 1), div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [show (0 : ℝ) ≤ ((k + 1).factorial : ℝ) by positivity]
    calc ((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * (x ^ 2 / 2) ^ (k + 1)
        ≤ (1 / ((k + 1).factorial : ℝ)) * (x ^ 2 / 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (x ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by ring
  rw [MeasureTheory.integral_tsum (fun k => (hint_k k).aestronglyMeasurable) (by
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) (ENNReal.ofReal_lt_top (r := ∑' k, ∫ s in Set.Ioi (0 : ℝ), ‖term k s‖)))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_int]
    refine tsum_congr fun k => ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)])]
  simp_rw [hval_k, tsum_mul_left]
  set u : ℝ := x ^ 2 / 2
  have hu_pos : 0 < u := by positivity
  have h1 : HasSum (fun k : ℕ => u ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp u - 1) := by
    have hs := (Real.summable_pow_div_factorial u).hasSum
    have hexp : ∑' n : ℕ, u ^ n / (n.factorial : ℝ) = Real.exp u := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp] at hs
    have h0 := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    refine h0.congr_fun fun k => by rw [add_comm k 1]
  have h2 : HasSum (fun k : ℕ => u ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp u - 1 - u) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr h1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h0
    refine h0.congr_fun fun k => by rw [show k + 1 + 1 = k + 2 by omega]
  have h2' : HasSum (fun k : ℕ => u ^ (k + 1) / ((k + 2).factorial : ℝ)) ((Real.exp u - 1 - u) / u) := by
    have := h2.div_const u
    refine this.congr_fun fun k => ?_
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    field_simp [ne_of_gt hu_pos]; ring
  have hdiff := h1.sub h2'
  have hsum_eq : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * u ^ (k + 1)
      = (Real.exp u - 1) - (Real.exp u - 1 - u) / u := by
    rw [← hdiff.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hk1, hk2]; ring
  rw [hsum_eq]
  have hexp_mul : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg : -x ^ 2 / 2 = -u := by simp only [u]; ring
  rw [hneg]
  have hid : Real.exp (-u) * ((Real.exp u - 1) - (Real.exp u - 1 - u) / u)
      = 1 - (1 - Real.exp (-u)) / u := by
    field_simp [ne_of_gt hu_pos]
    calc Real.exp (-u) * (u * (Real.exp u - 1) - (Real.exp u - 1 - u))
        = (Real.exp (-u) * Real.exp u) * (u - 1) + Real.exp (-u) := by ring
      _ = 1 * (u - 1) + Real.exp (-u) := by rw [hexp_mul]
      _ = u - (1 - Real.exp (-u)) := by ring
  rw [hid]
  simp only [u]; field_simp [ne_of_gt hx]

/-- **Wallis Central Binomial Inequality** (5 lines from Mathlib's `Real.Wallis.W_le`!):
`1 / (π * (m + 1/2)) ≤ ((2m).choose m / 4^m)^2` for ALL `m : ℕ`! -/
lemma wallis_central_binom (m : ℕ) :
    1 / (Real.pi * ((m : ℝ) + 1 / 2)) ≤ (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
  have hW := Real.Wallis.W_le m
  rw [Real.Wallis.W_eq_factorial_ratio m] at hW
  have hch : (((2 * m).choose m : ℝ)) * (m.factorial : ℝ) * (m.factorial : ℝ) = ((2 * m).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hnat
    exact_mod_cast hnat
  have hW_eq : (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 / (((2 * m).factorial : ℝ) ^ 2 * (2 * (m : ℝ) + 1))
      = 1 / ((((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1)) := by
    rw [← hch, show (4 : ℝ) ^ m = ((2 : ℝ) ^ 2) ^ m by norm_num, ← pow_mul,
        show (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ (2 * m)) ^ 2 by rw [← pow_mul]; congr 1; omega]
    have h2m : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    have hch_pos : (((2 * m).choose m : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show m ≤ 2 * m by omega))
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2m, hmf, hch_pos, h2m1]
  rw [hW_eq] at hW
  have hden_pos : 0 < (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1) := by
    have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
    positivity
  rw [div_le_div_iff₀ hden_pos two_pos] at hW
  rw [div_le_iff₀ (by positivity : 0 < Real.pi * ((m : ℝ) + 1 / 2))]
  nlinarith

/-- Vandermonde convolution identity for the Cauchy product `(I₀(t) + I₁(t))²`. -/
private lemma vandermonde_even_sq (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1),
      (if j % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ (j / 2) * ((j / 2).factorial : ℝ) ^ 2)
        else 1 / (2 * (4 : ℝ) ^ (j / 2) * ((j / 2).factorial : ℝ) * (((j / 2) + 1).factorial : ℝ)))
      * (if (2 * m - j) % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ ((2 * m - j) / 2) * (((2 * m - j) / 2).factorial : ℝ) ^ 2)
        else 1 / (2 * (4 : ℝ) ^ ((2 * m - j) / 2) * (((2 * m - j) / 2).factorial : ℝ) * ((((2 * m - j) / 2) + 1).factorial : ℝ)))
    = (((2 * m + 1).choose m : ℝ)) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
  -- Split into even j = 2*a (a ∈ 0..m) and odd j = 2*a + 1 (a ∈ 0..m-1):
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (2 * m + 1), f j
      = (∑ a ∈ Finset.range (m + 1), f (2 * a)) + ∑ a ∈ Finset.range m, f (2 * a + 1) := by
    intro f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (fun a => f (2 * a)) (m + 1),
          Finset.sum_range_succ (fun a => f (2 * a + 1)) m]
      have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2m]; ring
  rw [hsplit]
  have heven : ∑ a ∈ Finset.range (m + 1),
      (1 : ℝ) / ((4 : ℝ) ^ a * (a.factorial : ℝ) ^ 2)
      * (1 / ((4 : ℝ) ^ (m - a) * ((m - a).factorial : ℝ) ^ 2))
      = (((2 * m).choose m : ℝ)) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
    have hch : ∑ a ∈ Finset.range (m + 1), ((m.choose a : ℝ)) ^ 2 = ((2 * m).choose m : ℝ) := by
      exact_mod_cast Nat.sum_range_choose_sq m
    rw [← hch, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hca : (m.choose a : ℝ) * (a.factorial : ℝ) * ((m - a).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ham
    rw [show (4 : ℝ) ^ m = (4 : ℝ) ^ a * (4 : ℝ) ^ (m - a) by rw [← pow_add, Nat.add_sub_of_le ham]]
    have h4a : (4 : ℝ) ^ a ≠ 0 := by positivity
    have h4ma : (4 : ℝ) ^ (m - a) ≠ 0 := by positivity
    have haf : (a.factorial : ℝ) ≠ 0 := by positivity
    have hmaf : ((m - a).factorial : ℝ) ≠ 0 := by positivity
    have hca_ne : (m.choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos ham)
    rw [← hca]
    field_simp [h4a, h4ma, haf, hmaf, hca_ne]
  have hodd : ∑ a ∈ Finset.range m,
      (1 : ℝ) / (2 * (4 : ℝ) ^ a * (a.factorial : ℝ) * ((a + 1).factorial : ℝ))
      * (1 / (2 * (4 : ℝ) ^ (m - 1 - a) * ((m - 1 - a).factorial : ℝ) * (((m - 1 - a) + 1).factorial : ℝ)))
      = (if m = 0 then 0 else (((2 * m).choose (m - 1) : ℝ))) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
    rcases m with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hvand : ∑ a ∈ Finset.range (m + 1), ((m + 1).choose a) * ((m + 1).choose (m - a))
          = (2 * (m + 1)).choose m := by
        have h := Nat.add_choose_eq (m + 1) (m + 1) m
        rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega] at h
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (m + 1).choose x * (m + 1).choose y) m] at h
        exact h.symm
      have hvand' : ∑ a ∈ Finset.range (m + 1), (((m + 1).choose a : ℝ)) * (((m + 1).choose (m - a) : ℝ))
          = ((2 * (m + 1)).choose m : ℝ) := by exact_mod_cast hvand
      rw [← hvand', Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hc1 : ((m + 1).choose a : ℝ) * (a.factorial : ℝ) * ((m + 1 - a).factorial : ℝ) = ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
      have hc2 : ((m + 1).choose (m - a) : ℝ) * ((m - a).factorial : ℝ) * ((a + 1).factorial : ℝ) = ((m + 1).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m - a ≤ m + 1 by omega)
        rw [show m + 1 - (m - a) = a + 1 by omega] at h
        exact_mod_cast h
      have hpow4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ a * (4 : ℝ) ^ (m - a) := by
        rw [show 4 * (4 : ℝ) ^ a * (4 : ℝ) ^ (m - a) = (4 : ℝ) ^ (a + (m - a) + 1) by rw [pow_succ, pow_add]; ring]
        congr 1; omega
      rw [show m - a + 1 = m + 1 - a by omega, hpow4]
      have h4a : (4 : ℝ) ^ a ≠ 0 := by positivity
      have h4ma : (4 : ℝ) ^ (m - a) ≠ 0 := by positivity
      have haf : (a.factorial : ℝ) ≠ 0 := by positivity
      have ha1f : ((a + 1).factorial : ℝ) ≠ 0 := by positivity
      have hmaf : ((m - a).factorial : ℝ) ≠ 0 := by positivity
      have hm1af : ((m + 1 - a).factorial : ℝ) ≠ 0 := by positivity
      have hm1f : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have hsq : ((m + 1).factorial : ℝ) ^ 2
          = (((m + 1).choose a : ℝ) * (a.factorial : ℝ) * ((m + 1 - a).factorial : ℝ))
            * (((m + 1).choose (m - a) : ℝ) * ((m - a).factorial : ℝ) * ((a + 1).factorial : ℝ)) := by
        rw [sq, hc1, hc2]
      rw [hsq]
      have hca_ne : ((m + 1).choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
      have hcma_ne : ((m + 1).choose (m - a) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
      field_simp [h4a, h4ma, haf, ha1f, hmaf, hm1af, hca_ne, hcma_ne]
      ring
  have hcongr_e : ∑ a ∈ Finset.range (m + 1),
      (if (2 * a) % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ ((2 * a) / 2) * (((2 * a) / 2).factorial : ℝ) ^ 2)
        else 1 / (2 * (4 : ℝ) ^ ((2 * a) / 2) * (((2 * a) / 2).factorial : ℝ) * ((((2 * a) / 2) + 1).factorial : ℝ)))
      * (if (2 * m - 2 * a) % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ ((2 * m - 2 * a) / 2) * (((2 * m - 2 * a) / 2).factorial : ℝ) ^ 2)
        else 1 / (2 * (4 : ℝ) ^ ((2 * m - 2 * a) / 2) * (((2 * m - 2 * a) / 2).factorial : ℝ) * ((((2 * m - 2 * a) / 2) + 1).factorial : ℝ)))
      = ∑ a ∈ Finset.range (m + 1),
          (1 : ℝ) / ((4 : ℝ) ^ a * (a.factorial : ℝ) ^ 2)
          * (1 / ((4 : ℝ) ^ (m - a) * ((m - a).factorial : ℝ) ^ 2)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : (2 * a) % 2 = 0 := by omega
    have h2 : (2 * m - 2 * a) % 2 = 0 := by omega
    have h3 : (2 * a) / 2 = a := by omega
    have h4 : (2 * m - 2 * a) / 2 = m - a := by omega
    simp only [h1, h2, h3, h4, ite_true]
  have hcongr_o : ∑ a ∈ Finset.range m,
      (if (2 * a + 1) % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ ((2 * a + 1) / 2) * (((2 * a + 1) / 2).factorial : ℝ) ^ 2)
        else 1 / (2 * (4 : ℝ) ^ ((2 * a + 1) / 2) * (((2 * a + 1) / 2).factorial : ℝ) * ((((2 * a + 1) / 2) + 1).factorial : ℝ)))
      * (if (2 * m - (2 * a + 1)) % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ ((2 * m - (2 * a + 1)) / 2) * (((2 * m - (2 * a + 1)) / 2).factorial : ℝ) ^ 2)
        else 1 / (2 * (4 : ℝ) ^ ((2 * m - (2 * a + 1)) / 2) * (((2 * m - (2 * a + 1)) / 2).factorial : ℝ) * ((((2 * m - (2 * a + 1)) / 2) + 1).factorial : ℝ)))
      = ∑ a ∈ Finset.range m,
          (1 : ℝ) / (2 * (4 : ℝ) ^ a * (a.factorial : ℝ) * ((a + 1).factorial : ℝ))
          * (1 / (2 * (4 : ℝ) ^ (m - 1 - a) * ((m - 1 - a).factorial : ℝ) * (((m - 1 - a) + 1).factorial : ℝ))) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a < m := Finset.mem_range.mp ha
    have h1 : (2 * a + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * m - (2 * a + 1)) % 2 ≠ 0 := by omega
    have h3 : (2 * a + 1) / 2 = a := by omega
    have h4 : (2 * m - (2 * a + 1)) / 2 = m - 1 - a := by omega
    simp only [h1, h2, h3, h4, ite_false]
  rw [hcongr_e, hcongr_o, heven, hodd, ← add_div]
  congr 1
  rcases m with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hpas := Nat.choose_succ_succ (2 * (m + 1)) m
    rw [show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by rfl, add_comm]
    exact_mod_cast hpas.symm

private def bessel01Coeff (j : ℕ) : ℝ :=
  if j % 2 = 0 then (1 : ℝ) / ((4 : ℝ) ^ (j / 2) * ((j / 2).factorial : ℝ) ^ 2)
  else 1 / (2 * (4 : ℝ) ^ (j / 2) * ((j / 2).factorial : ℝ) * (((j / 2) + 1).factorial : ℝ))

private lemma bessel01Coeff_nonneg (j : ℕ) : 0 ≤ bessel01Coeff j := by
  unfold bessel01Coeff; split_ifs <;> positivity

private lemma bessel01Coeff_succ (j : ℕ) :
    bessel01Coeff (j + 1) = bessel01Coeff j / ((if j % 2 = 0 then j + 2 else j + 1 : ℕ) : ℝ) := by
  unfold bessel01Coeff
  by_cases he : j % 2 = 0
  · have ho : (j + 1) % 2 ≠ 0 := by omega
    have hd : (j + 1) / 2 = j / 2 := by omega
    have hj2 : j + 2 = 2 * (j / 2 + 1) := by omega
    simp only [he, ho, hd, ite_true, ite_false]
    have hfac : (((j / 2 + 1).factorial : ℝ)) = ((j / 2 + 1 : ℕ) : ℝ) * ((j / 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (j / 2)
    rw [hfac, hj2]
    have h4 : (4 : ℝ) ^ (j / 2) ≠ 0 := by positivity
    have hf : ((j / 2).factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((j / 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h4, hf, h1]
  · have he1 : (j + 1) % 2 = 0 := by omega
    have hd : (j + 1) / 2 = j / 2 + 1 := by omega
    have hj1 : j + 1 = 2 * (j / 2 + 1) := by omega
    simp only [he, he1, hd, ite_true, ite_false]
    have hfac : (((j / 2 + 1).factorial : ℝ)) = ((j / 2 + 1 : ℕ) : ℝ) * ((j / 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (j / 2)
    rw [pow_succ, hj1, hfac]
    have h4 : (4 : ℝ) ^ (j / 2) ≠ 0 := by positivity
    have hf : ((j / 2).factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((j / 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h4, hf, h1]; ring

private lemma vandermonde_odd_sq (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), bessel01Coeff j * bessel01Coeff (2 * m + 1 - j)
      = (((2 * m + 1).choose m : ℝ)) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (2 * m + 2), f j
      = (∑ a ∈ Finset.range (m + 1), f (2 * a)) + ∑ a ∈ Finset.range (m + 1), f (2 * a + 1) := by
    intro f
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (fun a => f (2 * a)) (m + 1),
          Finset.sum_range_succ (fun a => f (2 * a + 1)) (m + 1),
          show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
          show 2 * m + 2 = 2 * (m + 1) by omega]
      ring
  rw [hsplit]
  have hvand : ∑ a ∈ Finset.range (m + 1), (m.choose a) * ((m + 1).choose a)
      = (2 * m + 1).choose m := by
    have h := Nat.add_choose_eq (m + 1) m m
    rw [show m + 1 + m = 2 * m + 1 by omega] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (m + 1).choose x * m.choose y) m] at h
    simp only [Nat.succ_eq_add_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [mul_comm, Nat.choose_symm ham]
  have hvand' : ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * ((m + 1).choose a : ℝ)
      = ((2 * m + 1).choose m : ℝ) := by exact_mod_cast hvand
  have heven_part : ∑ a ∈ Finset.range (m + 1), bessel01Coeff (2 * a) * bessel01Coeff (2 * m + 1 - 2 * a)
      = (((2 * m + 1).choose m : ℝ)) / (2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
    rw [← hvand', Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    unfold bessel01Coeff
    have h1 : (2 * a) % 2 = 0 := by omega
    have h2 : (2 * m + 1 - 2 * a) % 2 ≠ 0 := by omega
    have h3 : (2 * a) / 2 = a := by omega
    have h4 : (2 * m + 1 - 2 * a) / 2 = m - a := by omega
    simp only [h1, h2, h3, h4, ite_true, ite_false]
    have hc1 : (m.choose a : ℝ) * (a.factorial : ℝ) * ((m - a).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ham
    have hc2 : ((m + 1).choose a : ℝ) * (a.factorial : ℝ) * ((m - a + 1).factorial : ℝ)
        = ((m + 1).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ m + 1 by omega)
      rw [show m + 1 - a = m - a + 1 by omega] at h
      exact_mod_cast h
    have hpow4 : (4 : ℝ) ^ m = (4 : ℝ) ^ a * (4 : ℝ) ^ (m - a) := by
      rw [← pow_add, Nat.add_sub_of_le ham]
    rw [hpow4, ← hc1, ← hc2]
    have h4a : (4 : ℝ) ^ a ≠ 0 := by positivity
    have h4ma : (4 : ℝ) ^ (m - a) ≠ 0 := by positivity
    have haf : (a.factorial : ℝ) ≠ 0 := by positivity
    have hmaf : ((m - a).factorial : ℝ) ≠ 0 := by positivity
    have hma1f : ((m - a + 1).factorial : ℝ) ≠ 0 := by positivity
    have hcm : (m.choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos ham)
    have hcm1 : ((m + 1).choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
    field_simp [h4a, h4ma, haf, hmaf, hma1f, hcm, hcm1]
  have hodd_part : ∑ a ∈ Finset.range (m + 1), bessel01Coeff (2 * a + 1) * bessel01Coeff (2 * m + 1 - (2 * a + 1))
      = ∑ a ∈ Finset.range (m + 1), bessel01Coeff (2 * a) * bessel01Coeff (2 * m + 1 - 2 * a) := by
    rw [← Finset.sum_range_reflect (fun a => bessel01Coeff (2 * a) * bessel01Coeff (2 * m + 1 - 2 * a)) (m + 1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : 2 * (m + 1 - 1 - a) = 2 * m + 1 - (2 * a + 1) := by omega
    have h2 : 2 * m + 1 - (2 * m + 1 - (2 * a + 1)) = 2 * a + 1 := by omega
    rw [h1, h2, mul_comm]
  rw [hodd_part, heven_part]; ring

/-- Exact finite-sum telescoping proof of `∑_{j=0}^k bessel01Coeff j / (k - j)! = (2k+1)! / (2^k k!^2 (k+1)!)`. -/
private lemma bessel01_exp_conv_eq (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), bessel01Coeff j / ((k - j).factorial : ℝ)
      = ((2 * k + 1).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ)) := by
  induction k with
  | zero => simp [bessel01Coeff]
  | succ k ih =>
    -- Prove the 1-step recurrence: (k+1)(k+2) * r(k+1) = (2k+3) * r(k) via our exact telescoping certificate!
    let term : ℕ → ℝ := fun j =>
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (bessel01Coeff j / ((k + 1 - j).factorial : ℝ))
      - (if j ≤ k then ((2 * k + 3 : ℕ) : ℝ) * (bessel01Coeff j / ((k - j).factorial : ℝ)) else 0)
    have hpart : ∀ n ≤ k,
        ∑ j ∈ Finset.range (n + 1), term j
          = -(((k + 1 + n % 2 : ℕ) : ℝ)) * (bessel01Coeff n / ((k - n).factorial : ℝ)) := by
      intro n hn
      induction n with
      | zero =>
        simp only [zero_add, Finset.sum_range_one, term, Nat.zero_le, ite_true, Nat.sub_zero, Nat.zero_mod, add_zero]
        have hfac : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ k
        rw [hfac]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hk1, hkf]; ring
      | succ n ihn =>
        have hn_le : n ≤ k := by omega
        rw [Finset.sum_range_succ, ihn hn_le]
        dsimp only [term]
        simp only [hn, ite_true]
        rw [bessel01Coeff_succ n]
        have hfac1 : (((k + 1 - (n + 1)).factorial : ℝ)) = ((k - n).factorial : ℝ) := by
          rw [show k + 1 - (n + 1) = k - n by omega]
        have hfac2 : ((k - n).factorial : ℝ)
            = ((k - n : ℕ) : ℝ) * (((k - (n + 1)).factorial : ℝ)) := by
          have : k - n = (k - (n + 1)) + 1 := by omega
          rw [this]; exact_mod_cast Nat.factorial_succ (k - (n + 1))
        rw [hfac1, hfac2]
        have hkn_pos : ((k - n : ℕ) : ℝ) ≠ 0 := by
          have : 0 < k - n := by omega
          exact_mod_cast Nat.ne_of_gt this
        have hknf : (((k - (n + 1)).factorial : ℝ)) ≠ 0 := by positivity
        have hsub_cast : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hn_le
        by_cases he : n % 2 = 0
        · have ho : (n + 1) % 2 = 1 := by omega
          simp only [he, ho, ite_true, add_zero]
          have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hsub_cast] at hkn_pos ⊢
          push_cast; field_simp [hkn_pos, hknf, hn2]; ring
        · have ho : n % 2 = 1 := by omega
          have he1 : (n + 1) % 2 = 0 := by omega
          simp only [ho, he1, add_zero]
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hsub_cast] at hkn_pos ⊢
          push_cast; field_simp [hkn_pos, hknf, hn1]; ring
    have htot_zero : ∑ j ∈ Finset.range (k + 2), term j = 0 := by
      rw [Finset.sum_range_succ, hpart k le_rfl]
      dsimp only [term]
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp only [hnot, ite_false, sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [bessel01Coeff_succ k]
      by_cases he : k % 2 = 0
      · simp only [he, ite_true, add_zero]
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hk2]; ring
      · have ho : k % 2 = 1 := by omega
        simp only [ho]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hk1]; ring
    have hsplit_sum : ∑ j ∈ Finset.range (k + 2), term j
        = ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 2), bessel01Coeff j / ((k + 1 - j).factorial : ℝ))
          - ((2 * k + 3 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 1), bessel01Coeff j / ((k - j).factorial : ℝ)) := by
      simp only [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [show ¬ (k + 1 ≤ k) by omega, ite_false, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjk, ite_true]
    rw [hsplit_sum, ih] at htot_zero
    have hrec : ∑ j ∈ Finset.range (k + 2), bessel01Coeff j / ((k + 1 - j).factorial : ℝ)
        = (((2 * k + 3 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
          * (((2 * k + 1).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ))) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul_eq : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 2), bessel01Coeff j / ((k + 1 - j).factorial : ℝ))
          = ((2 * k + 3 : ℕ) : ℝ) * (((2 * k + 1).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ))) := by
        linarith
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hk1 hk2)]
      linarith
    rw [hrec]
    have hfac2 : ((2 * (k + 1) + 1).factorial : ℝ)
        = ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac_k1 : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfac_k2 : (((k + 2).factorial : ℝ)) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    rw [hfac2, show k + 1 + 1 = k + 2 by omega, hfac_k2, pow_succ]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac_k1]
    push_cast
    field_simp [h2k, hkf, hk1, hk2]
    ring

private lemma bessel01Coeff_le_inv_fact (j : ℕ) :
    bessel01Coeff j ≤ 1 / (j.factorial : ℝ) := by
  unfold bessel01Coeff
  split_ifs with he
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have hj : 2 * (j / 2) = j := by omega
    have hch : (j.choose (j / 2) : ℝ) * ((j / 2).factorial : ℝ) ^ 2 = (j.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j / 2 ≤ j by omega)
      rw [show j - j / 2 = j / 2 by omega] at h
      have h' : (j.choose (j / 2) : ℝ) * ((j / 2).factorial : ℝ) * ((j / 2).factorial : ℝ) = (j.factorial : ℝ) := by
        exact_mod_cast h
      rw [sq, ← mul_assoc]; exact h'
    rw [← hch]
    have hc := choose_mul_pow_two_le j (j / 2) (by omega)
    have h4 : (2 : ℝ) ^ j = (4 : ℝ) ^ (j / 2) := by
      conv_lhs => rw [← hj]
      rw [pow_mul]; norm_num
    rw [h4] at hc
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have hj : 2 * (j / 2) + 1 = j := by omega
    have hch : (j.choose (j / 2) : ℝ) * ((j / 2).factorial : ℝ) * ((j / 2 + 1).factorial : ℝ) = (j.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j / 2 ≤ j by omega)
      rw [show j - j / 2 = j / 2 + 1 by omega] at h
      exact_mod_cast h
    rw [← hch, mul_assoc, mul_assoc]
    have hc := choose_mul_pow_two_le j (j / 2) (by omega)
    have h4 : (2 : ℝ) ^ j = 2 * (4 : ℝ) ^ (j / 2) := by
      conv_lhs => rw [← hj]
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h4] at hc
    exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma bessel01_eq_tsum (t : ℝ) :
    besselI 0 t + besselI 1 t = ∑' j : ℕ, bessel01Coeff j * t ^ j := by
  have hsum : Summable (fun j : ℕ => bessel01Coeff j * t ^ j) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bessel01Coeff_nonneg j), abs_pow]
    calc bessel01Coeff j * |t| ^ j ≤ (1 / (j.factorial : ℝ)) * |t| ^ j :=
          mul_le_mul_of_nonneg_right (bessel01Coeff_le_inv_fact j) (by positivity)
      _ = |t| ^ j / (j.factorial : ℝ) := by ring
  have heven : Summable (fun m : ℕ => bessel01Coeff (2 * m) * t ^ (2 * m)) :=
    hsum.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun m : ℕ => bessel01Coeff (2 * m + 1) * t ^ (2 * m + 1)) :=
    hsum.comp_injective (fun a b h => by omega)
  rw [(heven.hasSum.even_add_odd hodd.hasSum).tsum_eq]
  unfold besselI
  congr 1
  · refine tsum_congr fun m => ?_
    unfold besselTerm bessel01Coeff
    simp only [Nat.mul_mod_right, ite_true, show 2 * m / 2 = m by omega, Nat.zero_add, div_pow, pow_mul]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, sq]; ring
  · refine tsum_congr fun m => ?_
    unfold besselTerm bessel01Coeff
    have ho : (2 * m + 1) % 2 ≠ 0 := by omega
    have hpow : 1 + 2 * m = 2 * m + 1 := by omega
    simp only [ho, ite_false, show (2 * m + 1) / 2 = m by omega, hpow, show 1 + m = m + 1 by omega]
    rw [pow_succ, pow_mul, div_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring

/-- **Key Term-by-Term Binomial-Wallis Inequality**: for ALL `t ≥ 0`,
`exp (2 * t) ≤ (1 + (π / 2) * t) * (I₀(t) + I₁(t))²`. -/
lemma exp_two_mul_le_bessel01_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (2 * t) ≤ (1 + (Real.pi / 2) * t) * (besselI 0 t + besselI 1 t) ^ 2 := by
  have hsum01 : Summable (fun j : ℕ => bessel01Coeff j * t ^ j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (bessel01Coeff_nonneg j) (pow_nonneg ht j))
      (fun j => ?_) (Real.summable_pow_div_factorial t)
    calc bessel01Coeff j * t ^ j ≤ (1 / (j.factorial : ℝ)) * t ^ j :=
          mul_le_mul_of_nonneg_right (bessel01Coeff_le_inv_fact j) (pow_nonneg ht j)
      _ = t ^ j / (j.factorial : ℝ) := by ring
  let b : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), bessel01Coeff j * bessel01Coeff (k - j)
  have hsq_sum : HasSum (fun k : ℕ => b k * t ^ k) ((besselI 0 t + besselI 1 t) ^ 2) := by
    rw [bessel01_eq_tsum t, sq]
    have hc := hasSum_sum_range_mul_of_summable_norm hsum01.norm hsum01.norm
    refine hc.congr_fun fun k => ?_
    simp only [b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show t ^ k = t ^ j * t ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]; ring
  have hshift : HasSum (fun k : ℕ => (if k = 0 then 0 else (Real.pi / 2) * b (k - 1)) * t ^ k)
      ((Real.pi / 2) * t * (besselI 0 t + besselI 1 t) ^ 2) := by
    have h1 := (hsq_sum.mul_left ((Real.pi / 2) * t))
    have h2 : HasSum (fun k : ℕ => (Real.pi / 2) * b k * t ^ (k + 1))
        ((Real.pi / 2) * t * (besselI 0 t + besselI 1 t) ^ 2) := by
      refine h1.congr_fun fun k => ?_; rw [pow_succ]; ring
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    exact h2
  have htot := hsq_sum.add hshift
  have hrhs_eq : (besselI 0 t + besselI 1 t) ^ 2 + (Real.pi / 2) * t * (besselI 0 t + besselI 1 t) ^ 2
      = (1 + (Real.pi / 2) * t) * (besselI 0 t + besselI 1 t) ^ 2 := by ring
  rw [hrhs_eq] at htot
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← htot.tsum_eq]
  refine (Real.summable_pow_div_factorial (2 * t)).tsum_le_tsum (fun k => ?_) htot.summable
  rw [mul_pow, mul_div_right_comm]
  have hcoeff : (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ b k + if k = 0 then 0 else (Real.pi / 2) * b (k - 1) := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · simp [b, bessel01Coeff]
      · simp only [show 2 * (m + 1) ≠ 0 by omega, ite_false,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        have hb_even : b (2 * (m + 1)) = (((2 * (m + 1) + 1).choose (m + 1) : ℝ))
            / ((4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 2) := by
          simpa only [b, bessel01Coeff] using vandermonde_even_sq (m + 1)
        have hb_odd : b (2 * m + 1) = (((2 * m + 1).choose m : ℝ))
            / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := vandermonde_odd_sq m
        rw [hb_even, hb_odd]
        -- Express both in terms of C := ((2*(m+1)).choose (m+1) / 4^(m+1))^2 and apply wallis_central_binom (m+1)!
        set n : ℕ := m + 1
        have hch_n : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
          rw [show 2 * n - n = n by omega] at h
          rw [sq, ← mul_assoc]; exact_mod_cast h
        have hch_2n1 : ((2 * n + 1).choose n : ℝ) * ((n + 1 : ℕ) : ℝ)
            = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) := by
          have h := Nat.add_one_mul_choose_eq (2 * n) n
          have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
            rw [← Nat.choose_symm (show n + 1 ≤ 2 * n + 1 by omega), show 2 * n + 1 - (n + 1) = n by omega]
          rw [hsym] at h
          exact_mod_cast h.symm
        have hch_prev : ((2 * m + 1).choose m : ℝ) * 2 = ((2 * n).choose n : ℝ) := by
          have h := Nat.choose_succ_succ (2 * m + 1) m
          have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            rw [← Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega), show 2 * m + 1 - (m + 1) = m by omega]
          have h1 : (2 * m + 1).succ = 2 * n := by omega
          have h2 : m.succ = n := rfl
          rw [hsym, h1, h2] at h
          have h' : ((2 * n).choose n : ℝ) = ((2 * m + 1).choose m : ℝ) + ((2 * m + 1).choose m : ℝ) := by
            exact_mod_cast h
          linarith
        have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hratio : ((((2 * n + 1).choose n : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)
              + Real.pi / 2 * (((2 * m + 1).choose m : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * (n.factorial : ℝ))))
              * (((2 * n).factorial : ℝ) / (2 : ℝ) ^ (2 * n)))
            = (Real.pi * (n : ℝ) + ((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
              * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) ^ 2 := by
          rw [show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
          rw [← hch_n, show (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ m by rw [show n = m + 1 by rfl, pow_succ]; ring]
          have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
          have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2n1_eq : ((2 * n + 1).choose n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            field_simp [hn1]; linarith
          have hprev_eq : ((2 * m + 1).choose m : ℝ) = ((2 * n).choose n : ℝ) / 2 := by linarith
          rw [h2n1_eq, hprev_eq]
          have hmf_eq : (m.factorial : ℝ) = (n.factorial : ℝ) / (n : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn_ne]; linarith
          rw [hmf_eq]
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          field_simp [h4m, hnf, hn1, hn_ne]; ring
        -- Now prove the RHS ≥ 1!
        have hge1 : 1 ≤ (Real.pi * (n : ℝ) + ((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
            * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) ^ 2 := by
          rcases m with _ | m'
          · -- n = 1: direct check! (π + 3/2) * (1/2)^2 = (π + 1.5)/4 > 4.64/4 > 1!
            have hpi : 3 < Real.pi := Real.pi_gt_three
            have : n = 1 := rfl
            rw [this]; norm_num; linarith
          · -- n = m' + 2 ≥ 2: (2n+1)/(n+1) ≥ 5/3 > π/2, apply wallis_central_binom n!
            have hw := wallis_central_binom n
            have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
            have hfrac : Real.pi / 2 ≤ ((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
              push_cast; nlinarith
            have hnum : Real.pi * ((n : ℝ) + 1 / 2) ≤ Real.pi * (n : ℝ) + ((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              linarith
            calc (1 : ℝ) = (Real.pi * ((n : ℝ) + 1 / 2)) * (1 / (Real.pi * ((n : ℝ) + 1 / 2))) := by
                  field_simp [ne_of_gt (by positivity : 0 < Real.pi * ((n : ℝ) + 1 / 2))]
              _ ≤ (Real.pi * (n : ℝ) + ((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
                  * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) ^ 2 :=
                mul_le_mul hnum hw (by positivity) (by positivity)
        have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) / (2 : ℝ) ^ (2 * n) := by positivity
        rw [← hratio] at hge1
        have hdiv : 1 / (((2 * n).factorial : ℝ) / (2 : ℝ) ^ (2 * n))
            ≤ ((2 * n + 1).choose n : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)
              + Real.pi / 2 * (((2 * m + 1).choose m : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * (n.factorial : ℝ))) :=
          (div_le_iff₀ hfac_pos).mpr hge1
        convert hdiv using 1
        field_simp
    · -- Odd case k = 2 * m + 1:
      simp only [show 2 * m + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
      have hb_odd : b (2 * m + 1) = (((2 * m + 1).choose m : ℝ))
          / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := vandermonde_odd_sq m
      have hb_even : b (2 * m) = (((2 * m + 1).choose m : ℝ))
          / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
        simpa only [b, bessel01Coeff] using vandermonde_even_sq m
      rw [hb_odd, hb_even]
      have hch_m : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * m - m = m by omega] at h
        rw [sq, ← mul_assoc]; exact_mod_cast h
      have hch_2m1 : ((2 * m + 1).choose m : ℝ) * ((m + 1 : ℕ) : ℝ)
          = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
        have h := Nat.add_one_mul_choose_eq (2 * m) m
        have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
          rw [← Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega), show 2 * m + 1 - (m + 1) = m by omega]
        rw [hsym] at h; exact_mod_cast h.symm
      have hfac_2m1 : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * m)
      have hfac_m1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hratio : ((((2 * m + 1).choose m : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))
            + Real.pi / 2 * (((2 * m + 1).choose m : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)))
            * (((2 * m + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * m + 1)))
          = ((Real.pi / 4) * (((2 * m + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ))
              + ((2 * m + 1 : ℕ) : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))
            * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
        rw [show (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m by rw [pow_succ, pow_mul]; norm_num; ring]
        rw [hfac_2m1, ← hch_m, hfac_m1]
        have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2m1_eq : ((2 * m + 1).choose m : ℝ)
            = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          field_simp [hm1]; linarith
        rw [h2m1_eq]
        field_simp [h4m, hmf, hm1]; ring
      have hge1 : 1 ≤ ((Real.pi / 4) * (((2 * m + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ))
            + ((2 * m + 1 : ℕ) : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))
          * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
        rcases m with _ | m
        · have hpi : 3 < Real.pi := Real.pi_gt_three
          norm_num; linarith
        · rcases m with _ | m'
          · have hpi : 3 < Real.pi := Real.pi_gt_three
            norm_num; linarith
          · -- m = m' + 2 ≥ 2: (2m+1)/(2(m+1)) ≥ 5/6 > π/4, so the bracket ≥ π * (m + 1/2)!
            set n : ℕ := m' + 2
            have hw := wallis_central_binom n
            have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
            have hbrack : Real.pi * ((n : ℝ) + 1 / 2)
                ≤ (Real.pi / 4) * (((2 * n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ))
                  + ((2 * n + 1 : ℕ) : ℝ) ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
              have hden_pos : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
              have hdiff : ((Real.pi / 4) * (((2 * n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ))
                    + ((2 * n + 1 : ℕ) : ℝ) ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))
                  - Real.pi * ((n : ℝ) + 1 / 2)
                  = (((2 * n + 1 : ℕ) : ℝ) * (2 * ((2 * n + 1 : ℕ) : ℝ) - Real.pi * ((n + 1 : ℕ) : ℝ)))
                    / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
                have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                push_cast; field_simp [hn1]; ring
              have hnum_nn : 0 ≤ ((2 * n + 1 : ℕ) : ℝ) * (2 * ((2 * n + 1 : ℕ) : ℝ) - Real.pi * ((n + 1 : ℕ) : ℝ)) := by
                apply mul_nonneg (by positivity)
                push_cast; nlinarith
              have hdiv_nn : 0 ≤ (((2 * n + 1 : ℕ) : ℝ) * (2 * ((2 * n + 1 : ℕ) : ℝ) - Real.pi * ((n + 1 : ℕ) : ℝ)))
                  / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) := div_nonneg hnum_nn (le_of_lt hden_pos)
              linarith
            calc (1 : ℝ) = (Real.pi * ((n : ℝ) + 1 / 2)) * (1 / (Real.pi * ((n : ℝ) + 1 / 2))) := by
                  field_simp [ne_of_gt (by positivity : 0 < Real.pi * ((n : ℝ) + 1 / 2))]
              _ ≤ ((Real.pi / 4) * (((2 * n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ))
                    + ((2 * n + 1 : ℕ) : ℝ) ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))
                  * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) ^ 2 :=
                mul_le_mul hbrack hw (by positivity) (by positivity)
      have hfac_pos : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by positivity
      rw [← hratio] at hge1
      have hdiv : 1 / (((2 * m + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * m + 1))
          ≤ ((2 * m + 1).choose m : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))
            + Real.pi / 2 * (((2 * m + 1).choose m : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)) :=
        (div_le_iff₀ hfac_pos).mpr hge1
      convert hdiv using 1
      field_simp
  have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg ht k)
  linarith

/-- **Exact Rice Integral `f₁(x)`**: for all `x > 0`,
`∫₀^∞ s e^{-(s² + x²)/2} I₁(x s) ds = √(π/8) * x * e^{-x²/4} * (I₀(x²/4) + I₁(x²/4))`. -/
theorem rice_f1_eq {x : ℝ} (hx : 0 < x) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s ^ 2 + x ^ 2) / 2) * besselI 1 (x * s)
      = Real.sqrt (Real.pi / 8) * x * Real.exp (-x ^ 2 / 4)
        * (besselI 0 (x ^ 2 / 4) + besselI 1 (x ^ 2 / 4)) := by
  let term : ℕ → ℝ → ℝ := fun k s =>
    Real.exp (-x ^ 2 / 2) * ((x / 2) ^ (1 + 2 * k) / ((k.factorial : ℝ) * ((1 + k).factorial : ℝ)))
      * (s ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * s ^ 2))
  have hpoint : ∀ s : ℝ, s * Real.exp (-(s ^ 2 + x ^ 2) / 2) * besselI 1 (x * s) = ∑' k, term k s := by
    intro s
    unfold besselI
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold besselTerm term
    have hexp : Real.exp (-(s ^ 2 + x ^ 2) / 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, show x * s / 2 = (x / 2) * s by ring, mul_pow,
        show 2 * (k + 1) = (1 + 2 * k) + 1 by omega, pow_succ]
    ring
  simp_rw [hpoint]
  have hint_k : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioi 0) := fun k =>
    (integrableOn_gaussMoment (2 * (k + 1)) (by norm_num)).const_mul _
  have hval_k : ∀ k : ℕ, ∫ s in Set.Ioi (0 : ℝ), term k s
      = Real.exp (-x ^ 2 / 2) * (Real.sqrt (Real.pi / 8) * x)
        * ((((2 * k + 1).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ)))
          * (x ^ 2 / 4) ^ k) := by
    intro k
    dsimp only [term]
    rw [integral_const_mul]
    change _ * gaussMoment (2 * (k + 1)) (1 / 2) = _
    rw [gaussMoment_even (k + 1) (by norm_num)]
    have hsq_pi : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = 4 * Real.sqrt (Real.pi / 8) := by
      have h1 : Real.pi / (1 / 2 : ℝ) = 16 * (Real.pi / 8) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
      have : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    have hfac2 : ((2 * (k + 1)).factorial : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact_mod_cast Nat.factorial_succ (2 * k + 1)
    have hfac_k1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hsq_pi, hfac2, show 1 + k = k + 1 by omega, show 1 + 2 * k = 2 * k + 1 by omega,
        pow_succ (x / 2), pow_mul (x / 2), div_pow, div_pow, div_pow, div_pow, one_pow]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by rw [pow_succ]; ring,
        show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring,
        show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        show ((2 : ℝ) ^ 2) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul],
        show ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) by push_cast [hfac_k1]; ring]
    push_cast
    field_simp [h2k, hkf, hk1]
  set t : ℝ := x ^ 2 / 4
  have ht : 0 ≤ t := by positivity
  have hsum01 : Summable (fun j : ℕ => bessel01Coeff j * t ^ j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (bessel01Coeff_nonneg j) (pow_nonneg ht j))
      (fun j => ?_) (Real.summable_pow_div_factorial t)
    calc bessel01Coeff j * t ^ j ≤ (1 / (j.factorial : ℝ)) * t ^ j :=
          mul_le_mul_of_nonneg_right (bessel01Coeff_le_inv_fact j) (pow_nonneg ht j)
      _ = t ^ j / (j.factorial : ℝ) := by ring
  have hconv : HasSum (fun k : ℕ =>
      (((2 * k + 1).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ))) * t ^ k)
      ((besselI 0 t + besselI 1 t) * Real.exp t) := by
    have hexp_sum : HasSum (fun j : ℕ => t ^ j / (j.factorial : ℝ)) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial t).hasSum
    have hc := hasSum_sum_range_mul_of_summable_norm hsum01.norm (Real.summable_pow_div_factorial t).norm
    rw [← bessel01_eq_tsum t, hexp_sum.tsum_eq] at hc
    refine hc.congr_fun fun k => ?_
    rw [← bessel01_exp_conv_eq k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show t ^ k = t ^ j * t ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]; ring
  have hsum_int : Summable (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), ‖term k s‖) := by
    have heq : (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), ‖term k s‖)
        = (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), term k s) := by
      funext k
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [Real.norm_of_nonneg]
      dsimp only [term]
      have hs0 : 0 ≤ s := le_of_lt hs
      positivity
    rw [heq]
    simp_rw [hval_k]
    exact hconv.summable.mul_left _
  rw [MeasureTheory.integral_tsum (fun k => (hint_k k).aestronglyMeasurable) (by
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) (ENNReal.ofReal_lt_top (r := ∑' k, ∫ s in Set.Ioi (0 : ℝ), ‖term k s‖)))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_int]
    refine tsum_congr fun k => ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)])]
  simp_rw [hval_k, tsum_mul_left]
  change Real.exp (-x ^ 2 / 2) * (Real.sqrt (Real.pi / 8) * x) * (∑' k, _) = _
  rw [hconv.tsum_eq]
  have hexp_comb : Real.exp (-x ^ 2 / 2) * Real.exp t = Real.exp (-x ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; simp only [t]; ring
  calc Real.exp (-x ^ 2 / 2) * (Real.sqrt (Real.pi / 8) * x) * ((besselI 0 t + besselI 1 t) * Real.exp t)
      = Real.sqrt (Real.pi / 8) * x * (Real.exp (-x ^ 2 / 2) * Real.exp t) * (besselI 0 t + besselI 1 t) := by ring
    _ = Real.sqrt (Real.pi / 8) * x * Real.exp (-x ^ 2 / 4) * (besselI 0 t + besselI 1 t) := by rw [hexp_comb]

/-- **Sharp Rational Lower Bound on Rice `f₁(x)`**: for ALL `x > 0`,
`x / √(x² + 8/π) ≤ ∫₀^∞ s e^{-(s² + x²)/2} I₁(x s) ds`! -/
theorem rice_f1_ge {x : ℝ} (hx : 0 < x) :
    x / Real.sqrt (x ^ 2 + 8 / Real.pi)
      ≤ ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s ^ 2 + x ^ 2) / 2) * besselI 1 (x * s) := by
  rw [rice_f1_eq hx]
  set t : ℝ := x ^ 2 / 4
  have ht : 0 ≤ t := by positivity
  have hkey := exp_two_mul_le_bessel01_sq ht
  have h1 : 1 ≤ (1 + (Real.pi / 2) * t) * (Real.exp (-t) * (besselI 0 t + besselI 1 t)) ^ 2 := by
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hkey (le_of_lt hexp_pos)
    have hL : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    have hR : Real.exp (-2 * t) * ((1 + (Real.pi / 2) * t) * (besselI 0 t + besselI 1 t) ^ 2)
        = (1 + (Real.pi / 2) * t) * (Real.exp (-t) * (besselI 0 t + besselI 1 t)) ^ 2 := by
      have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, hsq]; ring
    linarith
  have hsq_rhs : (x / Real.sqrt (x ^ 2 + 8 / Real.pi)) ^ 2
      ≤ (Real.sqrt (Real.pi / 8) * x * Real.exp (-x ^ 2 / 4) * (besselI 0 t + besselI 1 t)) ^ 2 := by
    have hfac_eq : (Real.pi / 8) * (x ^ 2 + 8 / Real.pi) = 1 + (Real.pi / 2) * t := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      simp only [t]; field_simp [hpi]; ring
    have hden_pos : 0 < x ^ 2 + 8 / Real.pi := by positivity
    rw [div_pow, Real.sq_sqrt (le_of_lt hden_pos), mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 8)]
    have hneg_eq : -x ^ 2 / 4 = -t := by simp only [t]; ring
    rw [hneg_eq, div_le_iff₀ hden_pos]
    calc x ^ 2 = x ^ 2 * 1 := by ring
      _ ≤ x ^ 2 * ((1 + (Real.pi / 2) * t) * (Real.exp (-t) * (besselI 0 t + besselI 1 t)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
      _ = Real.pi / 8 * x ^ 2 * Real.exp (-t) ^ 2 * (besselI 0 t + besselI 1 t) ^ 2 * (x ^ 2 + 8 / Real.pi) := by
          rw [← hfac_eq]; ring
  have hRHS_nn : 0 ≤ Real.sqrt (Real.pi / 8) * x * Real.exp (-x ^ 2 / 4) * (besselI 0 t + besselI 1 t) := by
    have h0 := besselI_nonneg 0 ht
    have h1' := besselI_nonneg 1 ht
    positivity
  have hLHS_nn : 0 ≤ x / Real.sqrt (x ^ 2 + 8 / Real.pi) := by positivity
  nlinarith [sq_nonneg (x / Real.sqrt (x ^ 2 + 8 / Real.pi)
    - Real.sqrt (Real.pi / 8) * x * Real.exp (-x ^ 2 / 4) * (besselI 0 t + besselI 1 t))]

/-! ## 4. Radial Ornstein–Uhlenbeck Potential `V_zero`, Lower Bound `V_lo`, & 3-Term Gaussian Envelope -/

/-- Exact 2D radial Ornstein–Uhlenbeck density weight `W_ρ(r, s)` relative to `dp(r) = r e^{-r²/2} dr`. -/
def W_ou (ρ r s : ℝ) : ℝ :=
  Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)

/-- Exact zero-gauge radial confining potential `V₀(ρ, r) = 2 ∫₀^∞ W_ρ(r, s) D₃(ρ r s / (1 - ρ²)) s e^{-s²/2} ds`. -/
def V_zero (ρ r : ℝ) : ℝ :=
  2 * ∫ s in Set.Ioi (0 : ℝ), W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))

/-- Explicit closed-form radial potential lower bound `V_lo(x)` (where `x = ρ r / √(1 - ρ²)`). -/
def V_lo (x : ℝ) : ℝ :=
  (11 / (2 * Real.pi ^ 2)) * (x / Real.sqrt (x ^ 2 + 8 / Real.pi))
  + (27 / (8 * Real.pi ^ 2) - 1 / 9) * (1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2)

/-- Pure 3-term Gaussian upper envelope `env(x) ≥ 1 / V_lo(x)` for ALL `x > 0`. -/
def invV_env (x : ℝ) : ℝ :=
  (295 / 100 : ℝ) / x * Real.exp (-x ^ 2) + (78 / 100 : ℝ) * Real.exp (-(1 / 20 : ℝ) * x ^ 2) + 132 / 100

/-- Change-of-variable Rice integral identity: `∫₀^∞ W_ρ(r, s) I_n(ρ r s / (1 - ρ²)) s e^{-s²/2} ds = ∫₀^∞ u e^{-(u²+x²)/2} I_n(x u) du`. -/
lemma ou_bessel_integral_eq (n : ℕ) {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), W_ou ρ r s * besselI n (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))
      = ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + (ρ * r / Real.sqrt (1 - ρ ^ 2)) ^ 2) / 2)
          * besselI n ((ρ * r / Real.sqrt (1 - ρ ^ 2)) * u) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs2
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (le_of_lt hs2)
  -- Substitute s = σ * u via MeasureTheory.integral_comp_mul_left_Ioi:
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ => W_ou ρ r s * besselI n (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)))
    (0 : ℝ) hσ
  rw [mul_zero, smul_eq_mul] at hsub
  have hsub' : ∫ x in Set.Ioi (0 : ℝ), W_ou ρ r x * besselI n (ρ * r * x / (1 - ρ ^ 2)) * (x * Real.exp (-x ^ 2 / 2))
      = σ * ∫ u in Set.Ioi (0 : ℝ), W_ou ρ r (σ * u) * besselI n (ρ * r * (σ * u) / (1 - ρ ^ 2)) * (σ * u * Real.exp (-(σ * u) ^ 2 / 2)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hσ), one_mul]
  rw [hsub', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  unfold W_ou
  have hexp : Real.exp (-ρ ^ 2 * (r ^ 2 + (σ * u) ^ 2) / (2 * (1 - ρ ^ 2))) * Real.exp (-(σ * u) ^ 2 / 2)
      = Real.exp (-(u ^ 2 + (ρ * r / σ) ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1
    rw [mul_pow, div_pow, hσ2]
    field_simp [ne_of_gt hs2]; ring
  have harg : ρ * r * (σ * u) / (1 - ρ ^ 2) = (ρ * r / σ) * u := by
    rw [← hσ2]; field_simp [ne_of_gt hσ]
  rw [harg]
  calc σ * (Real.exp (-ρ ^ 2 * (r ^ 2 + (σ * u) ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
        * besselI n (ρ * r / σ * u) * (σ * u * Real.exp (-(σ * u) ^ 2 / 2)))
      = (σ ^ 2 / (1 - ρ ^ 2)) * u * (Real.exp (-ρ ^ 2 * (r ^ 2 + (σ * u) ^ 2) / (2 * (1 - ρ ^ 2)))
        * Real.exp (-(σ * u) ^ 2 / 2)) * besselI n (ρ * r / σ * u) := by ring
    _ = u * Real.exp (-(u ^ 2 + (ρ * r / σ) ^ 2) / 2) * besselI n (ρ * r / σ * u) := by
        rw [hσ2, div_self (ne_of_gt hs2), one_mul, hexp]

lemma integrableOn_ou_bessel (n : ℕ) {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => W_ou ρ r s * besselI n (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)))
      (Set.Ioi 0) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hdom : IntegrableOn (fun s : ℝ =>
      (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)) * (s * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)))
      (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ =>
        (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)) * (s ^ 1 * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)))
        (Set.Ioi 0) :=
      (integrableOn_gaussMoment 1 (by positivity : (0 : ℝ) < 1 / (4 * (1 - ρ ^ 2)))).const_mul _
    exact h1.congr_fun (fun s _ => by dsimp only; rw [pow_one]) measurableSet_Ioi
  refine hdom.mono' ?_ ?_
  · -- Continuous on ℝ, hence AEStronglyMeasurable
    have hcont : Continuous (fun s : ℝ => W_ou ρ r s * besselI n (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))) := by
      have hI_cont : Continuous (besselI n) := by
        refine continuous_iff_continuousAt.mpr fun z => ?_
        -- besselI n is differentiable everywhere (hasDerivAt for n=0 and n+1)!
        rcases n with _ | m
        · exact (hasDerivAt_besselI_zero z).continuousAt
        · exact (hasDerivAt_besselI_succ m z).continuousAt
      unfold W_ou
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hz : 0 ≤ ρ * r * s / (1 - ρ ^ 2) := by positivity
    have hI_le : besselI n (ρ * r * s / (1 - ρ ^ 2)) ≤ Real.exp (ρ * r * s / (1 - ρ ^ 2)) :=
      besselI_le_exp n hz
    have hI_nn : 0 ≤ besselI n (ρ * r * s / (1 - ρ ^ 2)) := besselI_nonneg n hz
    unfold W_ou
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
          * besselI n (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))
        ≤ Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
          * Real.exp (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)) := by
            gcongr
      _ = (s / (1 - ρ ^ 2)) * Real.exp (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2))) := by
            have hexp_comb : Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) * Real.exp (ρ * r * s / (1 - ρ ^ 2)) * Real.exp (-s ^ 2 / 2)
                = Real.exp (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2))) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; field_simp [ne_of_gt hs2]; ring
            calc Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
                  * Real.exp (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))
                = (s / (1 - ρ ^ 2)) * (Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2)))
                  * Real.exp (ρ * r * s / (1 - ρ ^ 2)) * Real.exp (-s ^ 2 / 2)) := by ring
              _ = _ := by rw [hexp_comb]
      _ ≤ (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2))
          * (s * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)) := by
            have hquad : -(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2))
                ≤ ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2)) + -(1 / (4 * (1 - ρ ^ 2))) * s ^ 2 := by
              have hdiff : ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2)) + -(1 / (4 * (1 - ρ ^ 2))) * s ^ 2
                  - (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2)))
                  = (s - 2 * ρ * r) ^ 2 / (4 * (1 - ρ ^ 2)) := by
                field_simp [ne_of_gt hs2]; ring
              have hnn : 0 ≤ (s - 2 * ρ * r) ^ 2 / (4 * (1 - ρ ^ 2)) := by positivity
              linarith
            have hexp := Real.exp_le_exp.mpr hquad
            rw [Real.exp_add] at hexp
            calc (s / (1 - ρ ^ 2)) * Real.exp (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2)))
                ≤ (s / (1 - ρ ^ 2)) * (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2)))
                  * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ = _ := by ring

lemma integrableOn_ou_D3 {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)))
      (Set.Ioi 0) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hdom : IntegrableOn (fun s : ℝ =>
      (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)) * (s * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)))
      (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ =>
        (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)) * (s ^ 1 * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)))
        (Set.Ioi 0) :=
      (integrableOn_gaussMoment 1 (by positivity : (0 : ℝ) < 1 / (4 * (1 - ρ ^ 2)))).const_mul _
    exact h1.congr_fun (fun s _ => by dsimp only; rw [pow_one]) measurableSet_Ioi
  have hD_bound : ∀ z : ℝ, 0 ≤ z → |D3_vm z| ≤ 2 * Real.exp z := by
    intro z hz
    unfold D3_vm
    have hs_ub : Summable (fun n : ℕ => ((27 / (4 * Real.pi ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) * Real.exp z) := by
      have h1 := ((hasSum_zeta_two.summable.comp_injective Nat.succ_injective).mul_left (27 / (4 * Real.pi ^ 2))).mul_right (Real.exp z)
      exact h1
    have hsum_term : Summable (fun n : ℕ => dCoeff (n + 1) * besselI (n + 1) z) := by
      refine Summable.of_norm_bounded hs_ub fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselI_nonneg (n + 1) hz)]
      exact mul_le_mul (abs_dCoeff_le (n + 1) (Nat.succ_pos n)) (besselI_le_exp (n + 1) hz)
        (besselI_nonneg _ hz) (by positivity)
    calc |∑' n, dCoeff (n + 1) * besselI (n + 1) z|
        ≤ ∑' n, |dCoeff (n + 1) * besselI (n + 1) z| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_term.norm
      _ ≤ ∑' n, ((27 / (4 * Real.pi ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) * Real.exp z := by
          refine hsum_term.abs.tsum_le_tsum (fun n => ?_) hs_ub
          rw [abs_mul, abs_of_nonneg (besselI_nonneg (n + 1) hz)]
          exact mul_le_mul (abs_dCoeff_le (n + 1) (Nat.succ_pos n)) (besselI_le_exp (n + 1) hz)
            (besselI_nonneg _ hz) (by positivity)
      _ = (27 / (4 * Real.pi ^ 2) * (Real.pi ^ 2 / 6)) * Real.exp z := by
          rw [tsum_mul_right, tsum_mul_left]
          congr 2
          have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
          simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero] at hshift
          rw [← hshift.tsum_eq]
      _ ≤ 2 * Real.exp z := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hval : 27 / (4 * Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 9 / 8 := by field_simp [hpi]; norm_num
          rw [hval]
          nlinarith [Real.exp_pos z]
  have hcont_D3 : Continuous D3_vm := by
    refine continuous_iff_continuousAt.mpr fun z₀ => ?_
    let R : ℝ := |z₀| + 1
    have hu : TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, dCoeff (n + 1) * besselI (n + 1) z)
        D3_vm atTop (Set.Icc (-R) R) := by
      refine tendstoUniformlyOn_tsum_nat (u := fun n => ((27 / (4 * Real.pi ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) * Real.exp R) ?_ ?_
      · exact ((hasSum_zeta_two.summable.comp_injective Nat.succ_injective).mul_left (27 / (4 * Real.pi ^ 2))).mul_right (Real.exp R)
      · intro n z hz
        rw [Real.norm_eq_abs, abs_mul]
        have hI_abs : |besselI (n + 1) z| ≤ Real.exp R := by
          have hz_le : |z| ≤ R := abs_le.mpr hz
          calc |besselI (n + 1) z|
              ≤ ∑' k, |besselTerm (n + 1) k z| := by
                unfold besselI
                simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (besselI_summable (n + 1) z).norm
            _ = besselI (n + 1) |z| := by
                unfold besselI besselTerm
                refine tsum_congr fun k => ?_
                have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) * ((n + 1 + k).factorial : ℝ) := by positivity
                rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hfac_pos]
            _ ≤ Real.exp |z| := besselI_le_exp (n + 1) (abs_nonneg z)
            _ ≤ Real.exp R := Real.exp_le_exp.mpr hz_le
        exact mul_le_mul (abs_dCoeff_le (n + 1) (Nat.succ_pos n)) hI_abs (abs_nonneg _) (by positivity)
    have hcont_on : ContinuousOn D3_vm (Set.Icc (-R) R) := by
      refine hu.continuousOn (Filter.Eventually.of_forall fun N => ?_).frequently
      have hcont_N : Continuous (fun z : ℝ => ∑ n ∈ Finset.range N, dCoeff (n + 1) * besselI (n + 1) z) := by
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
        | succ N ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (continuous_const.mul
            (continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselI_succ N z).continuousAt))
      exact hcont_N.continuousOn
    exact hcont_on.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le z₀]) (by linarith [le_abs_self z₀]))
  refine (hdom.const_mul 2).mono' ?_ ?_
  · have hcont : Continuous (fun s : ℝ => W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))) := by
      unfold W_ou; fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hz : 0 ≤ ρ * r * s / (1 - ρ ^ 2) := by positivity
    unfold W_ou
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)),
        abs_of_nonneg (by positivity : 0 ≤ s * Real.exp (-s ^ 2 / 2))]
    calc Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
          * |D3_vm (ρ * r * s / (1 - ρ ^ 2))| * (s * Real.exp (-s ^ 2 / 2))
        ≤ Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
          * (2 * Real.exp (ρ * r * s / (1 - ρ ^ 2))) * (s * Real.exp (-s ^ 2 / 2)) := by
            gcongr; exact hD_bound _ hz
      _ = 2 * ((s / (1 - ρ ^ 2)) * Real.exp (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2)))) := by
            have hexp_comb : Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) * Real.exp (ρ * r * s / (1 - ρ ^ 2)) * Real.exp (-s ^ 2 / 2)
                = Real.exp (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2))) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; field_simp [ne_of_gt hs2]; ring
            calc Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2)
                  * (2 * Real.exp (ρ * r * s / (1 - ρ ^ 2))) * (s * Real.exp (-s ^ 2 / 2))
                = 2 * ((s / (1 - ρ ^ 2)) * (Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2)))
                  * Real.exp (ρ * r * s / (1 - ρ ^ 2)) * Real.exp (-s ^ 2 / 2))) := by ring
              _ = _ := by rw [hexp_comb]
      _ ≤ 2 * ((Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2))
          * (s * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2))) := by
            have hquad : -(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2))
                ≤ ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2)) + -(1 / (4 * (1 - ρ ^ 2))) * s ^ 2 := by
              have hdiff : ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2)) + -(1 / (4 * (1 - ρ ^ 2))) * s ^ 2
                  - (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2)))
                  = (s - 2 * ρ * r) ^ 2 / (4 * (1 - ρ ^ 2)) := by
                field_simp [ne_of_gt hs2]; ring
              have hnn : 0 ≤ (s - 2 * ρ * r) ^ 2 / (4 * (1 - ρ ^ 2)) := by positivity
              linarith
            have hexp := Real.exp_le_exp.mpr hquad
            rw [Real.exp_add] at hexp
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            calc (s / (1 - ρ ^ 2)) * Real.exp (-(s ^ 2 - 2 * ρ * r * s + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2)))
                ≤ (s / (1 - ρ ^ 2)) * (Real.exp (ρ ^ 2 * r ^ 2 / (2 * (1 - ρ ^ 2)))
                  * Real.exp (-(1 / (4 * (1 - ρ ^ 2))) * s ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ = _ := by ring

/-- **Master Potential Lower Bound `V_lo(x) ≤ V_zero(ρ, r)`** for ALL `ρ ∈ (0, 1)` and ALL `r > 0`! -/
theorem V0_ge_Vlo {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) :
    V_lo (ρ * r / Real.sqrt (1 - ρ ^ 2)) ≤ V_zero ρ r := by
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  set x : ℝ := ρ * r / Real.sqrt (1 - ρ ^ 2)
  have hx : 0 < x := by positivity
  have hint1 := integrableOn_ou_bessel 1 hρ0 hρ1 hr
  have hint2 := integrableOn_ou_bessel 2 hρ0 hρ1 hr
  have hintD := integrableOn_ou_D3 hρ0 hρ1 hr
  have hpoint : ∀ s ∈ Set.Ioi (0 : ℝ),
      ((11 / (4 * Real.pi ^ 2)) * (W_ou ρ r s * besselI 1 (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)))
        + (27 / (16 * Real.pi ^ 2) - 1 / 18) * (W_ou ρ r s * besselI 2 (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))))
      ≤ W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)) := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hz : 0 ≤ ρ * r * s / (1 - ρ ^ 2) := by positivity
    have hD := D3_vm_ge hz
    have hW_nn : 0 ≤ W_ou ρ r s * (s * Real.exp (-s ^ 2 / 2)) := by unfold W_ou; positivity
    nlinarith
  have hmono : (11 / (4 * Real.pi ^ 2)) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 1 (x * u))
        + (27 / (16 * Real.pi ^ 2) - 1 / 18) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 2 (x * u))
      ≤ ∫ s in Set.Ioi (0 : ℝ), W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)) := by
    have hm := setIntegral_mono_on
      ((hint1.const_mul (11 / (4 * Real.pi ^ 2))).add (hint2.const_mul (27 / (16 * Real.pi ^ 2) - 1 / 18)))
      hintD measurableSet_Ioi hpoint
    have hadd_eq : ∫ s in Set.Ioi (0 : ℝ),
          ((11 / (4 * Real.pi ^ 2)) * (W_ou ρ r s * besselI 1 (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)))
            + (27 / (16 * Real.pi ^ 2) - 1 / 18) * (W_ou ρ r s * besselI 2 (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2))))
        = (11 / (4 * Real.pi ^ 2)) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 1 (x * u))
          + (27 / (16 * Real.pi ^ 2) - 1 / 18) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 2 (x * u)) := by
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
          ou_bessel_integral_eq 1 hρ0 hρ1 hr, ou_bessel_integral_eq 2 hρ0 hρ1 hr]
    exact hadd_eq ▸ hm
  have hf1 := rice_f1_ge hx
  have hf2 := rice_f2 hx
  have hc1_nn : 0 ≤ (11 : ℝ) / (2 * Real.pi ^ 2) := by positivity
  have hc2_nn : 0 ≤ (27 : ℝ) / (8 * Real.pi ^ 2) - 1 / 9 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  unfold V_zero V_lo
  rw [hf2] at hmono
  have h2 : (11 / (2 * Real.pi ^ 2)) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 1 (x * u))
      + (27 / (8 * Real.pi ^ 2) - 1 / 9) * (1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2)
      ≤ 2 * ∫ s in Set.Ioi (0 : ℝ), W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)) := by
    calc (11 / (2 * Real.pi ^ 2)) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 1 (x * u))
          + (27 / (8 * Real.pi ^ 2) - 1 / 9) * (1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2)
        = 2 * ((11 / (4 * Real.pi ^ 2)) * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2 + x ^ 2) / 2) * besselI 1 (x * u))
          + (27 / (16 * Real.pi ^ 2) - 1 / 18) * (1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2)) := by ring
      _ ≤ 2 * ∫ s in Set.Ioi (0 : ℝ), W_ou ρ r s * D3_vm (ρ * r * s / (1 - ρ ^ 2)) * (s * Real.exp (-s ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hmono zero_le_two
  nlinarith

/-! ## 5. Alternating Taylor Bounds on `exp(-y)` & 100% Pure-Rational Proof of `1 / V_lo(x) ≤ invV_env(x)` -/

/-- Truncated alternating Taylor sum `∑_{j < n} (-y)^j / j!` for `exp(-y)`. -/
def expNegSum (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-y) ^ j / (j.factorial : ℝ)

lemma hasDerivAt_expNegSum (n : ℕ) (y : ℝ) :
    HasDerivAt (expNegSum (n + 1)) (-expNegSum n y) y := by
  induction n with
  | zero =>
    have h1 : expNegSum 1 = fun _ => (1 : ℝ) := by funext t; simp [expNegSum]
    have h0 : expNegSum 0 y = 0 := by simp [expNegSum]
    rw [h1, h0, neg_zero]
    exact hasDerivAt_const y 1
  | succ n ih =>
    have hsplit : expNegSum (n + 2) = fun t => expNegSum (n + 1) t + (-t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext t; unfold expNegSum; rw [Finset.sum_range_succ]
    rw [hsplit]
    have hterm : HasDerivAt (fun t : ℝ => (-t) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (-((-y) ^ n / (n.factorial : ℝ))) y := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
      have h2 := (h1.pow (n + 1)).div_const ((n + 1).factorial : ℝ)
      convert h2 using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hnf, hn1]
    convert ih.add hterm using 1
    unfold expNegSum; rw [Finset.sum_range_succ]; ring

/-- **Global Alternating Taylor Bounds on `exp(-y)`** (valid for ALL `y ≥ 0` and ALL `k : ℕ`, with NO restriction `y < 2k`!):
`expNegSum (2*k + 2) y ≤ exp (-y) ≤ expNegSum (2*k + 1) y`. -/
theorem exp_neg_alternating_bounds (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    expNegSum (2 * k + 2) y ≤ Real.exp (-y) ∧ Real.exp (-y) ≤ expNegSum (2 * k + 1) y := by
  induction k generalizing y with
  | zero =>
    constructor
    · have hmono : MonotoneOn (fun t : ℝ => Real.exp (-t) - (1 - t)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · fun_prop
        · exact (Differentiable.sub (Real.differentiable_exp.comp differentiable_neg)
            (differentiable_const 1 |>.sub differentiable_id)).differentiableOn
        · intro t ht
          have ht_pos : 0 < t := by simpa [interior_Ici] using ht
          have h0 : 0 ≤ t := le_of_lt ht_pos
          have hd : HasDerivAt (fun s : ℝ => Real.exp (-s) - (1 - s)) (-Real.exp (-t) + 1) t := by
            have h1 := ((hasDerivAt_id' t).neg.exp).sub ((hasDerivAt_const t 1).sub (hasDerivAt_id' t))
            convert h1 using 1; simp only [Pi.neg_apply]; ring
          rw [hd.deriv]
          have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
      simp only [neg_zero, Real.exp_zero, sub_zero, sub_self] at h0
      have heq : expNegSum 2 y = 1 - y := by
        unfold expNegSum; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
      rw [heq]; linarith
    · have heq : expNegSum 1 y = 1 := by simp [expNegSum]
      rw [heq]; exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    have hupper : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ expNegSum (2 * (k + 1) + 1) t := by
      intro t ht
      have hmono : MonotoneOn (fun s : ℝ => expNegSum (2 * k + 3) s - Real.exp (-s)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((Continuous.sub (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_expNegSum (2 * k + 2) s).continuousAt)
            (Real.continuous_exp.comp continuous_neg))).continuousOn
        · exact (Differentiable.sub (fun s => (hasDerivAt_expNegSum (2 * k + 2) s).differentiableAt)
            (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
        · intro s hs
          have hs_pos : 0 < s := by simpa [interior_Ici] using hs
          have hs0 : 0 ≤ s := le_of_lt hs_pos
          have hd : HasDerivAt (fun u : ℝ => expNegSum (2 * k + 3) u - Real.exp (-u))
              (Real.exp (-s) - expNegSum (2 * k + 2) s) s := by
            have h1 := (hasDerivAt_expNegSum (2 * k + 2) s).sub ((hasDerivAt_id' s).neg.exp)
            convert h1 using 1; simp only [Pi.neg_apply]; ring
          rw [hd.deriv]
          linarith [(ih hs0).1]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      have he0 : expNegSum (2 * k + 3) 0 = 1 := by
        unfold expNegSum
        rw [Finset.sum_range_succ']
        simp
      simp only [he0, neg_zero, Real.exp_zero, sub_self] at h0
      simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using (sub_nonneg.mp h0)
    refine ⟨?_, hupper y hy⟩
    have hmono : MonotoneOn (fun s : ℝ => Real.exp (-s) - expNegSum (2 * k + 4) s) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((Continuous.sub (Real.continuous_exp.comp continuous_neg)
          (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_expNegSum (2 * k + 3) s).continuousAt))).continuousOn
      · exact (Differentiable.sub (Real.differentiable_exp.comp differentiable_neg)
          (fun s => (hasDerivAt_expNegSum (2 * k + 3) s).differentiableAt)).differentiableOn
      · intro s hs
        have hs_pos : 0 < s := by simpa [interior_Ici] using hs
        have hs0 : 0 ≤ s := le_of_lt hs_pos
        have hd : HasDerivAt (fun u : ℝ => Real.exp (-u) - expNegSum (2 * k + 4) u)
            (expNegSum (2 * k + 3) s - Real.exp (-s)) s := by
          have h1 := ((hasDerivAt_id' s).neg.exp).sub (hasDerivAt_expNegSum (2 * k + 3) s)
          convert h1 using 1; simp only [Pi.neg_apply]; ring
        rw [hd.deriv]
        have hu := hupper s hs0
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hu
        linarith
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    have he0 : expNegSum (2 * k + 4) 0 = 1 := by
      unfold expNegSum
      rw [Finset.sum_range_succ']
      simp
    simp only [he0, neg_zero, Real.exp_zero, sub_self] at h0
    simpa only [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using (sub_nonneg.mp h0)

/-- `f₂(x) = 1 - 2(1 - exp(-x²/2))/x²` is strictly nonnegative and monotone increasing on `(0, ∞)`. -/
lemma f2_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ 1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2 := by
  have hu : 0 ≤ x ^ 2 / 2 := by positivity
  have hlb := (exp_neg_alternating_bounds 0 hu).1
  have heq : expNegSum 2 (x ^ 2 / 2) = 1 - x ^ 2 / 2 := by
    unfold expNegSum; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  rw [heq, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring] at hlb
  rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < x ^ 2)]
  linarith

lemma f2_mono : MonotoneOn (fun x : ℝ => 1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.sub continuousOn_const (ContinuousOn.div ?_ (continuous_pow 2).continuousOn fun x hx => ne_of_gt (sq_pos_of_pos hx))
    fun_prop
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 - Real.exp (-t ^ 2 / 2)) / t ^ 2)
        ((4 - (4 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2)) / x ^ 3) x := by
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x := by
        have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
        exact harg.exp
      have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-t ^ 2 / 2))) (2 * x * Real.exp (-x ^ 2 / 2)) x := by
        convert ((hasDerivAt_const x 1).sub he).const_mul 2 using 1; ring
      have hq := hnum.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx_ne)
      convert (hasDerivAt_const x 1).sub hq using 1
      field_simp [hx_ne]; ring
    exact h1.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 - Real.exp (-t ^ 2 / 2)) / t ^ 2)
        ((4 - (4 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2)) / x ^ 3) x := by
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x := by
        have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
        exact harg.exp
      have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-t ^ 2 / 2))) (2 * x * Real.exp (-x ^ 2 / 2)) x := by
        convert ((hasDerivAt_const x 1).sub he).const_mul 2 using 1; ring
      have hq := hnum.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx_ne)
      convert (hasDerivAt_const x 1).sub hq using 1
      field_simp [hx_ne]; ring
    rw [h1.deriv]
    have hadd := Real.add_one_le_exp (x ^ 2 / 2)
    have hmul : (4 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2) ≤ 4 := by
      have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
      have hprod : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; simp [show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring]
      nlinarith
    exact div_nonneg (by linarith) (by positivity)

/-- `f₂(x) / x` is monotone increasing on `(0, 1]`. -/
lemma f2_div_x_mono : MonotoneOn (fun x : ℝ => (1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2) / x) (Set.Ioc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun x hx => ne_of_gt hx.1
    refine ContinuousOn.sub continuousOn_const
      (ContinuousOn.div ?_ (continuous_pow 2).continuousOn fun x hx => ne_of_gt (sq_pos_of_pos hx.1))
    fun_prop
  · intro x hx
    rw [interior_Ioc] at hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have hd : HasDerivAt (fun t : ℝ => (1 - 2 * (1 - Real.exp (-t ^ 2 / 2)) / t ^ 2) / t)
        (((6 - x ^ 2) - (6 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2)) / x ^ 4) x := by
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x := by
        have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
        exact harg.exp
      have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-t ^ 2 / 2))) (2 * x * Real.exp (-x ^ 2 / 2)) x := by
        convert ((hasDerivAt_const x 1).sub he).const_mul 2 using 1; ring
      have hf2 := (hasDerivAt_const x 1).sub (hnum.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx_ne))
      convert hf2.div (hasDerivAt_id' x) hx_ne using 1
      simp only [Pi.sub_apply, Pi.div_apply]; field_simp [hx_ne]; ring
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx_pos : 0 < x := hx.1
    have hx_le : x ≤ 1 := le_of_lt hx.2
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hd : HasDerivAt (fun t : ℝ => (1 - 2 * (1 - Real.exp (-t ^ 2 / 2)) / t ^ 2) / t)
        (((6 - x ^ 2) - (6 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2)) / x ^ 4) x := by
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x := by
        have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
        exact harg.exp
      have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-t ^ 2 / 2))) (2 * x * Real.exp (-x ^ 2 / 2)) x := by
        convert ((hasDerivAt_const x 1).sub he).const_mul 2 using 1; ring
      have hf2 := (hasDerivAt_const x 1).sub (hnum.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx_ne))
      convert hf2.div (hasDerivAt_id' x) hx_ne using 1
      simp only [Pi.sub_apply, Pi.div_apply]; field_simp [hx_ne]; ring
    rw [hd.deriv]
    have hub := (exp_neg_alternating_bounds 1 (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)).2
    have heq : expNegSum 3 (x ^ 2 / 2) = 1 - x ^ 2 / 2 + x ^ 4 / 8 := by
      unfold expNegSum
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.factorial]; ring
    rw [heq, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring] at hub
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hnum : 0 ≤ (6 - x ^ 2) - (6 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2) := by
      have h1 : (6 + 2 * x ^ 2) * Real.exp (-x ^ 2 / 2) ≤ (6 + 2 * x ^ 2) * (1 - x ^ 2 / 2 + x ^ 4 / 8) :=
        mul_le_mul_of_nonneg_left hub (by positivity)
      have h2 : (6 - x ^ 2) - (6 + 2 * x ^ 2) * (1 - x ^ 2 / 2 + x ^ 4 / 8) = x ^ 4 * (1 - x ^ 2) / 4 := by ring
      have h3 : 0 ≤ x ^ 4 * (1 - x ^ 2) / 4 := by
        have h1m : 0 ≤ 1 - x ^ 2 := by linarith
        positivity
      linarith
    exact div_nonneg hnum (by positivity)

lemma V_lo_mono : MonotoneOn V_lo (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold V_lo
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hc2_nn : 0 ≤ (27 : ℝ) / (8 * Real.pi ^ 2) - 1 / 9 := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h1 : a / Real.sqrt (a ^ 2 + 8 / Real.pi) ≤ b / Real.sqrt (b ^ 2 + 8 / Real.pi) := by
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    have hsq : (a / Real.sqrt (a ^ 2 + 8 / Real.pi)) ^ 2 ≤ (b / Real.sqrt (b ^ 2 + 8 / Real.pi)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : 0 < 8 / Real.pi := by positivity
      have hab2 : a ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
    have hL : 0 ≤ a / Real.sqrt (a ^ 2 + 8 / Real.pi) := by positivity
    have hR : 0 ≤ b / Real.sqrt (b ^ 2 + 8 / Real.pi) := by positivity
    nlinarith [sq_nonneg (a / Real.sqrt (a ^ 2 + 8 / Real.pi) - b / Real.sqrt (b ^ 2 + 8 / Real.pi))]
  have h2 := f2_mono ha hb hab
  gcongr

lemma invV_env_anti : AntitoneOn invV_env (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold invV_env
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : (295 / 100 : ℝ) / b * Real.exp (-b ^ 2) ≤ (295 / 100 : ℝ) / a * Real.exp (-a ^ 2) := by
    apply mul_le_mul
    · exact div_le_div_of_nonneg_left (by norm_num) ha0 hab
    · exact Real.exp_le_exp.mpr (by nlinarith)
    · exact le_of_lt (Real.exp_pos _)
    · positivity
  have h2 : (78 / 100 : ℝ) * Real.exp (-(1 / 20 : ℝ) * b ^ 2) ≤ (78 / 100 : ℝ) * Real.exp (-(1 / 20 : ℝ) * a ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith
  linarith

/-! ### Pure Core-`Int` Computable Checker for All 25 Envelope Subintervals (`decide`, ZERO `native_decide`!) -/

end PluralityStablest
end

namespace PluralityStablest

/-- Exact unreduced rational `num / den` (`den > 0`) using ONLY kernel-reducible core `Int`/`Nat` operations! -/
private structure QInt where
  num : Int
  den : Nat
  deriving DecidableEq

private def qAdd (a b : QInt) : QInt := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
private def qSub (a b : QInt) : QInt := ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩
private def qMul (a b : QInt) : QInt := ⟨a.num * b.num, a.den * b.den⟩
private def qDivPos (a b : QInt) : QInt := ⟨a.num * (b.den : Int), a.den * b.num.toNat⟩
private def qMaxZero (a : QInt) : QInt := if a.num < 0 then ⟨0, 1⟩ else a
private def qLe (a b : QInt) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

/-- Exact Horner evaluation of `∑_{j=0}^{m} (-p/q)^j / j!` as a single `QInt` with denominator `q^m * m!` (ZERO `gcd`!). -/
private def expNegHornerAux (p q : Nat) : Nat → QInt → QInt
  | 0, acc => acc
  | j + 1, acc =>
    let d : Nat := q * (j + 1) * acc.den
    expNegHornerAux p q j ⟨(d : Int) - (p : Int) * acc.num, d⟩

private def expNegLoQI (p q k : Nat) : QInt :=
  if k = 0 then ⟨0, 1⟩ else expNegHornerAux p q (2 * k + 1) ⟨1, 1⟩

private def piLoQI : QInt := ⟨314159, 100000⟩
private def piHiQI : QInt := ⟨31416, 10000⟩
private def c1LoQI : QInt := qDivPos ⟨11, 2⟩ (qMul piHiQI piHiQI)
private def c2LoQI : QInt := qSub (qDivPos ⟨27, 8⟩ (qMul piHiQI piHiQI)) ⟨1, 9⟩
private def eightDivPiHiQI : QInt := qDivPos ⟨8, 1⟩ piLoQI

/-- Pure core-`Int` check for small intervals `(a, b] ⊆ (0, 1]`. -/
private def checkEnvSmall (an ad bn bd sn sd kf2 ke1 ke2 : Nat) : Bool :=
  let a : QInt := ⟨an, ad⟩
  let b : QInt := ⟨bn, bd⟩
  let s : QInt := ⟨sn, sd⟩
  let f2DivA : QInt :=
    if an = 0 ∨ kf2 = 0 then ⟨0, 1⟩
    else
      let e := expNegLoQI (an * an) (2 * ad * ad) kf2
      let u : QInt := ⟨an * an, 2 * ad * ad⟩
      qDivPos (qSub ⟨1, 1⟩ (qDivPos (qSub ⟨1, 1⟩ e) u)) a
  let e1 := expNegLoQI (bn * bn) (bd * bd) ke1
  let e2 := expNegLoQI (bn * bn) (20 * bd * bd) ke2
  decide (0 < ad) && decide (0 < bd) && decide (0 < sd) && decide (0 < sn) &&
  decide (an * bd < bn * ad) && decide (bn ≤ bd) &&
  qLe (qAdd (qMul b b) eightDivPiHiQI) (qMul s s) &&
  qLe ⟨0, 1⟩ f2DivA && qLe ⟨0, 1⟩ e1 && qLe ⟨0, 1⟩ e2 &&
  qLe ⟨1, 1⟩ (qMul (qAdd (qDivPos c1LoQI s) (qMul c2LoQI f2DivA))
    (qAdd (qAdd (qMul ⟨295, 100⟩ e1) (qMul (qMul ⟨78, 100⟩ a) e2)) (qMul ⟨132, 100⟩ a)))

/-- Pure core-`Int` check for monotone intervals `[a, b] ⊂ (0, ∞)`. -/
private def checkEnvBig (an ad bn bd sn sd kf2 ke1 ke2 : Nat) : Bool :=
  let a : QInt := ⟨an, ad⟩
  let b : QInt := ⟨bn, bd⟩
  let s : QInt := ⟨sn, sd⟩
  let e_f2 := expNegLoQI (an * an) (2 * ad * ad) kf2
  let u : QInt := ⟨an * an, 2 * ad * ad⟩
  let f2a : QInt := qMaxZero (qSub ⟨1, 1⟩ (qDivPos (qSub ⟨1, 1⟩ e_f2) u))
  let e1 := expNegLoQI (bn * bn) (bd * bd) ke1
  let e2 := expNegLoQI (bn * bn) (20 * bd * bd) ke2
  decide (0 < an) && decide (0 < ad) && decide (0 < bn) && decide (0 < bd) && decide (0 < sn) && decide (0 < sd) &&
  decide (an * bd ≤ bn * ad) &&
  qLe (qAdd (qMul a a) eightDivPiHiQI) (qMul s s) &&
  qLe ⟨0, 1⟩ e1 && qLe ⟨0, 1⟩ e2 &&
  qLe ⟨1, 1⟩ (qMul (qAdd (qDivPos (qMul c1LoQI a) s) (qMul c2LoQI f2a))
    (qAdd (qAdd (qDivPos (qMul ⟨295, 100⟩ e1) b) (qMul ⟨78, 100⟩ e2)) ⟨132, 100⟩))

private def envSmallList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (0, 1, 3, 20, 16029, 10000, 0, 1, 0),
    (3, 20, 3, 10, 8119, 5000, 0, 1, 1),
    (3, 10, 9, 20, 16581, 10000, 0, 1, 1),
    (9, 20, 11, 20, 16879, 10000, 1, 2, 1) ]

private def envBigList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (11, 20, 13, 20, 16879, 10000, 1, 1, 1),
    (13, 20, 3, 4, 17231, 10000, 1, 1, 1),
    (3, 4, 17, 20, 17633, 10000, 1, 2, 1),
    (17, 20, 9, 10, 18081, 10000, 1, 1, 1),
    (9, 10, 19, 20, 18321, 10000, 1, 1, 1),
    (19, 20, 1, 1, 4643, 2500, 1, 1, 1),
    (1, 1, 21, 20, 18833, 10000, 1, 2, 1),
    (21, 20, 11, 10, 19103, 10000, 1, 2, 1),
    (11, 10, 23, 20, 9691, 5000, 1, 2, 1),
    (23, 20, 6, 5, 1967, 1000, 1, 2, 1),
    (6, 5, 5, 4, 19967, 10000, 1, 3, 1),
    (5, 4, 13, 10, 20271, 10000, 1, 3, 1),
    (13, 10, 27, 20, 20583, 10000, 1, 3, 1),
    (27, 20, 7, 5, 20903, 10000, 1, 3, 1),
    (7, 5, 3, 2, 21229, 10000, 2, 4, 1),
    (3, 2, 33, 20, 21901, 10000, 2, 5, 1),
    (33, 20, 39, 20, 4591, 2000, 2, 6, 1),
    (39, 20, 59, 20, 12599, 5000, 2, 0, 1),
    (59, 20, 99, 20, 1677, 500, 0, 0, 2),
    (99, 20, 139, 20, 52009, 10000, 0, 0, 3) ]

private def checkChain (loN loD hiN hiD : Nat)
    (L : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (chk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  match L with
  | [] => decide (loN * hiD = hiN * loD)
  | (an, ad, bn, bd, sn, sd, k1, k2, k3) :: rest =>
    decide (an * loD = loN * ad) && decide (0 < ad) && decide (0 < bd) &&
    chk an ad bn bd sn sd k1 k2 k3 && checkChain bn bd hiN hiD rest chk

private lemma envSmallList_ok : checkChain 0 1 11 20 envSmallList checkEnvSmall = true := by decide
private lemma envBigList_ok : checkChain 11 20 139 20 envBigList checkEnvBig = true := by decide

noncomputable section

private def QInt.toReal (q : QInt) : ℝ := (q.num : ℝ) / (q.den : ℝ)

private lemma qAdd_toReal {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (qAdd a b).toReal = a.toReal + b.toReal := by
  unfold qAdd QInt.toReal; push_cast
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  field_simp [ha', hb']

private lemma qSub_toReal {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (qSub a b).toReal = a.toReal - b.toReal := by
  unfold qSub QInt.toReal; push_cast
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  field_simp [ha', hb']

private lemma qMul_toReal (a b : QInt) : (qMul a b).toReal = a.toReal * b.toReal := by
  unfold qMul QInt.toReal; push_cast; ring

private lemma qDivPos_toReal {a b : QInt} (hb_pos : 0 < b.num) :
    (qDivPos a b).toReal = a.toReal / b.toReal := by
  unfold qDivPos QInt.toReal
  have hb_cast : ((b.num.toNat : ℕ) : ℝ) = (b.num : ℝ) := by
    have : ((b.num.toNat : ℕ) : Int) = b.num := Int.toNat_of_nonneg (le_of_lt hb_pos)
    exact_mod_cast this
  push_cast; rw [hb_cast]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

private lemma qMaxZero_toReal {a : QInt} (ha : 0 < a.den) :
    (qMaxZero a).toReal = max 0 a.toReal := by
  unfold qMaxZero QInt.toReal
  have ha' : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  split_ifs with h
  · have hlt : (a.num : ℝ) / (a.den : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) ha'
    simp [max_eq_left (le_of_lt hlt)]
  · have hge : 0 ≤ (a.num : ℝ) / (a.den : ℝ) := div_nonneg (by exact_mod_cast Int.not_lt.mp h) (le_of_lt ha')
    simp [max_eq_right hge]

private lemma qLe_sound {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) (h : qLe a b = true) :
    a.toReal ≤ b.toReal := by
  simp only [qLe, decide_eq_true_eq] at h
  unfold QInt.toReal
  have ha' : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ ha' hb']
  exact_mod_cast h

private lemma expNegHornerAux_den_pos (p q : Nat) (hq : 0 < q) :
    ∀ n (acc : QInt), 0 < acc.den → 0 < (expNegHornerAux p q n acc).den := by
  intro n
  induction n with
  | zero => intro acc h; exact h
  | succ j ih =>
    intro acc h
    unfold expNegHornerAux
    exact ih _ (Nat.mul_pos (Nat.mul_pos hq (Nat.succ_pos j)) h)

private lemma expNegHornerAux_toReal (p q : Nat) (hq : 0 < q) :
    ∀ n (acc : QInt), 0 < acc.den →
      (expNegHornerAux p q n acc).toReal
        = (∑ j ∈ Finset.range n, (-((p : ℝ) / (q : ℝ))) ^ j / (j.factorial : ℝ))
          + (-((p : ℝ) / (q : ℝ))) ^ n / (n.factorial : ℝ) * acc.toReal := by
  intro n
  induction n with
  | zero => intro acc _; simp [expNegHornerAux]
  | succ m ih =>
    intro acc hacc
    unfold expNegHornerAux
    have hd_pos : 0 < q * (m + 1) * acc.den := Nat.mul_pos (Nat.mul_pos hq (Nat.succ_pos m)) hacc
    rw [ih _ hd_pos]
    have hstep : (⟨((q * (m + 1) * acc.den : Nat) : Int) - (p : Int) * acc.num, q * (m + 1) * acc.den⟩ : QInt).toReal
        = 1 - ((p : ℝ) / (q : ℝ)) / ((m + 1 : ℕ) : ℝ) * acc.toReal := by
      unfold QInt.toReal
      push_cast
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
      have hm' : ((m : ℝ) + 1) ≠ 0 := by positivity
      have ha' : (acc.den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hacc
      field_simp [hq', hm', ha']
    rw [hstep, Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hmf, hm1]; ring

private lemma expNegLoQI_den_pos (p q k : Nat) (hq : 0 < q) : 0 < (expNegLoQI p q k).den := by
  unfold expNegLoQI
  split_ifs
  · exact Nat.one_pos
  · exact expNegHornerAux_den_pos p q hq (2 * k + 1) ⟨1, 1⟩ Nat.one_pos

private lemma expNegLoQI_le_exp (p q k : Nat) (hq : 0 < q) :
    (expNegLoQI p q k).toReal ≤ Real.exp (-((p : ℝ) / (q : ℝ))) := by
  unfold expNegLoQI
  split_ifs with hk
  · simp [QInt.toReal]; exact le_of_lt (Real.exp_pos _)
  · rw [expNegHornerAux_toReal p q hq (2 * k + 1) ⟨1, 1⟩ Nat.one_pos]
    have h1 : (⟨1, 1⟩ : QInt).toReal = 1 := by simp [QInt.toReal]
    rw [h1, mul_one, ← Finset.sum_range_succ (f := fun j => (-((p : ℝ) / (q : ℝ))) ^ j / (j.factorial : ℝ))]
    exact (exp_neg_alternating_bounds k (by positivity : 0 ≤ (p : ℝ) / (q : ℝ))).1

private lemma piLoQI_lt_pi : piLoQI.toReal < Real.pi := by
  have h := Real.pi_gt_d6
  unfold piLoQI QInt.toReal; norm_num; linarith

private lemma pi_lt_piHiQI : Real.pi < piHiQI.toReal := by
  have h := Real.pi_lt_d4
  unfold piHiQI QInt.toReal; norm_num; linarith

private lemma c1LoQI_val : c1LoQI.toReal = (11 / 2 : ℝ) / piHiQI.toReal ^ 2 ∧ 0 < c1LoQI.den ∧ 0 ≤ c1LoQI.toReal := by
  have h1 : c1LoQI.toReal = (11 / 2 : ℝ) / piHiQI.toReal ^ 2 := by
    unfold c1LoQI
    rw [qDivPos_toReal (by decide), qMul_toReal, sq]
    simp [QInt.toReal]
  refine ⟨h1, by decide, ?_⟩
  rw [h1]; unfold piHiQI QInt.toReal; norm_num

private lemma c2LoQI_val : c2LoQI.toReal = (27 / 8 : ℝ) / piHiQI.toReal ^ 2 - 1 / 9 ∧ 0 < c2LoQI.den ∧ 0 ≤ c2LoQI.toReal := by
  have h1 : c2LoQI.toReal = (27 / 8 : ℝ) / piHiQI.toReal ^ 2 - 1 / 9 := by
    unfold c2LoQI
    rw [qSub_toReal (by decide) (by decide), qDivPos_toReal (by decide), qMul_toReal, sq]
    simp [QInt.toReal]
  refine ⟨h1, by decide, ?_⟩
  rw [h1]; unfold piHiQI QInt.toReal; norm_num

private lemma eightDivPiHiQI_val : eightDivPiHiQI.toReal = 8 / piLoQI.toReal ∧ 0 < eightDivPiHiQI.den := by
  refine ⟨?_, by decide⟩
  unfold eightDivPiHiQI
  rw [qDivPos_toReal (by decide)]
  simp [QInt.toReal]

private lemma c1LoQI_le : c1LoQI.toReal ≤ 11 / (2 * Real.pi ^ 2) := by
  rw [c1LoQI_val.1]
  have hpi := pi_lt_piHiQI
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpiHi0 : 0 < piHiQI.toReal := by unfold piHiQI QInt.toReal; norm_num
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma c2LoQI_le : c2LoQI.toReal ≤ 27 / (8 * Real.pi ^ 2) - 1 / 9 := by
  rw [c2LoQI_val.1]
  have hpi := pi_lt_piHiQI
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpiHi0 : 0 < piHiQI.toReal := by unfold piHiQI QInt.toReal; norm_num
  have : (27 : ℝ) / 8 / piHiQI.toReal ^ 2 ≤ 27 / (8 * Real.pi ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

private lemma eightDivPi_le : 8 / Real.pi ≤ eightDivPiHiQI.toReal := by
  rw [eightDivPiHiQI_val.1]
  have hpi := piLoQI_lt_pi
  have hlo : 0 < piLoQI.toReal := by unfold piLoQI QInt.toReal; norm_num
  exact div_le_div_of_nonneg_left (by norm_num) hlo (le_of_lt hpi)

private lemma checkEnvSmall_sound {an ad bn bd sn sd kf2 ke1 ke2 : Nat}
    (h : checkEnvSmall an ad bn bd sn sd kf2 ke1 ke2 = true) :
    ∀ {x : ℝ}, ((an : ℝ) / (ad : ℝ)) < x → x ≤ ((bn : ℝ) / (bd : ℝ)) → 1 ≤ V_lo x * invV_env x := by
  unfold checkEnvSmall at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨had, hbd⟩, hsd⟩, hsn⟩, hab⟩, hb1⟩, hs_sq⟩, hf2_nn⟩, he1_nn⟩, he2_nn⟩, hprod⟩
  intro x hax hxb
  set aR : ℝ := (an : ℝ) / (ad : ℝ)
  set bR : ℝ := (bn : ℝ) / (bd : ℝ)
  set sR : ℝ := (sn : ℝ) / (sd : ℝ)
  have had' : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  have hbd' : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbd
  have hsd' : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
  have hsR_pos : 0 < sR := div_pos (by exact_mod_cast hsn) hsd'
  have haR_nn : 0 ≤ aR := by positivity
  have habR : aR < bR := (div_lt_div_iff₀ had' hbd').mpr (by exact_mod_cast hab)
  have hbR1 : bR ≤ 1 := (div_le_one hbd').mpr (by exact_mod_cast hb1)
  have hx0 : 0 < x := lt_of_le_of_lt haR_nn hax
  have hx1 : x ≤ 1 := le_trans hxb hbR1
  let e1Q := expNegLoQI (bn * bn) (bd * bd) ke1
  let e2Q := expNegLoQI (bn * bn) (20 * bd * bd) ke2
  let f2DivAQ : QInt :=
    if an = 0 ∨ kf2 = 0 then ⟨0, 1⟩
    else qDivPos (qSub ⟨1, 1⟩ (qDivPos (qSub ⟨1, 1⟩ (expNegLoQI (an * an) (2 * ad * ad) kf2)) ⟨an * an, 2 * ad * ad⟩)) ⟨an, ad⟩
  have he1_den : 0 < e1Q.den := expNegLoQI_den_pos _ _ _ (Nat.mul_pos hbd hbd)
  have he2_den : 0 < e2Q.den := expNegLoQI_den_pos _ _ _ (Nat.mul_pos (Nat.mul_pos (by omega) hbd) hbd)
  have hf2_den : 0 < f2DivAQ.den := by
    dsimp only [f2DivAQ]
    split_ifs with hc
    · exact Nat.one_pos
    · push Not at hc
      have han_pos : 0 < an := Nat.pos_of_ne_zero hc.1
      have hu_den : 0 < (qSub ⟨1, 1⟩ (expNegLoQI (an * an) (2 * ad * ad) kf2)).den :=
        Nat.mul_pos Nat.one_pos (expNegLoQI_den_pos _ _ _ (Nat.mul_pos (Nat.mul_pos (by omega) had) had))
      have hd1 : 0 < (qDivPos (qSub ⟨1, 1⟩ (expNegLoQI (an * an) (2 * ad * ad) kf2)) ⟨an * an, 2 * ad * ad⟩).den :=
        Nat.mul_pos hu_den (by simpa using Nat.mul_pos han_pos han_pos)
      exact Nat.mul_pos (Nat.mul_pos Nat.one_pos hd1) (by simpa using han_pos)
  have hhs_sq : bR ^ 2 + eightDivPiHiQI.toReal ≤ sR ^ 2 := by
    have hle := qLe_sound (Nat.mul_pos (Nat.mul_pos hbd hbd) eightDivPiHiQI_val.2) (Nat.mul_pos hsd hsd) hs_sq
    rw [qAdd_toReal (Nat.mul_pos hbd hbd) eightDivPiHiQI_val.2, qMul_toReal, qMul_toReal] at hle
    have hb_eq : (⟨bn, bd⟩ : QInt).toReal = bR := by simp [QInt.toReal, bR]
    have hs_eq : (⟨sn, sd⟩ : QInt).toReal = sR := by simp [QInt.toReal, sR]
    rw [hb_eq, hs_eq, ← sq, ← sq] at hle; exact hle
  have hf2_nn' : 0 ≤ f2DivAQ.toReal := by
    have := qLe_sound Nat.one_pos hf2_den hf2_nn
    simpa [QInt.toReal] using this
  have he1_nn' : 0 ≤ e1Q.toReal := by
    have := qLe_sound Nat.one_pos he1_den he1_nn
    simpa [QInt.toReal] using this
  have he2_nn' : 0 ≤ e2Q.toReal := by
    have := qLe_sound Nat.one_pos he2_den he2_nn
    simpa [QInt.toReal] using this
  have hprod' : 1 ≤ (c1LoQI.toReal / sR + c2LoQI.toReal * f2DivAQ.toReal)
      * ((295 / 100 : ℝ) * e1Q.toReal + (78 / 100 : ℝ) * aR * e2Q.toReal + (132 / 100 : ℝ) * aR) := by
    have hdenL : 0 < (qAdd (qDivPos c1LoQI ⟨sn, sd⟩) (qMul c2LoQI f2DivAQ)).den :=
      Nat.mul_pos (Nat.mul_pos c1LoQI_val.2.1 (by simpa using hsn)) (Nat.mul_pos c2LoQI_val.2.1 hf2_den)
    have hdenR : 0 < (qAdd (qAdd (qMul ⟨295, 100⟩ e1Q) (qMul (qMul ⟨78, 100⟩ ⟨an, ad⟩) e2Q)) (qMul ⟨132, 100⟩ ⟨an, ad⟩)).den :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) he1_den) (Nat.mul_pos (Nat.mul_pos (by decide) had) he2_den))
        (Nat.mul_pos (by decide) had)
    have hle := qLe_sound Nat.one_pos (Nat.mul_pos hdenL hdenR) hprod
    rw [qMul_toReal,
        qAdd_toReal (Nat.mul_pos c1LoQI_val.2.1 (by simpa using hsn)) (Nat.mul_pos c2LoQI_val.2.1 hf2_den),
        qDivPos_toReal (by dsimp only; exact_mod_cast hsn), qMul_toReal,
        qAdd_toReal (Nat.mul_pos (Nat.mul_pos (by decide) he1_den) (Nat.mul_pos (Nat.mul_pos (by decide) had) he2_den)) (Nat.mul_pos (by decide) had),
        qAdd_toReal (Nat.mul_pos (by decide) he1_den) (Nat.mul_pos (Nat.mul_pos (by decide) had) he2_den),
        qMul_toReal, qMul_toReal, qMul_toReal, qMul_toReal] at hle
    simpa [QInt.toReal, aR, sR] using hle
  have hV_over_x : c1LoQI.toReal / sR + c2LoQI.toReal * f2DivAQ.toReal ≤ V_lo x / x := by
    have hsqrt : Real.sqrt (x ^ 2 + 8 / Real.pi) ≤ sR := by
      have hxb2 : x ^ 2 ≤ bR ^ 2 := by nlinarith
      exact (Real.sqrt_le_iff).mpr ⟨le_of_lt hsR_pos, by linarith [eightDivPi_le]⟩
    have h1 : c1LoQI.toReal / sR ≤ (11 / (2 * Real.pi ^ 2)) / Real.sqrt (x ^ 2 + 8 / Real.pi) :=
      div_le_div₀ (by positivity) c1LoQI_le (Real.sqrt_pos.mpr (by positivity)) hsqrt
    have hf2_le : f2DivAQ.toReal ≤ (1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2) / x := by
      dsimp only [f2DivAQ]
      split_ifs with hc
      · simp [QInt.toReal]; exact div_nonneg (f2_nonneg hx0) (le_of_lt hx0)
      · push Not at hc
        have han_pos : 0 < an := Nat.pos_of_ne_zero hc.1
        have haR_pos : 0 < aR := div_pos (by exact_mod_cast han_pos) had'
        have haR1 : aR ≤ 1 := le_trans (le_of_lt habR) hbR1
        have hmono := f2_div_x_mono ⟨haR_pos, haR1⟩ ⟨hx0, hx1⟩ (le_of_lt hax)
        have he_a := expNegLoQI_le_exp (an * an) (2 * ad * ad) kf2 (Nat.mul_pos (Nat.mul_pos (by omega) had) had)
        have hu_eq : ((an * an : Nat) : ℝ) / ((2 * ad * ad : Nat) : ℝ) = aR ^ 2 / 2 := by
          simp only [aR]; push_cast; ring
        rw [hu_eq] at he_a
        have he_den : 0 < (expNegLoQI (an * an) (2 * ad * ad) kf2).den :=
          expNegLoQI_den_pos _ _ _ (Nat.mul_pos (Nat.mul_pos (by omega) had) had)
        have hval : (qDivPos (qSub ⟨1, 1⟩ (qDivPos (qSub ⟨1, 1⟩ (expNegLoQI (an * an) (2 * ad * ad) kf2)) ⟨an * an, 2 * ad * ad⟩)) ⟨an, ad⟩).toReal
            = (1 - (1 - (expNegLoQI (an * an) (2 * ad * ad) kf2).toReal) / (aR ^ 2 / 2)) / aR := by
          rw [qDivPos_toReal (by dsimp only; exact_mod_cast han_pos),
              qSub_toReal Nat.one_pos (Nat.mul_pos (Nat.mul_pos Nat.one_pos he_den) (by simpa using Nat.mul_pos han_pos han_pos)),
              qDivPos_toReal (by dsimp only; exact_mod_cast Nat.mul_pos han_pos han_pos),
              qSub_toReal Nat.one_pos he_den]
          have h1' : (⟨1, 1⟩ : QInt).toReal = 1 := by simp [QInt.toReal]
          have hu' : (⟨an * an, 2 * ad * ad⟩ : QInt).toReal = aR ^ 2 / 2 := by
            simp only [QInt.toReal, aR]; push_cast; ring
          have ha' : (⟨an, ad⟩ : QInt).toReal = aR := by simp [QInt.toReal, aR]
          rw [h1', hu', ha']
        rw [hval]
        have hfa : (1 - (1 - (expNegLoQI (an * an) (2 * ad * ad) kf2).toReal) / (aR ^ 2 / 2)) / aR
            ≤ (1 - 2 * (1 - Real.exp (-aR ^ 2 / 2)) / aR ^ 2) / aR := by
          rw [show -(aR ^ 2 / 2) = -aR ^ 2 / 2 by ring] at he_a
          have hdiv := div_le_div_of_nonneg_right (by linarith : 1 - Real.exp (-aR ^ 2 / 2) ≤ 1 - (expNegLoQI (an * an) (2 * ad * ad) kf2).toReal)
            (by positivity : 0 ≤ aR ^ 2 / 2)
          have heq : 2 * (1 - Real.exp (-aR ^ 2 / 2)) / aR ^ 2 = (1 - Real.exp (-aR ^ 2 / 2)) / (aR ^ 2 / 2) := by
            field_simp [ne_of_gt haR_pos]
          rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt haR_pos)
        exact le_trans hfa hmono
    have h2 : c2LoQI.toReal * f2DivAQ.toReal
        ≤ (27 / (8 * Real.pi ^ 2) - 1 / 9) * ((1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2) / x) :=
      mul_le_mul c2LoQI_le hf2_le hf2_nn' (by linarith [c2LoQI_le, c2LoQI_val.2.2])
    have hVx : V_lo x / x = (11 / (2 * Real.pi ^ 2)) / Real.sqrt (x ^ 2 + 8 / Real.pi)
        + (27 / (8 * Real.pi ^ 2) - 1 / 9) * ((1 - 2 * (1 - Real.exp (-x ^ 2 / 2)) / x ^ 2) / x) := by
      unfold V_lo; field_simp [ne_of_gt hx0]
    rw [hVx]; linarith
  have hx_env : (295 / 100 : ℝ) * e1Q.toReal + (78 / 100 : ℝ) * aR * e2Q.toReal + (132 / 100 : ℝ) * aR
      ≤ x * invV_env x := by
    have he1 := expNegLoQI_le_exp (bn * bn) (bd * bd) ke1 (Nat.mul_pos hbd hbd)
    have he2 := expNegLoQI_le_exp (bn * bn) (20 * bd * bd) ke2 (Nat.mul_pos (Nat.mul_pos (by omega) hbd) hbd)
    have hb2_eq : ((bn * bn : Nat) : ℝ) / ((bd * bd : Nat) : ℝ) = bR ^ 2 := by simp only [bR]; push_cast; ring
    have hb20_eq : ((bn * bn : Nat) : ℝ) / ((20 * bd * bd : Nat) : ℝ) = bR ^ 2 / 20 := by simp only [bR]; push_cast; ring
    rw [hb2_eq] at he1; rw [hb20_eq] at he2
    have hxb2 : x ^ 2 ≤ bR ^ 2 := by nlinarith
    have h1 : Real.exp (-bR ^ 2) ≤ Real.exp (-x ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(bR ^ 2 / 20)) ≤ Real.exp (-(1 / 20 : ℝ) * x ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hmul2 : aR * e2Q.toReal ≤ x * Real.exp (-(1 / 20 : ℝ) * x ^ 2) :=
      mul_le_mul (le_of_lt hax) (le_trans he2 h2) he2_nn' (le_of_lt hx0)
    have hxE : x * invV_env x = (295 / 100 : ℝ) * Real.exp (-x ^ 2)
        + (78 / 100 : ℝ) * (x * Real.exp (-(1 / 20 : ℝ) * x ^ 2)) + (132 / 100 : ℝ) * x := by
      unfold invV_env; field_simp [ne_of_gt hx0]
    rw [hxE]; linarith
  have hR_nn : 0 ≤ (295 / 100 : ℝ) * e1Q.toReal + (78 / 100 : ℝ) * aR * e2Q.toReal + (132 / 100 : ℝ) * aR := by
    positivity
  have hV_nn : 0 ≤ V_lo x / x := by
    have : 0 ≤ c1LoQI.toReal / sR + c2LoQI.toReal * f2DivAQ.toReal :=
      add_nonneg (div_nonneg c1LoQI_val.2.2 (le_of_lt hsR_pos)) (mul_nonneg c2LoQI_val.2.2 hf2_nn')
    linarith
  have hmul := mul_le_mul hV_over_x hx_env hR_nn hV_nn
  have hcancel : (V_lo x / x) * (x * invV_env x) = V_lo x * invV_env x := by field_simp [ne_of_gt hx0]
  linarith

private lemma checkEnvBig_sound {an ad bn bd sn sd kf2 ke1 ke2 : Nat}
    (h : checkEnvBig an ad bn bd sn sd kf2 ke1 ke2 = true) :
    ∀ {x : ℝ}, ((an : ℝ) / (ad : ℝ)) ≤ x → x ≤ ((bn : ℝ) / (bd : ℝ)) → 1 ≤ V_lo x * invV_env x := by
  unfold checkEnvBig at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨han, had⟩, hbn⟩, hbd⟩, hsn⟩, hsd⟩, hab⟩, hs_sq⟩, he1_nn⟩, he2_nn⟩, hprod⟩
  intro x hax hxb
  set aR : ℝ := (an : ℝ) / (ad : ℝ)
  set bR : ℝ := (bn : ℝ) / (bd : ℝ)
  set sR : ℝ := (sn : ℝ) / (sd : ℝ)
  have had' : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  have hbd' : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbd
  have hsd' : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
  have haR_pos : 0 < aR := div_pos (by exact_mod_cast han) had'
  have hbR_pos : 0 < bR := div_pos (by exact_mod_cast hbn) hbd'
  have hsR_pos : 0 < sR := div_pos (by exact_mod_cast hsn) hsd'
  have hx0 : 0 < x := lt_of_lt_of_le haR_pos hax
  let ef2Q := expNegLoQI (an * an) (2 * ad * ad) kf2
  let f2aQ : QInt := qMaxZero (qSub ⟨1, 1⟩ (qDivPos (qSub ⟨1, 1⟩ ef2Q) ⟨an * an, 2 * ad * ad⟩))
  let e1Q := expNegLoQI (bn * bn) (bd * bd) ke1
  let e2Q := expNegLoQI (bn * bn) (20 * bd * bd) ke2
  have hef2_den : 0 < ef2Q.den := expNegLoQI_den_pos _ _ _ (Nat.mul_pos (Nat.mul_pos (by omega) had) had)
  have he1_den : 0 < e1Q.den := expNegLoQI_den_pos _ _ _ (Nat.mul_pos hbd hbd)
  have he2_den : 0 < e2Q.den := expNegLoQI_den_pos _ _ _ (Nat.mul_pos (Nat.mul_pos (by omega) hbd) hbd)
  have hf2a_inner_den : 0 < (qSub ⟨1, 1⟩ (qDivPos (qSub ⟨1, 1⟩ ef2Q) ⟨an * an, 2 * ad * ad⟩)).den :=
    Nat.mul_pos Nat.one_pos (Nat.mul_pos (Nat.mul_pos Nat.one_pos hef2_den) (by simpa using Nat.mul_pos han han))
  have hf2a_den : 0 < f2aQ.den := by
    dsimp only [f2aQ, qMaxZero]; split_ifs
    · exact Nat.one_pos
    · exact hf2a_inner_den
  have hhs_sq : aR ^ 2 + eightDivPiHiQI.toReal ≤ sR ^ 2 := by
    have hle := qLe_sound (Nat.mul_pos (Nat.mul_pos had had) eightDivPiHiQI_val.2) (Nat.mul_pos hsd hsd) hs_sq
    rw [qAdd_toReal (Nat.mul_pos had had) eightDivPiHiQI_val.2, qMul_toReal, qMul_toReal] at hle
    have ha_eq : (⟨an, ad⟩ : QInt).toReal = aR := by simp [QInt.toReal, aR]
    have hs_eq : (⟨sn, sd⟩ : QInt).toReal = sR := by simp [QInt.toReal, sR]
    rw [ha_eq, hs_eq, ← sq, ← sq] at hle; exact hle
  have he1_nn' : 0 ≤ e1Q.toReal := by simpa [QInt.toReal] using qLe_sound Nat.one_pos he1_den he1_nn
  have he2_nn' : 0 ≤ e2Q.toReal := by simpa [QInt.toReal] using qLe_sound Nat.one_pos he2_den he2_nn
  have hprod' : 1 ≤ (c1LoQI.toReal * aR / sR + c2LoQI.toReal * f2aQ.toReal)
      * ((295 / 100 : ℝ) * e1Q.toReal / bR + (78 / 100 : ℝ) * e2Q.toReal + 132 / 100) := by
    have hdenL : 0 < (qAdd (qDivPos (qMul c1LoQI ⟨an, ad⟩) ⟨sn, sd⟩) (qMul c2LoQI f2aQ)).den :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos c1LoQI_val.2.1 had) (by simpa using hsn)) (Nat.mul_pos c2LoQI_val.2.1 hf2a_den)
    have hdenR : 0 < (qAdd (qAdd (qDivPos (qMul ⟨295, 100⟩ e1Q) ⟨bn, bd⟩) (qMul ⟨78, 100⟩ e2Q)) ⟨132, 100⟩).den :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) he1_den) (by simpa using hbn))
        (Nat.mul_pos (by decide) he2_den)) (by decide)
    have hle := qLe_sound Nat.one_pos (Nat.mul_pos hdenL hdenR) hprod
    rw [qMul_toReal,
        qAdd_toReal (Nat.mul_pos (Nat.mul_pos c1LoQI_val.2.1 had) (by simpa using hsn)) (Nat.mul_pos c2LoQI_val.2.1 hf2a_den),
        qDivPos_toReal (by dsimp only; exact_mod_cast hsn), qMul_toReal, qMul_toReal,
        qAdd_toReal (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) he1_den) (by simpa using hbn)) (Nat.mul_pos (by decide) he2_den)) (by decide),
        qAdd_toReal (Nat.mul_pos (Nat.mul_pos (by decide) he1_den) (by simpa using hbn)) (Nat.mul_pos (by decide) he2_den),
        qDivPos_toReal (by dsimp only; exact_mod_cast hbn), qMul_toReal, qMul_toReal] at hle
    simpa [QInt.toReal, aR, bR, sR] using hle
  have hVa : c1LoQI.toReal * aR / sR + c2LoQI.toReal * f2aQ.toReal ≤ V_lo aR := by
    have hsqrt : Real.sqrt (aR ^ 2 + 8 / Real.pi) ≤ sR :=
      (Real.sqrt_le_iff).mpr ⟨le_of_lt hsR_pos, by linarith [eightDivPi_le]⟩
    have h1 : c1LoQI.toReal * aR / sR ≤ (11 / (2 * Real.pi ^ 2)) * (aR / Real.sqrt (aR ^ 2 + 8 / Real.pi)) := by
      rw [mul_div_assoc]
      exact mul_le_mul c1LoQI_le (div_le_div_of_nonneg_left (le_of_lt haR_pos) (Real.sqrt_pos.mpr (by positivity)) hsqrt)
        (by positivity) (by positivity)
    have hf2_eq : f2aQ.toReal = max 0 (1 - (1 - ef2Q.toReal) / (aR ^ 2 / 2)) := by
      dsimp only [f2aQ]
      rw [qMaxZero_toReal hf2a_inner_den,
          qSub_toReal Nat.one_pos (Nat.mul_pos (Nat.mul_pos Nat.one_pos hef2_den) (by simpa using Nat.mul_pos han han)),
          qDivPos_toReal (by dsimp only; exact_mod_cast Nat.mul_pos han han),
          qSub_toReal Nat.one_pos hef2_den]
      have h1' : (⟨1, 1⟩ : QInt).toReal = 1 := by simp [QInt.toReal]
      have hu' : (⟨an * an, 2 * ad * ad⟩ : QInt).toReal = aR ^ 2 / 2 := by simp only [QInt.toReal, aR]; push_cast; ring
      rw [h1', hu']
    have hf2_le : f2aQ.toReal ≤ 1 - 2 * (1 - Real.exp (-aR ^ 2 / 2)) / aR ^ 2 := by
      rw [hf2_eq]
      refine max_le (f2_nonneg haR_pos) ?_
      have he_a := expNegLoQI_le_exp (an * an) (2 * ad * ad) kf2 (Nat.mul_pos (Nat.mul_pos (by omega) had) had)
      have hu_eq : ((an * an : Nat) : ℝ) / ((2 * ad * ad : Nat) : ℝ) = aR ^ 2 / 2 := by simp only [aR]; push_cast; ring
      rw [hu_eq, show -(aR ^ 2 / 2) = -aR ^ 2 / 2 by ring] at he_a
      have heq : 2 * (1 - Real.exp (-aR ^ 2 / 2)) / aR ^ 2 = (1 - Real.exp (-aR ^ 2 / 2)) / (aR ^ 2 / 2) := by
        field_simp [ne_of_gt haR_pos]
      rw [heq]
      have hdiv := div_le_div_of_nonneg_right (by linarith : 1 - Real.exp (-aR ^ 2 / 2) ≤ 1 - ef2Q.toReal) (by positivity : 0 ≤ aR ^ 2 / 2)
      linarith
    have hf2_nn : 0 ≤ f2aQ.toReal := by rw [hf2_eq]; exact le_max_left _ _
    have h2 : c2LoQI.toReal * f2aQ.toReal ≤ (27 / (8 * Real.pi ^ 2) - 1 / 9) * (1 - 2 * (1 - Real.exp (-aR ^ 2 / 2)) / aR ^ 2) :=
      mul_le_mul c2LoQI_le hf2_le hf2_nn (by linarith [c2LoQI_le, c2LoQI_val.2.2])
    unfold V_lo; linarith
  have hEb : (295 / 100 : ℝ) * e1Q.toReal / bR + (78 / 100 : ℝ) * e2Q.toReal + 132 / 100 ≤ invV_env bR := by
    have he1 := expNegLoQI_le_exp (bn * bn) (bd * bd) ke1 (Nat.mul_pos hbd hbd)
    have he2 := expNegLoQI_le_exp (bn * bn) (20 * bd * bd) ke2 (Nat.mul_pos (Nat.mul_pos (by omega) hbd) hbd)
    have hb2_eq : ((bn * bn : Nat) : ℝ) / ((bd * bd : Nat) : ℝ) = bR ^ 2 := by simp only [bR]; push_cast; ring
    have hb20_eq : ((bn * bn : Nat) : ℝ) / ((20 * bd * bd : Nat) : ℝ) = bR ^ 2 / 20 := by simp only [bR]; push_cast; ring
    rw [hb2_eq] at he1; rw [hb20_eq] at he2
    unfold invV_env
    rw [show -(1 / 20 : ℝ) * bR ^ 2 = -(bR ^ 2 / 20) by ring]
    have h1 : (295 / 100 : ℝ) * e1Q.toReal / bR ≤ (295 / 100 : ℝ) / bR * Real.exp (-bR ^ 2) := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left he1 (by positivity)
    linarith
  have hVx : V_lo aR ≤ V_lo x := V_lo_mono haR_pos hx0 hax
  have hEx : invV_env bR ≤ invV_env x := invV_env_anti hx0 hbR_pos hxb
  have hE_nn : 0 ≤ (295 / 100 : ℝ) * e1Q.toReal / bR + (78 / 100 : ℝ) * e2Q.toReal + 132 / 100 := by positivity
  have hV_nn : 0 ≤ V_lo x := by
    have hf2_nn : 0 ≤ f2aQ.toReal := by
      dsimp only [f2aQ]; rw [qMaxZero_toReal hf2a_inner_den]; exact le_max_left _ _
    have : 0 ≤ c1LoQI.toReal * aR / sR + c2LoQI.toReal * f2aQ.toReal :=
      add_nonneg (div_nonneg (mul_nonneg c1LoQI_val.2.2 (le_of_lt haR_pos)) (le_of_lt hsR_pos))
        (mul_nonneg c2LoQI_val.2.2 hf2_nn)
    linarith
  have hmul := mul_le_mul (le_trans hVa hVx) (le_trans hEb hEx) hE_nn hV_nn
  linarith

private lemma env_tail_139_20 {x : ℝ} (hx : (139 / 20 : ℝ) ≤ x) : 1 ≤ V_lo x * invV_env x := by
  have ha0 : (0 : ℝ) < 139 / 20 := by norm_num
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hx
  have hVa : (764 / 1000 : ℝ) ≤ V_lo (139 / 20) := by
    have hsqrt : Real.sqrt ((139 / 20 : ℝ) ^ 2 + 8 / Real.pi) ≤ 71309 / 10000 := by
      refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
      have h8 := eightDivPi_le
      rw [eightDivPiHiQI_val.1] at h8
      unfold piLoQI QInt.toReal at h8
      norm_num at h8 ⊢; linarith
    have h1 : c1LoQI.toReal * (139 / 20) / (71309 / 10000)
        ≤ (11 / (2 * Real.pi ^ 2)) * ((139 / 20) / Real.sqrt ((139 / 20 : ℝ) ^ 2 + 8 / Real.pi)) := by
      rw [mul_div_assoc]
      exact mul_le_mul c1LoQI_le (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt)
        (by positivity) (by positivity)
    have hf2 : 1 - 2 / (139 / 20 : ℝ) ^ 2 ≤ 1 - 2 * (1 - Real.exp (-(139 / 20 : ℝ) ^ 2 / 2)) / (139 / 20 : ℝ) ^ 2 := by
      have hexp : 0 < Real.exp (-(139 / 20 : ℝ) ^ 2 / 2) := Real.exp_pos _
      have : 2 * (1 - Real.exp (-(139 / 20 : ℝ) ^ 2 / 2)) / (139 / 20 : ℝ) ^ 2 ≤ 2 / (139 / 20 : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num); linarith
      linarith
    have hc2_pos : (0 : ℝ) ≤ 27 / (8 * Real.pi ^ 2) - 1 / 9 := by
      linarith [c2LoQI_le, c2LoQI_val.2.2]
    have h2 : c2LoQI.toReal * (1 - 2 / (139 / 20 : ℝ) ^ 2)
        ≤ (27 / (8 * Real.pi ^ 2) - 1 / 9) * (1 - 2 * (1 - Real.exp (-(139 / 20 : ℝ) ^ 2 / 2)) / (139 / 20 : ℝ) ^ 2) :=
      mul_le_mul c2LoQI_le hf2 (by norm_num) hc2_pos
    have hnum : (764 / 1000 : ℝ) ≤ c1LoQI.toReal * (139 / 20) / (71309 / 10000) + c2LoQI.toReal * (1 - 2 / (139 / 20 : ℝ) ^ 2) := by
      rw [c1LoQI_val.1, c2LoQI_val.1]; unfold piHiQI QInt.toReal; norm_num
    unfold V_lo; linarith
  have hVx := V_lo_mono ha0 hx0 hx
  have hEx : (132 / 100 : ℝ) ≤ invV_env x := by
    unfold invV_env
    have h1 : 0 ≤ (295 / 100 : ℝ) / x * Real.exp (-x ^ 2) := by positivity
    have h2 : 0 ≤ (78 / 100 : ℝ) * Real.exp (-(1 / 20 : ℝ) * x ^ 2) := by positivity
    linarith
  nlinarith

private lemma checkChain_small_sound {loN loD hiN hiD : Nat} (hloD : 0 < loD) (hhiD : 0 < hiD)
    {L : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)}
    (h : checkChain loN loD hiN hiD L checkEnvSmall = true) :
    ∀ {x : ℝ}, ((loN : ℝ) / (loD : ℝ)) < x → x ≤ ((hiN : ℝ) / (hiD : ℝ)) → 1 ≤ V_lo x * invV_env x := by
  induction L generalizing loN loD with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at h
    intro x hlo hhi
    have heq : (loN : ℝ) / (loD : ℝ) = (hiN : ℝ) / (hiD : ℝ) :=
      (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt hloD) (by exact_mod_cast Nat.ne_of_gt hhiD)).mpr (by exact_mod_cast h)
    linarith
  | cons hd tl ih =>
    rcases hd with ⟨an, ad, bn, bd, sn, sd, k1, k2, k3⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨ha_eq, had⟩, hbd⟩, hchk⟩, hrest⟩
    intro x hlo hhi
    have heq : (an : ℝ) / (ad : ℝ) = (loN : ℝ) / (loD : ℝ) :=
      (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt had) (by exact_mod_cast Nat.ne_of_gt hloD)).mpr (by exact_mod_cast ha_eq)
    by_cases hxb : x ≤ (bn : ℝ) / (bd : ℝ)
    · exact checkEnvSmall_sound hchk (by linarith) hxb
    · exact ih hbd hrest (lt_of_not_ge hxb) hhi

private lemma checkChain_big_sound {loN loD hiN hiD : Nat} (hloD : 0 < loD) (hhiD : 0 < hiD)
    {L : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)}
    (h : checkChain loN loD hiN hiD L checkEnvBig = true) :
    ∀ {x : ℝ}, ((loN : ℝ) / (loD : ℝ)) ≤ x → x < ((hiN : ℝ) / (hiD : ℝ)) → 1 ≤ V_lo x * invV_env x := by
  induction L generalizing loN loD with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at h
    intro x hlo hhi
    have heq : (loN : ℝ) / (loD : ℝ) = (hiN : ℝ) / (hiD : ℝ) :=
      (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt hloD) (by exact_mod_cast Nat.ne_of_gt hhiD)).mpr (by exact_mod_cast h)
    linarith
  | cons hd tl ih =>
    rcases hd with ⟨an, ad, bn, bd, sn, sd, k1, k2, k3⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨ha_eq, had⟩, hbd⟩, hchk⟩, hrest⟩
    intro x hlo hhi
    have heq : (an : ℝ) / (ad : ℝ) = (loN : ℝ) / (loD : ℝ) :=
      (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt had) (by exact_mod_cast Nat.ne_of_gt hloD)).mpr (by exact_mod_cast ha_eq)
    by_cases hxb : x ≤ (bn : ℝ) / (bd : ℝ)
    · exact checkEnvBig_sound hchk (by linarith) hxb
    · exact ih hbd hrest (le_of_not_ge hxb) hhi

/-- **Master 3-Term Gaussian Envelope Theorem**: for ALL `x > 0`,
`0 < V_lo x` and `1 / V_lo x ≤ invV_env x`, proved 100% inside Lean 4 with ZERO `native_decide`! -/
theorem inv_Vlo_le_env {x : ℝ} (hx : 0 < x) :
    0 < V_lo x ∧ 1 / V_lo x ≤ invV_env x := by
  have hprod : 1 ≤ V_lo x * invV_env x := by
    by_cases h1 : x ≤ 11 / 20
    · exact checkChain_small_sound Nat.one_pos (by omega) envSmallList_ok (by norm_num; exact hx) (by norm_num; exact h1)
    · by_cases h2 : x < 139 / 20
      · exact checkChain_big_sound (by omega) (by omega) envBigList_ok (by norm_num; linarith) (by norm_num; exact h2)
      · exact env_tail_139_20 (by linarith)
  have hE_pos : 0 < invV_env x := by unfold invV_env; positivity
  have hV_pos : 0 < V_lo x := by nlinarith
  exact ⟨hV_pos, (div_le_iff₀ hV_pos).mpr (by linarith)⟩

end
end PluralityStablest

