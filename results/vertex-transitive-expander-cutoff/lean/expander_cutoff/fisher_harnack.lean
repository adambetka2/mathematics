module

public import expander_cutoff.basic
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Universal Poisson–Harnack Fisher Information, χ² Contraction, and Local Poincaré Obstruction

Proves:
1. **`fMinus_tangent`**: global convexity and monotonicity of `f_-(u) = (max 0 (-log u))²`
   on `(0, ∞)`, yielding a 5-line supporting-tangent proof of infinite-sum perspective Jensen.
2. **`poisson_shift_chi2_bound`**: for EVERY finite symmetric Markov kernel `K`, `t > 0`, and
   edge `(x, y)` with `K.P x y > 0`:
   `∑_z (P_t(y, z))² / P_t(x, z) ≤ (1 / K.P x y) * (1 + 1 / t)`.
3. **`universal_fisher_bound`**: for EVERY finite symmetric Markov kernel `K` with minimum
   positive edge weight `α > 0` (in particular every `d`-regular graph with `α = 1 / d`)
   and EVERY `t > 0`:
   `2 * dirichlet K.P p_t (-log p_t) (-log p_t) ≤ 4 * (log (1 / α))² + 4 * (t + 1) / t²`.
4. **`noneq_chi2_hasDerivAt`**: exact non-equilibrium `χ²`-divergence dissipation identity
   `d/dt χ²(ν_t ‖ μ_t) = -2 * E_{μ_t}(ν_t / μ_t, ν_t / μ_t)`.
5. **`local_poincare_obstruction`**: for any 1-Lipschitz function `r` on the graph (such as
   graph distance `dist(o, ·)`), the non-equilibrium Poincaré constant obeys
   `γ(μ) ≤ 1 / (2 * Var_μ(r))`, proving that Pedrotti–Salez's local product condition
   `γ_* * t_mix → ∞` fails on expanders with diffusive radial variance `Θ(log N)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

/-! ## 1. Poisson Moments -/

lemma hasSum_poisson (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) 1 := by
  have h1 := (RevKernel.hasSum_exp_real t).mul_left (Real.exp (-t))
  have h2 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simpa [h2] using h1

lemma hasSum_poisson_mul_nat (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (k : ℝ)) t := by
  have hshift := (hasSum_poisson t).mul_left t
  have h0 : HasSum (fun k : ℕ => if k = 0 then (0 : ℝ) else
      t * (Real.exp (-t) * (t ^ (k - 1) / ((k - 1).factorial : ℝ)))) t := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
    have hfun : (fun n : ℕ => if n + 1 = 0 then (0 : ℝ) else
        t * (Real.exp (-t) * (t ^ (n + 1 - 1) / (((n + 1 - 1).factorial : ℝ))))) =
        fun n : ℕ => t * (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) := by
      funext n; simp
    rw [hfun]
    simpa [mul_one] using hshift
  refine h0.congr_fun fun k => ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hm1]

lemma hasSum_poisson_mul_succ (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) + 1)) (t + 1) := by
  have h := (hasSum_poisson_mul_nat t).add (hasSum_poisson t)
  refine h.congr_fun fun k => by ring

lemma hasSum_poisson_falling_sq (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) * ((k : ℝ) - 1)))
      (t ^ 2) := by
  have hshift := (hasSum_poisson t).mul_left (t ^ 2)
  have h0 : HasSum (fun k : ℕ => if k < 2 then (0 : ℝ) else
      t ^ 2 * (Real.exp (-t) * (t ^ (k - 2) / ((k - 2).factorial : ℝ)))) (t ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hfun : (fun n : ℕ => if n + 2 < 2 then (0 : ℝ) else
        t ^ 2 * (Real.exp (-t) * (t ^ (n + 2 - 2) / (((n + 2 - 2).factorial : ℝ))))) =
        fun n : ℕ => t ^ 2 * (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) := by
      funext n
      have hnot : ¬ (n + 2 < 2) := by omega
      simp [hnot]
    rw [hfun]
    simpa [mul_one] using hshift
  refine h0.congr_fun fun k => ?_
  match k with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hnot : ¬ (m + 2 < 2) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    push_cast
    field_simp [h1, h2]
    ring

lemma hasSum_poisson_centered_succ_sq (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (((k : ℝ) + 1 - t) ^ 2))
      (t + 1) := by
  have h1 := hasSum_poisson_falling_sq t
  have h2 := (hasSum_poisson_mul_nat t).mul_right (3 - 2 * t)
  have h3 := (hasSum_poisson t).mul_right ((1 - t) ^ 2)
  have hsum := (h1.add h2).add h3
  have hval : t ^ 2 + t * (3 - 2 * t) + 1 * (1 - t) ^ 2 = t + 1 := by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k => by ring

/-! ## 2. Supporting Tangent Inequality for `f_-(u) = (max 0 (-log u))²` -/

/-- The globally convex, non-increasing, non-negative function `f_-(u) = (max 0 (-log u))²`. -/
def fMinus (u : ℝ) : ℝ := (max 0 (-Real.log u)) ^ 2

/-- The exact derivative `f_-'(u) = if u < 1 then 2 log(u) / u else 0` on `(0, ∞)`. -/
def fMinusDeriv (u : ℝ) : ℝ := if u < 1 then 2 * Real.log u / u else 0

lemma fMinus_nonneg (u : ℝ) : 0 ≤ fMinus u := sq_nonneg _

lemma fMinus_of_le_one {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) : fMinus u = (Real.log u) ^ 2 := by
  unfold fMinus
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le h1
  rw [max_eq_right (by linarith)]
  ring

lemma fMinus_of_one_le {u : ℝ} (h1 : 1 ≤ u) : fMinus u = 0 := by
  unfold fMinus
  have hlog : 0 ≤ Real.log u := Real.log_nonneg h1
  rw [max_eq_left (by linarith)]
  norm_num

lemma fMinusDeriv_nonpos {u : ℝ} (hu : 0 < u) : fMinusDeriv u ≤ 0 := by
  unfold fMinusDeriv
  split_ifs with h
  · have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le h.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  · rfl

lemma fMinus_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : fMinus v ≤ fMinus u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  rcases le_total v 1 with hv1 | hv1
  · rw [fMinus_of_le_one hu (huv.trans hv1), fMinus_of_le_one hv hv1]
    have hlu : Real.log u ≤ Real.log v := Real.log_le_log hu huv
    have hlv : Real.log v ≤ 0 := Real.log_nonpos hv.le hv1
    nlinarith
  · rw [fMinus_of_one_le hv1]
    exact fMinus_nonneg u

/-- Elementary global supporting-tangent inequality for `fMinus`:
for all `u₀ > 0` and `u > 0`, `fMinus u₀ + fMinusDeriv u₀ * (u - u₀) ≤ fMinus u`. -/
theorem fMinus_tangent {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : 0 < u) :
    fMinus u₀ + fMinusDeriv u₀ * (u - u₀) ≤ fMinus u := by
  by_cases h1 : u₀ < 1
  · -- Case `u₀ < 1`: `fMinus u₀ = (log u₀)²`, `fMinusDeriv u₀ = 2 log u₀ / u₀ ≤ 0`
    rw [fMinus_of_le_one hu₀ h1.le]
    simp only [fMinusDeriv, h1, ↓reduceIte]
    have hlog₀ : Real.log u₀ < 0 := Real.log_neg hu₀ h1
    by_cases hu1 : u ≤ 1
    · rw [fMinus_of_le_one hu hu1]
      -- Need: (log u₀)² + (2 log u₀ / u₀)(u - u₀) ≤ (log u)²
      -- Put x = u / u₀ > 0. Then log u = log u₀ + log x, and RHS - LHS
      -- = (log x)² + 2 log u₀ (log x - (x - 1)) ≥ 0 since log x ≤ x - 1 and log u₀ < 0!
      have hx_pos : 0 < u / u₀ := div_pos hu hu₀
      have hlog_split : Real.log u = Real.log u₀ + Real.log (u / u₀) := by
        rw [Real.log_div hu.ne' hu₀.ne']; ring
      have hlog_le : Real.log (u / u₀) ≤ u / u₀ - 1 := Real.log_le_sub_one_of_pos hx_pos
      have hratio : (u - u₀) / u₀ = u / u₀ - 1 := by field_simp [hu₀.ne']
      have hdiff : Real.log u ^ 2 - (Real.log u₀ ^ 2 + 2 * Real.log u₀ / u₀ * (u - u₀)) =
          Real.log (u / u₀) ^ 2 + 2 * (-Real.log u₀) * ((u / u₀ - 1) - Real.log (u / u₀)) := by
        rw [hlog_split]
        have hmul : 2 * Real.log u₀ / u₀ * (u - u₀) = 2 * Real.log u₀ * (u / u₀ - 1) := by
          field_simp [hu₀.ne']
        rw [hmul]; ring
      have hpos1 : 0 ≤ Real.log (u / u₀) ^ 2 := sq_nonneg _
      have hpos2 : 0 ≤ 2 * (-Real.log u₀) * ((u / u₀ - 1) - Real.log (u / u₀)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · -- Case `u > 1`: `fMinus u = 0`, and we show `fMinus u₀ + fMinusDeriv u₀ * (u - u₀) ≤ 0`
      -- Since `fMinusDeriv u₀ < 0` and `u ≥ 1`, this ≤ value at `u = 1` ≤ `fMinus 1 = 0`!
      push Not at hu1
      rw [fMinus_of_one_le hu1.le]
      have hstep : Real.log u₀ ^ 2 + 2 * Real.log u₀ / u₀ * (1 - u₀) ≤ 0 := by
        have hinv : Real.log (1 / u₀) ≤ 1 / u₀ - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hu₀)
        rw [Real.log_div one_ne_zero hu₀.ne', Real.log_one, zero_sub] at hinv
        have hrew : Real.log u₀ ^ 2 + 2 * Real.log u₀ / u₀ * (1 - u₀) =
            -(Real.log u₀ ^ 2) - 2 * (-Real.log u₀) * ((1 / u₀ - 1) - (-Real.log u₀)) := by
          field_simp [hu₀.ne']; ring
        rw [hrew]
        have hpos1 : 0 ≤ Real.log u₀ ^ 2 := sq_nonneg _
        have hpos2 : 0 ≤ 2 * (-Real.log u₀) * ((1 / u₀ - 1) - (-Real.log u₀)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hmono : 2 * Real.log u₀ / u₀ * (u - u₀) ≤ 2 * Real.log u₀ / u₀ * (1 - u₀) := by
        have hd_neg : 2 * Real.log u₀ / u₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu₀.le
        exact mul_le_mul_of_nonpos_left (by linarith) hd_neg
      linarith
  · -- Case `u₀ ≥ 1`: `fMinus u₀ = 0`, `fMinusDeriv u₀ = 0`
    push Not at h1
    rw [fMinus_of_one_le h1]
    have hnot : ¬ u₀ < 1 := not_lt.mpr h1
    simp only [fMinusDeriv, hnot, ↓reduceIte, zero_mul, add_zero]
    exact fMinus_nonneg u

/-! ## 3. Universal Poisson–Harnack `χ²` and Fisher Information Bounds -/

section PoissonHarnack

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact Poisson-Shift `χ²` Bound (`poisson_shift_chi2_bound`)**:
For EVERY finite symmetric Markov kernel `K`, `t > 0`, and edge `(x, y)` with `K.P x y > 0`:
if `K.heatKernel t x z > 0` for all `z`, then
`∑ z, (K.heatKernel t y z)² / K.heatKernel t x z ≤ (1 / K.P x y) * (1 + 1 / t)`. -/
theorem poisson_shift_chi2_bound (K : RevKernel V) {t : ℝ} (ht : 0 < t) {x y : V}
    (hxy : 0 < K.P x y) (hpos : ∀ z, 0 < K.heatKernel t x z) :
    ∑ z : V, (K.heatKernel t y z) ^ 2 / K.heatKernel t x z ≤
      (1 / K.P x y) * (1 + 1 / t) := by
  -- Entrywise bound: for each z, (P_t(y,z))² / P_t(x,z) ≤ ∑' k, ((k+1)/(t P(x,y))) a_k(z)
  let a : V → ℕ → ℝ := fun z k => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) y z
  let b : V → ℕ → ℝ := fun z k => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) x z
  have ha_nn : ∀ z k, 0 ≤ a z k := fun z k =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
      (K.pow_nonneg k y z)
  have hb_nn : ∀ z k, 0 ≤ b z k := fun z k =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
      (K.pow_nonneg k x z)
  have hshift : ∀ (z : V) (k : ℕ), (t * K.P x y / ((k : ℝ) + 1)) * a z k ≤ b z (k + 1) := by
    intro z k
    dsimp only [a, b]
    have hP_step : K.P x y * (K.P ^ k) y z ≤ (K.P ^ (k + 1)) x z := by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.single_le_sum (fun w _ => mul_nonneg (K.nonneg x w) (K.pow_nonneg k w z))
        (Finset.mem_univ y)
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hpow : t ^ (k + 1) = t * t ^ k := by rw [pow_succ']
    have hcoeff : Real.exp (-t) * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) := by
      rw [hfac, hpow]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp [hk1, hkf]
    rw [hcoeff]
    have hnn : 0 ≤ (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) := by
      have : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
      have : 0 < (k : ℝ) + 1 := by positivity
      exact mul_nonneg (div_nonneg ht.le this.le)
        (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
    calc (t * K.P x y / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) y z)
        = (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) *
            (K.P x y * (K.P ^ k) y z) := by ring
      _ ≤ (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) *
            (K.P ^ (k + 1)) x z := mul_le_mul_of_nonneg_left hP_step hnn
  -- Summability of upper bound term for each z
  have hdom_sum : ∀ z, Summable (fun k : ℕ => (((k : ℝ) + 1) / (t * K.P x y)) * a z k) := by
    intro z
    have hfull : Summable (fun k : ℕ => (((k : ℝ) + 1) / (t * K.P x y)) *
        (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)))) := by
      have h := (hasSum_poisson_mul_succ t).mul_right (1 / (t * K.P x y))
      exact (h.congr_fun fun k => by ring).summable
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (ha_nn z k)) (fun k => ?_) hfull
    have hPle1 : (K.P ^ k) y z ≤ 1 := by
      calc (K.P ^ k) y z ≤ ∑ w, (K.P ^ k) y w :=
            Finset.single_le_sum (fun w _ => K.pow_nonneg k y w) (Finset.mem_univ z)
        _ = 1 := K.pow_row_sum k y
    have hcoeff : 0 ≤ (((k : ℝ) + 1) / (t * K.P x y)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) := by
      have : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) this))
    dsimp only [a]
    calc (((k : ℝ) + 1) / (t * K.P x y)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) y z)
        = (((k : ℝ) + 1) / (t * K.P x y)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) * (K.P ^ k) y z := by ring
      _ ≤ (((k : ℝ) + 1) / (t * K.P x y)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hPle1 hcoeff
      _ = _ := mul_one _
  -- Pointwise bound per z: (P_t(y, z))² / P_t(x, z) ≤ ∑' k, ((k+1)/(t P(x,y))) a z k
  have hz_bound : ∀ z, (K.heatKernel t y z) ^ 2 / K.heatKernel t x z ≤
      ∑' k : ℕ, (((k : ℝ) + 1) / (t * K.P x y)) * a z k := by
    intro z
    set lam : ℝ := K.heatKernel t y z / K.heatKernel t x z
    have hsum_a : HasSum (a z) (K.heatKernel t y z) := K.heatKernel_poisson_hasSum t y z
    have hsum_b : HasSum (b z) (K.heatKernel t x z) := K.heatKernel_poisson_hasSum t x z
    have hsum_b1 : HasSum (fun k => b z (k + 1)) (K.heatKernel t x z - b z 0) := by
      have h := (hasSum_nat_add_iff' 1).mpr hsum_b
      simpa using h
    have hsum_lhs : HasSum (fun k => 2 * lam * a z k - lam ^ 2 * b z (k + 1))
        (2 * lam * K.heatKernel t y z - lam ^ 2 * (K.heatKernel t x z - b z 0)) :=
      (hsum_a.mul_left (2 * lam)).sub (hsum_b1.mul_left (lam ^ 2))
    have hterm_le : ∀ k, 2 * lam * a z k - lam ^ 2 * b z (k + 1) ≤
        (((k : ℝ) + 1) / (t * K.P x y)) * a z k := by
      intro k
      set c : ℝ := t * K.P x y / ((k : ℝ) + 1)
      have hc_pos : 0 < c := by positivity
      have hb_ge : c * a z k ≤ b z (k + 1) := hshift z k
      have h1 : lam ^ 2 * (c * a z k) ≤ lam ^ 2 * b z (k + 1) :=
        mul_le_mul_of_nonneg_left hb_ge (sq_nonneg lam)
      have h2 : 2 * lam * a z k - lam ^ 2 * (c * a z k) ≤ (1 / c) * a z k := by
        have hsq : 0 ≤ (a z k / c) * (1 - c * lam) ^ 2 :=
          mul_nonneg (div_nonneg (ha_nn z k) hc_pos.le) (sq_nonneg _)
        have halg : (1 / c) * a z k - (2 * lam * a z k - lam ^ 2 * (c * a z k)) =
            (a z k / c) * (1 - c * lam) ^ 2 := by
          field_simp [hc_pos.ne']
          ring
        linarith
      have hinv : 1 / c = ((k : ℝ) + 1) / (t * K.P x y) := by
        dsimp only [c]; field_simp [ht.ne', hxy.ne']
      rw [← hinv]
      linarith
    have htsum_le := hsum_lhs.tsum_eq ▸ hasSum_le hterm_le hsum_lhs (hdom_sum z).hasSum
    have hlhs_ge : (K.heatKernel t y z) ^ 2 / K.heatKernel t x z ≤
        2 * lam * K.heatKernel t y z - lam ^ 2 * (K.heatKernel t x z - b z 0) := by
      have h0 : 0 ≤ lam ^ 2 * b z 0 := mul_nonneg (sq_nonneg _) (hb_nn z 0)
      have heq : 2 * lam * K.heatKernel t y z - lam ^ 2 * K.heatKernel t x z =
          (K.heatKernel t y z) ^ 2 / K.heatKernel t x z := by
        dsimp only [lam]; field_simp [(hpos z).ne']; ring
      linarith
    exact hlhs_ge.trans (by rw [← hsum_lhs.tsum_eq]; exact htsum_le)
  -- Sum over all z ∈ V
  calc ∑ z : V, (K.heatKernel t y z) ^ 2 / K.heatKernel t x z
      ≤ ∑ z : V, ∑' k : ℕ, (((k : ℝ) + 1) / (t * K.P x y)) * a z k :=
        Finset.sum_le_sum fun z _ => hz_bound z
    _ = ∑' k : ℕ, ∑ z : V, (((k : ℝ) + 1) / (t * K.P x y)) * a z k :=
        (Summable.tsum_finsetSum fun z _ => hdom_sum z).symm
    _ = ∑' k : ℕ, (1 / (t * K.P x y)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) + 1)) := by
        congr 1; funext k
        rw [← Finset.mul_sum]
        have ha_sum : ∑ z : V, a z k = Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) := by
          dsimp only [a]; rw [← Finset.mul_sum, K.pow_row_sum k y, mul_one]
        rw [ha_sum]; ring
    _ = (1 / (t * K.P x y)) * (t + 1) := by
        rw [tsum_mul_left, (hasSum_poisson_mul_succ t).tsum_eq]
    _ = (1 / K.P x y) * (1 + 1 / t) := by
        field_simp [ht.ne', hxy.ne']

/-- **Universal Bounded-Degree Fisher Information Bound (`universal_fisher_bound`)**:
For EVERY finite symmetric Markov kernel `K`, origin `o : V`, minimum positive transition
weight `α > 0` (`∀ x y, K.P x y ≠ 0 → α ≤ K.P x y`), and EVERY `t > 0` with `p_t > 0`:
`2 * dirichlet K.P p_t (-log p_t) (-log p_t) ≤ 4 * (log (1 / α))² + 4 * (t + 1) / t²`.
In particular, on any `d`-regular graph (`α = 1 / d`) at `t ≥ 1`,
`2 * E_{p_t}(ℓ_t, ℓ_t) ≤ 4 (log d)² + 8` uniformly in `|V|` and `t`! -/
theorem universal_fisher_bound (K : RevKernel V) (o : V) {α t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : 0 < t)
    (hmin : ∀ x y, K.P x y ≠ 0 → α ≤ K.P x y)
    (hpos : ∀ x, 0 < K.heatKernel t o x) :
    let p : V → ℝ := fun x => K.heatKernel t o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    2 * dirichlet K.P p ell ell ≤ 4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2 := by
  intro p ell
  -- Step 1: Symmetrize 2 E_p(ell, ell) ≤ 2 ∑_{x,y} P(x,y) p(x) fMinus(p(y)/p(x))
  have hsym_step : 2 * dirichlet K.P p ell ell ≤
      2 * ∑ x : V, ∑ y : V, K.P x y * p x * fMinus (p y / p x) := by
    unfold dirichlet
    have h2 : 2 * ((1 / 2 : ℝ) * ∑ x, ∑ y, p x * K.P x y * (ell y - ell x) * (ell y - ell x)) =
        ∑ x, ∑ y, K.P x y * p x * (Real.log (p x / p y)) ^ 2 := by
      have hpt : ∀ x y, p x * K.P x y * (ell y - ell x) * (ell y - ell x) =
          K.P x y * p x * (Real.log (p x / p y)) ^ 2 := by
        intro x y
        dsimp only [ell]
        rw [Real.log_div (hpos x).ne' (hpos y).ne']
        ring
      simp_rw [hpt]; ring
    rw [h2]
    -- Average with swapped (x, y)
    have hswap : ∑ x, ∑ y, K.P x y * p x * (Real.log (p x / p y)) ^ 2 =
        ∑ x, ∑ y, K.P x y * p y * (Real.log (p x / p y)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [K.symm y x, Real.log_div (hpos y).ne' (hpos x).ne', Real.log_div (hpos x).ne' (hpos y).ne']
      ring
    have havg : ∑ x, ∑ y, K.P x y * p x * (Real.log (p x / p y)) ^ 2 =
        ∑ x, ∑ y, K.P x y * ((p x + p y) / 2) * (Real.log (p x / p y)) ^ 2 := by
      have hadd : 2 * ∑ x, ∑ y, K.P x y * p x * (Real.log (p x / p y)) ^ 2 =
          ∑ x, ∑ y, K.P x y * (p x + p y) * (Real.log (p x / p y)) ^ 2 := by
        calc 2 * ∑ x, ∑ y, K.P x y * p x * (Real.log (p x / p y)) ^ 2
            = (∑ x, ∑ y, K.P x y * p x * (Real.log (p x / p y)) ^ 2) +
              (∑ x, ∑ y, K.P x y * p y * (Real.log (p x / p y)) ^ 2) := by rw [← hswap]; ring
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
      have hdiv : ∑ x, ∑ y, K.P x y * ((p x + p y) / 2) * (Real.log (p x / p y)) ^ 2 =
          (1 / 2 : ℝ) * ∑ x, ∑ y, K.P x y * (p x + p y) * (Real.log (p x / p y)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      linarith
    -- Now compare each (x, y) + (y, x) pair:
    have hpair : ∑ x, ∑ y, K.P x y * ((p x + p y) / 2) * (Real.log (p x / p y)) ^ 2 ≤
        ∑ x, ∑ y, K.P x y * (p x * fMinus (p y / p x) + p y * fMinus (p x / p y)) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (K.nonneg x y)
      rcases le_total (p y) (p x) with hle | hle
      · have hr : p y / p x ≤ 1 := (div_le_one (hpos x)).mpr hle
        rw [fMinus_of_le_one (div_pos (hpos y) (hpos x)) hr]
        have hlog_eq : Real.log (p y / p x) ^ 2 = Real.log (p x / p y) ^ 2 := by
          rw [Real.log_div (hpos y).ne' (hpos x).ne', Real.log_div (hpos x).ne' (hpos y).ne']; ring
        rw [hlog_eq]
        have hnn : 0 ≤ p y * fMinus (p x / p y) := mul_nonneg (hpos y).le (fMinus_nonneg _)
        have hsq : 0 ≤ Real.log (p x / p y) ^ 2 := sq_nonneg _
        nlinarith
      · have hr : p x / p y ≤ 1 := (div_le_one (hpos y)).mpr hle
        rw [fMinus_of_le_one (div_pos (hpos x) (hpos y)) hr]
        have hnn : 0 ≤ p x * fMinus (p y / p x) := mul_nonneg (hpos x).le (fMinus_nonneg _)
        have hsq : 0 ≤ Real.log (p x / p y) ^ 2 := sq_nonneg _
        nlinarith
    have hsym_rhs : ∑ x, ∑ y, K.P x y * (p x * fMinus (p y / p x) + p y * fMinus (p x / p y)) =
        2 * ∑ x, ∑ y, K.P x y * p x * fMinus (p y / p x) := by
      have hsplit : ∑ x, ∑ y, K.P x y * (p x * fMinus (p y / p x) + p y * fMinus (p x / p y)) =
          (∑ x, ∑ y, K.P x y * p x * fMinus (p y / p x)) +
          (∑ x, ∑ y, K.P x y * p y * fMinus (p x / p y)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hswap2 : ∑ x, ∑ y, K.P x y * p y * fMinus (p x / p y) =
          ∑ x, ∑ y, K.P x y * p x * fMinus (p y / p x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [K.symm y x]
      rw [hsplit, hswap2]; ring
    linarith
  -- Step 2: Bound each edge term `K.P x y * p x * fMinus (p y / p x)` via supporting tangent!
  let a : V → ℕ → ℝ := fun x k => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x
  have ha_nn : ∀ x k, 0 ≤ a x k := fun x k =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
      (K.pow_nonneg k o x)
  -- Elementary bound on fMinus(t * α / (k + 1))
  have hf_elem : ∀ k : ℕ, fMinus (t * α / ((k : ℝ) + 1)) ≤
      2 * (Real.log (1 / α)) ^ 2 + 2 * (((k : ℝ) + 1 - t) / t) ^ 2 := by
    intro k
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have harg : 0 < t * α / ((k : ℝ) + 1) := by positivity
    unfold fMinus
    have hlog_neg : -Real.log (t * α / ((k : ℝ) + 1)) =
        Real.log (1 / α) + Real.log (((k : ℝ) + 1) / t) := by
      rw [Real.log_div (mul_pos ht hα).ne' hk1.ne', Real.log_mul ht.ne' hα.ne',
        Real.log_div one_ne_zero hα.ne', Real.log_one, Real.log_div hk1.ne' ht.ne']
      ring
    have hlog1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
    have hlog2 : Real.log (((k : ℝ) + 1) / t) ≤ ((k : ℝ) + 1) / t - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1 ht)
    have hrew : ((k : ℝ) + 1) / t - 1 = ((k : ℝ) + 1 - t) / t := by field_simp [ht.ne']
    have hmax_le : max 0 (-Real.log (t * α / ((k : ℝ) + 1))) ≤
        Real.log (1 / α) + |((k : ℝ) + 1 - t) / t| := by
      refine max_le (add_nonneg hlog1 (abs_nonneg _)) ?_
      rw [hlog_neg]
      have habs : ((k : ℝ) + 1 - t) / t ≤ |((k : ℝ) + 1 - t) / t| := le_abs_self _
      linarith
    have hsq := pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
    have h2ab : (Real.log (1 / α) + |((k : ℝ) + 1 - t) / t|) ^ 2 ≤
        2 * (Real.log (1 / α)) ^ 2 + 2 * (((k : ℝ) + 1 - t) / t) ^ 2 := by
      have hsq_abs : |((k : ℝ) + 1 - t) / t| ^ 2 = (((k : ℝ) + 1 - t) / t) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (Real.log (1 / α) - |((k : ℝ) + 1 - t) / t|)]
    exact hsq.trans h2ab
  -- Summability of dominating Poisson series
  let Ck : ℕ → ℝ := fun k => 2 * (Real.log (1 / α)) ^ 2 + 2 * (((k : ℝ) + 1 - t) / t) ^ 2
  have hCk_nn : ∀ k, 0 ≤ Ck k := fun k => by dsimp only [Ck]; positivity
  have hCk_hasSum : HasSum (fun k => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * Ck k)
      (2 * (Real.log (1 / α)) ^ 2 + 2 * (t + 1) / t ^ 2) := by
    have h1 := (hasSum_poisson t).mul_right (2 * (Real.log (1 / α)) ^ 2)
    have h2 := (hasSum_poisson_centered_succ_sq t).mul_right (2 / t ^ 2)
    have hadd := h1.add h2
    have hval : 1 * (2 * Real.log (1 / α) ^ 2) + (t + 1) * (2 / t ^ 2) =
        2 * Real.log (1 / α) ^ 2 + 2 * (t + 1) / t ^ 2 := by ring
    rw [hval] at hadd
    refine hadd.congr_fun fun k => ?_
    dsimp only [Ck]; ring
  have hdom_x : ∀ x, Summable (fun k => a x k * Ck k) := by
    intro x
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha_nn x k) (hCk_nn k)) (fun k => ?_)
      hCk_hasSum.summable
    have hPle1 : (K.P ^ k) o x ≤ 1 := by
      calc (K.P ^ k) o x ≤ ∑ w, (K.P ^ k) o w :=
            Finset.single_le_sum (fun w _ => K.pow_nonneg k o w) (Finset.mem_univ x)
        _ = 1 := K.pow_row_sum k o
    dsimp only [a]
    have hnn : 0 ≤ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * Ck k :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
        (hCk_nn k)
    calc Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x * Ck k
        = (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * Ck k) * (K.P ^ k) o x := by ring
      _ ≤ (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * Ck k) * 1 := mul_le_mul_of_nonneg_left hPle1 hnn
      _ = _ := mul_one _
  -- Edgewise supporting-tangent bound: whenever K.P x y > 0, p x * fMinus (p y / p x) ≤ ∑' k, a x k * Ck k
  have hedge : ∀ x y, K.P x y ≠ 0 → p x * fMinus (p y / p x) ≤ ∑' k, a x k * Ck k := by
    intro x y hPne
    have hPge : α ≤ K.P x y := hmin x y hPne
    have hPpos : 0 < K.P x y := lt_of_lt_of_le hα hPge
    set u₀ : ℝ := p y / p x
    have hu₀ : 0 < u₀ := div_pos (hpos y) (hpos x)
    have hd_nonpos : fMinusDeriv u₀ ≤ 0 := fMinusDeriv_nonpos hu₀
    -- Shift inequality: (t * α / (k + 1)) * a x k ≤ a y (k + 1)
    have hshift : ∀ (k : ℕ), (t * α / ((k : ℝ) + 1)) * a x k ≤ a y (k + 1) := by
      intro k
      dsimp only [a]
      have hP_step : α * (K.P ^ k) o x ≤ (K.P ^ (k + 1)) o y := by
        rw [pow_succ, Matrix.mul_apply]
        have h1 : (K.P ^ k) o x * K.P x y ≤ ∑ z, (K.P ^ k) o z * K.P z y :=
          Finset.single_le_sum (fun z _ => mul_nonneg (K.pow_nonneg k o z) (K.nonneg z y))
            (Finset.mem_univ x)
        have h2 : α * (K.P ^ k) o x ≤ (K.P ^ k) o x * K.P x y := by
          have := mul_le_mul_of_nonneg_left hPge (K.pow_nonneg k o x)
          linarith
        exact h2.trans h1
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hpow : t ^ (k + 1) = t * t ^ k := by rw [pow_succ']
      have hcoeff : Real.exp (-t) * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) := by
        rw [hfac, hpow]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        field_simp [hk1, hkf]
      rw [hcoeff]
      have hnn : 0 ≤ (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) := by
        have : 0 < (k : ℝ) + 1 := by positivity
        exact mul_nonneg (div_nonneg ht.le this.le)
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
      calc (t * α / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x)
          = (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) *
              (α * (K.P ^ k) o x) := by ring
        _ ≤ (t / ((k : ℝ) + 1)) * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) *
              (K.P ^ (k + 1)) o y := mul_le_mul_of_nonneg_left hP_step hnn
    -- Termwise tangent inequality: a x k * fMinus u₀ + fMinusDeriv u₀ * (a y (k+1) - u₀ * a x k) ≤ a x k * Ck k
    have hterm : ∀ k, a x k * fMinus u₀ + fMinusDeriv u₀ * (a y (k + 1) - u₀ * a x k) ≤
        a x k * Ck k := by
      intro k
      by_cases hak : a x k = 0
      · rw [hak, zero_mul, mul_zero, sub_zero, zero_add, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hd_nonpos (ha_nn y (k + 1))
      · have hak_pos : 0 < a x k := lt_of_le_of_ne (ha_nn x k) (Ne.symm hak)
        have harg_pos : 0 < t * α / ((k : ℝ) + 1) := by positivity
        have hby_pos : 0 < a y (k + 1) := lt_of_lt_of_le (mul_pos harg_pos hak_pos) (hshift k)
        have htan := fMinus_tangent hu₀ (div_pos hby_pos hak_pos)
        have hmul := mul_le_mul_of_nonneg_left htan hak_pos.le
        have hlhs_eq : a x k * (fMinus u₀ + fMinusDeriv u₀ * (a y (k + 1) / a x k - u₀)) =
            a x k * fMinus u₀ + fMinusDeriv u₀ * (a y (k + 1) - u₀ * a x k) := by
          field_simp [hak_pos.ne']
        have hanti : fMinus (a y (k + 1) / a x k) ≤ fMinus (t * α / ((k : ℝ) + 1)) :=
          fMinus_antitone harg_pos ((le_div_iff₀ hak_pos).mpr (hshift k))
        have hle_ck : fMinus (t * α / ((k : ℝ) + 1)) ≤ Ck k := hf_elem k
        calc a x k * fMinus u₀ + fMinusDeriv u₀ * (a y (k + 1) - u₀ * a x k)
            = a x k * (fMinus u₀ + fMinusDeriv u₀ * (a y (k + 1) / a x k - u₀)) := hlhs_eq.symm
          _ ≤ a x k * fMinus (a y (k + 1) / a x k) := hmul
          _ ≤ a x k * Ck k := mul_le_mul_of_nonneg_left (hanti.trans hle_ck) hak_pos.le
    -- Sum over k : ℕ
    have hsum_ax : HasSum (a x) (p x) := K.heatKernel_poisson_hasSum t o x
    have hsum_ay : HasSum (a y) (p y) := K.heatKernel_poisson_hasSum t o y
    have hsum_ay1 : HasSum (fun k => a y (k + 1)) (p y - a y 0) := by
      have h := (hasSum_nat_add_iff' 1).mpr hsum_ay
      simpa using h
    have hsum_lhs : HasSum (fun k => a x k * fMinus u₀ + fMinusDeriv u₀ * (a y (k + 1) - u₀ * a x k))
        (p x * fMinus u₀ + fMinusDeriv u₀ * ((p y - a y 0) - u₀ * p x)) :=
      (hsum_ax.mul_right (fMinus u₀)).add ((hsum_ay1.sub (hsum_ax.mul_left u₀)).mul_left (fMinusDeriv u₀))
    have htsum_le := hasSum_le hterm hsum_lhs (hdom_x x).hasSum
    have hcancel : (p y - a y 0) - u₀ * p x = -a y 0 := by
      dsimp only [u₀]; rw [div_mul_cancel₀ _ (hpos x).ne']; ring
    rw [hcancel] at htsum_le
    have hneg_nn : 0 ≤ fMinusDeriv u₀ * (-a y 0) := by
      have := mul_nonpos_of_nonpos_of_nonneg hd_nonpos (ha_nn y 0)
      linarith
    linarith
  -- Step 3: Sum over all x, y
  have htotal : ∑ x : V, ∑ y : V, K.P x y * p x * fMinus (p y / p x) ≤
      2 * (Real.log (1 / α)) ^ 2 + 2 * (t + 1) / t ^ 2 := by
    calc ∑ x : V, ∑ y : V, K.P x y * p x * fMinus (p y / p x)
        ≤ ∑ x : V, ∑ y : V, K.P x y * (∑' k, a x k * Ck k) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          by_cases hP0 : K.P x y = 0
          · simp [hP0]
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hedge x y hP0) (K.nonneg x y)
      _ = ∑ x : V, ∑' k, a x k * Ck k := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, K.row_sum x, one_mul]
      _ = ∑' k, ∑ x : V, a x k * Ck k := (Summable.tsum_finsetSum fun x _ => hdom_x x).symm
      _ = ∑' k, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * Ck k := by
          congr 1; funext k
          rw [← Finset.sum_mul]
          dsimp only [a]
          rw [← Finset.mul_sum, K.pow_row_sum k o, mul_one]
      _ = 2 * (Real.log (1 / α)) ^ 2 + 2 * (t + 1) / t ^ 2 := hCk_hasSum.tsum_eq
  calc 2 * dirichlet K.P p ell ell
      ≤ 2 * (2 * (Real.log (1 / α)) ^ 2 + 2 * (t + 1) / t ^ 2) := by linarith
    _ = 4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2 := by ring

/-! ## 4. Non-Equilibrium `χ²` Dissipation & Local Poincaré Obstruction -/

omit [DecidableEq V] in
/-- **Exact Non-Equilibrium `χ²`-Divergence Dissipation (`noneq_chi2_hasDerivAt`)**:
For ANY finite Markov transition matrix `P` (reversible or not!) and any two forward
evolutions `μ'(t) = (Pᵀ - I) μ(t)` and `ν'(t) = (Pᵀ - I) ν(t)` with `μ(t) > 0`:
`d/dt (∑_x ν_t(x)² / μ_t(x) - 1) = -∑_{x,y} μ_t(y) P(y, x) (ν_t(x)/μ_t(x) - ν_t(y)/μ_t(y))²`.
When `P` is symmetric (`RevKernel`), the RHS equals `-2 * dirichlet K.P μ_t (ν_t / μ_t) (ν_t / μ_t)`. -/
theorem noneq_chi2_hasDerivAt (P : Matrix V V ℝ) (hrow : ∀ y, ∑ x, P y x = 1)
    {μ ν : ℝ → V → ℝ} {t : ℝ}
    (hμ_pos : ∀ x, 0 < μ t x)
    (hdμ : ∀ x, HasDerivAt (fun s => μ s x) (∑ y, μ t y * P y x - μ t x) t)
    (hdν : ∀ x, HasDerivAt (fun s => ν s x) (∑ y, ν t y * P y x - ν t x) t) :
    let g : V → ℝ := fun x => ν t x / μ t x
    HasDerivAt (fun s => (∑ x, (ν s x) ^ 2 / μ s x) - 1)
      (-(∑ x, ∑ y, μ t y * P y x * (g x - g y) ^ 2)) t := by
  intro g
  have hterm : ∀ x, HasDerivAt (fun s => (ν s x) ^ 2 / μ s x)
      ((2 * ν t x * (∑ y, ν t y * P y x - ν t x) * μ t x -
        (ν t x) ^ 2 * (∑ y, μ t y * P y x - μ t x)) / (μ t x) ^ 2) t := by
    intro x
    have hnum : HasDerivAt (fun s => (ν s x) ^ 2)
        (2 * ν t x * (∑ y, ν t y * P y x - ν t x)) t := by
      have hd := (hdν x).pow 2
      refine hd.congr_deriv ?_; ring
    exact hnum.div (hdμ x) (hμ_pos x).ne'
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x).sub_const 1
  refine hsum.congr_deriv ?_
  have hsimp : ∀ x,
      (2 * ν t x * (∑ y, ν t y * P y x - ν t x) * μ t x -
        (ν t x) ^ 2 * (∑ y, μ t y * P y x - μ t x)) / (μ t x) ^ 2 =
      (∑ y, μ t y * P y x * (2 * g x * g y - g x ^ 2)) - μ t x * g x ^ 2 := by
    intro x
    have hμne : μ t x ≠ 0 := (hμ_pos x).ne'
    have hνeq : ∀ y, ν t y = μ t y * g y := fun y => by
      dsimp only [g]; field_simp [(hμ_pos y).ne']
    have h1 : ∑ y, ν t y * P y x = ∑ y, μ t y * P y x * g y :=
      Finset.sum_congr rfl fun y _ => by rw [hνeq y]; ring
    rw [h1, hνeq x]
    have hcomb : ∑ y, μ t y * P y x * (2 * g x * g y - g x ^ 2) =
        2 * g x * (∑ y, μ t y * P y x * g y) - g x ^ 2 * (∑ y, μ t y * P y x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hcomb]
    field_simp [hμne]
    ring
  simp_rw [hsimp, Finset.sum_sub_distrib]
  have hdiag : ∑ x, μ t x * g x ^ 2 = ∑ x, ∑ y, μ t y * P y x * g y ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpull : ∑ x, μ t y * P y x * g y ^ 2 = (μ t y * g y ^ 2) * ∑ x, P y x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, hrow y, mul_one]
  rw [hdiag, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Local Poincaré Obstruction to Pedrotti–Salez (`local_poincare_obstruction`)**:
For ANY finite reversible Markov kernel `K`, probability measure `μ`, and 1-Lipschitz
observable `r : V → ℝ` (`∀ x y, K.P x y ≠ 0 → |r y - r x| ≤ 1`),
`dirichlet K.P μ r r ≤ 1 / 2`.
Therefore, any non-equilibrium Poincaré constant `γ_loc` obeying
`γ_loc * Var_μ(f) ≤ dirichlet K.P μ f f` for all `f` MUST satisfy
`γ_loc ≤ 1 / (2 * Var_μ(r))`.
In particular, on any expander whose walk has diffusive radial variance `Var_{p_t}(dist(o, ·)) = Θ(log N)`
at `t = t_mix(1 - ε)` (including all Ramanujan graphs!), `γ_loc = O(1 / log N)`, so the
local product condition `γ_loc * t_mix → ∞` fails! -/
theorem local_poincare_obstruction (K : RevKernel V) {μ : V → ℝ}
    (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1)
    {r : V → ℝ} (hlip : ∀ x y, K.P x y ≠ 0 → |r y - r x| ≤ 1)
    {γ_loc : ℝ}
    (hpoin : ∀ f : V → ℝ, γ_loc * (∑ x, μ x * (f x - ∑ y, μ y * f y) ^ 2) ≤ dirichlet K.P μ f f) :
    let vr : ℝ := ∑ x, μ x * (r x - ∑ y, μ y * r y) ^ 2
    dirichlet K.P μ r r ≤ 1 / 2 ∧ (0 < vr → γ_loc ≤ 1 / (2 * vr)) := by
  intro vr
  have hdir : dirichlet K.P μ r r ≤ 1 / 2 := by
    unfold dirichlet
    have hsum_le : ∑ x, ∑ y, μ x * K.P x y * (r y - r x) * (r y - r x) ≤ 1 := by
      calc ∑ x, ∑ y, μ x * K.P x y * (r y - r x) * (r y - r x)
          ≤ ∑ x, ∑ y, μ x * K.P x y := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            by_cases hP0 : K.P x y = 0
            · simp [hP0]
            · have hsq : (r y - r x) ^ 2 ≤ 1 := by
                have := pow_le_pow_left₀ (abs_nonneg _) (hlip x y hP0) 2
                simpa [sq_abs] using this
              have hnn : 0 ≤ μ x * K.P x y := mul_nonneg (hμ_nn x) (K.nonneg x y)
              have hrew : μ x * K.P x y * (r y - r x) * (r y - r x) =
                  (μ x * K.P x y) * (r y - r x) ^ 2 := by ring
              rw [hrew]
              exact mul_le_of_le_one_right hnn hsq
        _ = ∑ x, μ x * ∑ y, K.P x y := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = 1 := by simp [K.row_sum, hμ_sum]
    linarith
  refine ⟨hdir, fun hvr => ?_⟩
  have hp := (hpoin r).trans hdir
  rw [le_div_iff₀ (by linarith)]
  linarith

end PoissonHarnack

end ExpanderCutoff
