module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Gromov.Quantum.GTG.Fields

open Evolution

/-- Scale-dependent gains and sources. Every source is transported by the
gains of all later scales, so gains above one amplify early errors. -/
theorem propagate {E G e : ℕ → ℝ} (hg : ∀ n, 0 ≤ G n)
    (step : ∀ n, E (n+1) ≤ G n * E n + e n) (n : ℕ) :
    E n ≤ (∏ i ∈ range n, G i) * E 0 +
      ∑ k ∈ range n, (∏ i ∈ Ico (k+1) n, G i) * e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∑ k ∈ range n, (∏ i ∈ Ico (k+1) (n+1), G i) * e k =
        G n * ∑ k ∈ range n, (∏ i ∈ Ico (k+1) n, G i) * e k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [prod_Ico_succ_top (by have := mem_range.mp hk; omega)]
      ring
    rw [prod_range_succ, sum_range_succ, hs, Ico_self, prod_empty, one_mul]
    nlinarith only [step n, mul_le_mul_of_nonneg_left ih (hg n)]

/-- One step of a coupling that grows toward the infrared, together with an
irrelevant remainder. The inverse coupling has slope b and a relative error. -/
structure Scale (b θ C : ℝ) (u r : ℕ → ℝ) (k : ℕ) : Prop where
  pos : 0 < u (k+1)
  rest : r (k+1) ≤ θ * r k + C * u k^2
  run : |1/u (k+1) - (1/u k-b)| ≤ C * (u k + r k/u k)

/-- Along a coupling increasing to the infrared the couplings sum to a logarithm. -/
theorem harmonic {b : ℝ} {u : ℕ → ℝ} (hb : 0 < b) {n : ℕ} (pos : ∀ k ≤ n, 0 < u k)
    (slope : ∀ k < n, b/2 ≤ 1/u k-1/u (k+1)) :
    ∑ k ∈ range n, u k ≤ 2/b * log (u n/u 0) := by
  induction n with
  | zero => simp [(pos 0 le_rfl).ne']
  | succ n ih =>
    have h := ih (fun k hk => pos k (by omega)) (fun k hk => slope k (by omega))
    have p0 := pos 0 (by omega)
    have pn := pos n (by omega)
    have ps := pos (n+1) le_rfl
    have hs := slope n (by omega)
    have hl : 1-u n/u (n+1) ≤ log (u (n+1)/u n) := by
      have := one_sub_inv_le_log_of_pos (div_pos ps pn)
      rwa [inv_div] at this
    have hu : b/2 * u n ≤ 1-u n/u (n+1) := by
      have := mul_le_mul_of_nonneg_right hs pn.le
      rwa [sub_mul, one_div_mul_cancel pn.ne', one_div_mul_eq_div] at this
    have split : log (u (n+1)/u 0) = log (u (n+1)/u n) + log (u n/u 0) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [sum_range_succ, split, mul_add]
    have : u n ≤ 2/b * log (u (n+1)/u n) := by
      have e : u n = 2/b*(b/2*u n) := by field_simp
      exact e.trans_le (mul_le_mul_of_nonneg_left (hu.trans hl) (by positivity))
    linarith

/-- Control lasts as long as the coupling stays in the domain. The number of scales,
and hence the ultraviolet cutoff, enters the error only through a logarithm. -/
theorem running {b θ C M v : ℝ} {u r : ℕ → ℝ} {n : ℕ}
    (hb : 0 < b) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C) (hM : C ≤ (1-θ)*M)
    (small : C*(1+M)*v ≤ b/2) (h0 : 0 < u 0) (init : r 0 ≤ M*u 0^2)
    (dom : ∀ k < n, u k ≤ v) (hr : ∀ k < n, Scale b θ C u r k) :
    (∀ k ≤ n, 0 < u k ∧ r k ≤ M*u k^2) ∧
    (∀ k < n, b/2 ≤ 1/u k-1/u (k+1) ∧ 1/u k-1/u (k+1) ≤ 3*b/2) ∧
    |1/u 0-1/u n-b*n| ≤ 2*C*(1+M)/b * log (u n/u 0) := by
  have M0 : 0 ≤ M := by
    by_contra! h
    nlinarith only [h, hM, hC, hθ1, mul_neg_of_pos_of_neg (sub_pos.mpr hθ1) h]
  have err (k : ℕ) (hk : k < n) (hp : 0 < u k) (hq : r k ≤ M*u k^2) :
      |1/u (k+1)-(1/u k-b)| ≤ C*(1+M)*u k := by
    have h1 : r k/u k ≤ M*u k := by
      rw [div_le_iff₀ hp]
      exact hq.trans_eq (by ring)
    refine (hr k hk).run.trans ((mul_le_mul_of_nonneg_left (add_le_add_right h1 _) hC).trans_eq ?_)
    ring
  have slope (k : ℕ) (hk : k < n) (hp : 0 < u k) (hq : r k ≤ M*u k^2) :
      b/2 ≤ 1/u k-1/u (k+1) ∧ 1/u k-1/u (k+1) ≤ 3*b/2 := by
    have h := abs_le.mp ((err k hk hp hq).trans
      ((mul_le_mul_of_nonneg_left (dom k hk) (by positivity)).trans small))
    constructor <;> linarith only [h.1,h.2]
  have inv : ∀ k ≤ n, 0 < u k ∧ r k ≤ M*u k^2 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨h0,init⟩
    | succ k ih =>
      intro hk
      obtain ⟨hp,hq⟩ := ih (by omega)
      have hs := (hr k (by omega)).pos
      have grow : u k ≤ u (k+1) := by
        have := (slope k (by omega) hp hq).1
        exact (one_div_le_one_div hs hp).mp (by linarith)
      refine ⟨hs,(hr k (by omega)).rest.trans ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hq hθ
      have h2 := mul_le_mul_of_nonneg_right hM (sq_nonneg (u k))
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le grow 2) M0
      linarith only [h1,h2,h3]
  have sl (k : ℕ) (hk : k < n) := slope k hk (inv k hk.le).1 (inv k hk.le).2
  refine ⟨inv,sl,?_⟩
  have tel : 1/u 0-1/u n-b*n = ∑ k ∈ range n, -(1/u (k+1)-(1/u k-b)) := by
    have h := sum_range_sub (fun k => 1/u k) n
    have e : ∑ k ∈ range n, -(1/u (k+1)-(1/u k-b)) =
        -(∑ k ∈ range n, (1/u (k+1)-1/u k)) - ∑ _k ∈ range n, b := by
      rw [← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e, h, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [tel]
  calc
    _ ≤ ∑ k ∈ range n, C*(1+M)*u k := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k hk => by
        rw [abs_neg]
        have hk := mem_range.mp hk
        exact err k hk (inv k hk.le).1 (inv k hk.le).2)
    _ ≤ C*(1+M)*(2/b*log (u n/u 0)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic hb (fun k hk => (inv k hk).1)
        fun k hk => (sl k hk).1) (by positivity)
    _ = _ := by ring

/-- A marginal error is amplified by at most a power of the coupling ratio. -/
theorem anomalous {b γ : ℝ} {u : ℕ → ℝ} (hb : 0 < b) (hγ : 0 ≤ γ) {n : ℕ}
    (pos : ∀ k ≤ n, 0 < u k) (slope : ∀ k < n, b/2 ≤ 1/u k-1/u (k+1)) :
    ∏ k ∈ range n, (1+γ*u k) ≤ (u n/u 0)^(2*γ/b) := by
  have hq : 0 < u n/u 0 := div_pos (pos n le_rfl) (pos 0 (Nat.zero_le _))
  calc
    _ ≤ ∏ k ∈ range n, exp (γ*u k) := by
      refine prod_le_prod₀ (fun k hk => ?_) fun k _ => ?_
      · have := (pos k (mem_range.mp hk).le).le
        positivity
      · rw [add_comm]
        exact add_one_le_exp _
    _ = exp (γ*∑ k ∈ range n, u k) := by rw [← exp_sum, mul_sum]
    _ ≤ exp (γ*(2/b*log (u n/u 0))) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (harmonic hb pos slope) hγ)
    _ = _ := by
      rw [rpow_def_of_pos hq]
      congr 1
      ring

/-- The exact one-loop trajectory satisfies the hypotheses with zero error. -/
theorem one_loop {b x : ℝ} {n : ℕ} (hb : 0 < b) (hx : b*n < x) (k : ℕ) (hk : k < n) :
    Scale b 0 0 (fun j => 1/(x-b*j)) (fun _ => 0) k := by
  have hj : b*((k+1 : ℕ):ℝ) ≤ b*n := by
    gcongr
    exact_mod_cast hk
  refine ⟨one_div_pos.mpr (by linarith),by simp,?_⟩
  simp only [one_div_one_div, zero_mul]
  push_cast
  rw [show x-b*(k+1)-(x-b*k-b) = 0 by ring, abs_zero]

end Gromov.Quantum.GTG.Fields
