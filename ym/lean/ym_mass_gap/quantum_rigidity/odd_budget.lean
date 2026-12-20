module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The two-orientation budget of stress-odd-finite.md

The mixed trace expansions and the tiled lower bounds for the trial
variances are hypotheses. Finite truncations give the weighted Cauchy
bound even for a null trial. Only the two mixed traces and the total
envelope need limits.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset Real
open scoped ComplexConjugate Topology
namespace YMMassGap.OddBudget

theorem pair (u v : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ‖u - (a:ℂ)*v‖^2 + ‖v - (a:ℂ)*u‖^2 ≤ (‖u‖^2 + ‖v‖^2)*(1+a)^2 := by
  have b (x y : ℂ) : ‖x - (a:ℂ)*y‖^2 ≤ (‖x‖+a*‖y‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using
      norm_sub_le x ((a:ℂ)*y)
  linarith only [b u v,b v u,mul_nonneg ha (sq_nonneg (‖u‖-‖v‖))]

variable {ι : Type*}

theorem weighted (I : Finset ι) (B z : ι → ℂ) (S : ι → ℝ)
    (pos : ∀ i, 0 < S i) {V : ℝ} (budget : 2 * (∑ i ∈ I, ‖B i‖^2*S i) ≤ V) :
    2 * ‖∑ i ∈ I, conj (B i) * z i‖^2 / V ≤ ∑ i ∈ I, ‖z i‖^2 / S i := by
  have nn : 0 ≤ ∑ i ∈ I, ‖z i‖^2 / S i :=
    sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (pos i).le
  have v0 : 0 ≤ V := le_trans
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pos i).le)) budget
  rcases v0.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact nn
  let f (i : ι) := ‖B i‖ * √(S i)
  let g (i : ι) := ‖z i‖ / √(S i)
  have e (i : ι) : ‖conj (B i) * z i‖ = f i * g i := by
    have si := pos i
    rw [norm_mul,RCLike.norm_conj]
    unfold f g
    field_simp
  have t := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I
    (fun i => conj (B i) * z i)) 2)
  simp_rw [e] at t
  have a := t.trans (sum_mul_sq_le_sq_mul_sq I f g)
  simp only [f,g,mul_pow,div_pow,sq_sqrt (pos _).le] at a
  rw [div_le_iff₀ h]
  linarith only [a,mul_le_mul_of_nonneg_right budget nn]

/-- Comparing the actual two-trial score Q with the budget q. Both trials
use the same eigenvalue pair but may have unrelated skew coefficients. -/
theorem comparison (B C u v : ι → ℂ) (a S c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, 0 < S i) (weight : ∀ i, ‖u i‖^2 + ‖v i‖^2 ≤ c i)
    {V W q : ℝ} {M N : ℂ}
    (left : ∀ I : Finset ι, 2 * (∑ i ∈ I, ‖B i‖^2*S i) ≤ V)
    (right : ∀ I : Finset ι, 2 * (∑ i ∈ I, ‖C i‖^2*S i) ≤ W)
    (mixed : HasSum (fun i => conj (B i) * (u i - (a i:ℂ)*v i)) M)
    (star : HasSum (fun i => conj (C i) * conj (v i - (a i:ℂ)*u i)) N)
    (sum : HasSum (fun i => c i * ((1+a i)^2 / S i)) q) :
    2 * ‖M‖^2 / V + 2 * ‖N‖^2 / W ≤ q := by
  unfold HasSum at mixed star sum
  have h := (((mixed.norm.pow 2).const_mul 2).div_const V).add
    (((star.norm.pow 2).const_mul 2).div_const W)
  apply le_of_tendsto_of_tendsto h sum
  filter_upwards with I
  apply (add_le_add (weighted I B (fun i => u i - (a i:ℂ)*v i) S hs (left I))
    (weighted I C (fun i => conj (v i - (a i:ℂ)*u i)) S hs (right I))).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [RCLike.norm_conj,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((pair _ _ (ha i)).trans
    (mul_le_mul_of_nonneg_right (weight i) (sq_nonneg _))) (hs i).le

theorem threshold {η γ : ℝ} (he : η < 1) (hg : γ < -log (1-η)/2) :
    ∀ᶠ k : ℕ in atTop, 1-exp (-(2*γ)) + 2/(k:ℝ) ≤ η := by
  have s : 1-η < exp (-(2*γ)) := by
    rw [← log_lt_log_iff (by linarith) (exp_pos _), log_exp]
    linarith
  have h : Tendsto (fun k : ℕ => 2/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_lt_const (show 0 < exp (-(2*γ)) - (1-η) by linarith)] with k hk
  linarith only [hk]

end YMMassGap.OddBudget
