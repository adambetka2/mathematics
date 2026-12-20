module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Wave3.Center
open Filter Topology Real

private lemma blocks {N T : ℕ} (hN : 1 ≤ N) (ht : N ≤ T) :
    (T : ℝ) ≤ 2 * (N : ℝ) * ((T / N : ℕ) : ℝ) := by
  have hh : 1 ≤ T/N := (Nat.le_div_iff_mul_le hN).mpr (by simpa using ht)
  have he : N ≤ N * (T/N) := by simpa using Nat.mul_le_mul_left N hh
  have hf : T ≤ 2*N*(T/N) := by
    rw [mul_assoc]
    have := Nat.mod_lt T hN
    have := Nat.div_add_mod T N
    omega
  exact_mod_cast hf

/-- Turn the block bound into a diverging potential for the unnormalized
trace. Maximize over a finite set of certified integer rates at each R,
so a zero block error needs no log convention. -/
theorem rate {b : ℕ → ℝ} (hb : ∀ R, 0 ≤ b R) (hlim : Tendsto b atTop (𝓝 0))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ V : ℕ → ℝ, Tendsto V atTop atTop ∧ ∀ R T : ℕ, 1 ≤ R → R ≤ T →
      ∀ w : ℝ, |w| ≤ 2 → |w| ≤ 8 * (4*b R)^(T/N) → |w| ≤ Real.exp (-(V R) * T) := by
  classical
  let P (R k : ℕ) := k = 0 ∨ N ≤ R ∧ 4*b R ≤ exp (-(2*(N:ℝ)) * k)
  let m (R : ℕ) := Nat.findGreatest (P R) R
  refine ⟨fun R => (m R : ℝ) - log 8,tendsto_atTop.2 ?_,?_⟩
  · intro c
    obtain ⟨k,hk⟩ := exists_nat_gt (c + log 8)
    have h : Tendsto (fun R => 4*b R) atTop (𝓝 0) := by
      simpa using hlim.const_mul 4
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop N,
      h.eventually (gt_mem_nhds (exp_pos (-(2*(N:ℝ)) * k)))] with R hr hn he
    have hl : k ≤ m R := Nat.le_findGreatest hr (Or.inr ⟨hn,le_of_lt he⟩ : P R k)
    exact le_sub_iff_add_le.mpr (hk.le.trans (Nat.cast_le.mpr hl))
  intro R T hr ht w hw hw'
  dsimp only
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast hr.trans ht
  have hlog := le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ) ≤ 8)) ht'
  have hm : P R (m R) := Nat.findGreatest_spec (Nat.zero_le R) (Or.inl rfl : P R 0)
  rcases hm with he|⟨hn,he⟩
  · rw [he,Nat.cast_zero,zero_sub,neg_neg]
    exact hw.trans ((show (2:ℝ) ≤ 8 by norm_num).trans
      ((exp_log (by norm_num : (0:ℝ) < 8)).symm.le.trans (exp_le_exp.mpr hlog)))
  have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hb R)) he (T/N)
  have hh := mul_le_mul_of_nonneg_right (blocks hN (hn.trans ht)) (Nat.cast_nonneg (α := ℝ) (m R))
  refine hw'.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 8)).trans ?_)
  rw [← exp_natCast_mul,← exp_log (by norm_num : (0:ℝ) < 8),← exp_add]
  rw [log_exp]
  exact exp_le_exp.mpr (by linarith)
end Wave3.Center
