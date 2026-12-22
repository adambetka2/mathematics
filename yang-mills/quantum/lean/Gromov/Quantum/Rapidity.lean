module

public import Gromov.Quantum.Thermal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real

namespace Gromov.Quantum.Rapidity

theorem kernel {c v : ℝ} (hc : 0 < c) (hu : c ≤ 1) (hv : 0 ≤ v) (hw : v ≤ 1) :
    c ≤ c/(c^2 + v*(1-c^2)) ∧ c/(c^2 + v*(1-c^2)) ≤ 1/c := by
  have hn := sub_nonneg.mpr (pow_le_one₀ hc.le hu (n := 2))
  have hl := mul_nonneg hv hn
  have hp : 0 < c^2 + v*(1-c^2) := add_pos_of_pos_of_nonneg (by positivity) hl
  constructor
  · rw [le_div_iff₀ hp]
    exact mul_le_of_le_one_right hc.le (by linarith only [mul_le_mul_of_nonneg_right hw hn])
  rw [div_le_div_iff₀ hp hc]
  linarith only [hl]

structure Comparison (D C : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < D n
  moment : ∀ n, D (n+1)^2 ≤ D n * D (n+2)
  lower : ∀ n : ℕ, 0 < n → (n:ℝ) * D (n+1) ≤ (n+1 : ℝ) * C n
  upper : ∀ n : ℕ, 0 < n → (n:ℝ) * C n ≤ (n+1 : ℝ) * D (n+1)

namespace Comparison
variable {D C : ℕ → ℝ} (h : Comparison D C)
include h

theorem mono : Monotone fun n => D (n+1) / D n := by
  apply monotone_nat_of_le_succ
  intro n
  rw [div_le_div_iff₀ (h.pos _) (h.pos _)]
  linarith only [h.moment n]

theorem step {q : ℝ} (events : ∀ k : ℕ, ∃ n ≥ k, C n ≤ q * D n) (j : ℕ) :
    D (j+1) ≤ q * D j := by
  rw [← div_le_iff₀ (h.pos j)]
  by_contra! hbad
  obtain ⟨k, hk⟩ := exists_nat_gt (q / (D (j+1) / D j - q))
  obtain ⟨n, hn, he⟩ := events (max k (j+1))
  have hnj : j ≤ n := by omega
  have hnk : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hc := (div_lt_iff₀ (sub_pos.mpr hbad)).mp (hk.trans_le hnk)
  have hl := (h.lower n (by omega)).trans
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ n+1 by positivity))
  have hu : (n:ℝ) * (D (n+1) / D n) ≤ (n+1 : ℝ) * q := by
    rw [← mul_div_assoc, div_le_iff₀ (h.pos n)]
    linarith only [hl]
  linarith only [hc, hu, mul_le_mul_of_nonneg_left (h.mono hnj) (Nat.cast_nonneg (α := ℝ) n)]

theorem powers {q : ℝ} (hq : 0 ≤ q) (events : ∀ k : ℕ, ∃ n ≥ k, C n ≤ q * D n) (j : ℕ) :
    D j ≤ q^j * D 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (h.step events j).trans (mul_le_mul_of_nonneg_left ih hq)

theorem band {q r w : ℝ} (hq : 0 ≤ q) (hw : 0 < w)
    (events : ∀ k : ℕ, ∃ n ≥ k, C n ≤ q * D n)
    (weight : ∀ j : ℕ, r^j * w ≤ D j) : r ≤ q := by
  by_contra! hbad
  have hr := hq.trans_lt hbad
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hq hr.le) ((div_lt_one hr).mpr hbad)).mul_const (D 0)
  rw [zero_mul] at ht
  apply hw.not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr j), mul_comm w]
  exact (weight j).trans (h.powers hq events j)

theorem converse {r : ℝ} (hr : ∀ n, D (n+1) ≤ r * D n) (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * C n ≤ (n+1:ℝ) * r * D n := by
  rw [mul_assoc]
  exact (h.upper n hn).trans (mul_le_mul_of_nonneg_left (hr n) (by positivity))

end Comparison
end Gromov.Quantum.Rapidity

namespace Gromov.Quantum.Rapidity

theorem density {E p M c d : ℝ} (he : 0 < E) (hc : 0 < c)
    (hu : c^2 - d^2 = 1) (hv : E^2 - p^2 = M^2) :
    ((E*c+p*d)⁻¹ + (E*c-p*d)⁻¹) / (2*c) = E / (E^2 + (M*d)^2) := by
  have hh : (E*c+p*d)*(E*c-p*d) = E^2 + (M*d)^2 := by
    linarith only [congrArg (fun x => x * E^2) hu, congrArg (fun x => x * d^2) hv]
  have hp : 0 < E^2 + (M*d)^2 := by positivity
  have hn := mul_ne_zero_iff.mp (hh.symm ▸ hp.ne' : (E*c+p*d)*(E*c-p*d) ≠ 0)
  rw [← hh]
  field_simp [hn.1, hn.2]
  ring

end Gromov.Quantum.Rapidity
