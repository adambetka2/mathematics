module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
The two-level transfer control of stress-innovation.md §4. The period is R
and there are h links per physical unit. The trace estimate (6) alone
cannot provide a uniform lower bound on the physical excitation energy.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Real Filter
open scoped Topology
namespace YMMassGap.StressTraceControl

def ratio (R h : ℝ) := exp (-1/(R*h))
def energy (R h : ℝ) := -h * log (ratio R h)
def Z (R h : ℝ) (n : ℕ) := 1 + ratio R h ^ n
def logTrace (R h : ℝ) (T : ℕ) := log (Z R h T / Z R h (2*T))

theorem spectrum {R h : ℝ} (p : 0 < R) (q : 0 < h) :
    0 < ratio R h ∧ ratio R h < 1 := by
  refine ⟨exp_pos _, exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem gap {R h : ℝ} (p : 0 < R) (q : 0 < h) : energy R h = R⁻¹ := by
  rw [energy, ratio, log_exp]
  field_simp

theorem bounded {R h : ℝ} (p : 0 < R) (q : 0 < h) (T : ℕ) :
    0 ≤ logTrace R h T ∧ logTrace R h T ≤ log 2 := by
  obtain ⟨hr,lt⟩ := spectrum p q
  have a : 1 ≤ Z R h (2*T) := le_add_of_nonneg_right (pow_nonneg hr.le _)
  have b : Z R h T ≤ 2 := by
    unfold Z
    linarith [show ratio R h ^ T ≤ 1 from pow_le_one₀ hr.le lt.le]
  have c : Z R h (2*T) ≤ Z R h T :=
    add_le_add_right (pow_le_pow_of_le_one hr.le lt.le (by omega : T ≤ 2*T)) _
  have d : 0 < Z R h (2*T) := zero_lt_one.trans_le a
  have e := (one_le_div d).mpr c
  exact ⟨log_nonneg e, log_le_log (zero_lt_one.trans_le e)
    ((div_le_iff₀ d).mpr (by linarith))⟩

theorem control {ι : Type*} {l : Filter ι} {R h : ι → ℝ} (T : ι → ℕ)
    (period : Tendsto R l atTop) (mesh : ∀ᶠ i in l, 0 < h i) :
    Tendsto (fun i => logTrace (R i) (h i) (T i) / R i) l (𝓝 0) ∧
    Tendsto (fun i => energy (R i) (h i)) l (𝓝 0) := by
  have pos := period.eventually (eventually_gt_atTop 0)
  have hi := tendsto_inv_atTop_zero.comp period
  constructor
  · have u : Tendsto (fun i => log 2 / R i) l (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hi.const_mul (log 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    · filter_upwards [pos,mesh] with i p q
      exact div_nonneg (bounded p q _).1 p.le
    · filter_upwards [pos,mesh] with i p q
      exact div_le_div_of_nonneg_right (bounded p q _).2 p.le
  · apply hi.congr'
    filter_upwards [pos,mesh] with i p q
    exact (gap p q).symm

theorem no_threshold {ι : Type*} {l : Filter ι} [l.NeBot] {R h : ι → ℝ}
    (period : Tendsto R l atTop) (mesh : ∀ᶠ i in l, 0 < h i) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∃ᶠ i in l, m ≤ energy (R i) (h i) := by
  rintro ⟨m,hm,many⟩
  obtain ⟨i,lo,hi⟩ := (many.and_eventually
    ((control (fun _ => 1) period mesh).2.eventually_lt_const hm)).exists
  exact hi.not_ge lo

/-- Concrete sequence with half-length T = R h / 2 and a growing denominator. -/
theorem example_sequence :
    let R := fun n : ℕ => 2*((n:ℝ)+1)
    let h := fun n : ℕ => (n:ℝ)+1
    let T : ℕ → ℕ := fun n : ℕ => (n+1)^2
    (∀ n, R n * h n = 2*(T n:ℝ)) ∧
    Tendsto (fun n => logTrace (R n) (h n) (T n) / R n) atTop (𝓝 0) ∧
    ¬ ∃ m : ℝ, 0 < m ∧ ∃ᶠ n in atTop, m ≤ energy (R n) (h n) := by
  intro R h T
  have p : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    unfold R
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have q : ∀ᶠ n in atTop, 0 < h n := Eventually.of_forall fun n => by unfold h; positivity
  exact ⟨fun n => by unfold R h T; push_cast; ring, (control T p q).1, no_threshold p q⟩

end YMMassGap.StressTraceControl
