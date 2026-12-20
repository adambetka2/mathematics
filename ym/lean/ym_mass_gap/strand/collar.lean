module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Conditional mixing along a selected Wilson strand. The variables in the
recurrence are expected chord distances in a coupling with a common left pin. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Strand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every possible direction of a local field with two arbitrary pins.
The test gives a cap strictly inside the typical region. -/
theorem cap (h u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (r k : ℝ) (hr : 399/100 ≤ r) (hk : 0 < k)
    (pins : ‖k • v - r • u‖ ≤ 2) (axis : h = r • u) :
    199/100 ≤ k ∧ 17/20 < inner ℝ u v ∧ 399/100 ≤ ‖h‖ := by
  have hr' : 0 < r := by linarith
  have hn := norm_le_norm_sub_add (r • u) (k • v)
  rw [norm_sub_rev, norm_smul, norm_smul, Real.norm_of_nonneg hr'.le,
    Real.norm_of_nonneg hk.le, hu, hv] at hn
  refine ⟨by linarith, ?_, by rw [axis, norm_smul, hu, Real.norm_of_nonneg hr'.le]; linarith⟩
  have hp := pow_le_pow_left₀ (norm_nonneg _) pins 2
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v, Real.norm_of_nonneg hr'.le,
    Real.norm_of_nonneg hk.le, hu, hv] at hp
  by_contra! hle
  have ht := mul_le_mul_of_nonneg_left hle (show 0 ≤ k*r by positivity)
  nlinarith only [ht,hp,sq_nonneg (k-17/20*r),
    show (399/100:ℝ)^2 ≤ r^2 from pow_le_pow_left₀ (by norm_num) hr 2]

/-- One neighbor in its usual cap and the other completely arbitrary.
The bound persists along all segments of admissible pins. -/
theorem field (u v w z : E) (hu : ‖u‖ = 1)
    (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) (align : ‖u-v‖ ≤ 1/25)
    (good : 3/4 ≤ inner ℝ v w) {r : ℝ} (hr : 399/100 ≤ r) :
    18/5 ≤ ‖r • u + w + z‖ := by
  have hb := real_inner_le_norm (v-u) w
  rw [inner_sub_left, norm_sub_rev] at hb
  have hc := mul_le_mul align hw (norm_nonneg _) (by norm_num)
  have hd := real_inner_le_norm u (-z)
  rw [inner_neg_right, norm_neg, hu] at hd
  have he := real_inner_le_norm u (r • u + w + z)
  rw [hu, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu] at he
  linarith

/-- A coupling stationary for random single-site updates has this comparison
at each site. A bad neighbor in either copy costs at most two in chord. -/
theorem discrepancy {d l r p η : ℝ} (step : d ≤ (l+r)/3 + 2*p)
    (rare : p ≤ 2*η) : 3*d ≤ l+r+12*η := by linarith

private theorem forward (d : ℕ → ℝ) (η : ℝ) (hn : 0 ≤ η) (left : d 0 = 0)
    (hd : ∀ i, 0 ≤ d i) (n : ℕ)
    (cmp : ∀ i, 1 ≤ i → i ≤ n → 3*d i ≤ d (i-1)+d (i+1)+12*η)
    (i : ℕ) (hi : i ≤ n) : d i ≤ d (i+1)/2+12*η := by
  induction i with
  | zero => rw [left]; linarith [hd 1]
  | succ i ih =>
    have h := cmp (i+1) (by omega) hi
    rw [Nat.add_sub_cancel] at h
    linarith [ih (by omega),hd (i+1+1)]

/-- Forget the right endpoint despite arbitrary, dependent cap failures.
No prior decay estimate appears in the hypotheses. -/
theorem forget (d : ℕ → ℝ) (η : ℝ) (hn : 0 ≤ η) (left : d 0 = 0)
    (hd : ∀ i, 0 ≤ d i) (n : ℕ) (right : d (n+1) ≤ 2)
    (cmp : ∀ i, 1 ≤ i → i ≤ n → 3*d i ≤ d (i-1)+d (i+1)+12*η) :
    d 1 ≤ 2*(1/2:ℝ)^n + 24*η := by
  have h (m : ℕ) (hm : m ≤ n) : d (n+1-m) ≤ 2*(1/2:ℝ)^m + 24*η := by
    induction m with
    | zero => simp only [Nat.sub_zero,pow_zero]; linarith
    | succ m ih =>
      have e := forward d η hn left hd n cmp (n+1-(m+1)) (by omega)
      rw [show n+1-(m+1)+1 = n+1-m by omega] at e
      rw [pow_succ]
      linarith [ih (by omega)]
  simpa using h n le_rfl

end YMMassGap.Strand
