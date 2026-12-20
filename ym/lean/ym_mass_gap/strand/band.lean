module

public import ym_mass_gap.strand.defects

/-! Spectator projection with no uniform bound on the test function. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace YMMassGap.Strand

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At fixed spectators suppose every pinned law dominates 1-w times the
unpinned law. Integrate the square error for the particular predictor y.
Only the corresponding comparison of the two second moments is needed. -/
theorem pinned {mean second w y loss : ℝ} (hn : 0 ≤ w) (hw : w ≤ 1)
    (overlap : (1-w)*(second - 2*y*mean + y^2) ≤ loss) :
    second - mean^2 ≤ loss + w*second := by
  have h := mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (mean-y))
  nlinarith only [overlap,h,mul_nonneg hn (sq_nonneg mean)]

/-- Trade an exceptional event weighted by one squared amplitude for the
same event with an amplitude at each end and the ordinary time loss. -/
theorem charge (w f g : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hi : Integrable (fun x => w x * f x ^ 2) μ)
    (hd : Integrable (fun x => (f x - g x)^2) μ)
    (hc : Integrable (fun x => w x * |f x * g x|) μ) :
    (∫ x, w x * f x^2 ∂μ) ≤
      (∫ x, (f x - g x)^2 ∂μ) + 2 * ∫ x, w x * |f x * g x| ∂μ := by
  rw [← integral_const_mul, ← integral_add hd (hc.const_mul 2)]
  apply integral_mono hi (hd.add (hc.const_mul 2))
  intro x
  change w x * f x^2 ≤ (f x - g x)^2 + 2*(w x*|f x*g x|)
  obtain ⟨hl,hu⟩ := hw x
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (f x - g x)),
    mul_nonneg hl (sq_nonneg (g x)),mul_le_mul_of_nonneg_left (le_abs_self (f x*g x)) hl]

/-- The good-window overlap estimate and a two-ended bound on each side
control conditional variance for the entire band. -/
theorem project {v a b e r ε normSq : ℝ}
    (pins : v ≤ e + a + b) (past : a ≤ e + 2*r) (future : b ≤ e + 2*r)
    (timeLoss : e ≤ 2*ε*normSq) :
    v ≤ 6*ε*normSq + 4*r := by linarith

/-- From a one-step Rayleigh loss to the cost for a whole collar.
The required discrete convexity follows from self-adjoint contraction. -/
theorem telescope (c : ℕ → ℝ)
    (convex : ∀ j, 2*c (j+1) ≤ c j + c (j+2)) (r : ℕ) :
    c 0 - c r ≤ r*(c 0 - c 1) := by
  have step (i : ℕ) : c i - c (i+1) ≤ c 0 - c 1 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => linarith [convex i]
  induction r with
  | zero => simp
  | succ r ih => push_cast; linarith [step r]

theorem band {c : ℕ → ℝ} {v a b δ ε : ℝ} {r : ℕ}
    (convex : ∀ j, 2*c (j+1) ≤ c j + c (j+2))
    (pins : v ≤ 2*(c 0 - c r) + a + b)
    (past : a ≤ 2*(c 0 - c r) + 2*(δ*c 0))
    (future : b ≤ 2*(c 0 - c r) + 2*(δ*c 0))
    (slow : c 0 - c 1 ≤ ε*c 0) :
    v ≤ (6*r*ε+4*δ)*c 0 := by
  have h := telescope c convex r
  have u := mul_le_mul_of_nonneg_left slow (Nat.cast_nonneg (α := ℝ) r)
  have k := project (ε := r*ε) (normSq := c 0) pins past future (by linarith)
  linarith

end YMMassGap.Strand
