module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Comparing two arbitrary positive boundary measures in a feature space.
The two measures can live on different sets of configurations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace YMMassGap.Overlap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem order {f g : X → H} {u v : Y → H}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u ν) (hv : Integrable v ν)
    (h : ∀ x y, inner ℝ (f x) (u y) ≤ inner ℝ (g x) (v y)) :
    inner ℝ (∫ x, f x ∂μ) (∫ y, u y ∂ν) ≤ inner ℝ (∫ x, g x ∂μ) (∫ y, v y ∂ν) := by
  rw [← integral_inner hu, ← integral_inner hv]
  apply integral_mono (hu.const_inner _) (hv.const_inner _)
  intro y
  dsimp only
  rw [real_inner_comm, real_inner_comm (v y), ← integral_inner hf, ← integral_inner hg]
  apply integral_mono (hf.const_inner _) (hg.const_inner _)
  intro x
  dsimp only
  rw [real_inner_comm,real_inner_comm (g x)]
  exact h x y

/-- A certificate P whose creation vectors are represented by w.
The one-sided Gram and testing conditions survive integration without
a support size, dimension or bound on the boundary densities. -/
theorem witness {u w : X → H} {v : Y → H}
    (hu : Integrable u μ) (hw : Integrable w μ) (hv : Integrable v ν)
    {A B : ℝ} (ha : 0 ≤ A)
    (pos : ∀ x y, 0 ≤ inner ℝ (u x) (v y))
    (test : ∀ x y, A * inner ℝ (u x) (v y) ≤ inner ℝ (w x) (v y))
    (cost : ∀ x z, inner ℝ (w x) (w z) ≤ B * inner ℝ (u x) (u z)) :
    (A * inner ℝ (∫ x, u x ∂μ) (∫ y, v y ∂ν)) ^ 2 ≤
      B * ‖∫ x, u x ∂μ‖^2 * ‖∫ y, v y ∂ν‖^2 := by
  have p := order (integrable_zero X H μ) hu hv hv (fun x y => by simpa using pos x y)
  simp only [Pi.zero_def,integral_zero,inner_zero_left] at p
  have h := order (hu.smul A) hw hv hv (fun x y => by
    simpa only [Pi.smul_apply,real_inner_smul_left] using test x y)
  have k := order hw (hu.smul B) hw hu (fun x z => by
    simpa only [Pi.smul_apply,real_inner_smul_left] using cost x z)
  simp only [Pi.smul_apply,integral_smul,real_inner_smul_left] at h k
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at k
  have c := real_inner_mul_inner_self_le (∫ x, w x ∂μ) (∫ y, v y ∂ν)
  rw [← sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at c
  exact (pow_le_pow_left₀ (mul_nonneg ha p) h 2).trans
    (c.trans (mul_le_mul_of_nonneg_right k (sq_nonneg _)))

end YMMassGap.Overlap
