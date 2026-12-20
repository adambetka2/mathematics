module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Recover the sharp exponential rate by taking roots of nonnegative measurements. -/

@[expose] public section
set_option autoImplicit false

open Filter Topology

namespace YMMassGap.ContinuumBridge

/-- The lower estimate may start at a different index for each exponent above `m`. -/
theorem root_limit (W : ℕ → ℝ) (hw : ∀ n, 0 ≤ W n) (m : ℝ)
    (hi : ∀ n : ℕ, W n ≤ Real.exp (-m * n))
    (lo : ∀ d : ℝ, m < d → ∀ᶠ n : ℕ in atTop, Real.exp (-d * n) < W n) :
    Tendsto (fun n : ℕ => (W n) ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp (-m))) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h : ∀ᶠ d : ℝ in 𝓝[>] m, a < Real.exp (-d) :=
      ((Real.continuous_exp.comp continuous_neg).continuousWithinAt
        (x := m) (s := Set.Ioi m)).eventually (Ioi_mem_nhds ha)
    obtain ⟨d, hd, had⟩ := (eventually_mem_nhdsWithin.and h).exists
    filter_upwards [eventually_gt_atTop (0 : ℕ), lo d hd] with n hn hW
    refine had.trans ((Real.lt_rpow_inv_iff_of_pos (Real.exp_pos _).le (hw n)
      (Nat.cast_pos.mpr hn)).mpr ?_)
    rwa [← Real.exp_mul]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine lt_of_le_of_lt ((Real.rpow_inv_le_iff_of_pos (hw n) (Real.exp_pos _).le
      (Nat.cast_pos.mpr hn)).mpr ?_) hb
    rw [← Real.exp_mul]
    exact hi n

end YMMassGap.ContinuumBridge
