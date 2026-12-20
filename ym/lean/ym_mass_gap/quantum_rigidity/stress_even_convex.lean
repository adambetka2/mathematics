module

public import ym_mass_gap.rigidity_step.gluing

/-!
# Log convexity of even slab traces from gluing

For the last line of (5) in ym/notes/wightman/stress-innovation.md,
moving one step between the two halves represents the middle trace as
a mixed product. Integral Cauchy–Schwarz then gives midpoint convexity
without diagonalization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.StressEvenConvex

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ℕ → X → X → ℝ}

private theorem product (h : Gluing μ F) (n : ℕ) (hn : 0 < n) :
    (∫ p : X × X, F n p.1 p.2 * F n p.1 p.2 ∂μ.prod μ) = hs μ (F n) :=
  integral_prod _ (ci ((h.cont n hn).mul (h.cont n hn)))

theorem positive (h : Gluing μ F) (n : ℕ) (hn : 0 < n) : 0 < hs μ (F n) := by
  rw [← product h n hn, integral_pos_iff_support_of_nonneg
    (fun p => mul_self_nonneg _) (ci ((h.cont n hn).mul (h.cont n hn)))]
  have full : Function.support (fun p : X × X => F n p.1 p.2 * F n p.1 p.2) = Set.univ :=
    Set.eq_univ_of_forall fun p => (mul_self_pos.mpr (h.pos n hn p.1 p.2).ne').ne'
  rw [full, measure_univ]
  exact zero_lt_one

theorem mixed (h : Gluing μ F) (n : ℕ) (hn : 0 < n) :
    (∫ p : X × X, F n p.1 p.2 * F (n+2) p.1 p.2 ∂μ.prod μ) = hs μ (F (n+1)) := by
  rw [integral_prod (fun p : X × X => F n p.1 p.2 * F (n+2) p.1 p.2) (ci ((h.cont n hn).mul (h.cont (n+2) (by omega))))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change dot μ (F n x) (F (n+1+1) x) = dot μ (F (n+1) x) (F (n+1) x)
  rw [h.join (n+1) 1 (by omega) one_pos x, adjoint (h.cont 1 one_pos)
    (h.sym 1 one_pos) (row_cont (h.cont n hn) x)
    (row_cont (h.cont (n+1) (by omega)) x), ← h.join n 1 hn one_pos x]

theorem convex (h : Gluing μ F) (n : ℕ) (hn : 0 < n) :
    2 * log (hs μ (F (n+1))) ≤ log (hs μ (F n)) + log (hs μ (F (n+2))) := by
  have p := positive h n hn
  have r := positive h (n+2) (by omega)
  have mid := positive h (n+1) (by omega)
  have cs := gram_bound (μ := μ.prod μ) (h.cont n hn) (h.cont (n+2) (by omega))
    (by rw [product h n hn]; exact p)
  rw [mixed h n hn, product h n hn, product h (n+2) (by omega)] at cs
  have l := log_le_log (pow_pos mid 2) cs
  rw [log_pow, log_mul p.ne' r.ne'] at l
  norm_num at l
  exact l

end YMMassGap.StressEvenConvex
