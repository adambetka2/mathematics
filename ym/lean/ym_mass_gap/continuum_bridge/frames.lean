module

public import ym_mass_gap.continuum_target.foundations
import Mathlib.MeasureTheory.Measure.Support

/-! A common lower energy bound in every Lorentz frame from scalar Fourier laws. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

/-- Covariance transports a lower energy bound `m` to every Lorentz frame.
Each frame imposes a closed half-space constraint, so the support satisfies
all of them simultaneously, even though there are uncountably many frames. -/
theorem energy_all_frames {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : X → H ≃ₗᵢ[ℂ] H) (V : Lorentz → H ≃ₗᵢ[ℂ] H) (law : H → Measure X)
    (finite : ∀ x, IsFiniteMeasure (law x))
    (fourier : ∀ x a, inner ℂ x (U a x) =
      ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂law x)
    (cov : ∀ Λ a x, V Λ (U a x) = U (Λ.L a) (V Λ x))
    (m : ℝ) (pos : ∀ x, ∀ᵐ p ∂law x, m ≤ p 0) (x : H) :
    ∀ᵐ p ∂law x, ∀ Λ : Lorentz, m ≤ Λ.L p 0 := by
  have := finite x
  have transport (Λ : Lorentz) : law (V Λ x) = (law x).map Λ.L := by
    have := finite (V Λ x)
    apply Measure.ext_of_charFunDual
    funext L
    have h := fourier (V Λ x) (Sector.dualPoint L)
    simp_rw [Sector.mink_dual, mul_comm Complex.I] at h
    have hu : U (Sector.dualPoint L) (V Λ x) =
        V Λ (U (Λ.L.symm (Sector.dualPoint L)) x) := by
      simpa using (cov Λ (Λ.L.symm (Sector.dualPoint L)) x).symm
    rw [charFunDual_apply, ← h, hu, (V Λ).inner_map_map, fourier, charFunDual_apply,
      integral_map Λ.L.continuous.measurable.aemeasurable
        (show Continuous (fun p => Complex.exp ((L p : ℂ) * Complex.I)) by
          fun_prop).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← Λ.metric p, Λ.L.apply_symm_apply, Sector.mink_dual, mul_comm]
  filter_upwards [Measure.support_mem_ae] with p hp Λ
  have h := pos (V Λ x)
  rw [transport] at h
  have hclosed : IsClosed {q : X | m ≤ q 0} := isClosed_le continuous_const (continuous_apply _)
  exact Measure.support_subset_of_isClosed (hclosed.preimage Λ.L.continuous)
    (ae_of_ae_map Λ.L.continuous.measurable.aemeasurable h) hp

end YMMassGap.ContinuumBridge
