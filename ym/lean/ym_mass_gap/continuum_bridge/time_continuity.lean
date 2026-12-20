module

public import ym_mass_gap.axis_continuum.boost
import ym_mass_gap.continuum_target.foundations

/-! A boost of a time translation followed by a compensating time translation
gives a spatial translation along any chosen axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Gromov.Physics YMMassGap.ContinuumTarget YMMassGap.AxisContinuum

namespace YMMassGap.ContinuumBridge

private lemma axis_split (k : Index) (hk : k ≠ 0) (z : ℝ) :
    z • (eVec k : X) =
      (ContinuumTarget.boost k hk 1).L (time (z / Real.sinh 1)) +
        time (-Real.cosh 1 * (z / Real.sinh 1)) := by
  have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  ext i
  change _ = boostFun k 1 _ i + _
  by_cases hi : i = 0
  · subst i
    simp [boostFun, time, eVec, hk, Ne.symm hk]
  by_cases he : i = k
  · subst i
    simp [boostFun, time, eVec, hk, mul_div_cancel₀ _ hs]
  simp [boostFun, time, eVec, hi, he]

/-- Covariance transports strong continuity along the time axis to all
spacetime translations. No continuity of the boosts is needed. -/
theorem continuous_of_time {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : X → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a + b) x = U a (U b x))
    (cov : ∃ V : Lorentz → H ≃ₗᵢ[ℂ] H, ∀ Λ a x, V Λ (U a x) = U (Λ.L a) (V Λ x))
    (cont : ∀ x, Continuous (fun t => U (time t) x)) (x : H) :
    Continuous (fun a => U a x) := by
  obtain ⟨V, hV⟩ := cov
  let good (f : X → X) := ∀ y, Continuous (fun a => U (f a) y)
  have plus {f g : X → X} (hf : good f) (hg : good g) : good (fun a => f a + g a) := by
    intro y
    have joint := continuous_prod_of_continuous_lipschitzWith'
      (fun p : X × H => U (f p.1) p.2) 1 (fun a => (U (f a)).isometry.lipschitzWith) hf
    simp_rw [add]
    exact joint.comp (continuous_id.prodMk (hg y))
  have axis (k : Index) : good (fun a => a k • eVec k) := by
    by_cases hk : k = 0
    · subst k
      exact fun y => (cont y).comp (continuous_apply 0)
    simp_rw [axis_split k hk]
    apply plus
    · intro y
      let Λ := ContinuumTarget.boost k hk 1
      obtain ⟨v, rfl⟩ := (V Λ).surjective y
      change Continuous (fun a : X => U (Λ.L (time (a k / Real.sinh 1))) (V Λ v))
      simp_rw [← hV Λ]
      exact (V Λ).continuous.comp ((cont v).comp ((continuous_apply k).div_const _))
    exact fun y => (cont y).comp (continuous_const.mul ((continuous_apply k).div_const _))
  have expand (a : X) : a = ∑ k : Index, a k • eVec k := by
    ext i
    simp [Finset.sum_apply, eVec, Pi.single_apply]
  conv => arg 1; ext a; rw [expand a, Fin.sum_univ_four]
  exact plus (plus (plus (axis 0) (axis 1)) (axis 2)) (axis 3) x

/-- Conversely, continuity of the Lorentz action alone supplies continuous
time evolution. Opposite boosts of two fixed spatial displacements cancel
their spatial parts and add their time components. -/
theorem time_continuous_of_lorentz {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : X → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a + b) x = U a (U b x))
    (V : Lorentz → H ≃ₗᵢ[ℂ] H) (cov : ∀ Λ a x, V Λ (U a x) = U (Λ.L a) (V Λ x))
    (hc : ∀ x, Continuous (fun Λ => V Λ x)) (x : H) :
    Continuous (fun t => U (time t) x) := by
  have inv (y : H) : Continuous (fun Λ => (V Λ).symm y) := by
    refine continuous_iff_continuousAt.mpr fun Λ => tendsto_iff_dist_tendsto_zero.mpr ?_
    have eq (M : Lorentz) : dist ((V M).symm y) ((V Λ).symm y) =
        dist y (V M ((V Λ).symm y)) := by
      rw [← (V M).isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply]
    simp_rw [eq]
    simpa using ((continuous_const (y := y)).dist (hc ((V Λ).symm y))).tendsto Λ
  have orbit (a : X) (y : H) : Continuous (fun Λ : Lorentz => U (Λ.L a) y) := by
    have joint := continuous_prod_of_continuous_lipschitzWith'
      (fun p : Lorentz × H => V p.1 p.2) 1 (fun Λ => (V Λ).isometry.lipschitzWith) hc
    simpa only [Function.comp_def, id_eq, cov, LinearIsometryEquiv.apply_symm_apply] using
      joint.comp (continuous_id.prodMk ((U a).continuous.comp (inv y)))
  have split (t : ℝ) : time t = (AxisContinuum.boost (t / 2)).L (space 1) +
      (AxisContinuum.boost (-(t / 2))).L (space (-1)) := by
    change time t = tilt (t / 2) (space 1) + tilt (-(t / 2)) (space (-1))
    ext i
    fin_cases i <;> norm_num [tilt, time, space, gamma, eVec, Pi.single_apply]
  have joint := continuous_prod_of_continuous_lipschitzWith'
    (fun p : Lorentz × H => U (p.1.L (space 1)) p.2) 1
    (fun Λ => (U (Λ.L (space 1))).isometry.lipschitzWith) (orbit (space 1))
  have half := (continuous_id (X := ℝ)).div_const 2
  simp_rw [split, add]
  exact joint.comp ((continuous_boost.comp half).prodMk
    ((orbit (space (-1)) x).comp (continuous_boost.comp half.neg)))

end YMMassGap.ContinuumBridge
