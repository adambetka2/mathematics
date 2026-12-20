module

public import ym_mass_gap.continuum_bridge.levy
public import ym_mass_gap.continuum_bridge.packets
public import ym_mass_gap.continuum_bridge.plancherel
public import ym_mass_gap.continuum_target.sector

/-! Joint spectral measures for strongly continuous unitary translations.
Approximate each matrix coefficient by autocorrelations of wave packets.
Plancherel and Lévy give a representing measure without a spectral axiom. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem unit_law (U : E4 → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a+b) x = U a (U b x))
    (x : H) (hc : Continuous (fun t => U t x)) (hx : ‖x‖ = 1) :
    ∃ ν : ProbabilityMeasure E4, ∀ t, charFun (ν : Measure E4) t = inner ℂ x (U t x) := by
  obtain ⟨f,hn,ht⟩ := exists_packets U add x hc hx
  choose μ hμ using fun n => law_of_packet (f n) (hn n)
  let ν : ℕ → ProbabilityMeasure E4 := fun n =>
    ⟨(μ n : Measure E4).map (((n : ℝ) + 1)⁻¹ • ·), inferInstance⟩
  apply limit_law ν (continuous_const.inner hc).continuousAt
  intro t
  refine (ht t).congr fun n => ?_
  exact ((charFun_map_smul (μ := (μ n : Measure E4)) ((n : ℝ) + 1)⁻¹ t).trans
    (hμ n _)).symm

/-- The diagonal law has the project's Minkowski sign convention. -/
theorem joint_law (U : X → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a+b) x = U a (U b x))
    (hc : ∀ x, Continuous (fun a => U a x)) (x : H) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ a, inner ℂ x (U a x) =
      ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂μ := by
  by_cases hx : x = 0
  · exact ⟨0, inferInstance, by simp [hx]⟩
  let V := fun t : E4 => U t.ofLp
  let y := (‖x‖ : ℂ)⁻¹ • x
  have hc' : Continuous (fun t => V t y) := (hc y).comp (PiLp.continuous_ofLp _ _)
  obtain ⟨ν,hν⟩ := unit_law V (fun _ _ => add _ _) y hc' (norm_smul_inv_norm hx)
  let P (p : E4) : X := fun i => sign i * p i
  have hp : Continuous P := by unfold P; fun_prop
  let μ := (ν : Measure E4).map P
  have law (a : X) : inner ℂ y (U a y) =
      ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂μ := by
    refine (hν (WithLp.toLp 2 a)).symm.trans ?_
    rw [charFun_apply, integral_map hp.measurable.aemeasurable
      (show Continuous (fun p => Complex.exp (Complex.I * (mink p a : ℂ))) by
        unfold mink; fun_prop).aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp only
    rw [mul_comm Complex.I]
    congr 3
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P, Real.inner_apply, sign]
    split <;> ring
  refine ⟨ENNReal.ofReal (‖x‖ ^ 2) • μ, ⟨?_⟩, fun a => ?_⟩
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), ← law, Complex.real_smul,
    Complex.ofReal_pow]
  have he : x = (‖x‖ : ℂ) • y := (smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)) x).symm
  conv_lhs => rw [he, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

end YMMassGap.ContinuumBridge
