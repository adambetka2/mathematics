module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactly supported wave packets for continuous unitary translation orbits. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology
namespace YMMassGap.ContinuumBridge

local notation "E" => EuclideanSpace ℝ (Fin 4)

private theorem envelope :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∫ y, g y ^ 2) = 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨fun y => √(b.normed volume y), b.continuous_normed.sqrt,
    b.hasCompactSupport_normed.comp_left Real.sqrt_zero, ?_⟩
  simp_rw [Real.sq_sqrt (b.nonneg_normed _)]
  exact b.integral_normed

private theorem overlap (g : E → ℝ) (hc : Continuous g) (hs : HasCompactSupport g)
    (hg : (∫ y, g y ^ 2) = 1) (t : E) :
    Tendsto (fun n : ℕ => ∫ y, g y * g (y + ((n : ℝ) + 1)⁻¹ • t)) atTop (𝓝 1) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  suffices h : Tendsto (fun n : ℕ => ∫ y, g y * g (y + ((n : ℝ) + 1)⁻¹ • t)) atTop
      (𝓝 (∫ y, g y ^ 2)) by rwa [hg] at h
  refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖ * M)
    (fun n => (hc.mul (hc.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    ((hc.integrable_of_hasCompactSupport hs).norm.mul_const M) ?_ ?_
  · intro n
    exact Eventually.of_forall fun y => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  · refine Eventually.of_forall fun y => ?_
    have ht : Tendsto (fun n : ℕ => y + ((n : ℝ) + 1)⁻¹ • t) atTop (𝓝 y) := by
      simpa [one_div] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const t).const_add y
    simpa [sq] using (hc.continuousAt.tendsto.comp ht).const_mul (g y)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- At scale n + 1 the small translation of the envelope vanishes, while
the unitary orbit undergoes the full translation t. -/
theorem exists_packets (U : E → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a+b) x = U a (U b x))
    (x : H) (hc : Continuous (fun t => U t x)) (hx : ‖x‖ = 1) :
    ∃ f : ℕ → Lp (α := E) H 2, (∀ n, ‖f n‖ = 1) ∧ ∀ t : E,
      Tendsto (fun n => ∫ y, inner ℂ (f n y) (f n (y + ((n : ℝ)+1)⁻¹ • t)))
        atTop (𝓝 (inner ℂ x (U t x))) := by
  obtain ⟨g, hg, hs, h1⟩ := envelope
  let F (n : ℕ) (y : E) := (g y : ℂ) • U (((n : ℝ) + 1) • y) x
  have sqF (n y) : ‖F n y‖ ^ 2 = g y ^ 2 := by
    simp [F, norm_smul, hx, Real.norm_eq_abs]
  have mem (n : ℕ) : MemLp (F n) 2 := by
    have hcF : Continuous (F n) := hg.ofReal.smul
      (hc.comp (show Continuous (fun y : E => ((n : ℝ) + 1) • y) by fun_prop))
    rw [memLp_two_iff_integrable_sq_norm hcF.aestronglyMeasurable]
    simp_rw [sqF]
    exact Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  let f (n : ℕ) := (mem n).toLp (F n)
  have he (n : ℕ) : ⇑(f n) =ᵐ[volume] F n := (mem n).coeFn_toLp
  refine ⟨f, ?_, ?_⟩
  · intro n
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    have eq : ‖f n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← h1]
      refine integral_congr_ae ((he n).mono fun y hy => ?_)
      simp only [hy, real_inner_self_eq_norm_sq, sqF]
    nlinarith [norm_nonneg (f n)]
  intro t
  have lim := (overlap g hg hs h1 t).smul_const (inner ℂ x (U t x))
  rw [one_smul] at lim
  refine lim.congr fun n => ?_
  rw [← integral_smul_const]
  refine integral_congr_ae ?_
  have shift := measurePreserving_add_right volume (((n : ℝ) + 1)⁻¹ • t)
  filter_upwards [he n, shift.quasiMeasurePreserving.ae_eq_comp (he n)] with y hy hy'
  simp only [Function.comp_apply] at hy'
  simp only [hy, hy', F, smul_add, smul_inv_smul₀ (by positivity : (n : ℝ) + 1 ≠ 0),
    add, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, mul_smul,
    Complex.real_smul, Complex.conj_ofReal]
  exact mul_left_comm _ _ _

end YMMassGap.ContinuumBridge
