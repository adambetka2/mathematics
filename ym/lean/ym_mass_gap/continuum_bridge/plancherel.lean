module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Spectral probability law of a unit vector in the translation representation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory FourierTransform Filter
open scoped ENNReal Real SchwartzMap

namespace YMMassGap.ContinuumBridge

abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Right translation becomes multiplication by the positive Fourier character.
The multiplier is in L∞, so the Schwartz identity extends by continuity. -/
private theorem fourier_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (f : Lp (α := E) H 2) (t : E) :
    (𝓕 (Lp.compMeasurePreserving _ (measurePreserving_add_right volume t) f) :
      Lp (α := E) H 2) =ᵐ[volume] fun ξ => (𝐞 (inner ℝ t ξ) : ℂ) • (𝓕 f : Lp (α := E) H 2) ξ := by
  let phase := fun ξ => (𝐞 (inner ℝ t ξ) : ℂ)
  have hc : Continuous phase := by
    unfold phase
    simp_rw [Real.fourierChar_apply]
    fun_prop
  have hp : MemLp phase ∞ volume := memLp_top_of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => by simp [phase])
  let m := hp.toLp phase
  let M : Lp (α := E) H 2 →ₗ[ℂ] Lp (α := E) H 2 :=
    { toFun := fun g => m • g
      map_add' := Lp.add_smul m
      map_smul' := fun c g => (Lp.smul_comm c m g).symm }
  have hm : Continuous M := (M.mkContinuous ‖m‖ (fun g => Lp.norm_smul_le m g)).continuous
  have hm' (g : Lp (α := E) H 2) : M g =ᵐ[volume] fun ξ => phase ξ • g ξ := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m g, hp.coeFn_toLp] with ξ h₁ h₂
    exact h₁.trans (congrArg (· • g ξ) h₂)
  have ht := measurePreserving_add_right volume t
  let T := Lp.compMeasurePreserving (E := H) (p := 2) _ ht
  have eq : 𝓕 (T f) = M (𝓕 f) := by
    apply DenseRange.induction_on (p := fun g => 𝓕 (T g) = M (𝓕 g))
      (SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure E)) (F := H) ENNReal.ofNat_ne_top) f
    · exact isClosed_eq (continuous_fourier.comp (Lp.isometry_compMeasurePreserving ht).continuous)
        (hm.comp continuous_fourier)
    intro g
    let h := g.compSubConstCLM ℂ (-t)
    have hh : ⇑h = g ∘ (fun y => y + t) := by
      funext y
      simp [h]
    have trans : T (g.toLp 2) = h.toLp 2 := by
      apply Lp.ext
      have a := Lp.coeFn_compMeasurePreserving (g.toLp 2) ht
      have b := ht.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp (p := 2) (by norm_num))
      have c := h.coeFn_toLp (p := 2) (by norm_num)
      rw [hh] at c
      exact (a.trans b).trans c.symm
    rw [SchwartzMap.toLpCLM_apply, trans, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have a := (𝓕 h : 𝓢(E, H)).coeFn_toLp (p := 2) (by norm_num)
    have b := hm' ((𝓕 g : 𝓢(E, H)).toLp 2)
    refine a.trans (EventuallyEq.trans ?_ b.symm)
    filter_upwards [(𝓕 g : 𝓢(E, H)).coeFn_toLp (p := 2) (by norm_num)] with ξ hξ
    rw [hξ, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hh]
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E) g t) ξ
  rw [show Lp.compMeasurePreserving _ ht f = T f from rfl, eq]
  exact hm' _

/-- The probability law of a unit packet is the pushforward of its Fourier
energy density by `ξ ↦ 2πξ`. The scale converts cycles into angular frequency. -/
theorem law_of_packet (f : Lp (α := E4) H 2) (hf : ‖f‖ = 1) :
    ∃ μ : ProbabilityMeasure E4, ∀ t : E4, charFun (μ : Measure E4) t =
      ∫ y, inner ℂ (f y) (f (y + t)) := by
  let g : Lp (α := E4) H 2 := 𝓕 f
  let w := fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2)
  have hw : AEMeasurable w volume := ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hn : (∫ ξ, ‖g ξ‖ ^ 2) = 1 := by
    have h := L2.inner_def (𝕜 := ℂ) g g
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      integral_complex_ofReal, Complex.ofReal_inj] at h
    exact h.symm.trans (by simp [g, hf])
  have : IsProbabilityMeasure (volume.withDensity w) := by
    rw [isProbabilityMeasure_iff_real, measureReal_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae (f := fun ξ => ‖g ξ‖ ^ 2)
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const 2).aestronglyMeasurable).symm.trans hn
  let scale := fun ξ : E4 => (2 * π) • ξ
  refine ⟨⟨(volume.withDensity w).map scale, inferInstance⟩, fun t => ?_⟩
  have ht := measurePreserving_add_right volume t
  let Tf := Lp.compMeasurePreserving _ ht f
  have shift : inner ℂ f Tf = ∫ y, inner ℂ (f y) (f (y + t)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f ht] with y hy
    exact congrArg (inner ℂ (f y)) hy
  change charFun ((volume.withDensity w).map scale) t = _
  rw [← shift, ← Lp.inner_fourier_eq, L2.inner_def, charFun_apply,
    integral_map (show Continuous scale by unfold scale; fun_prop).measurable.aemeasurable
      (show Continuous (fun ξ => Complex.exp ((inner ℝ ξ t : ℂ) * Complex.I)) by
        fun_prop).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [fourier_shift f t] with ξ hξ
  dsimp only [scale, w, g, Tf]
  rw [hξ, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Real.fourierChar_apply, real_inner_smul_left, real_inner_comm t ξ,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]

end YMMassGap.ContinuumBridge
