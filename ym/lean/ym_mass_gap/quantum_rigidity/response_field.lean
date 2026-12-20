module

public import ym_mass_gap.quantum_rigidity.stress_response
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Measurable optimization of conditional stress probes

Equation (2) in ym/notes/wightman/stress-response.md. In a conditional
Hilbert-space representation of the mark and score components, coefficients
need only be measurable. Only the resulting trial must be square integrable.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate
namespace YMMassGap.ResponseField
open StressResponse
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι]

private theorem cross {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℂ = ∫ x, ⟪f x,g x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem energy {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
    cross, RCLike.ofReal_eq_complex_ofReal, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

def ratio (μ : Measure X) (A W : X → E) :=
  2 * ‖∫ x, ⟪W x,A x⟫_ℂ ∂μ‖^2 / (∫ x, ‖W x‖^2 ∂μ)

def field (Z : X → ι → E) (v : X → ι → ℂ) (x : X) := trial (Z x) (v x)

def opt (Z : X → ι → E) (A : X → E) (x : X) := PackingGram.projected (A x) (Z x)

theorem upper {Z : X → ι → E} {A : X → E} {v : X → ι → ℂ}
    (hw : MemLp (field Z v) 2 μ) (ho : MemLp (opt Z A) 2 μ) :
    ratio μ A (field Z v) ≤ 2 * ∫ x, ‖opt Z A x‖^2 ∂μ := by
  have e (x : X) : ⟪field Z v x,A x⟫_ℂ = ⟪field Z v x,opt Z A x⟫_ℂ :=
    project_pair (Z x) (A x) (field Z v x)
      ((Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨v x,rfl⟩)
  unfold ratio
  simp_rw [e]
  rw [← cross hw ho, ← energy hw, ← energy ho]
  by_cases h : hw.toLp _ = 0
  · simp [h]
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)]
  have l := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (hw.toLp _) (ho.toLp _)) 2
  rw [mul_pow] at l
  linarith

theorem attained (μ : Measure X) (Z : X → ι → E) (A : X → E) :
    ratio μ A (opt Z A) = 2 * ∫ x, ‖opt Z A x‖^2 ∂μ := by
  have e (x : X) : ⟪opt Z A x,A x⟫_ℂ = (‖opt Z A x‖^2 : ℝ) := self (Z x) (A x)
  unfold ratio
  simp_rw [e]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_cases h : (∫ x, ‖opt Z A x‖^2 ∂μ) = 0
  · simp [h]
  field_simp

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Z : X → ι → E} {A : X → E}

theorem maximum (hz : ∀ i, Measurable (fun x => Z x i))
    (ha : Measurable A) (hi : MemLp A 2 μ) (H : X → Matrix ι ι ℂ)
    (hm : ∀ i j, Measurable (fun x => H x i j))
    (inv : ∀ x, gram (Z x) * H x * gram (Z x) = gram (Z x)) :
    IsGreatest {r | ∃ v : X → ι → ℂ, Measurable v ∧ MemLp (field Z v) 2 μ ∧
      ratio μ A (field Z v) = r}
      (2 * ∫ x, (pair (response (Z x) (A x)) (H x *ᵥ response (Z x) (A x))).re ∂μ) := by
  let v (x : X) := H x *ᵥ response (Z x) (A x)
  have mv : Measurable v := by
    apply Measurable.of_eval
    intro i
    unfold v mulVec dotProduct response
    exact Finset.measurable_fun_sum _ fun j _ => (hm i j).mul ((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp ((hz j).prodMk ha))
  have e : field Z v = opt Z A := funext fun x => optimizer (Z x) (A x) (H x) (inv x)
  have mo : Measurable (opt Z A) := by
    rw [← e]
    unfold field trial
    exact Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp mv).smul (hz i)
  have hp (x : X) : ‖opt Z A x‖ ≤ ‖A x‖ := by
    let : FiniteDimensional ℂ (PackingGram.patch (Z x)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range (Z x))
    exact (PackingGram.patch (Z x)).norm_starProjection_apply_le (A x)
  have ho : MemLp (opt Z A) 2 μ := hi.mono mo.aestronglyMeasurable
    (Eventually.of_forall hp)
  simp_rw [fun x => quadratic (Z x) (A x) (H x) (inv x), Complex.ofReal_re]
  refine ⟨⟨v,mv,e.symm ▸ ho,by rw [e]; exact attained μ Z A⟩, ?_⟩
  rintro _ ⟨w,_,hw,rfl⟩
  exact upper hw ho

end YMMassGap.ResponseField
