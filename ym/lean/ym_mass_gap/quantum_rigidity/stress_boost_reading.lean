module

public import ym_mass_gap.quantum_rigidity.stress_boost
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Equations (1) and (3) of stress-boost-bound.md. The positive-time
measure ν includes exp(-tE) but does not yet include the spatial difference.
The earlier reading uses the same ν with an extra exp(E). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real YMMassGap.StressBoost
open scoped Topology InnerProductSpace
namespace YMMassGap.StressReading

theorem limit {ι : Type*} {l : Filter ι} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (F G : ∀ i, H i) {d c : ℝ} (iso : ∀ᶠ i in l, ‖G i‖ = ‖F i‖)
    (hd : Tendsto (fun i => ‖F i‖ ^ 2) l (𝓝 d))
    (hc : Tendsto (fun i => RCLike.re ⟪F i,G i⟫_ℂ) l (𝓝 c)) :
    Tendsto (fun i => ‖G i - F i‖ ^ 2) l (𝓝 (2*(d-c))) := by
  refine (tendsto_const_nhds.mul (hd.sub hc)).congr' ?_
  filter_upwards [iso] with i hi
  simp only [norm_sub_rev (G i), norm_sub_sq (𝕜 := ℂ), hi]
  ring

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

def tilt (x : X → ℝ) := ν.withDensity (fun q => ENNReal.ofReal (gap (x q)))

def reading (x u f : X → ℝ) :=
  2 * (∫ q, cos (u q) * f q ∂ν) - (∫ q, cos (u q + x q) * f q ∂ν) -
    (∫ q, cos (u q - x q) * f q ∂ν)

theorem weighted (x u f : X → ℝ) (mx : Measurable x) (mu : Measurable u)
    (hf : Integrable f ν) :
    reading ν x u f = ∫ q, cos (u q) * f q ∂tilt ν x := by
  have I (a : X → ℝ) (ma : Measurable a) :
      Integrable (fun q => cos (a q) * f q) ν :=
    hf.bdd_mul (c := 1) ma.cos.aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have mg : Measurable (fun q => ENNReal.ofReal (gap (x q))) := by
    unfold gap
    fun_prop
  unfold reading tilt
  rw [integral_withDensity_eq_integral_toReal_smul mg
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul,
    ← integral_sub ((I u mu).const_mul 2) (I (fun q => u q + x q) (mu.add mx)),
    ← integral_sub (f := fun q => 2 * (cos (u q) * f q) - cos (u q + x q) * f q)
      (((I u mu).const_mul 2).sub (I (fun q => u q + x q) (mu.add mx))) (I (fun q => u q - x q) (mu.sub mx))]
  apply integral_congr_ae
  filter_upwards with q
  rw [ENNReal.toReal_ofReal (gap_bound (x q)).1]
  simp only [
    smul_eq_mul, gap, cos_add, cos_sub]
  ring

theorem unshifted (x f : X → ℝ) (mx : Measurable x) (hf : Integrable f ν) :
    reading ν x (fun _ => 0) f = ∫ q, f q ∂tilt ν x := by
  rw [weighted ν x _ f mx measurable_const hf]
  simp

theorem finite [IsFiniteMeasure ν] (x : X → ℝ) : IsFiniteMeasure (tilt ν x) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal 4 ∂ν := by
      apply lintegral_mono
      intro q
      apply ENNReal.ofReal_le_ofReal
      unfold gap
      linarith [neg_one_le_cos (x q)]
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)

theorem moments [IsFiniteMeasure ν] (x y E : X → ℝ) (h : ℝ)
    (mx : Measurable x) (my : Measurable y) (ie : Integrable (fun q => exp (E q)) ν)
    :
    reading ν x (fun _ => 0) (fun _ => 1) = (tilt ν x).real Set.univ ∧
    reading ν x (fun _ => 0) (fun q => exp (E q)) = (∫ q, exp (E q) ∂tilt ν x) ∧
    2 * (reading ν x (fun _ => 0) (fun _ => 1) -
      reading ν x (fun q => h*y q) (fun _ => 1)) = ∫ q, gap (h*y q) ∂tilt ν x := by
  let := finite ν x
  rw [unshifted ν _ _ mx (integrable_const _), unshifted ν _ _ mx ie,
    weighted ν x (fun q => h*y q) _ mx (measurable_const.mul my) (integrable_const _)]
  refine ⟨by simp, rfl, ?_⟩
  have ic : Integrable (fun q => cos (h*y q) * 1) (tilt ν x) :=
    (integrable_const (1 : ℝ)).bdd_mul (c := 1)
      (measurable_const.mul my).cos.aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  rw [← integral_sub (integrable_const _) ic, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  unfold gap
  ring

/-- Transport phase data from the weighted measure to the three observable readings. -/
theorem observable [IsFiniteMeasure ν] (x y E : X → ℝ) (t h : ℝ)
    (mx : Measurable x) (my : Measurable y) (ie : Integrable (fun q => exp (E q)) ν)
    (data : Phase t h ((tilt ν x).real Set.univ) (∫ q, exp (E q) ∂tilt ν x)
      (∫ q, gap (h*y q) ∂tilt ν x)) :
    Phase t h (reading ν x (fun _ => 0) (fun _ => 1))
      (reading ν x (fun _ => 0) (fun q => exp (E q)))
      (2 * (reading ν x (fun _ => 0) (fun _ => 1) -
        reading ν x (fun q => h*y q) (fun _ => 1))) := by
  obtain ⟨a,b,c⟩ := moments ν x y E h mx my ie
  rwa [c,a,b]

end YMMassGap.StressReading
