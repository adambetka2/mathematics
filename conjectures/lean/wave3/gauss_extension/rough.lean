module
public import wave3.gauss_extension.proof
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Field E} {R : ℝ} {Ω : Set X}

/-- Local L², weaker than critical H¹ for the connection in dimension four. -/
def LocallySquare (A : Field E) : Prop :=
  ∀ K : Set X, IsCompact K → MemLp A 2 (volume.restrict K)

private lemma compact_square {Y : Type} [NormedAddCommGroup Y] (A : X → Y) (ha : Continuous A) :
    ∀ K : Set X, IsCompact K → MemLp A 2 (volume.restrict K) := by
  intro K hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := A) ha.continuousOn
  apply MemLp.of_bound ha.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx

lemma continuous_square (ha : Continuous A) : LocallySquare A := compact_square A ha

omit [InnerProductSpace ℝ E] in
private lemma aux {Y : Type} [NormedAddCommGroup Y] {μ : Measure X}
    (a : X → Y) (F : X × Y → E) (C : ℝ) (ha : MemLp a 2 μ) (hc : Continuous F)
    (h : ∀ x, ‖F (x,a x)‖ ≤ C * ‖a x‖) : MemLp (fun x => F (x,a x)) 2 μ := by
  have he : AEStronglyMeasurable (fun x => F (x,a x)) μ :=
    hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha.aestronglyMeasurable)
  exact ha.of_le_mul (c := C) he (Eventually.of_forall h)

set_option maxHeartbeats 300000 in
lemma radial_rough (hR : 0 < R) (ha : LocallySquare A)
    (φ : X → E) (hφ : Test φ) : MemLp (radial R A φ) 2 (volume.restrict Ω) := by
  let K := tsupport φ
  have hm := ha K hφ.2.isCompact
  let B (x : X) := (weight R x)⁻¹ • A x x (φ x)
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hB (x) : ‖B x‖ ≤ C * ‖A x‖ := by
    have hh : ‖x‖ ≤ weight R x :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith [sq_nonneg R])
    unfold B; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos hR x)),
      inv_mul_le_iff₀ (weight_pos hR x)]
    calc
      _ ≤ ‖A x x‖ * ‖φ x‖ := (A x x).le_opNorm _
      _ ≤ (‖A x‖ * weight R x) * C := mul_le_mul
        (((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg (A x))))
        (hC x) (norm_nonneg (φ x)) (mul_nonneg (norm_nonneg (A x)) (weight_pos hR x).le)
      _ = _ := by ring
  have hb : MemLp B 2 (volume.restrict K) := by
    let F (p : X × (X →L[ℝ] E →L[ℝ] E)) := (weight R p.1)⁻¹ • p.2 p.1 (φ p.1)
    have hc : Continuous F :=
      (((weight_cont R).inv₀ (fun x => (weight_pos hR x).ne')).comp continuous_fst).smul
        ((continuous_snd.clm_apply continuous_fst).clm_apply (hφ.1.continuous.comp continuous_fst))
    exact aux A F C hm hc hB
  have he : K.indicator B = B := by
    funext x
    by_cases h : x ∈ K
    · exact indicator_of_mem h _
    have hz : φ x = 0 := by
      by_contra hn
      exact h (subset_closure (Function.mem_support.mpr hn))
    rw [indicator_of_notMem h]
    simp [B,hz]
  have hi := (memLp_indicator_iff_restrict hφ.2.isCompact.measurableSet.nullMeasurableSet).mpr hb
  rw [he] at hi
  have eq : radial R A φ = radial R (0 : Field E) φ + B := by
    funext x
    simp [radial,B,smul_add]
  rw [eq]
  exact ((radial_mem hR continuous_zero volume φ hφ).add hi).mono_measure Measure.restrict_le_self
end Wave3.Gauss
