import YangMills.Wightman
import MassGap.Final

noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.WilsonInterface
open YangMills MeasureTheory Filter Set
open YMMassGap.ContinuumTarget
open scoped Topology InnerProductSpace

variable {H : HilbertSpace} {L : FieldLabels}

def strip (m : ℝ) : Set Spacetime := time ⁻¹' Ioo 0 m

def band (m : ℝ) (k : ℕ) : Set Spacetime :=
  time ⁻¹' Icc ((k+1 : ℝ)⁻¹) (m - (k+1 : ℝ)⁻¹)

theorem cover (m : ℝ) : strip m = ⋃ k, band m k := by
  ext x
  simp only [strip, band, mem_preimage, mem_Ioo, mem_iUnion, mem_Icc]
  constructor
  · intro ⟨hl,hu⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min hl (sub_pos.mpr hu))
    rw [one_div] at hk
    exact ⟨k, (lt_min_iff.mp hk).1.le, by linarith [(lt_min_iff.mp hk).2]⟩
  · rintro ⟨k,hl,hu⟩
    have h : 0 < (k+1 : ℝ)⁻¹ := by positivity
    exact ⟨lt_of_lt_of_le h hl, by linarith⟩

theorem kills (P : EnergyMomentumMeasure H) {S : Set Spacetime} (hS : MeasurableSet S)
    (u : H.carrier) (h : P.diagonal u S = 0) : P.projection S u = 0 := by
  have he : (P.projection S).comp (P.projection S) = P.projection S := by
    rw [P.intersection hS hS, inter_self]
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [← ContinuousLinearMap.adjoint_inner_right, P.selfAdjoint hS,
    ← ContinuousLinearMap.comp_apply, he, ← P.diagonalIdentity hS, measureReal_def, h]
  simp

theorem zero_on_total (P : EnergyMomentumMeasure H) {S : Set Spacetime} (hS : MeasurableSet S)
    {A : Set H.carrier} (ha : Dense (Submodule.span ℂ A : Set H.carrier)) :
    P.projection S = 0 ↔ ∀ u ∈ A, P.diagonal u S = 0 := by
  constructor
  · intro he u _
    have hd := P.diagonalIdentity hS u
    rw [he] at hd
    change ↑((P.diagonal u).real S) = inner ℂ u (0 : H.carrier) at hd
    rw [inner_zero_right, Complex.ofReal_eq_zero] at hd
    exact (measureReal_eq_zero_iff (by finiteness)).mp hd
  intro h
  have hsub : Submodule.span ℂ A ≤ LinearMap.ker (P.projection S).toLinearMap :=
    Submodule.span_le.mpr fun u hu => kills P hS u (h u hu)
  exact ContinuousLinearMap.ext fun x => closure_minimal
    (s := (Submodule.span ℂ A : Set H.carrier)) (fun _ hx => hsub hx)
    (P.projection S).isClosed_ker (ha x)

theorem projection_zero (T : WightmanTheory H L) (hT : T.W1) (m : ℝ)
    (h : ∀ w k, T.energyMomentum.diagonal (T.fields.vector w).1 (band m k) = 0) :
    T.energyMomentum.projection (strip m) = 0 := by
  have ht : Continuous time := by unfold time; fun_prop
  have hs : MeasurableSet (strip m) := measurableSet_Ioo.preimage ht.measurable
  have hd := hT.domain.denseDomain
  rw [hT.domain.cyclicVacuum] at hd
  apply (zero_on_total _ hs hd).mpr
  rintro _ ⟨w,rfl⟩
  rw [cover]
  exact measure_iUnion_null (h w)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : Sector K) (T : WightmanTheory H L)

theorem energy_law (ht : T.W0) {x : K} {y : H.carrier}
    (he : ∀ t : ℝ, inner ℂ x (S.U (YMMassGap.AxisContinuum.time t) x) =
      inner ℂ y (T.translations.operator (EuclideanSpace.single timeAxis t) y)) :
    (S.law x).map (fun p => p 0) = (T.energyMomentum.diagonal y).map time := by
  have := S.finite x
  apply Measure.ext_of_charFun
  funext t
  have ht' : Continuous time := by unfold time; fun_prop
  have hl : Continuous (fun p : X => p 0) := continuous_apply 0
  have hc : Continuous (fun r : ℝ => Complex.exp (t * r * Complex.I)) := by fun_prop
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hl.aemeasurable hc.aestronglyMeasurable,
    integral_map ht'.aemeasurable hc.aestronglyMeasurable]
  have hh := he t
  rw [S.fourier, ← ht.spectralRepresentation, charFun_apply] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    rw [YMMassGap.AxisContinuum.mink_time, mul_comm Complex.I, mul_comm (p 0),
      Complex.ofReal_mul]
  · apply integral_congr_ae
    filter_upwards with p
    rw [EuclideanSpace.inner_single_right, conj_trivial, Complex.ofReal_mul]
    rfl

theorem openGap_iff_projection (ht : T.W0) {ι : Type*} (x : ι → K) (y : ι → H.carrier)
    (hx : Dense (Submodule.span ℂ (range x) : Set K))
    (hy : Dense (Submodule.span ℂ (range y) : Set H.carrier))
    (he : ∀ i t, inner ℂ (x i) (S.U (YMMassGap.AxisContinuum.time t) (x i)) =
      inner ℂ (y i) (T.translations.operator (EuclideanSpace.single timeAxis t) (y i)))
    (m : ℝ) :
    S.OpenGap m ↔ 0 < m ∧ T.energyMomentum.projection (strip m) = 0 := by
  have hr : Continuous time := by unfold time; fun_prop
  have hl : Continuous (fun p : X => p 0) := continuous_apply 0
  have hb (i : ι) :
      S.law (x i) {p | 0 < p 0 ∧ p 0 < m} = T.energyMomentum.diagonal (y i) (strip m) := by
    have e := congrArg (fun μ : Measure ℝ => μ (Ioo 0 m)) (energy_law S T ht (he i))
    rw [Measure.map_apply hl.measurable measurableSet_Ioo,
      Measure.map_apply hr.measurable measurableSet_Ioo] at e
    exact e
  rw [zero_on_total _ (show MeasurableSet (strip m) from
    measurableSet_Ioo.preimage hr.measurable) hy]
  constructor
  · intro hg
    refine ⟨hg.1,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hb i).symm.trans (hg.2 (x i))
  · rintro ⟨hm,hz⟩
    refine (S.openGap_iff_bands hx).mpr ⟨hm,?_⟩
    rintro _ ⟨i,rfl⟩ k
    refine measure_mono_null ?_ ((hb i).trans (hz _ ⟨i,rfl⟩))
    rw [energyBand_cover]
    exact subset_iUnion (energyBand m) k

theorem atMass_iff_projection {g : Gauge} {R : Reference g} (Q : Theory R)
    (ht : T.W0) {ι : Type*} (x : ι → Q.H) (y : ι → H.carrier)
    (hx : Dense (Submodule.span ℂ (range x) : Set Q.H))
    (hy : Dense (Submodule.span ℂ (range y) : Set H.carrier))
    (he : ∀ i t, inner ℂ (x i) (Q.sector.U (YMMassGap.AxisContinuum.time t) (x i)) =
      inner ℂ (y i) (T.translations.operator (EuclideanSpace.single timeAxis t) (y i)))
    (m : ℝ) :
    YMMassGap.Final.AtMass Q m ↔ 0 < m ∧
      IsLUB {d : ℝ | 0 < d ∧ T.energyMomentum.projection (strip d) = 0} m := by
  rw [YMMassGap.Final.sharp_iff, show {d | Q.sector.OpenGap d} =
      {d : ℝ | 0 < d ∧ T.energyMomentum.projection (strip d) = 0} from
    Set.ext (fun d => openGap_iff_projection Q.sector T ht x y hx hy he d)]

end Gromov.Quantum.WilsonInterface

#print axioms Gromov.Quantum.WilsonInterface.projection_zero
#print axioms Gromov.Quantum.WilsonInterface.energy_law
#print axioms Gromov.Quantum.WilsonInterface.openGap_iff_projection
#print axioms Gromov.Quantum.WilsonInterface.atMass_iff_projection
