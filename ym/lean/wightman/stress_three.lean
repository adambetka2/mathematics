import ShiftCharge

/-! A realized hierarchy cannot have vanishing centered third stress moments.
The test uses the same fixed energy density and local time translation as
ShiftCharge. It involves no gap or long distance decay assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave Charge

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

def velocity (T : Hierarchy C) (A : WightmanTheory H T.labels) :=
  (A.fields.field (label T) (delta (clock 1) sensor) A.fields.vacuum).val

def third (T : Hierarchy C) (A : WightmanTheory H T.labels) (n : ℕ) :=
  let B := A.fields.field (label T) sensor
  let L := Q T A n 0
  ⟪velocity T A, ((Complex.I • (L.comp B - B.comp L)) A.fields.vacuum).val⟫_ℂ

theorem single_compact (T : Hierarchy C) : compact [(label T,sensor)] := by
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact raw_compact

include P in
theorem sensor_derivative (t : ℝ) :
    HasDerivAt (orbit A (clock 1) (sensorVec T A)) (orbit A (clock 1) (velocity T A) t) t := by
  have d := word_deriv P (clock 1) _ (single_compact T) t
  simpa only [dvec,dop,op,vec,sensorVec,velocity,FieldSystem.vector,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.zero_apply,map_zero,add_zero,LinearMap.id_apply] using d

include P in
theorem velocity_orthogonal :
    ⟪A.fields.vacuum.val,velocity T A⟫_ℂ = 0 := by
  let b := A.fields.vacuum.val
  have e (t : ℝ) : ⟪b,orbit A (clock 1) (sensorVec T A) t⟫_ℂ = ⟪b,sensorVec T A⟫_ℂ := by
    have u := iso A (t • clock 1) A.fields.vacuum.val (sensorVec T A)
    rw [vac_move P] at u
    exact u
  have d := (hasDerivAt_const (0:ℝ) b).inner ℂ (sensor_derivative P 0)
  rw [orbit_zero,orbit_zero,inner_zero_left,add_zero] at d
  simp only [e] at d
  exact d.unique (hasDerivAt_const _ _)

include P in
theorem velocity_nonzero (h : centered T A ≠ 0) : velocity T A ≠ 0 := by
  intro hv
  have fix (t : ℝ) : A.translations.operator (clock t) (sensorVec T A) = sensorVec T A := by
    have d (u : ℝ) : HasDerivAt (orbit A (clock 1) (sensorVec T A)) 0 u := by
      have m := sensor_derivative P u
      rw [hv, show orbit A (clock 1) 0 u = 0 by simp [orbit]] at m
      exact m
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => (0:H.carrier))
      (a:=0) (b:=t) (fun u _ => d u) intervalIntegrable_const
    have tim : t • clock 1 = clock t := by
      ext i
      simp [clock,EuclideanSpace.single, PiLp.single_apply]
    rw [intervalIntegral.integral_zero,orbit_zero,orbit,tim] at eq
    exact sub_eq_zero.mp eq.symm
  have z := law_zero A P.axioms.w0 fix
  have outside : ∀ᵐ p ∂A.energyMomentum.diagonal (sensorVec T A), time p ≤ 0 := by
    have u := congrArg (fun μ : Measure ℝ => μ (Ioi 0)) z
    rw [Measure.map_apply ct.measurable measurableSet_Ioi,
      Measure.map_apply measurable_const measurableSet_Ioi] at u
    rw [ae_iff]
    simpa [Set.preimage,not_le] using u
  have origin : ∀ᵐ p ∂A.energyMomentum.diagonal (sensorVec T A), p = 0 := by
    filter_upwards [cone A P.axioms.w0 (sensorVec T A), outside] with p hp hz
    exact zero_origin hp hz
  obtain ⟨a,ha⟩ := stationary A P.axioms.w0 origin
  apply h
  simp [centered, expectation, ← ha, inner_smul_right, inner_self_eq_norm_sq_to_K,
    P.axioms.w1.domain.normalizedVacuum]

include P in
theorem stress_third (recn : T.Reconstructed) (ward : ContinuedStress T A)
    (h : centered T A ≠ 0) :
    ⟪A.fields.vacuum.val,velocity T A⟫_ℂ = 0 ∧
    0 < ‖velocity T A‖^2 ∧
    ∀ᶠ n : ℕ in atTop, third T A n = (↑(‖velocity T A‖^2) : ℂ) := by
  refine ⟨velocity_orthogonal P, sq_pos_of_pos (norm_pos_iff.mpr (velocity_nonzero P h)), ?_⟩
  obtain ⟨R,hr,nearby⟩ := near_compact (single_compact T)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2*R+5))] with n hn
  have l := letter_charge P recn ward (n:=n) (s:=0) (R:=R) (by linarith)
    (by rw [abs_zero]; linarith) (label T) sensor (nearby _ List.mem_cons_self)
  unfold third
  dsimp only
  rw [l]
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (velocity T A)

theorem realized_third {B : Maxwell.Reference g} {run : Construction g}
    (r : run.Realizes B) {p : ℕ → ℕ} (h : StrictMono p) :
    let T := (run.refine p h).hierarchy
    ⟪T.theory.fields.vacuum.val,velocity T T.theory⟫_ℂ = 0 ∧
    0 < ‖velocity T T.theory‖^2 ∧
    ∀ᶠ n : ℕ in atTop, third T T.theory n = (↑(‖velocity T T.theory‖^2) : ℂ) := by
  obtain ⟨_,_,_,_,limits⟩ := r
  have lim := limits p h
  intro T
  obtain ⟨ph⟩ := lim.vacuumSectors
  let src (B : Σ F, WightmanTheory F T.labels) := PhaseSource T T.selected B.1 B.2
  let act (B : Σ F, WightmanTheory F T.labels) := ContinuedStress T B.2
  have P : src ⟨T.H,T.theory⟩ :=
    Eq.mp (congrArg src ph.selectedTheory) (ph.source _)
  have a : act ⟨T.H,T.theory⟩ :=
    Eq.mp (congrArg act ph.selectedTheory) (ph.continuedStress _)
  exact stress_third P lim.reconstruction a
    (sensor_nonzero lim.reconstruction lim.trace lim.vacuumSectors)

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.realized_third
