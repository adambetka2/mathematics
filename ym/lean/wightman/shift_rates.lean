import ShiftWords

/-!
# Propagating the single time-derivative estimate to a total set

No uniformity is needed over the boosted words. The only assumed
correlation estimate here concerns equal-time separations of the
time derivative of each fixed compact word.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge

section
variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

def frame (b : ℝ) : Spacetime ≃ₜ Spacetime where
  toFun := boostVec b
  invFun := boostVec (-b)
  left_inv := cancel b
  right_inv x := by simpa only [neg_neg] using cancel (-b) x
  continuous_toFun := (boostMap b).continuous
  continuous_invFun := (boostMap (-b)).continuous

def rotate (b : ℝ) (a : Letter L) : Letter L :=
  (A.poincare.onLabels (transform A b) a.1,A.poincare.onTests (transform A b) a.2)

theorem compact_rotate (b : ℝ) {w : Word L} (hw : compact w) :
    compact (w.map (rotate A b)) := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  have eq : ⇑(rotate A b a).2 = a.2 ∘ frame (-b) := by
    funext x
    have e : A.poincare.coordinates (transform A b) = (boost b,0) :=
      A.poincare.coordinates.apply_symm_apply _
    rw [rotate,A.poincare.pullback,e]
    simp only [sub_zero]
    rfl
  rw [eq]
  exact (hw a ha).comp_homeomorph _

theorem turn_word (h : A.W2) (b : ℝ) (w : Word L) :
    V A b (vec A w) = vec A (w.map (rotate A b)) := by
  induction w with
  | nil => exact h.vacuumInvariant _
  | cons a w ih =>
    let k := transform A b
    have e : (⟨A.poincare.onStates k (vec A w),h.domainInvariant _ (A.fields.vector w).property⟩ :
        A.fields.domain) = A.fields.vector (w.map (rotate A b)) := Subtype.ext ih
    have eq := h.fieldCovariance k a.1 a.2 (A.fields.vector w)
    unfold vec at e
    rw [e] at eq
    exact eq

theorem SpatialRate.smul {M : ℝ} {u : H.carrier} (h : SpatialRate A M u) (r : ℝ) :
    SpatialRate A M (r • u) := by
  intro σ hσ α ha ham
  have x := (h σ hσ α ha ham).const_mul (‖(r:ℂ)‖*‖(r:ℂ)‖)
  rw [mul_zero] at x
  apply x.congr'
  filter_upwards with n
  rw [← Complex.coe_smul,read,read,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,norm_mul,norm_mul]
  ring

theorem remove_x (b r : ℝ) (e : c b * r = b) :
    boostVec (-b) (r • space 1 + clock 1) = (c b-b*r) • clock 1 := by
  have hc : c (-b) = c b := by simp [c]
  ext i
  fin_cases i <;> norm_num [boostVec, space, clock, timeAxis, EuclideanSpace.single,
    PiLp.single_apply,hc,e]
  ring

theorem fast_step {v u : H.carrier} {R : H.Operator}
    (d : ∀ t, HasDerivAt (orbit A (space 1) v) (orbit A (space 1) u t) t)
    (k : ∀ x, R (A.translations.operator x u) = 0) :
    R (diff A 1 v) = 0 := by
  let f (t : ℝ) := R (orbit A (space 1) v t)
  have e (t : ℝ) : HasDerivAt f 0 t := by
    have h := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (d t)
    exact h.congr_deriv (k _)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => (0:H.carrier))
    (a:=0) (b:=1) (fun x _ => e x) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at eq
  simpa [f,orbit_zero,orbit,diff,A.translations.identity] using eq.symm

end
section
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

include P in
theorem turn_deriv (b : ℝ) (v : Spacetime) (w : Word T.labels) (hw : compact w) :
    V A b (dvec A v w) = dvec A (boostVec b v) (w.map (rotate A b)) := by
  have h := word_deriv P v w hw 0
  rw [orbit_zero] at h
  have d := ((V A b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have eq : (⇑((V A b).restrictScalars ℝ)) ∘ orbit A v (vec A w) =
      orbit A (boostVec b v) (vec A (w.map (rotate A b))) := by
    funext t
    have e : boostVec b (t • v) = t • boostVec b v := (boostMap b).map_smul t v
    rw [Function.comp_apply,ContinuousLinearMap.coe_restrictScalars',orbit,orbit,
      ← turn_word A P.axioms.w2,← semidirect,e]
  have dw := word_deriv P (boostVec b v) _ (compact_rotate A b hw) 0
  rw [orbit_zero] at dw
  rw [eq] at d
  exact d.unique dw

include P in
theorem derivative_step {M : ℝ} (hm : 0 < M)
    (rate : ∀ w : Word T.labels, compact w → SpatialRate A M (dvec A (clock 1) w))
    (w : Word T.labels) (hw : compact w) :
    A.energyMomentum.projection (time ⁻¹' Ioo 0 (M/2)) (diff A 1 (vec A w)) = 0 := by
  have hs : MeasurableSet (time ⁻¹' Ioo 0 (M/2)) := measurableSet_Ioo.preimage ct.measurable
  apply fast_step A (word_deriv P (space 1) w hw)
  intro x
  apply kill_move A P.axioms.w0 hs
  rw [← meas_kill A hs]
  apply measure_mono_null (preimage_mono Ioo_subset_Iio_self)
  rw [meas_kill A (measurableSet_Iio.preimage ct.measurable)]
  apply derivative_gap A P.axioms.w0 hm _ (dvec A (clock 1) w)
  intro b r e
  rw [← dvec_smul,← dvec_add,turn_deriv P _ _ _ hw,remove_x b r e,dvec_smul]
  exact SpatialRate.smul A (rate _ (compact_rotate A _ hw)) _

end

end YMMassGap.Shift.OpenAI.Ward
