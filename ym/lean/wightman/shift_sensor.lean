import ShiftImplements

/-!
# From a single stress measurement to the whole time signal

The compact charge on the vacuum is a finite sum of translates
of the very same vector. The scalar term disappears from the
commutator by Hermiticity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


open scoped ComplexConjugate

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

def sensorVec (T : Hierarchy C) (A : WightmanTheory H T.labels) :=
  (A.fields.field (label T) sensor A.fields.vacuum).val

def expectation (T : Hierarchy C) (A : WightmanTheory H T.labels) :=
  ⟪A.fields.vacuum.val,sensorVec T A⟫_ℂ

def centered (T : Hierarchy C) (A : WightmanTheory H T.labels) :=
  sensorVec T A - expectation T A • A.fields.vacuum.val

def signal (T : Hierarchy C) (A : WightmanTheory H T.labels) (n : ℕ) :=
  ∑ j : Cell n, A.translations.operator (shift n j) (centered T A)

def scalar (T : Hierarchy C) (A : WightmanTheory H T.labels) (n : ℕ) :=
  ∑ _ : Cell n, expectation T A

def Silent (T : Hierarchy C) (A : WightmanTheory H T.labels) (M : ℝ) :=
  A.energyMomentum.projection (time ⁻¹' Ioo 0 M) (centered T A) = 0

include P in
theorem expectation_real : conj (expectation T A) = expectation T A := by
  rw [expectation,inner_conj_symm,sensorVec,label,P.axioms.w1.adjoint,
    P.stressAdjoint,sensor_real]

include P in
theorem centering : ⟪A.fields.vacuum.val,centered T A⟫_ℂ = 0 := by
  simp [centered,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    P.axioms.w1.domain.normalizedVacuum,expectation]

include P in
theorem signal_support {M : ℝ} (h : Silent T A M) (n : ℕ) :
    A.energyMomentum.projection (time ⁻¹' Iio M) (signal T A n) = 0 := by
  rw [signal,map_sum]
  have z := remove_vacuum A P.axioms.w0 (centering P) h
  exact Finset.sum_eq_zero fun j _ => kill_move A P.axioms.w0
    (measurableSet_Iio.preimage ct.measurable) z (shift n j)

theorem signal_cost (n : ℕ) : ‖signal T A n‖ ≤ (2*n+2 : ℝ)^3 * ‖centered T A‖ := by
  unfold signal
  refine (norm_sum_le _ _).trans ?_
  simp [A.translations.unitary,Cell,SpaceAxis]

include P in
theorem vac_move (x : Spacetime) :
    A.translations.operator x A.fields.vacuum.val = A.fields.vacuum.val := by
  rw [← A.translationCompatibility,P.axioms.w2.vacuumInvariant]

include P in
theorem sensor_move (x : Spacetime) :
    (A.fields.field (label T) (SchwartzMap.compSubConstCLM ℂ x sensor) A.fields.vacuum).val =
      A.translations.operator x (sensorVec T A) := by
  have e : SchwartzMap.compSubConstCLM ℂ x sensor = tr A x sensor := by
    ext y
    rw [tr_eq,SchwartzMap.compSubConstCLM_apply]
  rw [e]
  exact move_word P [(label T,sensor)] x

include P in
theorem wide_vac (n : ℕ) (s : ℝ) :
    (Q T A n s A.fields.vacuum).val =
      A.translations.operator (clock s) (signal T A n) + scalar T A n • A.fields.vacuum.val := by
  rw [Q,wide,map_sum,LinearMap.sum_apply,Submodule.coe_sum,signal,map_sum,scalar,
    Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sensor_move P,U_add,centered,map_sub,map_smul,vac_move P,map_sub,map_smul,vac_move P,
    sub_add_cancel]

include P in
theorem from_center (n : ℕ) (s : ℝ) (l r : H.carrier)
    (e : ⟪A.fields.vacuum.val,r⟫_ℂ = ⟪l,A.fields.vacuum.val⟫_ℂ) :
    let q := A.translations.operator (clock s) (signal T A n)
    ⟪q,r⟫_ℂ - ⟪l,q⟫_ℂ =
      ⟪(Q T A n s A.fields.vacuum).val,r⟫_ℂ - ⟪l,(Q T A n s A.fields.vacuum).val⟫_ℂ := by
  have ec : conj (scalar T A n) = scalar T A n := by
    rw [scalar,map_sum]
    simp_rw [expectation_real P]
  dsimp only
  rw [wide_vac P,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,e,ec]
  abel

end YMMassGap.Shift.OpenAI.Ward
