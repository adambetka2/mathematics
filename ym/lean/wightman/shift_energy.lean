import ShiftTensor
import ym_mass_gap.shift.angular
import ym_mass_gap.shift.plateau

/-!
# Scalar spectral calculus for the local charge

All projections, diagonal measures and unitary maps here are the
ones of the public field system. No extra spectral action on a
projected domain is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge

variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

theorem ct : Continuous time := PiLp.continuous_apply 2 _ _

theorem cs : Continuous YangMills.spatial := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

theorem meas_cone : MeasurableSet forwardCone := (isClosed_le cs.norm ct).measurableSet

theorem meas_kill {S : Set Spacetime} (h : MeasurableSet S) (u : H.carrier) :
    A.energyMomentum.diagonal u S = 0 ↔ A.energyMomentum.projection S u = 0 := by
  have i : (A.energyMomentum.projection S).comp (A.energyMomentum.projection S) =
      A.energyMomentum.projection S := by rw [A.energyMomentum.intersection h h,inter_self]
  constructor
  · intro hu
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right,A.energyMomentum.selfAdjoint h,
      ← ContinuousLinearMap.comp_apply,i,← A.energyMomentum.diagonalIdentity h,
      Measure.real_def,hu]
    simp
  · intro hu
    have d := A.energyMomentum.diagonalIdentity h u
    rw [hu,inner_zero_right,Complex.ofReal_eq_zero] at d
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp d

theorem cone (h : A.W0) (u : H.carrier) :
    ∀ᵐ p ∂A.energyMomentum.diagonal u, p ∈ forwardCone := by
  rw [ae_iff]
  apply (meas_kill A meas_cone.compl _).mpr
  rw [h.positiveEnergy]
  rfl

theorem axial (h : A.W0) (u : H.carrier) :
    ∀ᵐ p ∂A.energyMomentum.diagonal u, |p 0| ≤ time p := by
  filter_upwards [cone A h u] with p hp
  refine le_trans ?_ (show ‖YangMills.spatial p‖ ≤ time p from hp)
  nlinarith [spatial_sq p, sq_nonneg (p 1),sq_nonneg (p 2),sq_abs (p 0),norm_nonneg (YangMills.spatial p)]

theorem in_region {S : Set Spacetime} (hs : MeasurableSet S) (u : H.carrier) :
    ∀ᵐ p ∂A.energyMomentum.diagonal (A.energyMomentum.projection S u), p ∈ S := by
  rw [ae_iff]
  apply (meas_kill A hs.compl _).mpr
  rw [← ContinuousLinearMap.comp_apply,A.energyMomentum.intersection hs.compl hs,
    compl_inter_self,A.energyMomentum.empty]
  rfl

theorem iso (x : Spacetime) (u v : H.carrier) :
    ⟪A.translations.operator x u,A.translations.operator x v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (A.translations.operator x)).mp
    (A.translations.unitary x) _ _

theorem diag_move (h : A.W0) (u : H.carrier) (x : Spacetime) :
    A.energyMomentum.diagonal (A.translations.operator x u) = A.energyMomentum.diagonal u := by
  apply Measure.ext_of_charFun
  funext y
  rw [h.spectralRepresentation,h.spectralRepresentation,← U_add,add_comm y x,U_add,iso]

theorem kill_move (h : A.W0) {S : Set Spacetime} (hs : MeasurableSet S)
    {u : H.carrier} (hu : A.energyMomentum.projection S u = 0) (x : Spacetime) :
    A.energyMomentum.projection S (A.translations.operator x u) = 0 := by
  rw [← meas_kill A hs,diag_move A h,meas_kill A hs,hu]

theorem zero_origin {p : Spacetime} (hp : p ∈ forwardCone) (hz : time p ≤ 0) : p = 0 := by
  have a : ‖YangMills.spatial p‖ = 0 := le_antisymm (le_trans hp hz) (norm_nonneg _)
  have ht := le_antisymm hz (a ▸ (show ‖YangMills.spatial p‖ ≤ time p from hp))
  have s (i : SpaceAxis) : p i.castSucc = 0 := by
    exact congrArg (fun x : Space => x i) (norm_eq_zero.mp a)
  ext i
  fin_cases i
  · exact s 0
  · exact s 1
  · exact s 2
  · exact ht

theorem stationary (h : A.W0) {u : H.carrier}
    (hu : ∀ᵐ p ∂A.energyMomentum.diagonal u, p = 0) :
    ∃ a : ℂ, a • A.fields.vacuum.val = u := by
  apply h.uniqueVacuum
  intro x
  have b : ⟪u,A.translations.operator x u⟫_ℂ = ⟪u,u⟫_ℂ := by
    have e := h.spectralRepresentation u 0
    rw [A.translations.identity,ContinuousLinearMap.id_apply] at e
    rw [← h.spectralRepresentation,← e,charFun_apply,charFun_apply]
    refine integral_congr_ae (hu.mono fun p hp => ?_)
    simp [hp]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_rev,@norm_sub_sq ℂ,b,A.translations.unitary,inner_self_eq_norm_sq]
  ring

theorem remove_vacuum (h : A.W0) {M : ℝ} {u : H.carrier}
    (orth : ⟪A.fields.vacuum.val,u⟫_ℂ = 0)
    (band : A.energyMomentum.projection (time ⁻¹' Ioo 0 M) u = 0) :
    A.energyMomentum.projection (time ⁻¹' Iio M) u = 0 := by
  let S := time ⁻¹' Iio M
  let B := time ⁻¹' Ioo 0 M
  have hs : MeasurableSet S := measurableSet_Iio.preimage ct.measurable
  have hb : MeasurableSet B := measurableSet_Ioo.preimage ct.measurable
  have sub : B ⊆ S := preimage_mono Ioo_subset_Iio_self
  let v := A.energyMomentum.projection S u
  have hv : A.energyMomentum.diagonal v B = 0 := by
    rw [meas_kill A hb]
    unfold v
    rw [← ContinuousLinearMap.comp_apply,A.energyMomentum.intersection hb hs,
      inter_eq_left.mpr sub]
    exact band
  have vz : ∀ᵐ p ∂A.energyMomentum.diagonal v, p = 0 := by
    have out : ∀ᵐ p ∂A.energyMomentum.diagonal v, p ∉ B := by rw [ae_iff]; simpa using hv
    filter_upwards [cone A h v,in_region A hs u,out] with p hp hps hpb
    exact zero_origin hp (not_lt.mp fun ht => hpb ⟨ht,hps⟩)
  obtain ⟨a,ha⟩ := stationary A h vz
  have ev : ⟪v,u⟫_ℂ = 0 := by rw [← ha,inner_smul_left,orth,mul_zero]
  have e : ⟪v,v⟫_ℂ = ⟪v,u⟫_ℂ := by
    unfold v
    rw [← ContinuousLinearMap.adjoint_inner_left,A.energyMomentum.selfAdjoint hs,
      ← ContinuousLinearMap.comp_apply,A.energyMomentum.intersection hs hs,inter_self]
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (e.trans ev)

theorem clock_zero : clock 0 = 0 := by ext i; simp [clock]

theorem clock_sub (s t : ℝ) : clock s + clock (t-s) = clock t := by
  ext i
  simp [clock]
  split <;> ring

attribute [local instance] InnerProductSpace.complexToReal

theorem gram_time (h : A.W0) (u : H.carrier) (s t : ℝ) :
    ⟪A.translations.operator (clock t) u,A.translations.operator (clock s) u⟫_ℝ =
      ∫ x, Real.cos (x*(t-s)) ∂(A.energyMomentum.diagonal u).map time := by
  rw [real_inner_comm,real_inner_eq_re_inner ℂ,← clock_sub s t, U_add,
    iso A _ u (A.translations.operator _ u),← h.spectralRepresentation,charFun_apply,
    integral_map ct.aemeasurable (by fun_prop)]
  let F (x : Spacetime) := Complex.exp (↑⟪x,clock (t-s)⟫_ℝ*Complex.I)
  have i : Integrable F (A.energyMomentum.diagonal u) := by
    refine Integrable.of_bound (by unfold F; fun_prop) 1 (.of_forall fun x => ?_)
    simp [F,Complex.norm_exp]
  change Complex.reCLM (∫ x, F x ∂A.energyMomentum.diagonal u) = _
  rw [← Complex.reCLM.integral_comp_comm i]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [F]
  rw [Complex.reCLM_apply,Complex.exp_ofReal_mul_I_re]
  simp [time,clock,EuclideanSpace.inner_single_right,mul_comm]

def signalMap (l r : H.carrier) : H.carrier →ₗ[ℝ] ℂ where
  toFun u := ⟪u,r⟫_ℂ - ⟪l,u⟫_ℂ
  map_add' u v := by rw [inner_add_left,inner_add_right]; abel
  map_smul' t u := by
    simp only [← Complex.coe_smul t u,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,RingHom.id_apply,Complex.real_smul,mul_sub]

theorem constant_cost (h : A.W0) (u l r : H.carrier) {M D : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hu : A.energyMomentum.projection (time ⁻¹' Iio M) u = 0)
    {a : ℂ} (ha : ∀ t : ℝ, |t| ≤ D →
      ⟪A.translations.operator (clock t) u,r⟫_ℂ - ⟪l,A.translations.operator (clock t) u⟫_ℂ = a) :
    Real.cosh (M*D)*‖a‖ ≤ (‖r‖+‖l‖)*‖u‖ := by
  have supp : ∀ᵐ x ∂(A.energyMomentum.diagonal u).map time, M ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    rw [show {x : ℝ | x < M} = Iio M from rfl, Measure.map_apply ct.measurable measurableSet_Iio,
      meas_kill A (measurableSet_Iio.preimage ct.measurable),hu]
  have b (x) : ‖signalMap (H:=H) l r x‖ ≤ (‖r‖+‖l‖)*‖x‖ := by
    rw [add_mul,mul_comm ‖r‖]
    exact (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm x r) (norm_inner_le_norm l x))
  have s := plateau (v:=fun t => A.translations.operator (clock t) u) (K:=‖r‖+‖l‖)
    (a:=a) hm hd supp (gram_time A h u) (signalMap (H:=H) l r) (by positivity) b ha
  rwa [clock_zero,A.translations.identity,ContinuousLinearMap.id_apply] at s

end YMMassGap.Shift.OpenAI.Ward
