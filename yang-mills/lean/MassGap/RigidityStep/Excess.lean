module

public import MassGap.RigidityStep.Level

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H K : X → X → ℝ} {w u v : X → ℝ} {l : ℝ}

variable [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X]

namespace Level
variable (d : Level μ K w l)
include d

omit [μ.IsOpenPosMeasure] [Nonempty X] in
theorem center (hu : Continuous u) (ho : dot μ w u = 0) : dot μ w (act μ K u) = 0 := by
  rw [adjoint d.cont d.sym d.state.cont hu,d.eig,swap,homogeneous,swap,ho,mul_zero]

theorem split (hu : Continuous u) :
    let a := dot μ u w ^ 2 / dot μ w w
    weight μ K u - l^2 * a ≤ (hs μ K - l^2)*(dot μ u u - a) := by
  intro a
  let c := dot μ u w / dot μ w w
  let z := mix w u (-c)
  have hc : Continuous z := mix_cont d.state.cont hu _
  have cs : c * dot μ w w = dot μ u w := div_mul_cancel₀ _ d.wp.ne'
  have ca : c^2 * dot μ w w = a := by
    unfold a c
    have := d.wp
    field_simp
  have oz : dot μ w z = 0 := by
    rw [show z = mix w u (-c) from rfl, dot_mix d.state.cont hu d.state.cont,swap w u]
    linarith only [cs]
  have ez : mix w z c = u := by ext x; simp [z,mix]
  have du := norm_mix d.state.cont hc oz c
  rw [ez,ca] at du
  have em : mix w (act μ K z) (l*c) = act μ K u := by
    conv => rhs; rw [← ez]
    funext x
    change act μ K z x + l*c*w x = dot μ (K x) (mix w z c)
    rw [dot_mix d.state.cont hc (row_cont d.cont x)]
    change act μ K z x + l*c*w x = act μ K z x + c * act μ K w x
    rw [d.eig,Pi.smul_apply,smul_eq_mul]
    ring
  have dy := norm_mix d.state.cont (act_cont d.cont hc) (d.center hc oz) (l*c)
  rw [em,← weight_act,← weight_act,mul_pow,mul_assoc,ca] at dy
  rw [du,dy,add_sub_cancel_right,add_sub_cancel_right]
  exact d.orth hc oz

theorem doubling : hs μ (block μ K) - (l^2)^2 ≤ (hs μ K - l^2)^2 := by
  let a := fun x => dot μ (K x) w ^ 2 / dot μ w w
  have ca : Continuous a := ((act_cont d.cont d.state.cont).pow 2).div_const _
  have ma : ∫ x, a x ∂μ = l^2 := by
    unfold a
    rw [integral_div]
    change weight μ K w / dot μ w w = _
    rw [d.self,mul_div_cancel_right₀ _ d.wp.ne']
  have cs := hs_cont (μ := μ) d.cont
  have ct := hs_cont (μ := μ) (block_cont (μ := μ) d.cont)
  have point (x) : dot μ (block μ K x) (block μ K x) - l^2 * a x ≤
      (hs μ K-l^2) * (dot μ (K x) (K x) - a x) := by
    rw [d.row_action,← weight_act]
    exact d.split (row_cont d.cont x)
  have h := integral_mono (μ := μ) (ci (ct.sub (continuous_const.mul ca)))
    (ci (continuous_const.mul (cs.sub ca))) point
  change (∫ x, dot μ (block μ K x) (block μ K x) - l^2*a x ∂μ) ≤
    ∫ x, (hs μ K - l^2) * (dot μ (K x) (K x) - a x) ∂μ at h
  erw [integral_sub (ci ct) (ci (continuous_const.mul ca)),integral_const_mul,
    integral_const_mul,integral_sub (ci cs) (ci ca),ma] at h
  simpa only [sq,hs] using h

omit [Nonempty X] in

theorem descend (hu : Continuous u) {p : ℝ}
    (h : weight μ (block μ K) u ≤ (p^2)^2 * dot μ u u) :
    weight μ K u ≤ p^2 * dot μ u u := by
  have hi := schwarz (μ := μ) hu (act_cont (μ := μ) (block_cont (μ := μ) d.cont) hu)
  rw [quadratic d.cont hu,← weight_act] at hi
  have b := dot_nn μ u
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_left h b]

end Level
end YMMassGap.RigidityStep
