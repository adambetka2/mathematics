module

public import MassGap.RigidityStep.Sustained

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

def hs (μ : Measure X) (K : X → X → ℝ) :=
  ∫ x, dot μ (K x) (K x) ∂μ

theorem hs_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) :
    Continuous (fun x => dot μ (K x) (K x)) := cp (hc.mul hc)

omit [CompactSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem weight_act : weight μ K u = dot μ (act μ K u) (act μ K u) := by
  simp only [dot,act,weight,sq]

omit [CompactSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem block_sym (μ : Measure X) (H : X → X → ℝ) (x y : X) :
    block μ H x y = block μ H y x := swap (fun z => H z x) (fun z => H z y)

structure Level (μ : Measure X) (K : X → X → ℝ) (w : X → ℝ) (l : ℝ) : Prop where
  cont : Continuous (fun p : X × X => K p.1 p.2)
  pos : ∀ x y, 0 < K x y
  sym : ∀ x y, K x y = K y x
  state : Density μ w
  lp : 0 < l
  eig : act μ K w = l • w

variable [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X]

omit [μ.IsOpenPosMeasure] [Nonempty X] in
theorem adjoint (hc : Continuous (fun p : X × X => K p.1 p.2))
    (sym : ∀ x y, K x y = K y x) (hu : Continuous u) (hv : Continuous v) :
    dot μ u (act μ K v) = dot μ (act μ K u) v := by
  have h : Continuous (fun p : X × X => u p.1 * (K p.1 p.2 * v p.2)) :=
    (hu.comp continuous_fst).mul (hc.mul (hv.comp continuous_snd))
  unfold dot act
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun x z => u x * (K x z * v z)) (ci h)]
  simp_rw [← mul_assoc, integral_mul_const, mul_comm (u _) (K _ _)]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· * v x)
    (integral_congr_ae (Eventually.of_forall fun z => congrArg (· * u z) (sym z x))))

namespace Level
variable (d : Level μ K w l)
include d

omit [SecondCountableTopology X] in
theorem wp : 0 < dot μ w w := cp_pos (a := Classical.arbitrary X)
  (d.state.cont.mul d.state.cont) (fun z => mul_self_nonneg (w z))
  (mul_self_pos.mpr (d.state.pos _).ne')

omit [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X] in
theorem self : weight μ K w = l^2 * dot μ w w := by
  rw [weight_act,d.eig,homogeneous,swap,homogeneous]
  ring

omit [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X] in
theorem row_action (x : X) : block μ K x = act μ K (K x) := by
  funext y
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [d.sym z x,d.sym z y,mul_comm]

theorem square : Level μ (block μ K) w (l^2) := by
  refine ⟨block_cont d.cont,block_pos d.cont d.pos,block_sym _ _,d.state,
    pow_pos d.lp _,?_⟩
  funext x
  rw [factor d.cont d.state.cont, d.eig]
  change (∫ z, K z x * (l * w z) ∂μ) = l^2*w x
  have he : (∫ z, K z x * (l * w z) ∂μ) = l * act μ K w x := by
    unfold act
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [d.sym z x]
    ring
  rw [he,d.eig,Pi.smul_apply,smul_eq_mul]
  ring

theorem upper (hu : Continuous u) : weight μ K u ≤ l^2 * dot μ u u :=
  maximal d.cont d.pos d.state d.square.eig hu

omit [SecondCountableTopology X] in
theorem lower : l^2 ≤ hs μ K := by
  have wp := d.wp
  have i : Continuous (fun x => dot μ (K x) w ^ 2) := (act_cont d.cont d.state.cont).pow 2
  have h := integral_mono (μ := μ) (ci i)
    (ci ((hs_cont (μ := μ) d.cont).mul continuous_const))
    (fun x => schwarz (μ := μ) (row_cont d.cont x) d.state.cont)
  change weight μ K w ≤ ∫ x, dot μ (K x) (K x) * dot μ w w ∂μ at h
  rw [d.self,integral_mul_const] at h
  exact le_of_mul_le_mul_right h wp

omit [SecondCountableTopology X] in
theorem orth (hu : Continuous u) (ho : dot μ w u = 0) :
    weight μ K u ≤ (hs μ K - l^2)*dot μ u u := by
  have unit (g : X → ℝ) (hg : Continuous g) (ng : dot μ g g = 1) (og : dot μ w g = 0) :
      1 * weight μ K g ≤ hs μ K - l^2 := by
    have cf : Continuous (fun z => dot μ (K z) w ^ 2 / dot μ w w) :=
      ((act_cont d.cont d.state.cont).pow 2).div_const _
    have cg : Continuous (fun z => dot μ (K z) g ^ 2) := (act_cont d.cont hg).pow 2
    have ht := integral_mono (μ := μ) (ci (cf.add cg)) (ci (hs_cont (μ := μ) d.cont))
      (fun z => two (row_cont d.cont z) d.state.cont hg d.wp ng og)
    erw [integral_add (ci cf) (ci cg),integral_div] at ht
    change weight μ K w / dot μ w w + weight μ K g ≤ hs μ K at ht
    rw [d.self,mul_div_cancel_right₀ _ d.wp.ne'] at ht
    linarith only [ht]
  simpa only [one_mul] using rescale w unit u hu ho

end Level
end YMMassGap.RigidityStep
