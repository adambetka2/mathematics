module

public import MassGap.QuantumRigidity.CouplingFlowStrain
public import MassGap.QuantumRigidity.ThermalVacuum
public import MassGap.Turning.Link

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.Turning
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.ThermalVacuumBridge

namespace YMMassGap.QuantumRigidity.VacuumConvexityCeiling

section LieFrameConcavity

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

theorem lieFrame_global_concavity {d : ℕ} (C : Core (LieAxis Link d) A) :
    C.avg (lap C.X C.ℓ) = -2 * C.avg (grad C.X C.ℓ C.ℓ) := by
  unfold lap grad
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := C.parts i (C.X i C.ℓ)
  linarith

theorem lieFrame_global_concavity_strict {d : ℕ} (C : Core (LieAxis Link d) A)
    (hnonconst : 0 < C.avg (grad C.X C.ℓ C.ℓ)) :
    C.avg (lap C.X C.ℓ) < 0 := by
  rw [lieFrame_global_concavity C]
  linarith

def harvestedConvexity {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) : ℝ :=
  (2 * ∑ i : LieAxis Link d, C.mixed f i) / C.avg (grad C.X f f)

theorem bochner_convexity_deficit_identity {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {f : A} (hM : 0 < C.avg (grad C.X f f)) :
    C.avg (C.H f * C.H f) / C.avg (grad C.X f f) =
      lieBending C f / C.avg (grad C.X f f) + cA / 4 - harvestedConvexity C f := by
  have hbal := LieFrame.balance hF hcas f
  unfold harvestedConvexity
  have hne : C.avg (grad C.X f f) ≠ 0 := hM.ne'
  field_simp [hne]
  linarith

theorem bochner_convexity_ceiling_iff {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {f : A} (hM : 0 < C.avg (grad C.X f f)) (δ : ℝ) :
    δ ≤ C.avg (C.H f * C.H f) / C.avg (grad C.X f f) ↔
      harvestedConvexity C f ≤ cA / 4 + lieBending C f / C.avg (grad C.X f f) - δ := by
  rw [bochner_convexity_deficit_identity hF hcas hM]
  constructor <;> intro h <;> linarith

theorem sub_ricci_forces_positive_convexity {cA κ M₁ B V_conv Δ : ℝ}
    (hκ : 0 < κ) (hM : 0 < M₁) (hB : 0 ≤ B)
    (hbal : Δ * M₁ = B + (cA / 4) * κ * M₁ - κ * V_conv * M₁)
    (hsub : Δ < (cA / 4) * κ) :
    0 < cA / 4 - Δ / κ ∧
    cA / 4 - Δ / κ ≤ V_conv ∧
    0 < V_conv := by
  have hV : V_conv = cA / 4 + B / (κ * M₁) - Δ / κ := by
    have hne : κ * M₁ ≠ 0 := by positivity
    field_simp [hne, hκ.ne']
    linarith
  have h1 : 0 < cA / 4 - Δ / κ := by
    have hlt : Δ / κ < cA / 4 := (div_lt_iff₀ hκ).mpr hsub
    linarith
  have h2 : cA / 4 - Δ / κ ≤ V_conv := by
    rw [hV]
    have hnn : 0 ≤ B / (κ * M₁) := by positivity
    linarith
  exact ⟨h1, h2, h1.trans_le h2⟩

end LieFrameConcavity

theorem abelian_linear_vs_nonabelian_singlet_bending {d : ℕ} (hd : 1 ≤ d) {ω : ℝ} (hω : 0 < ω) :
    let M1_lin : ℝ := 1
    let B_lin : ℝ := 0
    let Vconv_lin : ℝ := -2 * ω
    let Delta_lin : ℝ := B_lin / M1_lin - Vconv_lin
    let M1_quad : ℝ := 4 * ((d : ℝ) / (2 * ω))
    let B_quad : ℝ := 4 * (d : ℝ)
    let Vconv_quad : ℝ := -2 * ω
    let Delta_quad : ℝ := B_quad / M1_quad - Vconv_quad
    (B_lin / M1_lin = 0 ∧ Delta_lin = 2 * ω) ∧
    (B_quad / M1_quad = 2 * ω ∧ Delta_quad = 4 * ω ∧ B_quad / M1_quad = Delta_quad / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨⟨by norm_num, by ring⟩, ?_, ?_, ?_⟩
  · field_simp [hω.ne', hd_pos.ne']
  · field_simp [hω.ne', hd_pos.ne']; ring
  · field_simp [hω.ne', hd_pos.ne']; ring

theorem moving_frame_convexity_jump {A d e z κ N Δ V_conv : ℝ}
    (H : LinkBudget A d e z) (hκ : 0 < κ) (hN : 0 < N)
    (hboch : Δ * N = 6 * κ * N * e - κ * V_conv * N) :
    (d ≤ 1 / (100 * (1 + A)) → 3 / 2 - Δ / κ < V_conv) ∧
    (d = 0 → 3 - Δ / κ ≤ V_conv) := by
  have hboch' : Δ * N = 6 * κ * N * e + (-(κ * V_conv * N)) := by linarith
  refine ⟨fun hpar => ?_, fun hd0 => ?_⟩
  · have hp := pure_price H hκ hN hboch' hpar

    have h1 : (3 / 2) * (κ * N) - Δ * N < V_conv * (κ * N) := by linarith
    have hdiv := (div_lt_iff₀ (mul_pos hκ hN)).mpr h1
    have heq : ((3 / 2) * (κ * N) - Δ * N) / (κ * N) = 3 / 2 - Δ / κ := by
      field_simp [hκ.ne', hN.ne']
    rwa [heq] at hdiv
  · have hp := parallel_price H hκ hN hboch' hd0
    have h1 : 3 * (κ * N) - Δ * N ≤ V_conv * (κ * N) := by linarith
    have hdiv := (div_le_iff₀ (mul_pos hκ hN)).mpr h1
    have heq : (3 * (κ * N) - Δ * N) / (κ * N) = 3 - Δ / κ := by
      field_simp [hκ.ne', hN.ne']
    rwa [heq] at hdiv

theorem twowell_neck_convexity_blowup (γ : ℝ) :
    let ℓ : ℝ → ℝ := fun x => Real.log (Real.cosh (γ * x))
    (∀ x, HasDerivAt ℓ (γ * Real.tanh (γ * x)) x) ∧
    HasDerivAt (fun x => γ * Real.tanh (γ * x)) (γ ^ 2) 0 ∧
    (0 < γ → Real.cosh 0 / Real.cosh γ ≤ 2 * Real.exp (-γ)) ∧
    Tendsto (fun g : ℝ => g ^ 2) atTop atTop := by
  intro ℓ
  have hcosh_pos : ∀ z : ℝ, 0 < Real.cosh z := Real.cosh_pos
  have hd1 : ∀ x : ℝ, HasDerivAt ℓ (γ * Real.tanh (γ * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => γ * t) γ x := by
      simpa using (hasDerivAt_id' x).const_mul γ
    have hch : HasDerivAt (fun t : ℝ => Real.cosh (γ * t)) (Real.sinh (γ * x) * γ) x :=
      (Real.hasDerivAt_cosh (γ * x)).comp x hlin
    have hlog := hch.log (hcosh_pos (γ * x)).ne'
    refine hlog.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have hd2 : HasDerivAt (fun x : ℝ => γ * Real.tanh (γ * x)) (γ ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => γ * t) γ 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul γ
    have hsh : HasDerivAt (fun t : ℝ => Real.sinh (γ * t)) (Real.cosh (γ * 0) * γ) 0 :=
      (Real.hasDerivAt_sinh (γ * 0)).comp 0 hlin
    have hch : HasDerivAt (fun t : ℝ => Real.cosh (γ * t)) (Real.sinh (γ * 0) * γ) 0 :=
      (Real.hasDerivAt_cosh (γ * 0)).comp 0 hlin
    have hdiv := hsh.div hch (hcosh_pos (γ * 0)).ne'
    have hmul := hdiv.const_mul γ
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp [Real.sinh_zero, Real.cosh_zero]; ring
    · simp [Real.tanh_eq_sinh_div_cosh]
  refine ⟨hd1, hd2, fun _hγ => ?_, tendsto_pow_atTop (by norm_num : 2 ≠ 0)⟩
  rw [Real.cosh_zero]
  have hge : Real.exp γ / 2 ≤ Real.cosh γ := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
    linarith
  have hdiv : 1 / Real.cosh γ ≤ 1 / (Real.exp γ / 2) :=
    one_div_le_one_div_of_le (by positivity) hge
  have heq : 1 / (Real.exp γ / 2) = 2 * Real.exp (-γ) := by
    rw [Real.exp_neg]; field_simp
  linarith

theorem convexity_ceiling_implies_survives_and_reciprocal
    {cA : ℝ} {S : YMMassGap.Bending.Spectrum} (E : GeneralExperiment cA S) (live : S.Excited)
    {δ : ℝ} (hδ : 0 < δ)
    (hceil : ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
      (E.cutoff n).cut < t ∧
      0 < E.κ n ∧
      0 < (E.cutoff n).M t ∧
      (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
        cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) :
    E.Survives δ ∧
    δ ≤ S.edge ∧
    (∀ T : ℝ, S.cut < T →
      ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T) := by
  have hsurv : E.Survives δ := by
    intro r hr
    rw [Filter.frequently_atTop]
    intro T₀
    obtain ⟨t, ht, hn_ex⟩ := hceil T₀
    have ht_T0 : T₀ ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht).le
    refine ⟨t, ht_T0, ?_⟩
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨n, hn, _hcut, hκ, hM, hc⟩ := hn_ex N₀
    refine ⟨n, hn, ?_⟩
    have hκM : 0 < E.κ n * (E.cutoff n).M t := mul_pos hκ hM
    have hmul := mul_le_mul_of_nonneg_right hc hκM.le
    have hlhs : (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) *
        (E.κ n * (E.cutoff n).M t) = -(E.split.vacuum n t) :=
      div_mul_cancel₀ _ hκM.ne'
    have hrhs : (cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) *
        (E.κ n * (E.cutoff n).M t) =
        (cA / 4) * (E.κ n * (E.cutoff n).M t) + E.split.bend n t - δ * (E.cutoff n).M t := by
      field_simp [hκ.ne', hM.ne']
    rw [hlhs, hrhs] at hmul
    have hnet : δ * (E.cutoff n).M t ≤ E.net n t := by
      unfold GeneralExperiment.net; linarith
    have hrle : r * (E.cutoff n).M t ≤ δ * (E.cutoff n).M t :=
      mul_le_mul_of_nonneg_right hr.le hM.le
    exact hrle.trans hnet
  have hedge : δ ≤ S.edge := (E.survives_iff live).mp hsurv
  refine ⟨hsurv, hedge, fun T hT u hu => ?_⟩
  have hcons := reciprocal_conservation_law live hT hu
  have hedge_le : S.edge ≤ S.M u := S.le_mean (lt_of_lt_of_le hT hu)
  have hδ_le : δ ≤ S.M u := hedge.trans hedge_le
  have hinv : 1 / S.M u ≤ 1 / δ := one_div_le_one_div_of_le hδ hδ_le
  linarith

theorem convexity_ceiling_to_final_atMass
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hceil : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector h
      let E := F.read x hx h
      ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        (E.cutoff n).cut < t ∧
        0 < E.κ n ∧
        0 < (E.cutoff n).M t ∧
        (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
          cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  refine unified_four_route_mass_gap Q F hδ fun x hx h => Or.inl ?_
  have hlive : (YMMassGap.Vacuum.detector Q.sector h).Excited :=
    YMMassGap.Vacuum.excited Q.sector h
  exact (convexity_ceiling_implies_survives_and_reciprocal (F.read x hx h) hlive hδ
    (hceil x hx h)).1

end YMMassGap.QuantumRigidity.VacuumConvexityCeiling
