module

public import MassGap.QuantumRigidity.ComplexFlow
public import MassGap.QuantumRigidity.GTGConvexityBridge
public import MassGap.QuantumRigidity.FlowRigidity
public import MassGap.QuantumRigidity.ThermalCharacteristics
public import MassGap.Vacuum.MagneticBounds
public import MassGap.MultiscalePolymer.BlockingRoutes
public import MassGap.RouteAssembly.SU2SchwingerDyson
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Classical
open MeasureTheory Set Real Topology Filter Metric Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ComplexFlowShield
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.GTGConvexityBridge
open YMMassGap.QuantumRigidity.UnifiedFlowRigidity
open YMMassGap.QuantumRigidity.ThermalCharacteristics
open YMMassGap.MultiscalePolymer
open YMMassGap.MasterAssembly.VarianceShield
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.QuantumRigidity.MultiscaleComplexRiccati

section PairedComplexShield

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

structure PairedTorusContourShield (A : Action G) (ν : Measure G) (k : ℕ) (z : ℂ) (P_max : ℝ) where
  logAmpL : (Sites (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k) × Fin 4 → G) → ℝ
  phaseL : (Sites (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k) × Fin 4 → G) → ℝ
  logAmp3L :
    (Sites (2 * rung (k + 1)) (2 * rung (k + 1)) (2 * rung (k + 1)) (2 * rung (k + 1)) × Fin 4 → G) → ℝ
  phase3L :
    (Sites (2 * rung (k + 1)) (2 * rung (k + 1)) (2 * rung (k + 1)) (2 * rung (k + 1)) × Fin 4 → G) → ℝ
  shift3L : ℝ
  intExpL : Integrable (fun U => Real.exp (logAmpL U)) (torusLaw ν (rung k))
  intC3L : Integrable (fun U =>
    Complex.exp ((logAmp3L U : ℂ) + Complex.I * (phase3L U : ℂ))) (torusLaw ν (rung (k + 1)))
  intCos3L : Integrable (fun U =>
    Real.exp (logAmp3L U) * Real.cos (phase3L U - shift3L)) (torusLaw ν (rung (k + 1)))
  intExp3L : Integrable (fun U => Real.exp (logAmp3L U)) (torusLaw ν (rung (k + 1)))
  intSq3L : Integrable (fun U =>
    Real.exp (logAmp3L U) * (phase3L U - shift3L) ^ 2) (torusLaw ν (rung (k + 1)))
  mass3L_pos : 0 < ∫ U, Real.exp (logAmp3L U) ∂torusLaw ν (rung (k + 1))
  cauchy_L :
    partition (Action.none G) A ν (rung k) z =
      ∫ U, Complex.exp ((logAmpL U : ℂ) + Complex.I * (phaseL U : ℂ)) ∂torusLaw ν (rung k)
  cauchy_3L :
    partition (Action.none G) A ν (rung (k + 1)) z =
      ∫ U, Complex.exp ((logAmp3L U : ℂ) + Complex.I * (phase3L U : ℂ)) ∂torusLaw ν (rung (k + 1))
  var3L_le_one :
    (∫ U, Real.exp (logAmp3L U) * (phase3L U - shift3L) ^ 2 ∂torusLaw ν (rung (k + 1))) ≤
      ∫ U, Real.exp (logAmp3L U) ∂torusLaw ν (rung (k + 1))
  tilted_pressure_le :
    (∫ U, Real.exp (logAmpL U) ∂torusLaw ν (rung k)) ^ 81 ≤
      Real.exp P_max * ∫ U, Real.exp (logAmp3L U) ∂torusLaw ν (rung (k + 1))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] in

theorem PairedTorusContourShield.quotient_bound {k : ℕ} {z : ℂ} {P_max : ℝ}
    (S : PairedTorusContourShield A ν k z P_max) :
    partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        (2 * Real.exp P_max) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
  let M_L : ℝ := ∫ U, Real.exp (S.logAmpL U) ∂torusLaw ν (rung k)
  let M_3L : ℝ := ∫ U, Real.exp (S.logAmp3L U) ∂torusLaw ν (rung (k + 1))

  have hupL : ‖partition (Action.none G) A ν (rung k) z‖ ≤ M_L := by
    rw [S.cauchy_L]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Complex.norm_exp]
    simp

  obtain ⟨hsh, hne⟩ := complex_contour_tilted_bound
    S.logAmp3L S.phase3L S.shift3L S.intC3L S.intCos3L S.intExp3L S.intSq3L S.mass3L_pos
  have hV_le : (∫ U, Real.exp (S.logAmp3L U) * (S.phase3L U - S.shift3L) ^ 2
      ∂torusLaw ν (rung (k + 1))) / M_3L ≤ 1 :=
    (div_le_one S.mass3L_pos).mpr S.var3L_le_one
  rw [← S.cauchy_3L] at hsh hne
  have hlow3L : (1 / 2 : ℝ) * M_3L ≤ ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
    refine le_trans ?_ hsh
    exact mul_le_mul_of_nonneg_right (by linarith) S.mass3L_pos.le
  refine ⟨hne (by linarith), ?_⟩
  calc ‖partition (Action.none G) A ν (rung k) z‖ ^ 81
      ≤ M_L ^ 81 := pow_le_pow_left₀ (norm_nonneg _) hupL 81
    _ ≤ Real.exp P_max * M_3L := S.tilted_pressure_le
    _ = (2 * Real.exp P_max) * ((1 / 2 : ℝ) * M_3L) := by ring
    _ ≤ (2 * Real.exp P_max) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖ :=
        mul_le_mul_of_nonneg_left hlow3L (by positivity)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] in

theorem paired_flow_screened_guarded [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {B P_max : ℝ} {ρ : ℕ → ℝ}
    (hshield : ∀ k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A ν k b → reading A ν k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (ρ k),
        Nonempty (PairedTorusContourShield A ν k z P_max)) :
    Guarded A ν B ρ (fun _ => 2 * Real.exp P_max) := by
  intro k b hb hB lo hi z hz
  obtain ⟨S⟩ := hshield k b hb hB lo hi z hz
  exact S.quotient_bound A

theorem gevrey_optimal_truncation {n : ℕ} (hn : 1 ≤ n) {A σ C_k y : ℝ}
    (hA : 0 < A) (_hσ : 0 ≤ σ)
    (hCk : C_k ≤ (A * ((2 * (Nat.ceil (Real.log (n : ℝ)) : ℝ) + 1) ^ σ)) ^
      (4 * Nat.ceil (Real.log (n : ℝ)) + 2))
    (hy : |y| ≤ 1 / (Real.exp 1 * A * ((2 * (Nat.ceil (Real.log (n : ℝ)) : ℝ) + 1) ^ σ))) :
    C_k * (n : ℝ) ^ 4 * |y| ^ (4 * Nat.ceil (Real.log (n : ℝ)) + 2) ≤ Real.exp (-2) ∧
      Real.exp (-2) < 1 := by
  set k : ℕ := Nat.ceil (Real.log (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hrpow_pos : 0 < (2 * (k : ℝ) + 1) ^ σ := Real.rpow_pos_of_pos hbase_pos σ
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hM_pos : 0 < A * (2 * (k : ℝ) + 1) ^ σ := mul_pos hA hrpow_pos
  have hprod_le : (A * (2 * (k : ℝ) + 1) ^ σ) * |y| ≤ Real.exp (-1) := by
    have hmul := mul_le_mul_of_nonneg_left hy hM_pos.le
    have heq : (A * (2 * (k : ℝ) + 1) ^ σ) *
        (1 / (Real.exp 1 * A * (2 * (k : ℝ) + 1) ^ σ)) = Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp [he_pos.ne', hA.ne', hrpow_pos.ne']
    linarith
  have hpow_le : C_k * |y| ^ (4 * k + 2) ≤ Real.exp (-(4 * (k : ℝ) + 2)) := by
    calc C_k * |y| ^ (4 * k + 2)
        ≤ (A * (2 * (k : ℝ) + 1) ^ σ) ^ (4 * k + 2) * |y| ^ (4 * k + 2) :=
          mul_le_mul_of_nonneg_right hCk (pow_nonneg (abs_nonneg _) _)
      _ = ((A * (2 * (k : ℝ) + 1) ^ σ) * |y|) ^ (4 * k + 2) := (mul_pow _ _ _).symm
      _ ≤ (Real.exp (-1)) ^ (4 * k + 2) :=
          pow_le_pow_left₀ (mul_nonneg hM_pos.le (abs_nonneg _)) hprod_le _
      _ = Real.exp (-(4 * (k : ℝ) + 2)) := by
          rw [← Real.exp_natCast_mul]
          congr 1; push_cast; ring
  have hn4_eq : (n : ℝ) ^ 4 = Real.exp (4 * Real.log (n : ℝ)) := by
    rw [show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hn_pos]
  have hk_ge : Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  refine ⟨?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  calc C_k * (n : ℝ) ^ 4 * |y| ^ (4 * k + 2)
      = (n : ℝ) ^ 4 * (C_k * |y| ^ (4 * k + 2)) := by ring
    _ ≤ (n : ℝ) ^ 4 * Real.exp (-(4 * (k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = Real.exp (4 * Real.log (n : ℝ)) * Real.exp (-(4 * (k : ℝ) + 2)) := by rw [hn4_eq]
    _ = Real.exp (4 * Real.log (n : ℝ) - (4 * (k : ℝ) + 2)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)

private lemma log_three_lt_three_halves : Real.log 3 < 3 / 2 := by
  have he : (2 : ℝ) + 1 / 2 < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h3 : (9 : ℝ) < Real.exp 3 := by
    have hpow : ((2 : ℝ) + 1 / 2) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hlog9 : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h3
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem gevrey_rung_radius_bound (m : ℕ) {A σ C_k y : ℝ}
    (hA : 0 < A) (hσ : 0 ≤ σ)
    (hCk : C_k ≤ (A * ((2 * (Nat.ceil (Real.log (rung (m + 1) : ℝ)) : ℝ) + 1) ^ σ)) ^
      (4 * Nat.ceil (Real.log (rung (m + 1) : ℝ)) + 2))
    (hy : |y| ≤ (1 / ((10 : ℝ) ^ σ * Real.exp 1 * A)) / ((m : ℝ) + 1) ^ σ) :
    C_k * (rung (m + 1) : ℝ) ^ 4 *
      |y| ^ (4 * Nat.ceil (Real.log (rung (m + 1) : ℝ)) + 2) ≤ Real.exp (-2) := by
  have hrung_eq : rung (m + 1) = 3 ^ (m + 2) := by unfold rung; ring
  have hrung_ge : 1 ≤ rung (m + 1) := by rw [hrung_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hlog : Real.log (rung (m + 1) : ℝ) ≤ (3 / 2 : ℝ) * ((m : ℝ) + 2) := by
    rw [hrung_eq, Nat.cast_pow, Real.log_pow]
    have hlt := log_three_lt_three_halves
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
    push_cast
    nlinarith
  have hceil_lt : (Nat.ceil (Real.log (rung (m + 1) : ℝ)) : ℝ) <
      (3 / 2 : ℝ) * ((m : ℝ) + 2) + 1 := by
    have hlog_nn : 0 ≤ Real.log (rung (m + 1) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrung_ge)
    exact (Nat.ceil_lt_add_one hlog_nn).trans_le (by linarith)
  have h2k_le : 2 * (Nat.ceil (Real.log (rung (m + 1) : ℝ)) : ℝ) + 1 ≤ 10 * ((m : ℝ) + 1) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hpow_le : (2 * (Nat.ceil (Real.log (rung (m + 1) : ℝ)) : ℝ) + 1) ^ σ ≤
      (10 : ℝ) ^ σ * ((m : ℝ) + 1) ^ σ := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h2k_le hσ
  have hy' : |y| ≤ 1 / (Real.exp 1 * A *
      ((2 * (Nat.ceil (Real.log (rung (m + 1) : ℝ)) : ℝ) + 1) ^ σ)) := by
    refine hy.trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have heA : 0 ≤ Real.exp 1 * A := by positivity
    calc Real.exp 1 * A * (2 * (Nat.ceil (Real.log (rung (m + 1) : ℝ)) : ℝ) + 1) ^ σ
        ≤ Real.exp 1 * A * ((10 : ℝ) ^ σ * ((m : ℝ) + 1) ^ σ) :=
          mul_le_mul_of_nonneg_left hpow_le heA
      _ = (10 : ℝ) ^ σ * Real.exp 1 * A * ((m : ℝ) + 1) ^ σ := by ring
  exact (gevrey_optimal_truncation hrung_ge hA hσ hCk hy').1

theorem gevrey_sigma_summability_dichotomy {r a σ : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (σ ≤ 1 → ¬ Summable (fun m : ℕ => (r / ((m : ℝ) + 1) ^ σ) / a)) ∧
    (1 < σ → Summable (fun m : ℕ => (r / ((m : ℝ) + 1) ^ σ) / a)) := by
  have heq : (fun m : ℕ => (r / ((m : ℝ) + 1) ^ σ) / a) =
      fun m : ℕ => (r / a) * ((((m + 1 : ℕ) : ℝ) ^ σ)⁻¹) := by
    funext m
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [heq]
  have hra : r / a ≠ 0 := (div_pos hr ha).ne'
  refine ⟨fun hσ hs => ?_, fun hσ => ?_⟩
  · have hs1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_mul_left_iff hra).mp hs
    have hs0 : Summable (fun m : ℕ => ((m : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mp hs1
    exact absurd (Real.summable_nat_rpow_inv.mp hs0) (not_lt.mpr hσ)
  · have hs0 : Summable (fun m : ℕ => ((m : ℝ) ^ σ)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hσ
    have hs1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr hs0
    exact hs1.mul_left (r / a)

end PairedComplexShield

section GaugePairedReached

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

theorem paired_gevrey_corridor_reached (g : Gauge)
    {A : Action g.G} (H : Torus.Sized A (Torus.haar g.G))
    {σ : ℝ} (hσ : σ ≤ 1)
    {r P_max : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A (Torus.haar g.G) k b →
      reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (PairedTorusContourShield A (Torus.haar g.G) k z (P_max B))) :
    StripResponse.Reached g A := by
  refine StripResponse.reached g H fun c hc => ?_
  have hguard : Guarded A (Torus.haar g.G) c
      (fun k => r c / ((k : ℝ) + 1) ^ σ) (fun _ => 2 * Real.exp (P_max c)) :=
    paired_flow_screened_guarded A (hshield c)
  have hρ_pos : ∀ k : ℕ, 0 < r c / ((k : ℝ) + 1) ^ σ := fun k =>
    div_pos (hr c) (Real.rpow_pos_of_pos (by positivity) σ)
  have ha_pos : ∀ _ : ℕ, 0 < 2 * Real.exp (P_max c) := fun _ => by positivity
  have hdiv : ¬ Summable (fun k : ℕ =>
      (r c / ((k : ℝ) + 1) ^ σ) / (2 * Real.exp (P_max c))) :=
    (gevrey_sigma_summability_dichotomy (hr c) (ha_pos 0)).1 hσ
  exact (StripResponse.passes_iff A c).mp
    (StripResponse.guarded_no_soft A hρ_pos ha_pos hdiv hguard ⟨hc, le_rfl⟩)

theorem block_kp_to_strip_response_reached (g : Gauge)
    {A : Action g.G} (H : Torus.Sized A (Torus.haar g.G))
    {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (hkp : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A (Torus.haar g.G) k b →
      reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
      ∃ (ρ c μ : ℝ) (L : ℕ)
        (V₁ Γ₁ V₂ Γ₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁) (_ : DecidableEq Γ₁)
        (_ : Fintype V₂) (_ : DecidableEq V₂) (_ : DecidableEq Γ₂)
        (supp₁ : Γ₁ → Finset V₁) (U₁ Λ₁ : Finset Γ₁) (w₁ : ℂ → Γ₁ → ℂ)
        (supp₂ : Γ₂ → Finset V₂) (U₂ Λ₂ : Finset Γ₂) (w₂ : ℂ → Γ₂ → ℂ),
        0 < ρ ∧ Λ₁ ⊆ U₁ ∧ Λ₂ ⊆ U₂ ∧
        (∀ γ ∈ U₁, DifferentiableOn ℂ (fun z => w₁ z γ) (ball (b : ℂ) ρ)) ∧
        (∀ γ ∈ U₂, DifferentiableOn ℂ (fun z => w₂ z γ) (ball (b : ℂ) ρ)) ∧
        (∀ z ∈ ball (b : ℂ) ρ, KPMargin supp₁ U₁ (w₁ z) c μ) ∧
        (∀ z ∈ ball (b : ℂ) ρ, KPMargin supp₂ U₂ (w₂ z) c μ) ∧
        (∀ z ∈ ball (b : ℂ) ρ, ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
          (81 : ℂ) * ∑ S ∈ (Finset.univ : Finset V₁).powerset.filter (fun S => S.card < L),
                kpCluster supp₁ (scaleW supp₁ (w₁ z) ζ) Λ₁ S =
          (1 : ℂ) * ∑ S ∈ (Finset.univ : Finset V₂).powerset.filter (fun S => S.card < L),
                kpCluster supp₂ (scaleW supp₂ (w₂ z) ζ) Λ₂ S) ∧
        (∀ x : ℝ, |x - b| < ρ →
          (81 : ℂ) * kpLog supp₁ (w₁ x) Λ₁ - (1 : ℂ) * kpLog supp₂ (w₂ x) Λ₂ =
            ((reading A (Torus.haar g.G) k x : ℝ) : ℂ)) ∧
        2 * ((81 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
          Real.exp (-(μ * (L : ℝ)))) / ρ ≤ C B * ((k : ℝ) + 1)) :
    StripResponse.Reached g A := by
  refine StripResponse.from_corridor g H (ρ := fun B k => C B * ((k : ℝ) + 1))
    (fun B k => mul_pos (hC B) (by positivity))
    (fun B => StripResponse.not_summable_linear (hC B)) fun B => ?_
  refine StripResponse.corridor_of_slopes A (fun k => mul_nonneg (hC B).le (by positivity))
    fun k b hb hB lo hi => ?_
  rcases hkp B k b hb hB lo hi with
    ⟨ρ, c, μ, L, V₁, Γ₁, V₂, Γ₂, _, _, _, _, _, _, supp₁, U₁, Λ₁, w₁, supp₂, U₂, Λ₂, w₂,
      hρ, hΛ₁, hΛ₂, hw₁, hw₂, hM₁, hM₂, hmatch, hagree, hbd⟩
  have hresp := response_bound_of_kp_cauchy A (Torus.haar g.G) k hρ hΛ₁ hΛ₂ hw₁ hw₂
    hM₁ hM₂ hmatch hagree
  exact ⟨ClayTrack.groupResponse A (Torus.haar g.G) k b,
    ClayTrack.hasDerivAt_reading_general A (Torus.haar g.G) k b, hresp.trans hbd⟩

end GaugePairedReached

section ExactSU2SL2CHomology

theorem periodic_entire_complex_shift_eq (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z) (s : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), f ((t : ℂ) + Complex.I * (s : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f (t : ℂ) := by
  let g : ℝ → ℂ := fun y => ∫ t in (0 : ℝ)..(2 * Real.pi), f ((t : ℂ) + Complex.I * (y : ℂ))
  have hderiv : ∀ y : ℝ, HasDerivAt g 0 y := by
    intro y

    let K : Set ℂ := Metric.closedBall (0 : ℂ) (2 * Real.pi + |y| + 2)
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hf'_cont : Continuous (deriv f) := (hf.contDiff (n := (2 : ℕ))).continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := (hK_comp.image hf'_cont.norm).bddAbove
    let M' : ℝ := max M 0
    have hbound : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ u ∈ Metric.ball y 1,
        ‖Complex.I * deriv f ((t : ℂ) + Complex.I * (u : ℂ))‖ ≤ M' := by
      intro t ht u hu
      have hu_abs : |u| ≤ |y| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hu
        have := abs_sub_abs_le_abs_sub u y
        linarith
      have hzK : ((t : ℂ) + Complex.I * (u : ℂ)) ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖(t : ℂ) + Complex.I * (u : ℂ)‖
            ≤ ‖(t : ℂ)‖ + ‖Complex.I * (u : ℂ)‖ := norm_add_le _ _
          _ = |t| + |u| := by rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 2 * Real.pi + (|y| + 1) := by
              rw [abs_of_nonneg ht.1]; linarith [ht.2, hu_abs]
          _ ≤ 2 * Real.pi + |y| + 2 := by linarith
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (hM ⟨_, hzK, rfl⟩).trans (le_max_left _ _)
    have hcontF : ∀ u : ℝ, Continuous (fun t : ℝ => f ((t : ℂ) + Complex.I * (u : ℂ))) := fun u =>
      hf.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    have hcontF' : Continuous (fun t : ℝ => Complex.I * deriv f ((t : ℂ) + Complex.I * (y : ℂ))) :=
      continuous_const.mul (hf'_cont.comp (Complex.continuous_ofReal.add continuous_const))
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := fun (u : ℝ) (t : ℝ) => f ((t : ℂ) + Complex.I * (u : ℂ)))
      (F' := fun (u : ℝ) (t : ℝ) => Complex.I * deriv f ((t : ℂ) + Complex.I * (u : ℂ)))
      (bound := fun _ => M')
      (Metric.ball_mem_nhds y one_pos)
      (Eventually.of_forall fun (u : ℝ) => (hcontF u).aestronglyMeasurable)
      ((hcontF y).intervalIntegrable _ _)
      hcontF'.aestronglyMeasurable
      (Eventually.of_forall fun t ht (u : ℝ) hu => by
        have ht' : t ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
          exact ⟨ht.1.le, ht.2⟩
        exact hbound t ht' u hu)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ (u : ℝ) _ => by
        have hlin : HasDerivAt (fun v : ℝ => (t : ℂ) + Complex.I * (v : ℂ)) Complex.I u := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).const_add (t : ℂ)
        have hfd := (((hf ((t : ℂ) + Complex.I * (u : ℂ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp
          u hlin.hasFDerivAt).hasDerivAt
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using hfd)

    have hftc : ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.I * deriv f ((t : ℂ) + Complex.I * (y : ℂ)) = 0 := by
      have hdt : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x : ℝ => Complex.I * f ((x : ℂ) + Complex.I * (y : ℂ)))
            (Complex.I * deriv f ((t : ℂ) + Complex.I * (y : ℂ))) t := fun t _ => by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + Complex.I * (y : ℂ)) 1 t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Complex.I * (y : ℂ))
        have hcomp := (hf ((t : ℂ) + Complex.I * (y : ℂ))).hasDerivAt.comp t hlin
        simpa using hcomp.const_mul Complex.I
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdt (hcontF'.intervalIntegrable _ _)]
      have hp := hper (Complex.I * (y : ℂ))
      rw [add_comm] at hp
      push_cast at hp
      simp [hp]
    rw [hftc] at hdiff_int
    exact hdiff_int.2
  have hconst : ∀ y : ℝ, g y = g 0 := fun y =>
    is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
      (fun u => (hderiv u).deriv) y 0
  simpa [g] using hconst s

theorem periodic_entire_nonlinear_flow_cauchy_eq (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (v v' : ℝ → ℝ) (hv_deriv : ∀ t, HasDerivAt v (v' t) t) (hv'_cont : Continuous v')
    (hv_per : v (2 * Real.pi) = v 0) (y : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        f ((t : ℂ) + Complex.I * ((y * v t : ℝ) : ℂ)) * (1 + Complex.I * ((y * v' t : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f (t : ℂ) := by
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv_deriv t).continuousAt
  have hf'_cont : Continuous (deriv f) := (hf.contDiff (n := (2 : ℕ))).continuous_deriv (by simp)
  let F : ℝ → ℝ → ℂ := fun s t =>
    f ((t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ)) * (1 + Complex.I * ((s * v' t : ℝ) : ℂ))
  let F' : ℝ → ℝ → ℂ := fun s t =>
    Complex.I * (v t : ℂ) * deriv f ((t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ)) *
        (1 + Complex.I * ((s * v' t : ℝ) : ℂ)) +
      f ((t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ)) * (Complex.I * (v' t : ℂ))
  let g : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), F s t
  have hcontF : ∀ s : ℝ, Continuous (F s) := fun s => by
    dsimp only [F]
    have hz : Continuous (fun t : ℝ => (t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hv_cont)))
    have hj : Continuous (fun t : ℝ => (1 : ℂ) + Complex.I * ((s * v' t : ℝ) : ℂ)) :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hv'_cont)))
    exact (hf.continuous.comp hz).mul hj
  have hcontF' : ∀ s : ℝ, Continuous (F' s) := fun s => by
    dsimp only [F']
    have hz : Continuous (fun t : ℝ => (t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hv_cont)))
    have hj : Continuous (fun t : ℝ => (1 : ℂ) + Complex.I * ((s * v' t : ℝ) : ℂ)) :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hv'_cont)))
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp hv_cont)).mul
        (hf'_cont.comp hz)).mul hj).add
      ((hf.continuous.comp hz).mul (continuous_const.mul (Complex.continuous_ofReal.comp hv'_cont)))
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s

    have hF'_joint : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
      dsimp only [F']
      have hz : Continuous (fun p : ℝ × ℝ =>
          (p.2 : ℂ) + Complex.I * ((p.1 * v p.2 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.mul (hv_cont.comp continuous_snd))))
      have hj : Continuous (fun p : ℝ × ℝ =>
          (1 : ℂ) + Complex.I * ((p.1 * v' p.2 : ℝ) : ℂ)) :=
        continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_fst.mul (hv'_cont.comp continuous_snd))))
      exact (((continuous_const.mul (Complex.continuous_ofReal.comp (hv_cont.comp continuous_snd))).mul
          (hf'_cont.comp hz)).mul hj).add
        ((hf.continuous.comp hz).mul
          (continuous_const.mul (Complex.continuous_ofReal.comp (hv'_cont.comp continuous_snd))))
    have hK : IsCompact ((Icc (s - 1) (s + 1)) ×ˢ (Icc (0 : ℝ) (2 * Real.pi))) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := (hK.image hF'_joint.norm).bddAbove
    let M' : ℝ := max M 0
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := F) (F' := F') (bound := fun _ => M')
      (Metric.ball_mem_nhds s one_pos)
      (Eventually.of_forall fun (u : ℝ) => (hcontF u).aestronglyMeasurable)
      ((hcontF s).intervalIntegrable _ _)
      (hcontF' s).aestronglyMeasurable
      (Eventually.of_forall fun t ht (u : ℝ) hu => by
        have ht' : t ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
          exact ⟨ht.1.le, ht.2⟩
        have hu' : u ∈ Icc (s - 1) (s + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
          exact ⟨by linarith, by linarith⟩
        exact (hM ⟨(u, t), ⟨hu', ht'⟩, rfl⟩).trans (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun t _ (u : ℝ) _ => by
        dsimp only [F, F']
        have hlin : HasDerivAt (fun r : ℝ => (t : ℂ) + Complex.I * ((r * v t : ℝ) : ℂ))
            (Complex.I * (v t : ℂ)) u := by
          have hr : HasDerivAt (fun r : ℝ => r * v t) (v t) u := by
            simpa using (hasDerivAt_id' u).mul_const (v t)
          have hc : HasDerivAt (fun r : ℝ => ((r * v t : ℝ) : ℂ)) (v t : ℂ) u := hr.ofReal_comp
          simpa using (hc.const_mul Complex.I).const_add (t : ℂ)
        have hd1 : HasDerivAt (fun r : ℝ => f ((t : ℂ) + Complex.I * ((r * v t : ℝ) : ℂ)))
            (Complex.I * (v t : ℂ) * deriv f ((t : ℂ) + Complex.I * ((u * v t : ℝ) : ℂ))) u := by
          have hfd := (((hf ((t : ℂ) + Complex.I * ((u * v t : ℝ) : ℂ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp
            u hlin.hasFDerivAt).hasDerivAt
          simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_assoc] using hfd
        have hd2 : HasDerivAt (fun r : ℝ => (1 : ℂ) + Complex.I * ((r * v' t : ℝ) : ℂ))
            (Complex.I * (v' t : ℂ)) u := by
          have hr : HasDerivAt (fun r : ℝ => r * v' t) (v' t) u := by
            simpa using (hasDerivAt_id' u).mul_const (v' t)
          have hc : HasDerivAt (fun r : ℝ => ((r * v' t : ℝ) : ℂ)) (v' t : ℂ) u := hr.ofReal_comp
          simpa using (hc.const_mul Complex.I).const_add (1 : ℂ)
        exact hd1.mul hd2)

    have hftc : ∫ t in (0 : ℝ)..(2 * Real.pi), F' s t = 0 := by
      have hdt : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x : ℝ => Complex.I * (v x : ℂ) * f ((x : ℂ) + Complex.I * ((s * v x : ℝ) : ℂ)))
            (F' s t) t := fun t _ => by
        have hdv : HasDerivAt (fun x : ℝ => Complex.I * (v x : ℂ)) (Complex.I * (v' t : ℂ)) t :=
          (hv_deriv t).ofReal_comp.const_mul Complex.I
        have hdz : HasDerivAt (fun x : ℝ => (x : ℂ) + Complex.I * ((s * v x : ℝ) : ℂ))
            (1 + Complex.I * ((s * v' t : ℝ) : ℂ)) t := by
          have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
          have h2 : HasDerivAt (fun x : ℝ => Complex.I * ((s * v x : ℝ) : ℂ))
              (Complex.I * ((s * v' t : ℝ) : ℂ)) t :=
            ((hv_deriv t).const_mul s).ofReal_comp.const_mul Complex.I
          exact h1.add h2
        have hdf : HasDerivAt (fun x : ℝ => f ((x : ℂ) + Complex.I * ((s * v x : ℝ) : ℂ)))
            ((1 + Complex.I * ((s * v' t : ℝ) : ℂ)) *
              deriv f ((t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ))) t := by
          have hfd := (((hf ((t : ℂ) + Complex.I * ((s * v t : ℝ) : ℂ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp
            t hdz.hasFDerivAt).hasDerivAt
          simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_assoc] using hfd
        convert hdv.mul hdf using 1
        dsimp only [F']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdt ((hcontF' s).intervalIntegrable _ _)]
      have hp := hper (Complex.I * ((s * v 0 : ℝ) : ℂ))
      rw [add_comm] at hp
      push_cast at hp
      rw [hv_per]
      simp [hp]
    rw [hftc] at hdiff_int
    exact hdiff_int.2
  have hconst : ∀ s : ℝ, g s = g 0 := fun s =>
    is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
      (fun u => (hderiv u).deriv) s 0
  simpa [g, F] using hconst y

theorem su2_weyl_nonlinear_luscher_cauchy_eq (w : ℂ) (v v' : ℝ → ℝ)
    (hv_deriv : ∀ t, HasDerivAt v (v' t) t) (hv'_cont : Continuous v')
    (hv_per : v (2 * Real.pi) = v 0) (y : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-w * (1 - Complex.cos ((t : ℂ) + Complex.I * ((y * v t : ℝ) : ℂ)))) *
          Complex.sin ((t : ℂ) + Complex.I * ((y * v t : ℝ) : ℂ)) ^ 2 *
          (1 + Complex.I * ((y * v' t : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-w * (1 - Complex.cos (t : ℂ))) * Complex.sin (t : ℂ) ^ 2 := by
  let f : ℂ → ℂ := fun z => Complex.exp (-w * (1 - Complex.cos z)) * Complex.sin z ^ 2
  have hf : Differentiable ℂ f := by
    intro z; unfold f; fun_prop
  have hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z := by
    intro z
    unfold f
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi := by push_cast; rfl
    rw [h2pi, Complex.cos_add_two_pi, Complex.sin_add_two_pi]
  simpa [f] using periodic_entire_nonlinear_flow_cauchy_eq f hf hper v v' hv_deriv hv'_cont hv_per y

def su2ComplexLinkAction {L T : ℕ} [NeZero L] [NeZero T]
    (e₀ : Link4 L T) (a : Fin 3) (z : ℂ) (U : Config4 L T) : ℂ :=
  ((wilsonAction4 1 U - linkPlaqSum4 U e₀ : ℝ) : ℂ) +
    Complex.cos z * (linkPlaqSum4 U e₀ : ℂ) +
    Complex.sin z * (qdot (imagUnit a * U e₀).1 (stapleSum4 U e₀) : ℂ)

theorem su2_4d_complex_link_cauchy_eq {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (e₀ : Link4 L T) (a : Fin 3) (w : ℂ)
    (s : Config4 L T → ℝ) (hs_cont : Continuous s)
    (hs_inv : ∀ (h : SU2) (U : Config4 L T), s (singleLinkMul e₀ h U) = s U) :
    ∫ U : Config4 L T, Complex.exp (w * (wilsonAction4 1 U : ℂ)) ∂configHaar4 L T =
      ∫ U : Config4 L T, Complex.exp (w * su2ComplexLinkAction e₀ a (Complex.I * (s U : ℂ)) U)
        ∂configHaar4 L T := by

  have hshift_real : ∀ (t : ℝ) (z : ℂ) (U : Config4 L T),
      su2ComplexLinkAction e₀ a z (singleLinkMul e₀ (rotPath a t) U) =
        su2ComplexLinkAction e₀ a ((t : ℂ) + z) U := by
    intro t z U
    have hact := wilsonAction4_singleLinkMul hL hT e₀ (rotPath a t) U
    have hst := stapleSum4_singleLinkMul hL hT e₀ (rotPath a t) U
    have hlink : linkPlaqSum4 (singleLinkMul e₀ (rotPath a t) U) e₀ =
        Real.cos t * linkPlaqSum4 U e₀ +
          Real.sin t * qdot (imagUnit a * U e₀).1 (stapleSum4 U e₀) := by
      unfold linkPlaqSum4
      rw [hst]
      simp only [singleLinkMul, ↓reduceIte, qdot_rotPath_mul]
    have him : qdot (imagUnit a * (singleLinkMul e₀ (rotPath a t) U) e₀).1
        (stapleSum4 (singleLinkMul e₀ (rotPath a t) U) e₀) =
        Real.cos t * qdot (imagUnit a * U e₀).1 (stapleSum4 U e₀) -
          Real.sin t * linkPlaqSum4 U e₀ := by
      rw [hst]
      simp only [singleLinkMul, ↓reduceIte, qdot_imagUnit_rotPath_mul]
      rfl
    have hbase : wilsonAction4 1 (singleLinkMul e₀ (rotPath a t) U) -
        linkPlaqSum4 (singleLinkMul e₀ (rotPath a t) U) e₀ =
        wilsonAction4 1 U - linkPlaqSum4 U e₀ := by
      rw [hact, hlink]
      have hq : qdot (rotPath a t * U e₀).1 (stapleSum4 U e₀) =
          Real.cos t * linkPlaqSum4 U e₀ +
            Real.sin t * qdot (imagUnit a * U e₀).1 (stapleSum4 U e₀) :=
        qdot_rotPath_mul a t (U e₀) (stapleSum4 U e₀)
      rw [hq]; ring
    unfold su2ComplexLinkAction
    rw [hbase, hlink, him, Complex.cos_add, Complex.sin_add]
    set R0 : ℂ := ((wilsonAction4 1 U - linkPlaqSum4 U e₀ : ℝ) : ℂ)
    set A0 : ℂ := (linkPlaqSum4 U e₀ : ℂ)
    set B0 : ℂ := (qdot (imagUnit a * U e₀).1 (stapleSum4 U e₀) : ℂ)
    have hct : ((Real.cos t : ℝ) : ℂ) = Complex.cos (t : ℂ) := Complex.ofReal_cos t
    have hst' : ((Real.sin t : ℝ) : ℂ) = Complex.sin (t : ℂ) := Complex.ofReal_sin t
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, hct, hst']
    change R0 + Complex.cos z * (Complex.cos (t : ℂ) * A0 + Complex.sin (t : ℂ) * B0) +
        Complex.sin z * (Complex.cos (t : ℂ) * B0 - Complex.sin (t : ℂ) * A0) =
      R0 + (Complex.cos (t : ℂ) * Complex.cos z - Complex.sin (t : ℂ) * Complex.sin z) * A0 +
        (Complex.sin (t : ℂ) * Complex.cos z + Complex.cos (t : ℂ) * Complex.sin z) * B0
    ring

  have hact_cont : Continuous (fun U : Config4 L T => wilsonAction4 1 U) := by
    unfold wilsonAction4
    refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
    have hhol : Continuous (fun U : Config4 L T => plaquetteHol4 U x p.1 p.2) := by
      unfold plaquetteHol4
      exact (((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
        (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv
    exact (continuous_su2_coord 0).comp hhol
  have hA_cont : Continuous (fun U : Config4 L T => linkPlaqSum4 U e₀) :=
    continuous_linkPlaqSum4 e₀
  have hB_cont : Continuous (fun U : Config4 L T => qdot (imagUnit a * U e₀).1 (stapleSum4 U e₀)) :=
    continuous_qdot_stapleSum4 e₀ (imagUnit a)
  let G : ℝ → ℝ → Config4 L T → ℂ := fun lam t U =>
    Complex.exp (w * su2ComplexLinkAction e₀ a ((t : ℂ) + Complex.I * ((lam * s U : ℝ) : ℂ)) U)
  have hG_cont : ∀ lam : ℝ, Continuous (fun p : ℝ × Config4 L T => G lam p.1 p.2) := fun lam => by
    have hz : Continuous (fun p : ℝ × Config4 L T =>
        (p.1 : ℂ) + Complex.I * ((lam * s p.2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (hs_cont.comp continuous_snd))))
    have hR : Continuous (fun p : ℝ × Config4 L T =>
        ((wilsonAction4 1 p.2 - linkPlaqSum4 p.2 e₀ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hact_cont.sub hA_cont).comp continuous_snd)
    have hAc : Continuous (fun p : ℝ × Config4 L T => (linkPlaqSum4 p.2 e₀ : ℂ)) :=
      Complex.continuous_ofReal.comp (hA_cont.comp continuous_snd)
    have hBc : Continuous (fun p : ℝ × Config4 L T =>
        (qdot (imagUnit a * p.2 e₀).1 (stapleSum4 p.2 e₀) : ℂ)) :=
      Complex.continuous_ofReal.comp (hB_cont.comp continuous_snd)
    exact (continuous_const.mul ((hR.add ((Complex.continuous_cos.comp hz).mul hAc)).add
      ((Complex.continuous_sin.comp hz).mul hBc))).cexp

  have hG_t_eq : ∀ (lam t : ℝ),
      ∫ U : Config4 L T, G lam t U ∂configHaar4 L T =
        ∫ U : Config4 L T, G lam 0 U ∂configHaar4 L T := by
    intro lam t
    have hmp := measurePreserving_singleLinkMulEquiv e₀ (rotPath a t)
    rw [← hmp.integral_comp' (g := fun U => G lam 0 U)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [G]
    rw [singleLinkMulEquiv_apply, hs_inv, hshift_real]
    simp

  have havg : ∀ lam : ℝ,
      (2 * Real.pi : ℂ) * (∫ U : Config4 L T, G lam 0 U ∂configHaar4 L T) =
        ∫ U : Config4 L T, (∫ t in (0 : ℝ)..(2 * Real.pi), G lam t U) ∂configHaar4 L T := by
    intro lam
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have h1 : (2 * Real.pi : ℂ) * (∫ U : Config4 L T, G lam 0 U ∂configHaar4 L T) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), (∫ U : Config4 L T, G lam t U ∂configHaar4 L T) := by
      simp_rw [hG_t_eq lam]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast; rfl
    rw [h1, intervalIntegral.integral_of_le h2pi_nn]
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hcomp_prod : IsCompact ((Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.univ : Set (Config4 L T))) :=
      isCompact_Icc.prod isCompact_univ
    have hint_prod : Integrable (Function.uncurry (G lam))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (configHaar4 L T)) := by
      have hio : IntegrableOn (Function.uncurry (G lam))
          ((Ioc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.univ : Set (Config4 L T)))
          (volume.prod (configHaar4 L T)) :=
        ((hG_cont lam).continuousOn.integrableOn_compact hcomp_prod).mono_set
          (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
      rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hio
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact (intervalIntegral.integral_of_le h2pi_nn).symm

  have hinner : ∀ U : Config4 L T,
      ∫ t in (0 : ℝ)..(2 * Real.pi), G 1 t U = ∫ t in (0 : ℝ)..(2 * Real.pi), G 0 t U := by
    intro U
    let fU : ℂ → ℂ := fun z => Complex.exp (w * su2ComplexLinkAction e₀ a z U)
    have hfU : Differentiable ℂ fU := by
      intro z
      unfold fU su2ComplexLinkAction
      fun_prop
    have hperU : ∀ z : ℂ, fU (z + (2 * Real.pi : ℝ)) = fU z := by
      intro z
      unfold fU su2ComplexLinkAction
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi := by push_cast; rfl
      rw [h2pi, Complex.cos_add_two_pi, Complex.sin_add_two_pi]
    simpa [G, fU] using periodic_entire_complex_shift_eq fU hfU hperU (s U)
  have hmul_eq : (2 * Real.pi : ℂ) * (∫ U : Config4 L T, G 1 0 U ∂configHaar4 L T) =
      (2 * Real.pi : ℂ) * (∫ U : Config4 L T, G 0 0 U ∂configHaar4 L T) := by
    rw [havg 1, havg 0]
    exact integral_congr_ae (Eventually.of_forall hinner)
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have heq := mul_left_cancel₀ h2pi_ne hmul_eq
  have hG0 : (fun U : Config4 L T => G 0 0 U) =
      fun U => Complex.exp (w * (wilsonAction4 1 U : ℂ)) := by
    funext U
    dsimp only [G, su2ComplexLinkAction]
    simp
  have hG1 : (fun U : Config4 L T => G 1 0 U) =
      fun U => Complex.exp (w * su2ComplexLinkAction e₀ a (Complex.I * (s U : ℂ)) U) := by
    funext U
    dsimp only [G]
    simp
  rw [hG0, hG1] at heq
  exact heq.symm

end ExactSU2SL2CHomology

section SU2IBPKernel

def su2PlaqNu (β x : ℝ) : ℝ :=
  Real.exp (β * x) * Real.sqrt (1 - x ^ 2)

def su2PlaqZ (β : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, su2PlaqNu β y

def su2PlaqMean (β : ℝ) : ℝ :=
  (∫ y in (-1 : ℝ)..1, y * su2PlaqNu β y) / su2PlaqZ β

def su2IBPKernel (β x : ℝ) : ℝ :=
  (∫ y in (-1 : ℝ)..x, (su2PlaqMean β - y) * su2PlaqNu β y) / ((1 - x ^ 2) * su2PlaqNu β x)

lemma continuous_su2PlaqNu (β : ℝ) : Continuous (su2PlaqNu β) :=
  (continuous_const.mul continuous_id).rexp.mul (continuous_const.sub (continuous_id.pow 2)).sqrt

lemma su2PlaqNu_nonneg (β x : ℝ) : 0 ≤ su2PlaqNu β x :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma su2PlaqNu_pos (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < su2PlaqNu β x := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr h1)

lemma su2PlaqZ_pos (β : ℝ) : 0 < su2PlaqZ β := by
  unfold su2PlaqZ
  exact intervalIntegral.integral_pos (by norm_num) (continuous_su2PlaqNu β).continuousOn
    (fun x _ => su2PlaqNu_nonneg β x) ⟨0, ⟨by norm_num, by norm_num⟩, su2PlaqNu_pos β ⟨by norm_num, by norm_num⟩⟩

lemma su2PlaqMean_mem_Ioo (β : ℝ) : su2PlaqMean β ∈ Ioo (-1 : ℝ) 1 := by
  have hZ := su2PlaqZ_pos β
  have hint_nu : IntervalIntegrable (su2PlaqNu β) volume (-1) 1 :=
    (continuous_su2PlaqNu β).intervalIntegrable _ _
  have hint_ynu : IntervalIntegrable (fun y => y * su2PlaqNu β y) volume (-1) 1 :=
    (continuous_id.mul (continuous_su2PlaqNu β)).intervalIntegrable _ _
  have hlt1 : ∫ y in (-1 : ℝ)..1, (1 - y) * su2PlaqNu β y > 0 :=
    intervalIntegral.integral_pos (by norm_num)
      ((continuous_const.sub continuous_id).mul (continuous_su2PlaqNu β)).continuousOn
      (fun y hy => mul_nonneg (by linarith [hy.2]) (su2PlaqNu_nonneg β y))
      ⟨0, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) (su2PlaqNu_pos β ⟨by norm_num, by norm_num⟩)⟩
  have hgt_m1 : ∫ y in (-1 : ℝ)..1, (y + 1) * su2PlaqNu β y > 0 :=
    intervalIntegral.integral_pos (by norm_num)
      ((continuous_id.add continuous_const).mul (continuous_su2PlaqNu β)).continuousOn
      (fun y hy => mul_nonneg (by linarith [hy.1]) (su2PlaqNu_nonneg β y))
      ⟨0, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) (su2PlaqNu_pos β ⟨by norm_num, by norm_num⟩)⟩
  have h1eq : (∫ y in (-1 : ℝ)..1, (1 - y) * su2PlaqNu β y) =
      su2PlaqZ β - ∫ y in (-1 : ℝ)..1, y * su2PlaqNu β y := by
    have hpt : (fun y => (1 - y) * su2PlaqNu β y) = fun y => su2PlaqNu β y - y * su2PlaqNu β y := by
      funext y; ring
    rw [hpt, intervalIntegral.integral_sub hint_nu hint_ynu]; rfl
  have h2eq : (∫ y in (-1 : ℝ)..1, (y + 1) * su2PlaqNu β y) =
      (∫ y in (-1 : ℝ)..1, y * su2PlaqNu β y) + su2PlaqZ β := by
    have hpt : (fun y => (y + 1) * su2PlaqNu β y) = fun y => y * su2PlaqNu β y + su2PlaqNu β y := by
      funext y; ring
    rw [hpt, intervalIntegral.integral_add hint_ynu hint_nu]; rfl
  unfold su2PlaqMean
  constructor
  · rw [lt_div_iff₀ hZ]; linarith
  · rw [div_lt_iff₀ hZ]; linarith

lemma hasDerivAt_su2PlaqFactor (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => (1 - y ^ 2) * su2PlaqNu β y)
      ((β * (1 - x ^ 2) - 3 * x) * su2PlaqNu β x) x := by
  have h1pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hd1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)
    convert h using 1; ring
  have hdexp : HasDerivAt (fun y : ℝ => Real.exp (β * y)) (β * Real.exp (β * x)) x := by
    have h := ((hasDerivAt_id' x).const_mul β).exp
    convert h using 1; ring
  have hdsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    hd1.sqrt h1pos.ne'
  have hdnu : HasDerivAt (su2PlaqNu β)
      (β * Real.exp (β * x) * Real.sqrt (1 - x ^ 2) +
        Real.exp (β * x) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hdexp.mul hdsqrt
  have hprod := hd1.mul hdnu
  convert hprod using 1
  unfold su2PlaqNu
  have hsq : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1pos).ne'
  field_simp [hsq]
  rw [Real.sq_sqrt h1pos.le]
  ring

theorem su2IBPKernel_ode (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∃ h' : ℝ, HasDerivAt (su2IBPKernel β) h' x ∧
      (1 - x ^ 2) * h' + (β * (1 - x ^ 2) - 3 * x) * su2IBPKernel β x = su2PlaqMean β - x := by
  have h1pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hnu_pos : 0 < su2PlaqNu β x := su2PlaqNu_pos β hx
  have hden_pos : 0 < (1 - x ^ 2) * su2PlaqNu β x := mul_pos h1pos hnu_pos
  have hnum_cont : Continuous (fun y => (su2PlaqMean β - y) * su2PlaqNu β y) :=
    (continuous_const.sub continuous_id).mul (continuous_su2PlaqNu β)
  have hd_num : HasDerivAt (fun t => ∫ y in (-1 : ℝ)..t, (su2PlaqMean β - y) * su2PlaqNu β y)
      ((su2PlaqMean β - x) * su2PlaqNu β x) x :=
    intervalIntegral.integral_hasDerivAt_right (hnum_cont.intervalIntegrable _ _)
      (hnum_cont.stronglyMeasurableAtFilter _ _) hnum_cont.continuousAt
  have hd_den := hasDerivAt_su2PlaqFactor β hx
  have hd_h := hd_num.div hd_den hden_pos.ne'
  refine ⟨_, hd_h, ?_⟩
  have hmul : ((1 - x ^ 2) * su2PlaqNu β x) *
      ((((su2PlaqMean β - x) * su2PlaqNu β x) * ((1 - x ^ 2) * su2PlaqNu β x) -
        (∫ y in (-1 : ℝ)..x, (su2PlaqMean β - y) * su2PlaqNu β y) *
          ((β * (1 - x ^ 2) - 3 * x) * su2PlaqNu β x)) /
        ((1 - x ^ 2) * su2PlaqNu β x) ^ 2) +
      ((β * (1 - x ^ 2) - 3 * x) * su2PlaqNu β x) * su2IBPKernel β x =
      (su2PlaqMean β - x) * su2PlaqNu β x := by
    unfold su2IBPKernel
    field_simp [hden_pos.ne']
    ring
  have hfac : su2PlaqNu β x * ((1 - x ^ 2) *
      ((((su2PlaqMean β - x) * su2PlaqNu β x) * ((1 - x ^ 2) * su2PlaqNu β x) -
        (∫ y in (-1 : ℝ)..x, (su2PlaqMean β - y) * su2PlaqNu β y) *
          ((β * (1 - x ^ 2) - 3 * x) * su2PlaqNu β x)) /
        ((1 - x ^ 2) * su2PlaqNu β x) ^ 2) +
      (β * (1 - x ^ 2) - 3 * x) * su2IBPKernel β x) =
      su2PlaqNu β x * (su2PlaqMean β - x) := by
    linarith
  exact mul_left_cancel₀ hnu_pos.ne' hfac

private lemma integral_sign_change_nonneg {q : ℝ → ℝ} (hq : ContinuousOn q (Icc (-1) 1))
    (htot : ∫ y in (-1 : ℝ)..1, q y = 0)
    (hcross : ∃ x₀ : ℝ, (∀ y ∈ Icc (-1 : ℝ) 1, y ≤ x₀ → 0 ≤ q y) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, x₀ ≤ y → q y ≤ 0))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 ≤ ∫ y in (-1 : ℝ)..x, q y := by
  rcases hcross with ⟨x₀, hpos, hneg⟩
  by_cases hle : x ≤ x₀
  · exact intervalIntegral.integral_nonneg hx.1 fun y hy => hpos y ⟨hy.1, hy.2.trans hx.2⟩ (hy.2.trans hle)
  · push Not at hle
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (-1 : ℝ)) (b := x) (c := 1)
      ((hq.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      ((hq.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
    have htail : ∫ y in x..1, q y ≤ 0 := by
      have hneg_nn : 0 ≤ ∫ y in x..1, -q y :=
        intervalIntegral.integral_nonneg hx.2 fun y hy =>
          neg_nonneg.mpr (hneg y ⟨hx.1.trans hy.1, hy.2⟩ (hle.le.trans hy.1))
      rw [intervalIntegral.integral_neg] at hneg_nn
      linarith
    linarith

private lemma su2Plaq_centered_integral_zero (β : ℝ) :
    ∫ y in (-1 : ℝ)..1, (su2PlaqMean β - y) * su2PlaqNu β y = 0 := by
  have hint1 : IntervalIntegrable (fun y => su2PlaqMean β * su2PlaqNu β y) volume (-1) 1 :=
    (continuous_const.mul (continuous_su2PlaqNu β)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y => y * su2PlaqNu β y) volume (-1) 1 :=
    (continuous_id.mul (continuous_su2PlaqNu β)).intervalIntegrable _ _
  have hpt : (fun y => (su2PlaqMean β - y) * su2PlaqNu β y) =
      fun y => su2PlaqMean β * su2PlaqNu β y - y * su2PlaqNu β y := by funext y; ring
  rw [hpt, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  change su2PlaqMean β * su2PlaqZ β - ∫ y in (-1 : ℝ)..1, y * su2PlaqNu β y = 0
  unfold su2PlaqMean
  rw [div_mul_cancel₀ _ (su2PlaqZ_pos β).ne', sub_self]

theorem su2IBPKernel_bounds {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 - su2PlaqMean β) / 3 ∧
      (1 - su2PlaqMean β) / 3 ≤ su2IBPKernel β x ∧
      su2IBPKernel β x ≤ (1 + su2PlaqMean β) / 3 ∧
      β * (1 + x) * su2IBPKernel β x ≤ 1 := by
  have hr := su2PlaqMean_mem_Ioo β
  have h1pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hden_pos : 0 < (1 - x ^ 2) * su2PlaqNu β x := mul_pos h1pos (su2PlaqNu_pos β hx)

  have hftc_trial : ∀ (W R : ℝ → ℝ), ContinuousOn W (Icc (-1) 1) → ContinuousOn R (Icc (-1) 1) →
      W (-1) = 0 → W 1 = 0 →
      (∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt W (R y) y) →
      (∀ t ∈ Icc (-1 : ℝ) 1, ∫ y in (-1 : ℝ)..t, R y = W t) ∧
      ∫ y in (-1 : ℝ)..1, R y = 0 := by
    intro W R hWc hRc hWm hWp hd
    have hI : ∀ t ∈ Icc (-1 : ℝ) 1, ∫ y in (-1 : ℝ)..t, R y = W t := fun t ht => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hWc.mono (Icc_subset_Icc le_rfl ht.2))
        (fun y hy => hd y ⟨hy.1, hy.2.trans_le ht.2⟩)
        ((hRc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      rw [hWm, sub_zero] at h
      exact h
    exact ⟨hI, by rw [hI 1 ⟨by norm_num, le_rfl⟩, hWp]⟩

  have hconst_diff : ∀ c : ℝ,
      let R : ℝ → ℝ := fun y => (c * (β * (1 - y ^ 2) - 3 * y) + y - su2PlaqMean β) * su2PlaqNu β y
      (∫ y in (-1 : ℝ)..1, R y = 0) ∧
      (∫ y in (-1 : ℝ)..x, R y = (1 - x ^ 2) * su2PlaqNu β x * (c - su2IBPKernel β x)) := by
    intro c R
    let W : ℝ → ℝ := fun y => c * ((1 - y ^ 2) * su2PlaqNu β y)
    let R0 : ℝ → ℝ := fun y => c * ((β * (1 - y ^ 2) - 3 * y) * su2PlaqNu β y)
    have hftc := hftc_trial W R0
      (continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).mul
        (continuous_su2PlaqNu β))).continuousOn
      (continuous_const.mul (((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).sub
        (continuous_const.mul continuous_id)).mul (continuous_su2PlaqNu β))).continuousOn
      (by simp [W]) (by simp [W])
      (fun y hy => (hasDerivAt_su2PlaqFactor β hy).const_mul c)
    have hsplit : ∀ t ∈ Icc (-1 : ℝ) 1,
        ∫ y in (-1 : ℝ)..t, R y =
          (∫ y in (-1 : ℝ)..t, R0 y) - ∫ y in (-1 : ℝ)..t, (su2PlaqMean β - y) * su2PlaqNu β y := by
      intro t _
      have hpt : R = fun y => R0 y - (su2PlaqMean β - y) * su2PlaqNu β y := by
        funext y; dsimp only [R, R0]; ring
      rw [hpt, intervalIntegral.integral_sub]
      · exact (continuous_const.mul (((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).sub
          (continuous_const.mul continuous_id)).mul (continuous_su2PlaqNu β))).intervalIntegrable _ _
      · exact ((continuous_const.sub continuous_id).mul (continuous_su2PlaqNu β)).intervalIntegrable _ _
    refine ⟨?_, ?_⟩
    · rw [hsplit 1 ⟨by norm_num, le_rfl⟩, hftc.2, su2Plaq_centered_integral_zero β, sub_self]
    · rw [hsplit x ⟨hx.1.le, hx.2.le⟩, hftc.1 x ⟨hx.1.le, hx.2.le⟩]
      dsimp only [W]; unfold su2IBPKernel
      set Ix := ∫ y in (-1 : ℝ)..x, (su2PlaqMean β - y) * su2PlaqNu β y
      set D0 := (1 - x ^ 2) * su2PlaqNu β x
      field_simp [hden_pos.ne']

  have hlow : (1 - su2PlaqMean β) / 3 ≤ su2IBPKernel β x := by
    let c : ℝ := (1 - su2PlaqMean β) / 3
    have hc_pos : 0 < c := by dsimp [c]; linarith [hr.2]
    obtain ⟨htot, heval⟩ := hconst_diff c
    let q : ℝ → ℝ := fun y => -((c * (β * (1 - y ^ 2) - 3 * y) + y - su2PlaqMean β) * su2PlaqNu β y)
    have hq_fac : ∀ y, q y = (1 - y) * (su2PlaqMean β - β * c * (1 + y)) * su2PlaqNu β y := by
      intro y; dsimp only [q, c]; ring
    have hq_cont : ContinuousOn q (Icc (-1) 1) := by
      have hqc : Continuous q := by
        have : q = fun y => (1 - y) * (su2PlaqMean β - β * c * (1 + y)) * su2PlaqNu β y :=
          funext hq_fac
        rw [this]
        exact ((continuous_const.sub continuous_id).mul
          (continuous_const.sub (continuous_const.mul (continuous_const.add continuous_id)))).mul
          (continuous_su2PlaqNu β)
      exact hqc.continuousOn
    have hq_tot : ∫ y in (-1 : ℝ)..1, q y = 0 := by
      dsimp only [q]; rw [intervalIntegral.integral_neg, htot, neg_zero]
    have hq_nn : 0 ≤ ∫ y in (-1 : ℝ)..x, q y := by
      refine integral_sign_change_nonneg hq_cont hq_tot ?_ ⟨hx.1.le, hx.2.le⟩
      refine ⟨su2PlaqMean β / (β * c) - 1, fun y hy hle => ?_, fun y hy hge => ?_⟩
      · rw [hq_fac]
        have hβc : 0 < β * c := mul_pos hβ hc_pos
        have h1 : 0 ≤ su2PlaqMean β - β * c * (1 + y) := by
          have := mul_le_mul_of_nonneg_left (show 1 + y ≤ su2PlaqMean β / (β * c) by linarith) hβc.le
          rw [mul_div_cancel₀ _ hβc.ne'] at this; linarith
        exact mul_nonneg (mul_nonneg (by linarith [hy.2]) h1) (su2PlaqNu_nonneg β y)
      · rw [hq_fac]
        have hβc : 0 < β * c := mul_pos hβ hc_pos
        have h1 : su2PlaqMean β - β * c * (1 + y) ≤ 0 := by
          have := mul_le_mul_of_nonneg_left (show su2PlaqMean β / (β * c) ≤ 1 + y by linarith) hβc.le
          rw [mul_div_cancel₀ _ hβc.ne'] at this; linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.2]) h1) (su2PlaqNu_nonneg β y)
    have hneg_eq : ∫ y in (-1 : ℝ)..x, q y =
        -((1 - x ^ 2) * su2PlaqNu β x * (c - su2IBPKernel β x)) := by
      dsimp only [q]; rw [intervalIntegral.integral_neg, heval]
    rw [hneg_eq] at hq_nn
    have hle : c - su2IBPKernel β x ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hpos := mul_pos hden_pos hgt
      linarith
    dsimp only [c] at hle; linarith

  have hup : su2IBPKernel β x ≤ (1 + su2PlaqMean β) / 3 := by
    let c : ℝ := (1 + su2PlaqMean β) / 3
    have hc_pos : 0 < c := by dsimp [c]; linarith [hr.1]
    obtain ⟨htot, heval⟩ := hconst_diff c
    let q : ℝ → ℝ := fun y => (c * (β * (1 - y ^ 2) - 3 * y) + y - su2PlaqMean β) * su2PlaqNu β y
    have hq_fac : ∀ y, q y = (1 + y) * (β * c * (1 - y) - su2PlaqMean β) * su2PlaqNu β y := by
      intro y; dsimp only [q, c]; ring
    have hq_cont : ContinuousOn q (Icc (-1) 1) := by
      have hqc : Continuous q := by
        have : q = fun y => (1 + y) * (β * c * (1 - y) - su2PlaqMean β) * su2PlaqNu β y :=
          funext hq_fac
        rw [this]
        exact ((continuous_const.add continuous_id).mul
          ((continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const)).mul
          (continuous_su2PlaqNu β)
      exact hqc.continuousOn
    have hq_nn : 0 ≤ ∫ y in (-1 : ℝ)..x, q y := by
      refine integral_sign_change_nonneg hq_cont htot ?_ ⟨hx.1.le, hx.2.le⟩
      refine ⟨1 - su2PlaqMean β / (β * c), fun y hy hle => ?_, fun y hy hge => ?_⟩
      · rw [hq_fac]
        have hβc : 0 < β * c := mul_pos hβ hc_pos
        have h1 : 0 ≤ β * c * (1 - y) - su2PlaqMean β := by
          have := mul_le_mul_of_nonneg_left (show su2PlaqMean β / (β * c) ≤ 1 - y by linarith) hβc.le
          rw [mul_div_cancel₀ _ hβc.ne'] at this; linarith
        exact mul_nonneg (mul_nonneg (by linarith [hy.1]) h1) (su2PlaqNu_nonneg β y)
      · rw [hq_fac]
        have hβc : 0 < β * c := mul_pos hβ hc_pos
        have h1 : β * c * (1 - y) - su2PlaqMean β ≤ 0 := by
          have := mul_le_mul_of_nonneg_left (show 1 - y ≤ su2PlaqMean β / (β * c) by linarith) hβc.le
          rw [mul_div_cancel₀ _ hβc.ne'] at this; linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1]) h1) (su2PlaqNu_nonneg β y)
    rw [heval] at hq_nn
    have hge : 0 ≤ c - su2IBPKernel β x := by
      by_contra hlt; push Not at hlt
      have hneg := mul_neg_of_pos_of_neg hden_pos hlt
      linarith
    dsimp only [c] at hge; linarith

  have hwk : β * (1 + x) * su2IBPKernel β x ≤ 1 := by
    let W : ℝ → ℝ := fun y => (1 - y) * su2PlaqNu β y / β
    let R0 : ℝ → ℝ := fun y => ((1 - y) - (1 + 2 * y) / (β * (1 + y))) * su2PlaqNu β y

    have hdW : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt W (((1 - y) - (1 + 2 * y) / (β * (1 + y))) * su2PlaqNu β y) y := by
      intro y hy
      have h1pos_y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1y_pos : 0 < 1 + y := by linarith [hy.1]
      have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
        have h := (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)
        convert h using 1; norm_num
      have hdexp : HasDerivAt (fun t : ℝ => Real.exp (β * t)) (β * Real.exp (β * y)) y := by
        have h := ((hasDerivAt_id' y).const_mul β).exp; convert h using 1; ring
      have hdsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
          ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2))) y := by
        have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * y) y := by
          have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).pow 2)
          convert h using 1; ring
        exact hq.sqrt h1pos_y.ne'
      have hdnu : HasDerivAt (su2PlaqNu β)
          (β * Real.exp (β * y) * Real.sqrt (1 - y ^ 2) +
            Real.exp (β * y) * ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2)))) y :=
        hdexp.mul hdsq
      have hdm := (hd1.mul hdnu).div_const β
      convert hdm using 1
      unfold su2PlaqNu
      have hsq_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1pos_y).ne'
      have hsq2 : Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) = 1 - y ^ 2 := Real.mul_self_sqrt h1pos_y.le
      field_simp [hβ.ne', h1y_pos.ne', hsq_ne]
      nlinarith [hsq2]

    let D : ℝ → ℝ := fun t => W t - ∫ y in (-1 : ℝ)..t, (su2PlaqMean β - y) * su2PlaqNu β y
    have hD_cont : Continuous D := by
      have hW_cont : Continuous W :=
        ((continuous_const.sub continuous_id).mul (continuous_su2PlaqNu β)).div_const β
      have hI_cont : Continuous (fun t => ∫ y in (-1 : ℝ)..t, (su2PlaqMean β - y) * su2PlaqNu β y) :=
        intervalIntegral.continuous_primitive
          (fun a b => ((continuous_const.sub continuous_id).mul (continuous_su2PlaqNu β)).intervalIntegrable a b) (-1)
      exact hW_cont.sub hI_cont
    have hDm1 : D (-1) = 0 := by simp [D, W, su2PlaqNu]
    have hDp1 : D 1 = 0 := by simp [D, W, su2Plaq_centered_integral_zero β]
    have hdD : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt D ((1 - su2PlaqMean β - (1 + 2 * y) / (β * (1 + y))) * su2PlaqNu β y) y := by
      intro y hy
      have hnum_cont : Continuous (fun z => (su2PlaqMean β - z) * su2PlaqNu β z) :=
        (continuous_const.sub continuous_id).mul (continuous_su2PlaqNu β)
      have hdI : HasDerivAt (fun t => ∫ z in (-1 : ℝ)..t, (su2PlaqMean β - z) * su2PlaqNu β z)
          ((su2PlaqMean β - y) * su2PlaqNu β y) y :=
        intervalIntegral.integral_hasDerivAt_right (hnum_cont.intervalIntegrable _ _)
          (hnum_cont.stronglyMeasurableAtFilter _ _) hnum_cont.continuousAt
      convert (hdW y hy).sub hdI using 1
      ring

    have hD_nn : 0 ≤ D x := by
      by_contra hneg; push Not at hneg

      obtain ⟨xstar, hxstar_mem, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hD_cont.continuousOn
      have hDxstar_neg : D xstar < 0 := lt_of_le_of_lt (hmin ⟨hx.1.le, hx.2.le⟩) hneg
      have hxstar_ne_m1 : xstar ≠ -1 := fun h => by rw [h, hDm1] at hDxstar_neg; exact lt_irrefl 0 hDxstar_neg
      have hxstar_ne_p1 : xstar ≠ 1 := fun h => by rw [h, hDp1] at hDxstar_neg; exact lt_irrefl 0 hDxstar_neg
      have hxstar_ioo : xstar ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hxstar_mem.1 hxstar_ne_m1.symm, lt_of_le_of_ne hxstar_mem.2 hxstar_ne_p1⟩

      have hloc : IsLocalMin D xstar :=
        hmin.isLocalMin (Icc_mem_nhds hxstar_ioo.1 hxstar_ioo.2)
      have hd0 : (1 - su2PlaqMean β - (1 + 2 * xstar) / (β * (1 + xstar))) *
          su2PlaqNu β xstar = 0 :=
        (hdD xstar hxstar_ioo).deriv ▸ hloc.deriv_eq_zero
      have hf0 : 1 - su2PlaqMean β - (1 + 2 * xstar) / (β * (1 + xstar)) = 0 :=
        (mul_eq_zero.mp hd0).resolve_right (su2PlaqNu_pos β hxstar_ioo).ne'

      have hanti : AntitoneOn D (Icc xstar 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc xstar 1)
        · exact hD_cont.continuousOn
        · intro y hy
          rw [interior_Icc] at hy
          exact (hdD y ⟨hxstar_ioo.1.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 := ⟨hxstar_ioo.1.trans hy.1, hy.2⟩
          rw [(hdD y hy_ioo).deriv]
          have h1y : 0 < 1 + y := by linarith [hy_ioo.1]
          have h1xs : 0 < 1 + xstar := by linarith [hxstar_ioo.1]
          have hdiff : (1 - su2PlaqMean β - (1 + 2 * y) / (β * (1 + y))) -
              (1 - su2PlaqMean β - (1 + 2 * xstar) / (β * (1 + xstar))) =
              (xstar - y) / (β * (1 + y) * (1 + xstar)) := by
            field_simp [hβ.ne', h1y.ne', h1xs.ne']; ring
          have hle0 : 1 - su2PlaqMean β - (1 + 2 * y) / (β * (1 + y)) ≤ 0 := by
            have hneg_frac : (xstar - y) / (β * (1 + y) * (1 + xstar)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [hy.1]) (by positivity)
            linarith
          exact mul_nonpos_of_nonpos_of_nonneg hle0 (su2PlaqNu_nonneg β y)
      have hle_end := hanti (left_mem_Icc.mpr hxstar_ioo.2.le)
        (right_mem_Icc.mpr hxstar_ioo.2.le) hxstar_ioo.2.le
      rw [hDp1] at hle_end
      linarith

    dsimp only [D, W] at hD_nn
    unfold su2IBPKernel
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hnu_pos : 0 < su2PlaqNu β x := su2PlaqNu_pos β hx
    have hmul : β * (1 + x) * ((∫ y in (-1 : ℝ)..x, (su2PlaqMean β - y) * su2PlaqNu β y) /
        ((1 - x ^ 2) * su2PlaqNu β x)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hden_pos]
      have h1 : β * (∫ y in (-1 : ℝ)..x, (su2PlaqMean β - y) * su2PlaqNu β y) ≤
          (1 - x) * su2PlaqNu β x := by
        have := mul_le_mul_of_nonneg_left (sub_nonneg.mp hD_nn) hβ.le
        rwa [mul_div_cancel₀ _ hβ.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left h1 h1x.le
      have hfac : (1 + x) * ((1 - x) * su2PlaqNu β x) = (1 - x ^ 2) * su2PlaqNu β x := by ring
      linarith
    exact hmul
  exact ⟨by linarith [hr.2], hlow, hup, hwk⟩

end SU2IBPKernel

section LocalizedLieFrameRiccati

variable {Link A : Type} [Fintype Link] [DecidableEq Link] [CommRing A] [Algebra ℝ A]

def linkSymHess {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (e : Link) : ℝ :=
  (∑ a : Fin d, ∑ b : Fin d,
    C.avg ((C.X (e, a) (C.X (e, b) f) + C.X (e, b) (C.X (e, a) f)) *
           (C.X (e, a) (C.X (e, b) f) + C.X (e, b) (C.X (e, a) f)))) / 4

def linkCrossHess {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (e : Link) : ℝ :=
  ∑ e' ∈ Finset.univ.erase e, ∑ a : Fin d, ∑ b : Fin d,
    C.avg (C.X (e', b) (C.X (e, a) f) * C.X (e', b) (C.X (e, a) f))

def linkGradSq {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (e : Link) : ℝ :=
  ∑ a : Fin d, C.avg (C.X (e, a) f * C.X (e, a) f)

def linkLapAvg {d : ℕ} (C : Core (LieAxis Link d) A) (V : A) (e : Link) : ℝ :=
  ∑ a : Fin d, C.avg (C.X (e, a) (C.X (e, a) V))

omit [DecidableEq Link] in
lemma linkSymHess_nonneg {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (e : Link) :
    0 ≤ linkSymHess C f e :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _) (by norm_num)

lemma linkCrossHess_nonneg {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (e : Link) :
    0 ≤ linkCrossHess C f e :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _

omit [DecidableEq Link] in
lemma linkGradSq_nonneg {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (e : Link) :
    0 ≤ linkGradSq C f e :=
  Finset.sum_nonneg fun _ _ => C.pos _

omit [DecidableEq Link] in

theorem lieFrame_link_casimir {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (f : A) (e : Link) :
    ∑ a : Fin d, ∑ b : Fin d, lieComm C f (e, a) (e, b) ^ 2 =
      cA • ∑ a : Fin d, C.X (e, a) f * C.X (e, a) f := by
  simp_rw [hF.bracket]
  have hexp : ∀ a b : Fin d,
      (∑ c : Fin d, (L.bracket (eVec a) (eVec b) c) • C.X (e, c) f) ^ 2 =
      ∑ c : Fin d, ∑ c' : Fin d,
        (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
          (C.X (e, c) f * C.X (e, c') f) := by
    intro a b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_mul_smul_comm]
  simp_rw [hexp]
  calc ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ c' : Fin d,
          (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
            (C.X (e, c) f * C.X (e, c') f)
      = ∑ c : Fin d, ∑ c' : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
            (C.X (e, c) f * C.X (e, c') f) := by
          trans ∑ a : Fin d, ∑ c : Fin d, ∑ c' : Fin d, ∑ b : Fin d,
              (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
                (C.X (e, c) f * C.X (e, c') f)
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c : Fin d, ∑ c' : Fin d,
          (∑ a : Fin d, ∑ b : Fin d,
            L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
            (C.X (e, c) f * C.X (e, c') f) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
          simp_rw [← Finset.sum_smul]
    _ = ∑ c : Fin d, ∑ c' : Fin d,
          (if c = c' then cA else 0) • (C.X (e, c) f * C.X (e, c') f) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
          rw [structure_const_casimir_sum hcas c c']
    _ = cA • ∑ c : Fin d, C.X (e, c) f * C.X (e, c) f := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro c' _ hne; simp [Ne.symm hne]
          · simp

theorem lieFrame_link_local_riccati_tax {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (e : Link) :
    linkSymHess C C.ℓ e + linkCrossHess C C.ℓ e + (cA / 4) * linkGradSq C C.ℓ e =
      (1 / 2 : ℝ) * linkLapAvg C C.V e := by

  have hraw_e : ∑ a : Fin d, C.raw C.ℓ (e, a) = (1 / 2 : ℝ) * linkLapAvg C C.V e := by
    unfold Core.raw linkLapAvg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc := C.contact (e, a)
    unfold Core.score Core.force at hc
    rw [map_neg, map_neg, neg_neg] at hc
    linarith

  have hsplit : ∑ a : Fin d, C.raw C.ℓ (e, a) =
      (∑ a : Fin d, ∑ b : Fin d, C.avg (C.X (e, b) (C.X (e, a) C.ℓ) * C.X (e, b) (C.X (e, a) C.ℓ))) +
      linkCrossHess C C.ℓ e := by
    unfold Core.raw grad linkCrossHess
    simp_rw [map_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (a : Fin d) (e' : Link) =>
        ∑ b : Fin d, C.avg (C.X (e', b) (C.X (e, a) C.ℓ) * C.X (e', b) (C.X (e, a) C.ℓ)))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]

  have hsame :
      ∑ a : Fin d, ∑ b : Fin d, C.avg (C.X (e, b) (C.X (e, a) C.ℓ) * C.X (e, b) (C.X (e, a) C.ℓ)) =
      linkSymHess C C.ℓ e + (cA / 4) * linkGradSq C C.ℓ e := by
    let dx := fun a b : Fin d => C.X (e, a) (C.X (e, b) C.ℓ)
    have hpt : ∀ a b : Fin d,
        C.avg ((dx a b + dx b a) * (dx a b + dx b a)) + C.avg (lieComm C C.ℓ (e, a) (e, b) ^ 2) =
        2 * C.avg (dx a b * dx a b) + 2 * C.avg (dx b a * dx b a) := fun a b => by
      rw [← map_add, show (dx a b + dx b a) * (dx a b + dx b a) + lieComm C C.ℓ (e, a) (e, b) ^ 2 =
          (dx a b * dx a b + dx a b * dx a b) + (dx b a * dx b a + dx b a * dx b a) by
            unfold dx lieComm; ring, map_add, map_add, map_add]
      ring
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => hpt a b
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcomm_sum :
        ∑ a : Fin d, ∑ b : Fin d, C.avg (lieComm C C.ℓ (e, a) (e, b) ^ 2) =
        cA * linkGradSq C C.ℓ e := by
      have hcas_e := congrArg C.avg (lieFrame_link_casimir hF hcas C.ℓ e)
      simp only [map_sum, map_smul, smul_eq_mul] at hcas_e
      exact hcas_e
    have hsw : ∑ a : Fin d, ∑ b : Fin d, C.avg (dx a b * dx a b) =
        ∑ a : Fin d, ∑ b : Fin d, C.avg (dx b a * dx b a) := Finset.sum_comm
    rw [hcomm_sum, hsw] at hsum
    unfold linkSymHess
    dsimp only [dx] at hsum
    linarith
  linarith

theorem lieFrame_local_bochner_certified {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (S : LieAxis Link d → Finset (LieAxis Link d)) (f : A)
    (hd : ∀ i, 0 < C.localStiff i (S i)) :
    lieBending C f + (cA / 4) * C.avg (grad C.X f f) -
        2 * ∑ i : LieAxis Link d, C.localUpper f i (S i) ≤
      C.avg (C.H f * C.H f) := by
  have hbal := LieFrame.balance hF hcas f
  have hmix : ∑ i : LieAxis Link d, C.mixed f i ≤
      ∑ i : LieAxis Link d, C.localUpper f i (S i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [C.mixed_split f i (S i)]
    unfold Core.localUpper
    exact add_le_add (C.localMixed_le f i (S i) (hd i)) (C.farMixed_le f i (S i))
  linarith

omit [DecidableEq Link] in

theorem lieFrame_screened_first_residual {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) {v₀ lamV : ℝ}
    (hchar : lap C.X C.V = v₀ • (1 : A) - lamV • C.V) (i : LieAxis Link d) :
    C.H (lamV • C.X i C.ℓ + C.X i C.V) = (2 : ℝ) • grad C.X C.ℓ (C.force i) := by
  have hX1 : C.X i (1 : A) = 0 := by
    have hp := C.product i 1 1; simp only [mul_one, one_mul] at hp
    have h0 : C.X i 1 + C.X i 1 - C.X i 1 = C.X i 1 - C.X i 1 := by rw [← hp]
    simpa using h0
  have heig : lap C.X (C.X i C.V) = -(lamV • C.X i C.V) := by
    rw [← lieFrame_comm_lap_zero hF C.V i, hchar, map_sub, map_smul, map_smul, hX1, smul_zero, zero_sub]
  have hsrc : C.H (C.X i C.ℓ) = -C.X i C.V := C.source i
  have hH_add : C.H (lamV • C.X i C.ℓ + C.X i C.V) =
      lamV • C.H (C.X i C.ℓ) + C.H (C.X i C.V) := by
    unfold Core.H lap grad
    simp only [map_add, map_smul, mul_add, Algebra.mul_smul_comm, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rw [smul_sub, smul_neg, smul_add]
    abel
  have hH_XV : C.H (C.X i C.V) = lamV • C.X i C.V + (2 : ℝ) • grad C.X C.ℓ (C.force i) := by
    unfold Core.H Core.force grad
    rw [heig, neg_neg, two_smul]
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib]
    abel
  rw [hH_add, hsrc, hH_XV, smul_neg, neg_add_cancel_left]

theorem lieFrame_screened_farContact_le {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) {v₀ lamV : ℝ}
    (hchar : lap C.X C.V = v₀ • (1 : A) - lamV • C.V)
    (i : LieAxis Link d) (S₁ : Finset (LieAxis Link d))
    (hsupp : ∀ j ∉ S₁, C.X j (C.X i C.V) = 0) :
    lamV ^ 2 * C.farContact i S₁ ≤
      2 * C.avg ((lamV • C.X i C.ℓ + C.X i C.V) * grad C.X C.ℓ (C.force i)) := by
  let r : A := lamV • C.X i C.ℓ + C.X i C.V
  have hfar_eq : lamV ^ 2 * C.farContact i S₁ =
      ∑ j ∈ S₁ᶜ, C.avg (C.X j r * C.X j r) := by
    unfold Core.farContact Core.score
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_out : j ∉ S₁ := Finset.mem_compl.mp hj
    have hXr : C.X j r = lamV • C.X j (C.X i C.ℓ) := by
      dsimp only [r]
      rw [map_add, map_smul, hsupp j hj_out, add_zero]
    rw [hXr, smul_mul_smul_comm, map_smul, smul_eq_mul, sq]
  have hsub_le : ∑ j ∈ S₁ᶜ, C.avg (C.X j r * C.X j r) ≤
      ∑ j : LieAxis Link d, C.avg (C.X j r * C.X j r) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => C.pos _
  have hdir_eq : ∑ j : LieAxis Link d, C.avg (C.X j r * C.X j r) =
      2 * C.avg (r * grad C.X C.ℓ (C.force i)) := by
    have h1 : ∑ j : LieAxis Link d, C.avg (C.X j r * C.X j r) = C.avg (grad C.X r r) := by
      unfold grad; rw [map_sum]
    rw [h1, ← core_H_dirichlet C r r]
    dsimp only [r]
    rw [lieFrame_screened_first_residual hF hchar i, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  rw [hfar_eq]
  exact hsub_le.trans_eq hdir_eq

end LocalizedLieFrameRiccati

section UVScreenedThermalCharacteristics

theorem uv_screened_thermal_characteristic_propagation {ι : Type*} [Fintype ι]
    {E E' : ι → ℝ → ℝ} {σ c₀ α t₀ β₀ β₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hβ : β₀ ≤ β₁)
    (hdE : ∀ j s, s ∈ Icc β₀ β₁ → HasDerivAt (E j) (E' j s) s)
    (huv : ∀ j s, s ∈ Icc β₀ β₁ →
      -((2 * σ + 2 * Real.sqrt (c₀ / α ^ 3)) * E j s) ≤ E' j s) :
    let γ : ℝ := 2 * σ + 2 * Real.sqrt (c₀ / α ^ 3)
    Real.log (1 + ∑ j : ι, Real.exp (-(t₀ * Real.exp (γ * (β₁ - β₀)) * E j β₁))) ≤
      Real.log (1 + ∑ j : ι, Real.exp (-(t₀ * E j β₀))) := by
  intro γ
  have hΓ : ∀ s ∈ Icc β₀ β₁, HasDerivAt (fun u : ℝ => γ * u) γ s := fun s _ => by
    simpa using (hasDerivAt_id' s).const_mul γ
  have hres := spectral_thermal_characteristic_of_softening_bound
    (E := E) (E' := E') (Γ := fun u => γ * u) (γ := fun _ => γ)
    ht₀ hβ hdE hΓ huv
  simpa [mul_sub] using hres

end UVScreenedThermalCharacteristics

end YMMassGap.QuantumRigidity.MultiscaleComplexRiccati
