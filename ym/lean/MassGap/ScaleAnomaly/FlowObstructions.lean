module

public import MassGap.ScaleAnomaly.NonlocalStrain
public import MassGap.ScaleAnomaly.CorridorEndpoints
public import MassGap.Compensation.NonlocalSemigroup
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators
open MeasureTheory Set Filter Topology Real Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.ScaleAnomaly

section LiouvilleJarzynski

theorem wilson_flow_liouville_jacobian_exact {J U Pflow : ℝ → ℝ} {cF T : ℝ} (hT : 0 ≤ T)
    (hJ0 : J 0 = 0) (hU0 : U 0 = 0)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivAt J (-4 * cF * Pflow t) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U (Pflow t) t) :
    J T = -4 * cF * U T ∧ Real.exp (J T) = Real.exp (-4 * cF * U T) := by
  let g : ℝ → ℝ := fun t => J t + 4 * cF * U t
  have hg_deriv : ∀ t ∈ Icc 0 T, HasDerivAt g 0 t := by
    intro t ht
    have h1 := (hJ t ht).add ((hU t ht).const_mul (4 * cF))
    refine h1.congr_deriv ?_
    ring
  have hg_eq : g T = g 0 := by
    by_cases h0 : T = 0
    · rw [h0]
    · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm h0)
      have hcont : ContinuousOn g (Icc 0 T) := fun t ht =>
        (hg_deriv t ht).continuousAt.continuousWithinAt
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun _ => (0 : ℝ)) hTpos hcont (fun t ht => hg_deriv t (Ioo_subset_Icc_self ht))
      have hsub : (g T - g 0) / (T - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hsub
      rcases hsub with hsub0 | hT0
      · linarith
      · exact absurd hT0 hTpos.ne'
  have hJT : J T = -4 * cF * U T := by
    dsimp only [g] at hg_eq
    rw [hJ0, hU0] at hg_eq
    linarith
  exact ⟨hJT, congrArg Real.exp hJT⟩

theorem wilson_flow_jarzynski_kl_and_sd_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {P P_T u_T lapU : Ω → ℝ} {β cF : ℝ} (hβ : 0 < β)
    (hP : Integrable P μ) (hPT : Integrable P_T μ) (hu : Integrable u_T μ)
    (hexp_int : Integrable (fun ω => Real.exp (β * (P_T ω - P ω) - 4 * cF * β * u_T ω)) μ)
    (hmono : ∀ ω, P ω ≤ P_T ω)
    (hjarz : ∫ ω, Real.exp (β * (P_T ω - P ω) - 4 * cF * β * u_T ω) ∂μ = 1)
    (hsd : -(∫ ω, lapU ω ∂μ) = ∫ ω, (P_T ω - P ω) ∂μ) :
    0 ≤ -(∫ ω, lapU ω ∂μ) ∧
    -(∫ ω, lapU ω ∂μ) = ∫ ω, (P_T ω - P ω) ∂μ ∧
    ∫ ω, (P_T ω - P ω) ∂μ ≤ 4 * cF * ∫ ω, u_T ω ∂μ := by
  have hnonneg : 0 ≤ ∫ ω, (P_T ω - P ω) ∂μ :=
    integral_nonneg fun ω => sub_nonneg.mpr (hmono ω)
  let Z : Ω → ℝ := fun ω => β * (P_T ω - P ω) - 4 * cF * β * u_T ω
  have hZ_int : Integrable Z μ :=
    ((hPT.sub hP).const_mul β).sub (hu.const_mul (4 * cF * β))
  have hlin_le : ∀ ω, Z ω + 1 ≤ Real.exp (Z ω) := fun ω => Real.add_one_le_exp (Z ω)
  have hint_le : ∫ ω, (Z ω + 1) ∂μ ≤ ∫ ω, Real.exp (Z ω) ∂μ :=
    integral_mono (hZ_int.add (integrable_const (1 : ℝ))) hexp_int hlin_le
  rw [integral_add hZ_int (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul,
    hjarz] at hint_le
  have hZ_nonpos : ∫ ω, Z ω ∂μ ≤ 0 := by linarith
  have hZ_eval : ∫ ω, Z ω ∂μ =
      β * ∫ ω, (P_T ω - P ω) ∂μ - 4 * cF * β * ∫ ω, u_T ω ∂μ := by
    dsimp only [Z]
    have h1 : Integrable (fun ω => β * (P_T ω - P ω)) μ := (hPT.sub hP).const_mul β
    have h2 : Integrable (fun ω => 4 * cF * β * u_T ω) μ := hu.const_mul (4 * cF * β)
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
  rw [hZ_eval] at hZ_nonpos
  refine ⟨by linarith, hsd, ?_⟩
  have hmul : β * ∫ ω, (P_T ω - P ω) ∂μ ≤ β * (4 * cF * ∫ ω, u_T ω ∂μ) := by linarith
  exact le_of_mul_le_mul_left hmul hβ

end LiouvilleJarzynski

section GeneralizedIWF

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

private lemma lieDiv_grad_wilson {d : ℕ} (C : Core (LieAxis Link d) A)
    {P : A} {β : ℝ} (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P) (u : A) :
    -lieDiv C (fun i => C.X i u) = -lap C.X u - β • grad C.X P u := by
  have hpos : lieDiv C (fun i => C.X i u) = lap C.X u + β • grad C.X P u := by
    unfold lieDiv lap grad
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hscore i]
    have h2 : (2 : ℝ) • (((β / 2) • C.X i P) * C.X i u) = β • (C.X i P * C.X i u) := by
      rw [smul_mul_assoc, smul_smul]; congr 1; ring
    rw [h2]
  rw [hpos]; abel

private lemma avg_lieDiv_zero {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) :
    C.avg (lieDiv C v) = 0 := by
  have hibp := lieDiv_ibp C (1 : A) v
  rw [one_mul] at hibp
  have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
    have h := C.product i 1 1; simpa using h
  simp [hX1] at hibp
  exact hibp

theorem generalized_time_dependent_iwf_continuity {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P F_0 F_T D_T u_T : A} {β : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (htelescope : grad C.X P u_T = (1 / β) • (F_T - F_0 - D_T)) :
    let v_T : LieAxis Link d → A := fun i => C.X i u_T
    (-lieDiv C v_T = (F_0 - F_T) + (D_T - lap C.X u_T)) ∧
    (C.avg (F_T - F_0) = C.avg (D_T - lap C.X u_T)) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (F_0 - C.avg F_0 • (1 : A))) =
        -strainForm C v_T h +
        C.avg ((grad C.X h h - f • (h * h)) * (F_T - C.avg F_T • (1 : A))) -
        C.avg ((grad C.X h h - f • (h * h)) *
          ((D_T - lap C.X u_T) - C.avg (D_T - lap C.X u_T) • (1 : A)))) := by
  intro v_T
  have hdiv : -lieDiv C v_T = (F_0 - F_T) + (D_T - lap C.X u_T) := by
    rw [lieDiv_grad_wilson C hscore u_T, htelescope, smul_smul,
      show β * (1 / β) = 1 by field_simp [hβ], one_smul]
    abel
  have havg : C.avg (F_T - F_0) = C.avg (D_T - lap C.X u_T) := by
    have h0 : C.avg (-lieDiv C v_T) = 0 := by rw [map_neg, avg_lieDiv_zero, neg_zero]
    rw [hdiv, map_add, map_sub] at h0
    rw [map_sub]
    linarith
  have havg_F0 : C.avg F_0 = C.avg F_T - C.avg (D_T - lap C.X u_T) := by
    rw [map_sub] at havg; linarith
  have hcont_c : lieDiv C v_T =
      -((F_0 - C.avg F_0 • (1 : A)) -
        (F_T - C.avg F_T • (1 : A)) +
        ((D_T - lap C.X u_T) - C.avg (D_T - lap C.X u_T) • (1 : A))) := by
    have h1 : -lieDiv C v_T =
        (F_0 - C.avg F_0 • (1 : A)) -
        (F_T - C.avg F_T • (1 : A)) +
        ((D_T - lap C.X u_T) - C.avg (D_T - lap C.X u_T) • (1 : A)) := by
      rw [hdiv, havg_F0, sub_smul]
      abel
    have := congrArg Neg.neg h1
    simpa using this
  refine ⟨hdiv, havg, fun {h f} heig => ?_⟩
  have htot := lieFrame_coupling_flow_strain hF v_T heig hcont_c
  rw [mul_add, mul_sub, map_add, map_sub] at htot
  linarith

theorem langevin_pullback_cancels_laplacian_iff {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P F_T D_T u_T : A} {β : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (htelescope : grad C.X P u_T = (1 / β) • (F_T - P - D_T)) :
    (D_T = lap C.X u_T ↔ -lieDiv C (fun i => C.X i u_T) = P - F_T) ∧
    (D_T = lap C.X u_T ↔ C.H u_T = P - F_T) := by
  have hdiv := (generalized_time_dependent_iwf_continuity hF hβ hscore htelescope).1
  have hH_eq : C.H u_T = -lieDiv C (fun i => C.X i u_T) := by
    rw [lieDiv_grad_wilson C hscore u_T]
    unfold Core.H
    have hgrad : grad C.X C.ℓ u_T + grad C.X C.ℓ u_T = β • grad C.X P u_T := by
      unfold grad
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hscore i, smul_mul_assoc, ← add_smul]
      congr 1; ring
    change -lap C.X u_T - (grad C.X C.ℓ u_T + grad C.X C.ℓ u_T) = -lap C.X u_T - β • grad C.X P u_T
    rw [hgrad]
  have hiff1 : D_T = lap C.X u_T ↔ -lieDiv C (fun i => C.X i u_T) = P - F_T := by
    rw [hdiv]
    constructor
    · intro h; rw [h, sub_self, add_zero]
    · intro h
      have h0 : D_T - lap C.X u_T = 0 := by
        have := congrArg (fun z => z - (P - F_T)) h
        simpa using this
      exact sub_eq_zero.mp h0
  rw [hH_eq]
  exact ⟨hiff1, hiff1⟩

theorem damped_iwf_continuity_and_strain_split {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P u_α : A} {β α : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hdamp : grad C.X P u_α = (1 / β) • (-P + (α * β) • u_α)) :
    let v_α : LieAxis Link d → A := fun i => C.X i u_α
    (-lieDiv C v_α + (α * β) • u_α = P - lap C.X u_α) ∧
    ((α * β) * C.avg u_α = C.avg P - C.avg (lap C.X u_α)) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v_α h +
        (α * β) * C.avg ((grad C.X h h - f • (h * h)) * (u_α - C.avg u_α • (1 : A))) +
        C.avg ((grad C.X h h - f • (h * h)) * (lap C.X u_α - C.avg (lap C.X u_α) • (1 : A)))) := by
  intro v_α
  have hdiv_raw : -lieDiv C v_α = P - (α * β) • u_α - lap C.X u_α := by
    rw [lieDiv_grad_wilson C hscore u_α, hdamp, smul_smul,
      show β * (1 / β) = 1 by field_simp [hβ], one_smul]
    abel
  have hdiv : -lieDiv C v_α + (α * β) • u_α = P - lap C.X u_α := by
    rw [hdiv_raw]; abel
  have havg : (α * β) * C.avg u_α = C.avg P - C.avg (lap C.X u_α) := by
    have h0 : C.avg (-lieDiv C v_α) = 0 := by rw [map_neg, avg_lieDiv_zero, neg_zero]
    rw [hdiv_raw, map_sub, map_sub, map_smul, smul_eq_mul] at h0
    linarith
  have havg_P : C.avg P = (α * β) * C.avg u_α + C.avg (lap C.X u_α) := by linarith
  have hcont_c : lieDiv C v_α =
      -((P - C.avg P • (1 : A)) -
        (α * β) • (u_α - C.avg u_α • (1 : A)) -
        (lap C.X u_α - C.avg (lap C.X u_α) • (1 : A))) := by
    have h1 : -lieDiv C v_α =
        (P - C.avg P • (1 : A)) -
        (α * β) • (u_α - C.avg u_α • (1 : A)) -
        (lap C.X u_α - C.avg (lap C.X u_α) • (1 : A)) := by
      rw [hdiv_raw, havg_P, add_smul, smul_sub, smul_smul]
      abel
    have := congrArg Neg.neg h1
    simpa using this
  refine ⟨hdiv, havg, fun {h f} heig => ?_⟩
  have htot := lieFrame_coupling_flow_strain hF v_α heig hcont_c
  rw [mul_sub, mul_sub, map_sub, map_sub, Algebra.mul_smul_comm, map_smul, smul_eq_mul] at htot
  linarith

theorem iterated_iwf_telescoping {d : ℕ} (C : Core (LieAxis Link d) A)
    (M : ℕ) (P : A) (u R_T : ℕ → A)
    (h0 : -lieDiv C (fun i => C.X i (u 0)) = P - R_T 0 - lap C.X (u 0))
    (hstep : ∀ m : ℕ, m < M →
      -lieDiv C (fun i => C.X i (u (m + 1))) = lap C.X (u m) - R_T (m + 1) - lap C.X (u (m + 1))) :
    -lieDiv C (fun i => C.X i (∑ m ∈ Finset.range (M + 1), u m)) =
      P - (∑ m ∈ Finset.range (M + 1), R_T m) - lap C.X (u M) := by
  have hlin : ∀ n : ℕ,
      -lieDiv C (fun i => C.X i (∑ m ∈ Finset.range (n + 1), u m)) =
        ∑ m ∈ Finset.range (n + 1), (-lieDiv C (fun i => C.X i (u m))) := by
    intro n
    unfold lieDiv
    rw [← Finset.sum_neg_distrib]
    have hinner : ∀ i : LieAxis Link d,
        -(C.X i (C.X i (∑ m ∈ Finset.range (n + 1), u m)) +
          (2 : ℝ) • (C.X i C.ℓ * C.X i (∑ m ∈ Finset.range (n + 1), u m))) =
        ∑ m ∈ Finset.range (n + 1),
          -(C.X i (C.X i (u m)) + (2 : ℝ) • (C.X i C.ℓ * C.X i (u m))) := by
      intro i
      simp only [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_neg_distrib]
  rw [hlin M]
  clear hlin
  induction M with
  | zero =>
    simpa [Finset.sum_range_one] using h0
  | succ k ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [ih (fun m hm => hstep m (Nat.lt_trans hm (Nat.lt_succ_self k))),
      hstep k (Nat.lt_succ_self k)]
    abel

end GeneralizedIWF

section SaddleObstructions

def iwfPotential1D (β T φ : ℝ) : ℝ :=
  (1 / β) * Real.log (Real.cosh T + Real.sinh T * Real.cos φ)

def iwfGrad1D (β T φ : ℝ) : ℝ :=
  -(Real.sinh T * Real.sin φ) / (β * (Real.cosh T + Real.sinh T * Real.cos φ))

def iwfHess1D (β T φ : ℝ) : ℝ :=
  -(Real.sinh T * (Real.cosh T * Real.cos φ + Real.sinh T)) /
    (β * (Real.cosh T + Real.sinh T * Real.cos φ) ^ 2)

def iwfLapSU2 (β T φ : ℝ) : ℝ :=
  iwfHess1D β T φ + 2 * (Real.cos φ / Real.sin φ) * iwfGrad1D β T φ

lemma iwf_denom_pos (T φ : ℝ) : 0 < Real.cosh T + Real.sinh T * Real.cos φ := by
  have hcosh : 0 < Real.cosh T := Real.cosh_pos T
  have hlt : |Real.sinh T| < Real.cosh T := by
    have hsq : Real.sinh T ^ 2 < Real.cosh T ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq T
      linarith
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh.le] at h1
  have habs : |Real.sinh T * Real.cos φ| ≤ |Real.sinh T| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)
  have hneg : -|Real.sinh T| ≤ Real.sinh T * Real.cos φ :=
    (neg_le_neg habs).trans (neg_abs_le _)
  linarith

theorem exact_circle_su2_iwf_closed_form_and_saddle_blowup {β : ℝ} (hβ : β ≠ 0) (T : ℝ) :
    (∀ φ : ℝ, HasDerivAt (iwfPotential1D β T) (iwfGrad1D β T φ) φ) ∧
    (∀ φ : ℝ, HasDerivAt (iwfGrad1D β T) (iwfHess1D β T φ) φ) ∧
    (∀ φ : ℝ, (-Real.sin φ) * iwfGrad1D β T φ =
      (1 / β) * ((Real.cosh T * Real.cos φ + Real.sinh T) /
        (Real.cosh T + Real.sinh T * Real.cos φ) - Real.cos φ)) ∧
    (iwfHess1D β T 0 = -(1 - Real.exp (-2 * T)) / (2 * β)) ∧
    (iwfHess1D β T Real.pi = (Real.exp (2 * T) - 1) / (2 * β)) := by
  have hd1 : ∀ φ : ℝ, HasDerivAt (iwfPotential1D β T) (iwfGrad1D β T φ) φ := by
    intro φ
    have hpos := iwf_denom_pos T φ
    have hd_den : HasDerivAt (fun x => Real.cosh T + Real.sinh T * Real.cos x)
        (-(Real.sinh T * Real.sin φ)) φ := by
      have h := ((Real.hasDerivAt_cos φ).const_mul (Real.sinh T)).const_add (Real.cosh T)
      refine h.congr_deriv ?_; ring
    have hd_log := (hd_den.log hpos.ne').const_mul (1 / β)
    refine hd_log.congr_deriv ?_
    unfold iwfGrad1D
    field_simp [hβ, hpos.ne']
  have hd2 : ∀ φ : ℝ, HasDerivAt (iwfGrad1D β T) (iwfHess1D β T φ) φ := by
    intro φ
    have hpos := iwf_denom_pos T φ
    have hnum : HasDerivAt (fun x => -(Real.sinh T * Real.sin x))
        (-(Real.sinh T * Real.cos φ)) φ := by
      have h := ((Real.hasDerivAt_sin φ).const_mul (Real.sinh T)).neg
      refine h.congr_deriv ?_; ring
    have hden : HasDerivAt (fun x => β * (Real.cosh T + Real.sinh T * Real.cos x))
        (-(β * Real.sinh T * Real.sin φ)) φ := by
      have h := (((Real.hasDerivAt_cos φ).const_mul (Real.sinh T)).const_add (Real.cosh T)).const_mul β
      refine h.congr_deriv ?_; ring
    have hquot := hnum.div hden (mul_ne_zero hβ hpos.ne')
    refine hquot.congr_deriv ?_
    unfold iwfHess1D
    have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    field_simp [hβ, hpos.ne']
    linear_combination -Real.sinh T ^ 2 * htrig
  have htelesc : ∀ φ : ℝ, (-Real.sin φ) * iwfGrad1D β T φ =
      (1 / β) * ((Real.cosh T * Real.cos φ + Real.sinh T) /
        (Real.cosh T + Real.sinh T * Real.cos φ) - Real.cos φ) := by
    intro φ
    have hpos := iwf_denom_pos T φ
    unfold iwfGrad1D
    have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    field_simp [hβ, hpos.ne']
    linear_combination Real.sinh T * htrig
  have h0 : iwfHess1D β T 0 = -(1 - Real.exp (-2 * T)) / (2 * β) := by
    unfold iwfHess1D
    simp only [Real.cos_zero, mul_one]
    have hcs : Real.cosh T + Real.sinh T = Real.exp T := Real.cosh_add_sinh T
    have hsinh : Real.sinh T = (Real.exp T - Real.exp (-T)) / 2 := Real.sinh_eq T
    have hexp_pos : Real.exp T ≠ 0 := (Real.exp_pos T).ne'
    have hsub : Real.exp (-2 * T) = Real.exp (-T) / Real.exp T := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hcs, hsinh, hsub]
    field_simp [hβ, hexp_pos]
  have hpi : iwfHess1D β T Real.pi = (Real.exp (2 * T) - 1) / (2 * β) := by
    unfold iwfHess1D
    simp only [Real.cos_pi, mul_neg_one]
    have hcs : Real.cosh T + -Real.sinh T = Real.exp (-T) := by
      simpa [sub_eq_add_neg] using Real.cosh_sub_sinh T
    have hnum_eq : -Real.cosh T + Real.sinh T = -Real.exp (-T) := by linarith
    have hsinh : Real.sinh T = (Real.exp T - Real.exp (-T)) / 2 := Real.sinh_eq T
    have hexp_pos : Real.exp (-T) ≠ 0 := (Real.exp_pos (-T)).ne'
    have hsub : Real.exp (2 * T) = Real.exp T / Real.exp (-T) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hcs, hnum_eq, hsinh, hsub]
    field_simp [hβ, hexp_pos]
  exact ⟨hd1, hd2, htelesc, h0, hpi⟩

theorem iwf_saddle_l2_laplacian_blowup_even_on_su2 {β T : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) :
    let a := Real.pi - Real.exp (-T)
    let b := Real.pi - (1 / 2) * Real.exp (-T)
    (a < b ∧ 0 < a ∧ b < Real.pi) ∧
    (Real.exp (-β) / (4096 * β ^ 2) * Real.exp (3 * T) ≤
      ∫ φ in a..b, (iwfHess1D β T φ) ^ 2 * Real.exp (β * Real.cos φ)) ∧
    (Real.exp (-β) / (4096 * Real.pi ^ 2 * β ^ 2) * Real.exp T ≤
      ∫ φ in a..b, (iwfLapSU2 β T φ) ^ 2 * Real.sin φ ^ 2 * Real.exp (β * Real.cos φ)) := by
  intro a b
  have hexp_neg_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have hexp_pos : 0 < Real.exp T := Real.exp_pos T
  have he_ge_2 : (2 : ℝ) ≤ Real.exp T := by
    have h1 : (2 : ℝ) ≤ 1 + T := by linarith
    exact h1.trans (by linarith [Real.add_one_le_exp T])
  have he_neg_le : Real.exp (-T) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he_ge_2
  have hpi_gt_3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hab : a < b := by dsimp only [a, b]; linarith
  have ha_half : Real.pi / 2 < a := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by linarith [Real.pi_pos]
  have hb_lt : b < Real.pi := by dsimp only [b]; linarith

  have hsinh_ge : Real.exp T / 4 ≤ Real.sinh T := by
    rw [Real.sinh_eq]
    have hmul : Real.exp (-T) ≤ Real.exp T / 2 := by
      have h1 : Real.exp (-T) ≤ 1 / 2 := he_neg_le
      have h2 : (1 : ℝ) ≤ Real.exp T / 2 := by linarith
      linarith
    linarith
  have hsinh_le : Real.sinh T ≤ Real.exp T / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-T)]
  have hcosh_sub : Real.cosh T - Real.sinh T = Real.exp (-T) := Real.cosh_sub_sinh T
  have hprod_one : Real.exp T * Real.exp (-T) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

  have hpt : ∀ φ ∈ Icc a b,
      Real.exp (2 * T) / (32 * β) ≤ iwfHess1D β T φ ∧
      iwfHess1D β T φ ≤ iwfLapSU2 β T φ ∧
      Real.exp (-T) / Real.pi ≤ Real.sin φ ∧
      Real.exp (-β) ≤ Real.exp (β * Real.cos φ) := by
    intro φ hφ
    set θ := Real.pi - φ
    have hθ_lo : (1 / 2) * Real.exp (-T) ≤ θ := by dsimp only [θ, b] at *; linarith [hφ.2]
    have hθ_hi : θ ≤ Real.exp (-T) := by dsimp only [θ, a] at *; linarith [hφ.1]
    have hθ_pos : 0 < θ := by linarith
    have hθ_le_half : θ ≤ 1 / 2 := hθ_hi.trans he_neg_le
    have hθ_le_pi2 : θ ≤ Real.pi / 2 := by linarith
    have hcos_eq : Real.cos φ = -Real.cos θ := by
      have h1 : φ = Real.pi - θ := by dsimp only [θ]; ring
      rw [h1, Real.cos_pi_sub]
    have hsin_eq : Real.sin φ = Real.sin θ := by
      have h1 : φ = Real.pi - θ := by dsimp only [θ]; ring
      rw [h1, Real.sin_pi_sub]

    have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
      have hs : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
      have hs_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := pow_le_pow_left₀ hs_nn hs 2
      have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hcs := Real.cos_sq_add_sin_sq (θ / 2)
        linarith
      linarith
    have hcos_pos : 0 < Real.cos θ := by nlinarith
    have hsin_ge_jordan : (2 / Real.pi) * θ ≤ Real.sin θ :=
      Real.mul_le_sin hθ_pos.le hθ_le_pi2
    have hsin_ge : Real.exp (-T) / Real.pi ≤ Real.sin φ := by
      rw [hsin_eq]
      have h1 : Real.exp (-T) / Real.pi = (2 / Real.pi) * ((1 / 2) * Real.exp (-T)) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hθ_lo (by positivity)).trans hsin_ge_jordan
    have hsin_pos : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) hsin_ge

    have hden_pos : 0 < Real.cosh T + Real.sinh T * Real.cos φ := iwf_denom_pos T φ
    have hden_le : Real.cosh T + Real.sinh T * Real.cos φ ≤ 2 * Real.exp (-T) := by
      rw [hcos_eq]
      have h1 : Real.cosh T + Real.sinh T * -Real.cos θ =
          (Real.cosh T - Real.sinh T) + Real.sinh T * (1 - Real.cos θ) := by ring
      rw [h1, hcosh_sub]
      have h1mc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith
      have hθsq : θ ^ 2 ≤ Real.exp (-T) ^ 2 := pow_le_pow_left₀ hθ_pos.le hθ_hi 2
      have hterm : Real.sinh T * (1 - Real.cos θ) ≤ Real.exp (-T) := by
        calc Real.sinh T * (1 - Real.cos θ)
            ≤ (Real.exp T / 2) * (Real.exp (-T) ^ 2 / 2) :=
              mul_le_mul hsinh_le (by linarith) (by linarith [Real.cos_le_one θ]) (by positivity)
          _ = (Real.exp T * Real.exp (-T)) * Real.exp (-T) / 4 := by ring
          _ = Real.exp (-T) / 4 := by rw [hprod_one, one_mul]
          _ ≤ Real.exp (-T) := by linarith
      linarith

    have hnum_ge : (1 / 8 : ℝ) ≤ -(Real.sinh T * (Real.cosh T * Real.cos φ + Real.sinh T)) := by
      rw [hcos_eq]
      have h1 : -(Real.cosh T * -Real.cos θ + Real.sinh T) =
          (Real.cosh T - Real.sinh T) - Real.cosh T * (1 - Real.cos θ) := by ring
      have hcosh_le : Real.cosh T ≤ Real.exp T := by
        rw [Real.cosh_eq]
        have : Real.exp (-T) ≤ Real.exp T := by linarith
        linarith
      have hθsq : θ ^ 2 ≤ Real.exp (-T) ^ 2 := pow_le_pow_left₀ hθ_pos.le hθ_hi 2
      have hsub_ge : Real.exp (-T) / 2 ≤ -(Real.cosh T * -Real.cos θ + Real.sinh T) := by
        rw [h1, hcosh_sub]
        have hsmall : Real.cosh T * (1 - Real.cos θ) ≤ Real.exp (-T) / 2 := by
          calc Real.cosh T * (1 - Real.cos θ)
              ≤ Real.exp T * (Real.exp (-T) ^ 2 / 2) :=
                mul_le_mul hcosh_le (by linarith) (by linarith [Real.cos_le_one θ]) (by positivity)
            _ = (Real.exp T * Real.exp (-T)) * Real.exp (-T) / 2 := by ring
            _ = Real.exp (-T) / 2 := by rw [hprod_one, one_mul]
        linarith
      have hmul := mul_le_mul hsinh_ge hsub_ge (by positivity) (by positivity)
      have hlhs : (Real.exp T / 4) * (Real.exp (-T) / 2) = 1 / 8 := by
        calc (Real.exp T / 4) * (Real.exp (-T) / 2)
            = (Real.exp T * Real.exp (-T)) / 8 := by ring
          _ = 1 / 8 := by rw [hprod_one]
      have hrhs : Real.sinh T * -(Real.cosh T * -Real.cos θ + Real.sinh T) =
          -(Real.sinh T * (Real.cosh T * -Real.cos θ + Real.sinh T)) := by ring
      linarith

    have hhess_ge : Real.exp (2 * T) / (32 * β) ≤ iwfHess1D β T φ := by
      unfold iwfHess1D
      have hdensq : (Real.cosh T + Real.sinh T * Real.cos φ) ^ 2 ≤ 4 * Real.exp (-T) ^ 2 := by
        have h := pow_le_pow_left₀ hden_pos.le hden_le 2
        linarith
      have hstep : (1 / 8 : ℝ) / (β * (4 * Real.exp (-T) ^ 2)) ≤
          -(Real.sinh T * (Real.cosh T * Real.cos φ + Real.sinh T)) /
            (β * (Real.cosh T + Real.sinh T * Real.cos φ) ^ 2) := by
        calc (1 / 8 : ℝ) / (β * (4 * Real.exp (-T) ^ 2))
            ≤ (1 / 8 : ℝ) / (β * (Real.cosh T + Real.sinh T * Real.cos φ) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hdensq hβ.le)
          _ ≤ -(Real.sinh T * (Real.cosh T * Real.cos φ + Real.sinh T)) /
                (β * (Real.cosh T + Real.sinh T * Real.cos φ) ^ 2) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
      have hsub : Real.exp (2 * T) = 1 / Real.exp (-T) ^ 2 := by
        rw [sq, ← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring
      have heq : (1 / 8 : ℝ) / (β * (4 * Real.exp (-T) ^ 2)) = Real.exp (2 * T) / (32 * β) := by
        rw [hsub]; field_simp [hβ.ne', hexp_neg_pos.ne']; ring
      linarith

    have hsu2_ge : iwfHess1D β T φ ≤ iwfLapSU2 β T φ := by
      unfold iwfLapSU2 iwfGrad1D
      have hterm_nn : 0 ≤ 2 * (Real.cos φ / Real.sin φ) *
          (-(Real.sinh T * Real.sin φ) / (β * (Real.cosh T + Real.sinh T * Real.cos φ))) := by
        have hcos_neg : Real.cos φ ≤ 0 := by rw [hcos_eq]; linarith
        have hsinh_pos : 0 < Real.sinh T := lt_of_lt_of_le (by positivity) hsinh_ge
        have h1 : Real.cos φ / Real.sin φ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcos_neg hsin_pos.le
        have h2 : -(Real.sinh T * Real.sin φ) / (β * (Real.cosh T + Real.sinh T * Real.cos φ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
        nlinarith
      linarith

    have hgibbs : Real.exp (-β) ≤ Real.exp (β * Real.cos φ) := by
      apply Real.exp_le_exp.mpr
      have hneg1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
      nlinarith
    exact ⟨hhess_ge, hsu2_ge, hsin_ge, hgibbs⟩

  have hden_cont : ContinuousOn (fun φ => Real.cosh T + Real.sinh T * Real.cos φ) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul Real.continuous_cos.continuousOn)
  have hhess_cont : ContinuousOn (iwfHess1D β T) (Icc a b) := by
    unfold iwfHess1D
    refine ((continuousOn_const.mul ((continuousOn_const.mul Real.continuous_cos.continuousOn).add
      continuousOn_const)).neg).div (continuousOn_const.mul (hden_cont.pow 2)) ?_
    intro φ _
    exact mul_ne_zero hβ.ne' (pow_ne_zero 2 (iwf_denom_pos T φ).ne')
  have hgrad_cont : ContinuousOn (iwfGrad1D β T) (Icc a b) := by
    unfold iwfGrad1D
    refine ((continuousOn_const.mul Real.continuous_sin.continuousOn).neg).div
      (continuousOn_const.mul hden_cont) ?_
    intro φ _
    exact mul_ne_zero hβ.ne' (iwf_denom_pos T φ).ne'
  have hsin_ne : ∀ φ ∈ Icc a b, Real.sin φ ≠ 0 := fun φ hφ =>
    (lt_of_lt_of_le (by positivity) (hpt φ hφ).2.2.1).ne'
  have hlap_cont : ContinuousOn (iwfLapSU2 β T) (Icc a b) := by
    unfold iwfLapSU2
    exact hhess_cont.add ((continuousOn_const.mul
      (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne)).mul hgrad_cont)
  have hexp_cont : ContinuousOn (fun φ => Real.exp (β * Real.cos φ)) (Icc a b) :=
    Real.continuous_exp.continuousOn.comp (continuousOn_const.mul Real.continuous_cos.continuousOn)
      (fun _ _ => Set.mem_univ _)
  have hint1 : IntervalIntegrable (fun φ => (iwfHess1D β T φ) ^ 2 * Real.exp (β * Real.cos φ))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact ((hhess_cont.pow 2).mul hexp_cont).integrableOn_Icc
  have hint2 : IntervalIntegrable
      (fun φ => (iwfLapSU2 β T φ) ^ 2 * Real.sin φ ^ 2 * Real.exp (β * Real.cos φ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact (((hlap_cont.pow 2).mul (Real.continuous_sin.continuousOn.pow 2)).mul hexp_cont).integrableOn_Icc
  have hwidth : b - a = (1 / 2) * Real.exp (-T) := by dsimp only [a, b]; ring

  have hbound1 : Real.exp (-β) / (4096 * β ^ 2) * Real.exp (3 * T) ≤
      ∫ φ in a..b, (iwfHess1D β T φ) ^ 2 * Real.exp (β * Real.cos φ) := by
    set C1 : ℝ := (Real.exp (2 * T) / (32 * β)) ^ 2 * Real.exp (-β)
    have hmono := intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const hint1 fun φ hφ => by
        obtain ⟨hh, _, _, hg⟩ := hpt φ hφ
        have hsq := pow_le_pow_left₀ (by positivity) hh 2
        exact mul_le_mul hsq hg (by positivity) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, hwidth] at hmono
    have hrew : (1 / 2) * Real.exp (-T) * C1 =
        Real.exp (-β) / (2048 * β ^ 2) * Real.exp (3 * T) := by
      dsimp only [C1]
      have hexp3 : Real.exp (-T) * Real.exp (2 * T) ^ 2 = Real.exp (3 * T) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have : (1 / 2) * Real.exp (-T) * ((Real.exp (2 * T) / (32 * β)) ^ 2 * Real.exp (-β)) =
          Real.exp (-β) / (2048 * β ^ 2) * (Real.exp (-T) * Real.exp (2 * T) ^ 2) := by ring
      rw [this, hexp3]
    rw [hrew] at hmono
    have hhalf : Real.exp (-β) / (4096 * β ^ 2) * Real.exp (3 * T) ≤
        Real.exp (-β) / (2048 * β ^ 2) * Real.exp (3 * T) := by
      have hpos_f : 0 < Real.exp (-β) * Real.exp (3 * T) / β ^ 2 := by positivity
      have h1 : Real.exp (-β) / (4096 * β ^ 2) * Real.exp (3 * T) =
          (1 / 4096) * (Real.exp (-β) * Real.exp (3 * T) / β ^ 2) := by ring
      have h2 : Real.exp (-β) / (2048 * β ^ 2) * Real.exp (3 * T) =
          (1 / 2048) * (Real.exp (-β) * Real.exp (3 * T) / β ^ 2) := by ring
      rw [h1, h2]; linarith
    exact hhalf.trans hmono

  have hbound2 : Real.exp (-β) / (4096 * Real.pi ^ 2 * β ^ 2) * Real.exp T ≤
      ∫ φ in a..b, (iwfLapSU2 β T φ) ^ 2 * Real.sin φ ^ 2 * Real.exp (β * Real.cos φ) := by
    set C2 : ℝ := (Real.exp (2 * T) / (32 * β)) ^ 2 * (Real.exp (-T) / Real.pi) ^ 2 * Real.exp (-β)
    have hmono := intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const hint2 fun φ hφ => by
        obtain ⟨hh, hsu2, hs, hg⟩ := hpt φ hφ
        have hlap_ge : Real.exp (2 * T) / (32 * β) ≤ iwfLapSU2 β T φ := hh.trans hsu2
        have hsq1 := pow_le_pow_left₀ (by positivity) hlap_ge 2
        have hsq2 := pow_le_pow_left₀ (by positivity) hs 2
        have hm1 := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
        exact mul_le_mul hm1 hg (by positivity) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, hwidth] at hmono
    have hrew : (1 / 2) * Real.exp (-T) * C2 =
        Real.exp (-β) / (2048 * Real.pi ^ 2 * β ^ 2) * Real.exp T := by
      dsimp only [C2]
      have hexp1 : Real.exp (-T) * Real.exp (2 * T) ^ 2 * Real.exp (-T) ^ 2 = Real.exp T := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have : (1 / 2) * Real.exp (-T) *
            ((Real.exp (2 * T) / (32 * β)) ^ 2 * (Real.exp (-T) / Real.pi) ^ 2 * Real.exp (-β)) =
          Real.exp (-β) / (2048 * Real.pi ^ 2 * β ^ 2) *
            (Real.exp (-T) * Real.exp (2 * T) ^ 2 * Real.exp (-T) ^ 2) := by ring
      rw [this, hexp1]
    rw [hrew] at hmono
    have hhalf : Real.exp (-β) / (4096 * Real.pi ^ 2 * β ^ 2) * Real.exp T ≤
        Real.exp (-β) / (2048 * Real.pi ^ 2 * β ^ 2) * Real.exp T := by
      have hpos_f : 0 < Real.exp (-β) * Real.exp T / (Real.pi ^ 2 * β ^ 2) := by positivity
      have h1 : Real.exp (-β) / (4096 * Real.pi ^ 2 * β ^ 2) * Real.exp T =
          (1 / 4096) * (Real.exp (-β) * Real.exp T / (Real.pi ^ 2 * β ^ 2)) := by ring
      have h2 : Real.exp (-β) / (2048 * Real.pi ^ 2 * β ^ 2) * Real.exp T =
          (1 / 2048) * (Real.exp (-β) * Real.exp T / (Real.pi ^ 2 * β ^ 2)) := by ring
      rw [h1, h2]; linarith
    exact hhalf.trans hmono
  exact ⟨⟨hab, ha_pos, hb_lt⟩, hbound1, hbound2⟩

theorem damped_iwf_saddle_convergence_threshold {α lam1 : ℝ} :
    (2 * lam1 < α → ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, Real.exp ((2 * lam1 - α) * t)) ≤ 1 / (α - 2 * lam1)) ∧
    (α ≤ 2 * lam1 → ∀ T : ℝ, 0 ≤ T →
      T ≤ ∫ t in (0 : ℝ)..T, Real.exp ((2 * lam1 - α) * t)) := by
  constructor
  · intro hlt T hT
    set r := 2 * lam1 - α
    have hr_neg : r < 0 := by linarith
    have hd : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun x => Real.exp (r * x) / r) (Real.exp (r * t)) t := by
      intro t _
      have h1 := ((hasDerivAt_id' t).const_mul r).exp.div_const r
      refine h1.congr_deriv ?_
      field_simp [hr_neg.ne]
    have hint : IntervalIntegrable (fun t => Real.exp (r * t)) volume 0 T :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.exp_zero]
    have hrew : Real.exp (r * T) / r - 1 / r = (1 - Real.exp (r * T)) / (α - 2 * lam1) := by
      have hneg : α - 2 * lam1 = -r := by dsimp only [r]; ring
      rw [hneg]; field_simp [hr_neg.ne]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (r * T)]) (by linarith)
  · intro hle T hT
    have hnonneg : 0 ≤ 2 * lam1 - α := by linarith
    have hint : IntervalIntegrable (fun t => Real.exp ((2 * lam1 - α) * t)) volume 0 T :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (c := (1 : ℝ))) hint fun t ht => by
      have h1 : 0 ≤ (2 * lam1 - α) * t := mul_nonneg hnonneg ht.1
      linarith [Real.add_one_le_exp ((2 * lam1 - α) * t)]
    simpa using hmono

theorem suN_vs_u1_morse_index_elevation {lam : ℝ} (hlam : 0 < lam) :
    let expL1 (k : ℕ) : ℝ := 2 * lam - (k : ℝ) * lam
    let expL2 (k : ℕ) : ℝ := 4 * lam - (k : ℝ) * lam
    (0 < expL1 1 ∧ 0 < expL2 1) ∧
    (expL1 3 < 0 ∧ 0 < expL2 3) ∧
    (expL1 8 < 0 ∧ expL2 8 < 0) ∧
    (∀ k : ℕ, (expL1 k < 0 ↔ 2 < k) ∧ (expL2 k < 0 ↔ 4 < k)) := by
  intro expL1 expL2
  refine ⟨⟨by dsimp [expL1]; push_cast; linarith, by dsimp [expL2]; push_cast; linarith⟩,
    ⟨by dsimp [expL1]; linarith, by dsimp [expL2]; linarith⟩,
    ⟨by dsimp [expL1]; linarith, by dsimp [expL2]; linarith⟩, ?_⟩
  intro k
  constructor
  · dsimp [expL1]
    have hrew : 2 * lam - (k : ℝ) * lam = (2 - (k : ℝ)) * lam := by ring
    rw [hrew, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨h2k, _⟩)
      · linarith
      · exact_mod_cast (show (2 : ℝ) < (k : ℝ) by linarith)
    · intro hk
      have h2k : (2 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      exact Or.inr ⟨by linarith, hlam⟩
  · dsimp [expL2]
    have hrew : 4 * lam - (k : ℝ) * lam = (4 - (k : ℝ)) * lam := by ring
    rw [hrew, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨h4k, _⟩)
      · linarith
      · exact_mod_cast (show (4 : ℝ) < (k : ℝ) by linarith)
    · intro hk
      have h4k : (4 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      exact Or.inr ⟨by linarith, hlam⟩

end SaddleObstructions

section MinimaxDualityAndCoexistence

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

theorem stress_tensor_duality_all_flows {d : ℕ} (C : Core (LieAxis Link d) A)
    (v : LieAxis Link d → A) (S ψ : A)
    (M : LieAxis Link d → LieAxis Link d → A)
    (hcont : -lieDiv C v = S)
    (hsymm : ∀ i j : LieAxis Link d, M i j = M j i)
    (hbal : ∀ j : LieAxis Link d, lieDiv C (fun i => M i j) = C.X j ψ) :
    (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
      C.avg ((C.X i (v j) + C.X j (v i)) * M i j)) = -C.avg (ψ * S) := by

  have hsymm_sum :
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg ((C.X i (v j) + C.X j (v i)) * M i j)) =
      2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * M i j)) := by
    have hsplit :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg ((C.X i (v j) + C.X j (v i)) * M i j)) =
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * M i j)) +
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X j (v i) * M i j)) := by
      simp only [add_mul, map_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hswap :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X j (v i) * M i j)) =
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * M i j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hsymm i j]
    rw [hswap]; ring
  rw [hsymm_sum]

  have hibp_j : ∀ j : LieAxis Link d,
      ∑ i : LieAxis Link d, C.avg (C.X i (v j) * M i j) = -C.avg (v j * C.X j ψ) := by
    intro j
    have h := lieDiv_ibp C (v j) (fun i => M i j)
    rw [hbal j] at h
    linarith
  have hsum_step :
      ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * M i j) =
      -(∑ j : LieAxis Link d, C.avg (C.X j ψ * v j)) := by
    rw [Finset.sum_comm]
    simp_rw [hibp_j, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring

  have hpsi : -C.avg (ψ * S) = -(∑ j : LieAxis Link d, C.avg (C.X j ψ * v j)) := by
    rw [← hcont, mul_neg, map_neg, neg_neg, lieDiv_ibp C ψ v]
  rw [hsum_step, ← hpsi]
  ring

theorem sublevel_set_coarea_flux_and_coexistence_explosion
    {flux v_inf S_bdry w_Ω Δe V C_int σ_int L : ℝ}
    (hv_inf : 0 ≤ v_inf)
    (hC : 0 < C_int)
    (hcoarea : w_Ω * (Δe * V) ≤ flux)
    (hflux_bd : flux ≤ v_inf * S_bdry)
    (hinterface : S_bdry ≤ C_int * Real.exp (-(σ_int * L ^ 3))) :
    (w_Ω * Δe * V / C_int) * Real.exp (σ_int * L ^ 3) ≤ v_inf := by
  have h1 : w_Ω * (Δe * V) ≤ v_inf * (C_int * Real.exp (-(σ_int * L ^ 3))) :=
    hcoarea.trans (hflux_bd.trans (mul_le_mul_of_nonneg_left hinterface hv_inf))
  have hexp_pos : 0 < Real.exp (σ_int * L ^ 3) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
  have hcancel : Real.exp (-(σ_int * L ^ 3)) * Real.exp (σ_int * L ^ 3) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrhs : v_inf * (C_int * Real.exp (-(σ_int * L ^ 3))) * Real.exp (σ_int * L ^ 3) =
      v_inf * C_int := by
    calc v_inf * (C_int * Real.exp (-(σ_int * L ^ 3))) * Real.exp (σ_int * L ^ 3)
        = v_inf * C_int * (Real.exp (-(σ_int * L ^ 3)) * Real.exp (σ_int * L ^ 3)) := by ring
      _ = v_inf * C_int * 1 := by rw [hcancel]
      _ = v_inf * C_int := mul_one _
  rw [hrhs] at hmul
  have hdiv : (w_Ω * (Δe * V) * Real.exp (σ_int * L ^ 3)) / C_int ≤ v_inf :=
    (div_le_iff₀ hC).mpr hmul
  have hrew : (w_Ω * Δe * V / C_int) * Real.exp (σ_int * L ^ 3) =
      (w_Ω * (Δe * V) * Real.exp (σ_int * L ^ 3)) / C_int := by ring
  linarith

end MinimaxDualityAndCoexistence

section LangevinClayShiftEndpoints

open YMMassGap.Compensation YMMassGap.ContinuumTarget

theorem langevin_poincare_bounds_plaquette_variance
    {β cF f avgP gradPsq varP : ℝ} (hβ : 0 < β) (hf : 0 < f)
    (hsd : 4 * cF * avgP = β * gradPsq)
    (hpoinc : f * varP ≤ gradPsq) :
    varP ≤ (4 * cF / (β * f)) * avgP := by
  have h1 : β * (f * varP) ≤ β * gradPsq := mul_le_mul_of_nonneg_left hpoinc hβ.le
  rw [← hsd] at h1
  have hbf : 0 < β * f := mul_pos hβ hf
  have h2 : (β * f) * varP ≤ 4 * cF * avgP := by linarith
  have h3 : varP ≤ (4 * cF * avgP) / (β * f) := (le_div_iff₀ hbf).mpr (by linarith)
  have hrew : (4 * cF * avgP) / (β * f) = (4 * cF / (β * f)) * avgP := by ring
  linarith

theorem langevin_semigroup_clay_and_shift_endpoints
    (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), ScaleAnomalyGroupCompletion Q)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Torus.Action G) {L : ℕ} (hl : 0 < L)
    (D : ℕ → ℕ) (b : Shift.Run G) (β_run : ℕ → ℕ → ℝ) (D₀ : ℝ)
    (hrun : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      b.action p N = A.at (β_run p N) ∧
      0 ≤ β_run p N ∧
      UniformScaleAnomalyShield A ν (β_run p N) D₀ ∧
      ∃ m_af : ℕ,
        1000 * β_run p N * Real.sqrt (3 * D₀ / 1000) < m_af ∧
        Torus.rung (max 6 m_af) ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧
        2 * (b.t p N : ℝ) = b.R p * D N) :
    Final.Problem tables ∧
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) :=
  ⟨clay_problem_of_scale_anomaly_bound tables present build,
   shift_pass_of_rg_scale_anomaly (ν := ν) A hl D b β_run D₀ hrun⟩

end LangevinClayShiftEndpoints

end YMMassGap.ScaleAnomaly
