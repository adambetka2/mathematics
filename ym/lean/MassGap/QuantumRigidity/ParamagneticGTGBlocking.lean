module

public import MassGap.QuantumRigidity.ContinuumGTG
public import MassGap.QuantumRigidity.NonabelianBianchiTwistRG
public import MassGap.QuantumRigidity.ContinuumSpectrum
public import MassGap.QuantumRigidity.CouplingFlowStrain
public import MassGap.QuantumRigidity.GTGRigidityFlexibility
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix
open Set Real Filter Topology Metric MeasureTheory Matrix
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.GTGConvexityBridge
open YMMassGap.QuantumRigidity.MultiscaleComplexRiccati
open YMMassGap.QuantumRigidity.ContinuumGTGMaster
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge
open YMMassGap.QuantumRigidity.NonAbelianBianchiTwistRG

namespace YMMassGap.QuantumRigidity.ParamagneticGTGBlocking

section ConcaveLogDet

theorem real_log_one_add_le_quad_drop {x R : ℝ} (hx_gt : -1 < x) (hx_le : x ≤ R) (hR : 0 ≤ R) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + R)) := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / (2 * (1 + R)) - Real.log (1 + t)
  have h1R : 0 < 1 + R := by linarith
  have hderiv : ∀ t : ℝ, -1 < t →
      HasDerivAt g (t * (R - t) / ((1 + t) * (1 + R))) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (1 + R))) (t / (1 + R)) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hdiv := hsq.div_const (2 * (1 + R))
      have heq : (2 * t) / (2 * (1 + R)) = t / (1 + R) := by
        field_simp [h1R.ne']
      rwa [heq] at hdiv
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hlog := hadd.log h1t.ne'
      simpa [one_div] using hlog
    have hsub := (h1.sub h2).sub h3
    have hval : 1 - t / (1 + R) - (1 + t)⁻¹ = t * (R - t) / ((1 + t) * (1 + R)) := by
      field_simp [h1t.ne', h1R.ne']
      ring
    rwa [hval] at hsub
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg : 0 ≤ g x := by
    by_cases hx0 : 0 ≤ x
    · have hcont : ContinuousOn g (Icc 0 x) := fun t ht =>
        (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (interior (Icc 0 x)) := fun t ht => by
        rw [interior_Icc] at ht
        exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      have hmono : MonotoneOn g (Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hderiv t (by linarith [ht.1])).deriv]
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have hRt : 0 ≤ R - t := by linarith [ht.2, hx_le]
        exact div_nonneg (mul_nonneg ht.1.le hRt) (mul_pos h1t h1R).le
      have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      linarith
    · push Not at hx0
      have hcont : ContinuousOn g (Icc x 0) := fun t ht =>
        (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (interior (Icc x 0)) := fun t ht => by
        rw [interior_Icc] at ht
        exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      have hanti : AntitoneOn g (Icc x 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x 0) hcont hdiff fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hderiv t (by linarith [ht.1])).deriv]
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have hRt : 0 ≤ R - t := by linarith [ht.2, hR]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht.2.le hRt)
          (mul_pos h1t h1R).le
      have := hanti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
      linarith
  dsimp only [g] at hg_nonneg
  linarith

theorem traceless_spectrum_concave_logdet_antiscreening {ι : Type*} [Fintype ι]
    (ev : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hgt : ∀ i, -1 < ev i) (hle : ∀ i, ev i ≤ R)
    (htr : ∑ i : ι, ev i = 0) :
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 + ev i) ≤
      -(1 / (4 * (1 + R))) * ∑ i : ι, (ev i) ^ 2 ∧
    ((∃ i : ι, ev i ≠ 0) → (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 + ev i) < 0) := by
  have hsum : ∑ i : ι, Real.log (1 + ev i) ≤
      ∑ i : ι, (ev i - (ev i) ^ 2 / (2 * (1 + R))) :=
    Finset.sum_le_sum fun i _ => real_log_one_add_le_quad_drop (hgt i) (hle i) hR
  rw [Finset.sum_sub_distrib, htr, zero_sub, ← Finset.sum_div] at hsum
  have hbound : (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 + ev i) ≤
      -(1 / (4 * (1 + R))) * ∑ i : ι, (ev i) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h1R : 1 + R ≠ 0 := by linarith
    have hrhs : (1 / 2 : ℝ) * -((∑ i : ι, (ev i) ^ 2) / (2 * (1 + R))) =
        -(1 / (4 * (1 + R))) * ∑ i : ι, (ev i) ^ 2 := by
      field_simp [h1R]
      ring
    linarith
  refine ⟨hbound, fun ⟨i₀, hi₀⟩ => ?_⟩
  have h1R : 0 < 1 + R := by linarith
  have hsq_pos : 0 < ∑ i : ι, (ev i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ => sq_nonneg (ev i)) (Finset.mem_univ i₀))
  have hneg : -(1 / (4 * (1 + R))) * ∑ i : ι, (ev i) ^ 2 < 0 := by
    have hcoeff : 0 < 1 / (4 * (1 + R)) := by positivity
    nlinarith
  exact lt_of_le_of_lt hbound hneg

theorem pm_paired_spectrum_logdet_exact_antiscreening {ι : Type*} [Fintype ι]
    (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1) :
    (1 / 2 : ℝ) * ∑ i : ι, (Real.log (1 + ev i) + Real.log (1 - ev i)) =
      (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) ∧
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) ≤ -(1 / 2 : ℝ) * ∑ i : ι, (ev i) ^ 2 ∧
    ((∃ i : ι, ev i ≠ 0) → (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) < 0) := by
  have heq : ∑ i : ι, (Real.log (1 + ev i) + Real.log (1 - ev i)) =
      ∑ i : ι, Real.log (1 - (ev i) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have habs := abs_lt.mp (hlt i)
    have hp : 0 < 1 + ev i := by linarith
    have hm : 0 < 1 - ev i := by linarith
    rw [← Real.log_mul hp.ne' hm.ne']
    congr 1; ring
  have hle : ∑ i : ι, Real.log (1 - (ev i) ^ 2) ≤ -∑ i : ι, (ev i) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have habs := abs_lt.mp (hlt i)
    have hpos : 0 < 1 - (ev i) ^ 2 := by nlinarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  have hmain : (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) ≤
      -(1 / 2 : ℝ) * ∑ i : ι, (ev i) ^ 2 := by linarith
  refine ⟨congrArg ((1 / 2 : ℝ) * ·) heq, hmain, fun ⟨i₀, hi₀⟩ => ?_⟩
  have hsq_pos : 0 < ∑ i : ι, (ev i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ => sq_nonneg (ev i)) (Finset.mem_univ i₀))
  linarith

theorem lorentz_involution_anticomm_spectrum_paired {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J A P_spin : Matrix ι ι ℂ)
    (hJ2 : J * J = 1) (hJA : J * A = A * J) (hJP : J * P_spin = -(P_spin * J)) :
    let M : Matrix ι ι ℂ := A * P_spin * A
    J * M = -(M * J) ∧
    Matrix.trace M = 0 ∧
    (∀ (lam : ℂ) (v : ι → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      J *ᵥ v ≠ 0 ∧ M *ᵥ (J *ᵥ v) = (-lam) • (J *ᵥ v)) := by
  intro M
  have hJM : J * M = -(M * J) := by
    dsimp only [M]
    calc J * (A * P_spin * A) = (J * A) * P_spin * A := by simp only [Matrix.mul_assoc]
      _ = A * (J * P_spin) * A := by rw [hJA]; simp only [Matrix.mul_assoc]
      _ = -(A * P_spin * (J * A)) := by rw [hJP]; simp [Matrix.mul_assoc]
      _ = -(A * P_spin * A * J) := by rw [hJA]; simp [Matrix.mul_assoc]
  have htr : Matrix.trace M = 0 := by
    have h1 : Matrix.trace (J * M * J) = Matrix.trace M := by
      rw [Matrix.trace_mul_cycle, hJ2, Matrix.one_mul]
    have h2 : J * M * J = -M := by
      rw [hJM, Matrix.neg_mul, Matrix.mul_assoc, hJ2, Matrix.mul_one]
    rw [h2, Matrix.trace_neg] at h1
    have htwo : (2 : ℂ) * Matrix.trace M = 0 := by
      calc (2 : ℂ) * Matrix.trace M = Matrix.trace M + Matrix.trace M := by ring
        _ = -Matrix.trace M + Matrix.trace M := by rw [h1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  refine ⟨hJM, htr, fun lam v hv heig => ?_⟩
  have hJv_ne : J *ᵥ v ≠ 0 := by
    intro h0
    have := congrArg (J *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hJ2, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hv this
  have hJeig : M *ᵥ (J *ᵥ v) = (-lam) • (J *ᵥ v) := by
    have hMJ : M * J = -(J * M) := by
      have := congrArg Neg.neg hJM
      simpa using this.symm
    rw [Matrix.mulVec_mulVec, hMJ, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul, neg_smul]
  exact ⟨hJv_ne, hJeig⟩

def lorentzReflect (n : ℕ) : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℂ :=
  Matrix.diagonal fun p => if p.1 = 1 then (-1 : ℂ) else 1

theorem four_dim_lorentz_block_paramagnetic_pairing (n : ℕ)
    (A P_spin : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℂ)
    (hAdiag : ∀ μ ν x y, μ ≠ ν → A (μ, x) (ν, y) = 0)
    (hP01 : ∀ μ ν x y, P_spin (μ, x) (ν, y) ≠ 0 → (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) :
    let J := lorentzReflect n
    let M := A * P_spin * A
    J * M = -(M * J) ∧
    Matrix.trace M = 0 ∧
    (∀ (lam : ℂ) (v : Fin 4 × Fin n → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      J *ᵥ v ≠ 0 ∧ M *ᵥ (J *ᵥ v) = (-lam) • (J *ᵥ v)) := by
  have hJ2 : lorentzReflect n * lorentzReflect n = 1 := by
    unfold lorentzReflect
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun p : Fin 4 × Fin n =>
        (if p.1 = 1 then (-1 : ℂ) else 1) * (if p.1 = 1 then (-1 : ℂ) else 1)) = fun _ => 1 := by
      funext p
      split_ifs <;> norm_num
    rw [hfun, Matrix.diagonal_one]
  have hJA : lorentzReflect n * A = A * lorentzReflect n := by
    ext ⟨μ, x⟩ ⟨ν, y⟩
    simp only [lorentzReflect, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hμν : μ = ν
    · subst hμν; ring
    · rw [hAdiag μ ν x y hμν]; simp
  have hJP : lorentzReflect n * P_spin = -(P_spin * lorentzReflect n) := by
    ext ⟨μ, x⟩ ⟨ν, y⟩
    simp only [lorentzReflect, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases h0 : P_spin (μ, x) (ν, y) = 0
    · rw [h0]; simp
    · rcases hP01 μ ν x y h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h01 : (0 : Fin 4) ≠ 1 := by decide
        simp [h01]
      · have h01 : (0 : Fin 4) ≠ 1 := by decide
        simp [h01]
  exact lorentz_involution_anticomm_spectrum_paired (lorentzReflect n) A P_spin hJ2 hJA hJP

end ConcaveLogDet

section ParamagneticCasimirAndGBP

theorem adMat_trace_zero {d : ℕ} (L : MetricLieAlg d) (F : Vec d) :
    Matrix.trace (L.adMat F) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have had := L.ad_invariant F (eVec i) (eVec i)
  have he : euclInner (L.bracket F (eVec i)) (eVec i) = L.bracket F (eVec i) i := by
    simp [euclInner, eVec, Pi.single_apply]
  have he2 : euclInner (eVec i) (L.bracket F (eVec i)) = L.bracket F (eVec i) i := by
    simp [euclInner, eVec, Pi.single_apply]
  change L.bracket F (eVec i) i = 0
  linarith

theorem adMat_frob_sq_eq_casimir {d : ℕ} (L : MetricLieAlg d) {cA : ℝ}
    (hcA : HasAdjointCasimir L cA) (F : Vec d) :
    Matrix.trace ((L.adMat F)ᵀ * L.adMat F) = cA * euclInner F F ∧
    (∑ a : Fin d, ∑ b : Fin d, (L.bracket F (eVec a) b) ^ 2) = cA * euclInner F F := by
  have htr_sum : Matrix.trace ((L.adMat F)ᵀ * L.adMat F) =
      ∑ a : Fin d, ∑ b : Fin d, (L.bracket F (eVec a) b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Matrix.transpose_apply, MetricLieAlg.adMat, sq]
  have hterm : ∀ a b : Fin d,
      (L.bracket F (eVec a) b) ^ 2 = ((L.adMat (eVec a) *ᵥ F) b) ^ 2 := by
    intro a b
    rw [L.bracket_antisymm F (eVec a)]
    change (-(L.bracket (eVec a) F b)) ^ 2 = ((L.adMat (eVec a) *ᵥ F) b) ^ 2
    rw [neg_sq, L.adMat_mulVec]
  have hdot : ∀ a : Fin d,
      (∑ b : Fin d, ((L.adMat (eVec a) *ᵥ F) b) ^ 2) =
        dotProduct F (((L.adMat (eVec a))ᵀ * L.adMat (eVec a)) *ᵥ F) := by
    intro a
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun z _ => by ring
  have hsum : (∑ a : Fin d, ∑ b : Fin d, (L.bracket F (eVec a) b) ^ 2) = cA * euclInner F F := by
    simp_rw [hterm, hdot]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hcA, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    rfl
  exact ⟨htr_sum.trans hsum, hsum⟩

theorem suN_vs_u1_paramagnetic_casimir (N : ℕ) (hN : 2 ≤ N)
    (F : Vec (N ^ 2 - 1)) (F₁ : Vec 1) :
    Matrix.trace (((suN N hN).adMat F)ᵀ * (suN N hN).adMat F) = (N : ℝ) * euclInner F F ∧
    Matrix.trace ((u1Alg.adMat F₁)ᵀ * u1Alg.adMat F₁) = 0 := by
  refine ⟨(adMat_frob_sq_eq_casimir (suN N hN) (suN_hasAdjointCasimir N hN) F).1, ?_⟩
  have h0 := (adMat_frob_sq_eq_casimir u1Alg u1Alg_hasAdjointCasimir F₁).1
  simpa using h0

theorem nielsen_hughes_antiscreening_net_drift {η_para η_dia cA : ℝ}
    (hdom : η_dia < η_para) :
    (0 < cA → (η_dia - η_para) * cA < 0) ∧
    (cA = 0 → (η_dia - η_para) * cA = 0) ∧
    (let ηp := (12 : ℝ) / (24 * Real.pi ^ 2)
     let ηd := (1 : ℝ) / (24 * Real.pi ^ 2)
     ηp / ηd = 12 ∧ (ηd - ηp) * cA = -(11 * cA) / (24 * Real.pi ^ 2)) := by
  refine ⟨fun hcA => by nlinarith, fun hc0 => by simp [hc0], ?_⟩
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · field_simp [hpi]
  · field_simp [hpi]
    ring

theorem gibbs_bogoliubov_peierls_nonperturbative_upper_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S ρ : Ω → ℝ)
    (hρ_pos : ∀ ω, 0 < ρ ω)
    (hρ_int : Integrable ρ μ)
    (hρ_one : ∫ ω, ρ ω ∂μ = 1)
    (hF_int : Integrable (fun ω => ρ ω * (S ω + Real.log (ρ ω))) μ)
    (hZ_int : Integrable (fun ω => Real.exp (-S ω)) μ) :
    0 < ∫ ω, Real.exp (-S ω) ∂μ ∧
    -Real.log (∫ ω, Real.exp (-S ω) ∂μ) ≤ ∫ ω, ρ ω * (S ω + Real.log (ρ ω)) ∂μ := by
  set F : ℝ := ∫ ω, ρ ω * (S ω + Real.log (ρ ω)) ∂μ
  set Z : ℝ := ∫ ω, Real.exp (-S ω) ∂μ
  have hpw : ∀ ω, ρ ω * (1 - S ω - Real.log (ρ ω) + F) ≤ Real.exp F * Real.exp (-S ω) := by
    intro ω
    have h1 := Real.add_one_le_exp (-S ω - Real.log (ρ ω) + F)
    have hmul := mul_le_mul_of_nonneg_left h1 (hρ_pos ω).le
    have hlhs : ρ ω * (-S ω - Real.log (ρ ω) + F + 1) =
        ρ ω * (1 - S ω - Real.log (ρ ω) + F) := by ring
    have hrhs : ρ ω * Real.exp (-S ω - Real.log (ρ ω) + F) =
        Real.exp F * Real.exp (-S ω) := by
      have hexp : Real.exp (-S ω - Real.log (ρ ω) + F) =
          Real.exp (-Real.log (ρ ω)) * (Real.exp F * Real.exp (-S ω)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hexp, Real.exp_neg, Real.exp_log (hρ_pos ω), ← mul_assoc,
        mul_inv_cancel₀ (hρ_pos ω).ne', one_mul]
    linarith
  have hlhs_eq : (fun ω => ρ ω * (1 - S ω - Real.log (ρ ω) + F)) =
      fun ω => (1 + F) * ρ ω - ρ ω * (S ω + Real.log (ρ ω)) := by
    funext ω; ring
  have hlhs_int : Integrable (fun ω => ρ ω * (1 - S ω - Real.log (ρ ω) + F)) μ := by
    rw [hlhs_eq]
    exact (hρ_int.const_mul (1 + F)).sub hF_int
  have hmono := MeasureTheory.integral_mono hlhs_int (hZ_int.const_mul (Real.exp F)) hpw
  have hint_lhs : ∫ ω, ρ ω * (1 - S ω - Real.log (ρ ω) + F) ∂μ = 1 := by
    rw [hlhs_eq, MeasureTheory.integral_sub (hρ_int.const_mul (1 + F)) hF_int,
      MeasureTheory.integral_const_mul, hρ_one]
    change (1 + F) * 1 - F = 1
    ring
  have hint_rhs : ∫ ω, Real.exp F * Real.exp (-S ω) ∂μ = Real.exp F * Z :=
    MeasureTheory.integral_const_mul (Real.exp F) (fun ω => Real.exp (-S ω))
  have hprod : 1 ≤ Real.exp F * Z := by linarith
  have hZpos : 0 < Z := by
    by_contra hle
    push Not at hle
    have hnonpos : Real.exp F * Z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos F).le hle
    linarith
  have hlog : 0 ≤ F + Real.log Z := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hprod
    rw [Real.log_one, Real.log_mul (Real.exp_pos F).ne' hZpos.ne', Real.log_exp] at h1
    exact h1
  exact ⟨hZpos, by linarith⟩

theorem even_measure_odd_cubic_vanishes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω → Ω) (ρ C₃ : Ω → ℝ)
    (hT_meas : Measurable T) (hT_mp : Measure.map T μ = μ)
    (hf_meas : AEStronglyMeasurable (fun ω => ρ ω * C₃ ω) μ)
    (hρ_even : ∀ ω, ρ (T ω) = ρ ω) (hC_odd : ∀ ω, C₃ (T ω) = -C₃ ω) :
    ∫ ω, ρ ω * C₃ ω ∂μ = 0 := by
  have h1 : ∫ ω, ρ ω * C₃ ω ∂μ = ∫ ω, ρ (T ω) * C₃ (T ω) ∂μ := by
    conv_lhs => rw [← hT_mp]
    exact MeasureTheory.integral_map hT_meas.aemeasurable (by rwa [hT_mp])
  have h2 : (fun ω => ρ (T ω) * C₃ (T ω)) = fun ω => -(ρ ω * C₃ ω) := by
    funext ω; rw [hρ_even ω, hC_odd ω]; ring
  rw [h2, MeasureTheory.integral_neg] at h1
  linarith

theorem nonperturbative_paramagnetic_block_action_upper_bound {ι : Type*} [Fintype ι]
    (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1)
    {ΔS_eff β S_cl S_orb C_rem η_para η_dia cA : ℝ}
    (hβ : 0 < β) (hScl : 0 < S_cl) (hcA : 0 < cA) (hdom : η_dia < η_para)
    (hgbp : ΔS_eff ≤ β * S_cl + S_orb + (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) +
      C_rem / β)
    (horb : S_orb ≤ η_dia * cA * S_cl)
    (hpara : η_para * cA * S_cl ≤ (1 / 2 : ℝ) * ∑ i : ι, (ev i) ^ 2)
    (hβ_large : C_rem / (((η_para - η_dia) * cA / 2) * S_cl) < β) :
    ΔS_eff < (β - (η_para - η_dia) * cA / 2) * S_cl ∧
    ΔS_eff < β * S_cl := by
  have hlog := (pm_paired_spectrum_logdet_exact_antiscreening ev hlt).2.1
  have hgap_pos : 0 < ((η_para - η_dia) * cA / 2) * S_cl := by
    have hdiff : 0 < η_para - η_dia := by linarith
    positivity
  have hrem_lt : C_rem / β < ((η_para - η_dia) * cA / 2) * S_cl := by
    have hmul := (div_lt_iff₀ hgap_pos).mp hβ_large
    exact (div_lt_iff₀ hβ).mpr (by linarith)
  have h1 : ΔS_eff < (β - (η_para - η_dia) * cA / 2) * S_cl := by nlinarith
  exact ⟨h1, by nlinarith⟩

theorem complex_gaussian_block_real_paramagnetic_drift {m : ℕ}
    (z c : ℂ) (hz : 0 < z.re) (hc : c ≠ 0)
    (h h0 : Fin m → ℝ) (hh : ∀ j, 0 < h j) :
    (∏ j : Fin m, (z * (h0 j : ℂ)) / (z * (h j : ℂ))) =
      ((∏ j : Fin m, h0 j / h j : ℝ) : ℂ) ∧
    (∏ j : Fin m, (z * (h0 j : ℂ)) / (z * (h j : ℂ))).im = 0 ∧
    ((c / z) ^ m) ^ 81 / (c / z) ^ (81 * m) = 1 := by
  have hzne : z ≠ 0 := fun h0z => by rw [h0z] at hz; simp at hz
  have hprod : (∏ j : Fin m, (z * (h0 j : ℂ)) / (z * (h j : ℂ))) =
      ((∏ j : Fin m, h0 j / h j : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hhj : ((h j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh j).ne'
    rw [Complex.ofReal_div]
    field_simp [hzne, hhj]
  have him : (∏ j : Fin m, (z * (h0 j : ℂ)) / (z * (h j : ℂ))).im = 0 := by
    rw [hprod, Complex.ofReal_im]
  have hcz : c / z ≠ 0 := div_ne_zero hc hzne
  have hbulk : ((c / z) ^ m) ^ 81 / (c / z) ^ (81 * m) = 1 := by
    rw [← pow_mul, mul_comm m 81, div_self (pow_ne_zero (81 * m) hcz)]
  exact ⟨hprod, him, hbulk⟩

end ParamagneticCasimirAndGBP

section BCHAndAdjointDecoherence

def blockSum4 {d : ℕ} (X : Fin 4 → Vec d) : Vec d :=
  ∑ r : Fin 4, X r

def blockBCHComm4 {d : ℕ} (L : MetricLieAlg d) (X : Fin 4 → Vec d) : Vec d :=
  (1 / 2 : ℝ) • ∑ r : Fin 4, ∑ s : Fin 4, if r < s then L.bracket (X r) (X s) else 0

theorem bch_2x2_block_commutator_abelian_zero (X : Fin 4 → Vec 1) :
    blockBCHComm4 u1Alg X = 0 := by
  unfold blockBCHComm4
  have h0 : (∑ r : Fin 4, ∑ s : Fin 4, if r < s then u1Alg.bracket (X r) (X s) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs <;> simp [u1Alg_abelian]
  rw [h0, smul_zero]

theorem bch_2x2_zero_linear_flux_nonzero_commutator {d : ℕ} (L : MetricLieAlg d)
    {u v : Vec d} (hne : L.bracket u v ≠ 0) :
    let X : Fin 4 → Vec d := ![u, v, -u, -v]
    blockSum4 X = 0 ∧
    blockBCHComm4 L X = L.bracket u v ∧
    0 < euclInner (blockBCHComm4 L X) (blockBCHComm4 L X) := by
  intro X
  have hsum : blockSum4 X = 0 := by
    unfold blockSum4
    rw [Fin.sum_univ_four]
    simp [X]
  have hcomm : blockBCHComm4 L X = L.bracket u v := by
    unfold blockBCHComm4
    have h4' : (∑ r : Fin 4, ∑ s : Fin 4, if r < s then L.bracket (X r) (X s) else 0) =
        (2 : ℝ) • L.bracket u v := by
      have hX0 : X 0 = u := rfl
      have hX1 : X 1 = v := rfl
      have hX2 : X 2 = -u := rfl
      have hX3 : X 3 = -v := rfl
      simp only [Fin.sum_univ_four]
      have hlt01 : (0 : Fin 4) < 1 := by decide
      have hlt02 : (0 : Fin 4) < 2 := by decide
      have hlt03 : (0 : Fin 4) < 3 := by decide
      have hlt12 : (1 : Fin 4) < 2 := by decide
      have hlt13 : (1 : Fin 4) < 3 := by decide
      have hlt23 : (2 : Fin 4) < 3 := by decide
      simp only [lt_irrefl, ite_false, hlt01, hlt02, hlt03, hlt12, hlt13, hlt23, ite_true,
        show ¬((1 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 0) by decide,
        show ¬((3 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
        show ¬((3 : Fin 4) < 1) by decide, show ¬((3 : Fin 4) < 2) by decide,
        hX0, hX1, hX2, hX3, add_zero, zero_add]
      have hneg_r : ∀ a b : Vec d, L.bracket a (-b) = -L.bracket a b := fun a b => by
        simpa using L.bracket_smul_right (-1 : ℝ) a b
      have hneg_l : ∀ a b : Vec d, L.bracket (-a) b = -L.bracket a b := fun a b => by
        simpa using L.bracket_smul_left (-1 : ℝ) a b
      rw [hneg_r u u, L.bracket_self, neg_zero, hneg_r u v, hneg_r v u,
        L.bracket_antisymm v u, neg_neg, hneg_r v v, L.bracket_self, neg_zero,
        hneg_l u (-v), hneg_r u v, neg_neg]
      rw [two_smul]
      abel
    rw [h4', smul_smul]
    norm_num
  have hpos : 0 < euclInner (blockBCHComm4 L X) (blockBCHComm4 L X) := by
    rw [hcomm]
    have hcoord : ∃ b : Fin d, L.bracket u v b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨b, hb⟩ := hcoord
    unfold euclInner
    exact lt_of_lt_of_le (mul_self_pos.mpr hb)
      (Finset.single_le_sum (fun c _ => mul_self_nonneg _) (Finset.mem_univ b))
  exact ⟨hsum, hcomm, hpos⟩

theorem two_path_adjoint_decoherence_destroys_alignment {d : ℕ}
    (hd : 0 < d) (W₁ W₂ P : Matrix (Fin d) (Fin d) ℂ)
    (hW₁1 : W₁ᴴ * W₁ = 1) (hW₁2 : W₁ * W₁ᴴ = 1)
    (hW₂1 : W₂ᴴ * W₂ = 1) (hW₂2 : W₂ * W₂ᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) :
    let Pperp : Matrix (Fin d) (Fin d) ℂ :=
      P - ((Matrix.trace P / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))
    ThermalVacuumBridge.hsNormSq
        ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) =
      ThermalVacuumBridge.hsNormSq Pperp - ((d : ℝ) / 2) * gtgMatrixComm (W₂ᴴ * W₁) P ∧
    (0 < gtgMatrixComm (W₂ᴴ * W₁) P →
      ThermalVacuumBridge.hsNormSq
          ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) <
        ThermalVacuumBridge.hsNormSq Pperp) ∧
    ((W₂ᴴ * W₁) * P = P * (W₂ᴴ * W₁) →
      ThermalVacuumBridge.hsNormSq
          ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) =
        ThermalVacuumBridge.hsNormSq Pperp) := by
  intro Pperp
  let w : Fin 2 → ℝ := fun _ => 1 / 2
  let W : Fin 2 → Matrix (Fin d) (Fin d) ℂ := ![W₁, W₂]
  have hw : ∑ s : Fin 2, w s = 1 := by simp [w]
  have hW1 : ∀ s : Fin 2, (W s)ᴴ * W s = 1 := fun s => by fin_cases s <;> simpa [W]
  have hW2 : ∀ s : Fin 2, W s * (W s)ᴴ = 1 := fun s => by fin_cases s <;> simpa [W]
  have hcoh := adjoint_traceless_coherence_eq_sub_gtg hd w hw W hW1 hW2 P hP1
  dsimp only at hcoh

  have hsum_lhs : (∑ s : Fin 2, (w s : ℂ) • (W s * Pperp * (W s)ᴴ)) =
      (1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ) := by
    rw [Fin.sum_univ_two]
    simp [w, W]
  have hdiag : ∀ U : Matrix (Fin d) (Fin d) ℂ, Uᴴ * U = 1 → gtgMatrixComm (Uᴴ * U) P = 0 := by
    intro U hU
    rw [hU]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) * P = P * 1 := by simp
    exact (abelian_bianchi_telescoping_zero hd (by simp) (by simp) hP1 hP2 h1).2
  have hsym : gtgMatrixComm (W₁ᴴ * W₂) P = gtgMatrixComm (W₂ᴴ * W₁) P := by
    have h1 := bianchi_telescoping_two_paths hd hW₁1 hW₁2 hW₂1 hW₂2 hP1 hP2
    have h2 := bianchi_telescoping_two_paths hd hW₂1 hW₂2 hW₁1 hW₁2 hP1 hP2
    have hneg : ThermalVacuumBridge.hsNormSq (W₂ * P * W₂ᴴ - W₁ * P * W₁ᴴ) =
        ThermalVacuumBridge.hsNormSq (W₁ * P * W₁ᴴ - W₂ * P * W₂ᴴ) := by
      have hsub : W₂ * P * W₂ᴴ - W₁ * P * W₁ᴴ = -(W₁ * P * W₁ᴴ - W₂ * P * W₂ᴴ) := by abel
      rw [hsub, hsNormSq_eq_trace_re, hsNormSq_eq_trace_re, Matrix.conjTranspose_neg,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    nlinarith
  have hsum_rhs : (∑ s : Fin 2, ∑ t : Fin 2, w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P) =
      (1 / 2 : ℝ) * gtgMatrixComm (W₂ᴴ * W₁) P := by
    simp only [Fin.sum_univ_two, w, W, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hdiag W₁ hW₁1, hdiag W₂ hW₂1, hsym]
    ring
  rw [hsum_lhs, hsum_rhs] at hcoh
  have hmain : ThermalVacuumBridge.hsNormSq
        ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) =
      ThermalVacuumBridge.hsNormSq Pperp - ((d : ℝ) / 2) * gtgMatrixComm (W₂ᴴ * W₁) P := by
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨hmain, fun hgtg => by nlinarith, fun hcomm => ?_⟩
  have hU1 : (W₂ᴴ * W₁)ᴴ * (W₂ᴴ * W₁) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc W₁ᴴ * W₂ * (W₂ᴴ * W₁) = W₁ᴴ * (W₂ * W₂ᴴ) * W₁ := by noncomm_ring
      _ = W₁ᴴ * W₁ := by rw [hW₂2]; noncomm_ring
      _ = 1 := hW₁1
  have hU2 : (W₂ᴴ * W₁) * (W₂ᴴ * W₁)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc W₂ᴴ * W₁ * (W₁ᴴ * W₂) = W₂ᴴ * (W₁ * W₁ᴴ) * W₂ := by noncomm_ring
      _ = W₂ᴴ * W₂ := by rw [hW₁2]; noncomm_ring
      _ = 1 := hW₂1
  have hz := (abelian_bianchi_telescoping_zero hd hU1 hU2 hP1 hP2 hcomm).2
  rw [hmain, hz, mul_zero, sub_zero]

theorem paramagnetic_amplifies_gtg_quadratically
    {β₀ β_k c_G C₀ C_k : ℝ}
    (hβk : 0 < β_k) (hdrop : β_k < β₀) (hcG : 0 < c_G)
    (hbare : C₀ ≤ c_G / β₀ ^ 2) (hblock : c_G / β_k ^ 2 ≤ C_k) :
    (β₀ / β_k) ^ 2 * C₀ ≤ C_k ∧
    1 < (β₀ / β_k) ^ 2 ∧
    (0 < C₀ → C₀ < C_k) := by
  have hβ0 : 0 < β₀ := lt_trans hβk hdrop
  have hratio_gt : 1 < β₀ / β_k := (one_lt_div hβk).mpr hdrop
  have hsq_gt : 1 < (β₀ / β_k) ^ 2 := by nlinarith
  have hamp : (β₀ / β_k) ^ 2 * C₀ ≤ C_k := by
    calc (β₀ / β_k) ^ 2 * C₀
        ≤ (β₀ / β_k) ^ 2 * (c_G / β₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hbare (sq_nonneg _)
      _ = c_G / β_k ^ 2 := by field_simp [hβ0.ne', hβk.ne']
      _ ≤ C_k := hblock
  exact ⟨hamp, hsq_gt, fun hC0 => by nlinarith⟩

end BCHAndAdjointDecoherence

section BreakingOneOverBetaBarrier

theorem bare_single_step_trapped_behind_one_over_beta
    {C_D C_G C₁ ε : ℝ} (hε : 0 < ε) :
    ∃ β_min : ℝ, 0 < β_min ∧ ∀ β : ℝ, β_min < β →
      C_D / β < ε ∧ C_G / β ^ 2 < ε ∧ C₁ / β ^ 2 < ε := by
  refine ⟨max 1 (max (C_D / ε) (max (C_G / ε) (C₁ / ε))), by positivity, fun β hβ => ?_⟩
  have h1 : 1 < β := lt_of_le_of_lt (le_max_left _ _) hβ
  have hβpos : 0 < β := by linarith
  have hβsq : β ≤ β ^ 2 := by nlinarith
  have hD : C_D / β < ε := by
    have hlt : C_D / ε < β := lt_of_le_of_lt
      ((le_max_left _ _).trans (le_max_right _ _)) hβ
    have hmul := (div_lt_iff₀ hε).mp hlt
    exact (div_lt_iff₀ hβpos).mpr (by linarith)
  have hG : C_G / β ^ 2 < ε := by
    have hlt : C_G / ε < β := lt_of_le_of_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hβ
    have hmul := (div_lt_iff₀ hε).mp hlt
    exact (div_lt_iff₀ (sq_pos_of_pos hβpos)).mpr (by nlinarith)
  have h1s : C₁ / β ^ 2 < ε := by
    have hlt : C₁ / ε < β := lt_of_le_of_lt
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hβ
    have hmul := (div_lt_iff₀ hε).mp hlt
    exact (div_lt_iff₀ (sq_pos_of_pos hβpos)).mpr (by nlinarith)
  exact ⟨hD, hG, h1s⟩

theorem paramagnetic_blocking_breaks_one_over_beta_barrier
    {η_para η_dia cA βstar c_D c_G : ℝ}
    {β_eff D C_GTG : ℕ → ℝ}
    (hdom : η_dia < η_para) (hcA : 0 < cA)
    (hβstar : 0 < βstar) (hcD : 0 < c_D) (hcG : 0 < c_G)
    (hβpos : ∀ k, 0 < β_eff k)
    (hstep : ∀ k, βstar < β_eff k → β_eff (k + 1) ≤ β_eff k - (η_para - η_dia) * cA)
    (hD : ∀ k, c_D / β_eff k ≤ D k)
    (hG : ∀ k, c_G / (β_eff k) ^ 2 ≤ C_GTG k)
    (h0_ge : βstar ≤ β_eff 0) :
    let γ_N : ℝ := (η_para - η_dia) * cA
    0 < γ_N ∧
    ∃ K : ℕ,
      β_eff K ≤ βstar ∧
      c_D / βstar ≤ D K ∧
      c_G / βstar ^ 2 ≤ C_GTG K ∧
      (K : ℝ) ≤ (β_eff 0 - βstar) / γ_N + 1 ∧
      (2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ_N) * β_eff 0) ≤
        2 * Real.exp (-(Real.log 2 / γ_N) * βstar) := by
  intro γ_N
  have hγ : 0 < γ_N := mul_pos (by linarith) hcA
  set N : ℕ := Nat.ceil ((β_eff 0 - βstar) / γ_N)
  have h_exists : ∃ K ≤ N, β_eff K ≤ βstar := by
    by_contra hall
    push Not at hall
    have hrec : ∀ m ≤ N, β_eff m ≤ β_eff 0 - (m : ℝ) * γ_N := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmN : m ≤ N := by omega
        have hlt : βstar < β_eff m := hall m hmN
        have hst := hstep m hlt
        have ihm := ih (by omega)
        push_cast
        linarith
    have hN_gt : βstar < β_eff N := hall N le_rfl
    have hN_le := hrec N le_rfl
    have hceil : (β_eff 0 - βstar) / γ_N ≤ (N : ℝ) := Nat.le_ceil _
    have hmul : β_eff 0 - βstar ≤ (N : ℝ) * γ_N := (div_le_iff₀ hγ).mp hceil
    linarith
  obtain ⟨K, hKN, hβK⟩ := h_exists
  have hD_K : c_D / βstar ≤ D K :=
    le_trans (div_le_div_of_nonneg_left hcD.le (hβpos K) hβK) (hD K)
  have hG_K : c_G / βstar ^ 2 ≤ C_GTG K := by
    have hsq_le : (β_eff K) ^ 2 ≤ βstar ^ 2 := by
      nlinarith [hβpos K]
    exact le_trans (div_le_div_of_nonneg_left hcG.le (sq_pos_of_pos (hβpos K)) hsq_le) (hG K)
  have hN_lt : (N : ℝ) < (β_eff 0 - βstar) / γ_N + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hγ.le)
  have hK_le : (K : ℝ) ≤ (β_eff 0 - βstar) / γ_N + 1 :=
    le_trans (by exact_mod_cast hKN) hN_lt.le
  have hscale : (2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ_N) * β_eff 0) ≤
      2 * Real.exp (-(Real.log 2 / γ_N) * βstar) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpow : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2pos, mul_comm]
    have hexp_le : (K : ℝ) * Real.log 2 - (Real.log 2 / γ_N) * β_eff 0 ≤
        Real.log 2 - (Real.log 2 / γ_N) * βstar := by
      have hm := mul_le_mul_of_nonneg_right hK_le hl2
      have hring : ((β_eff 0 - βstar) / γ_N + 1) * Real.log 2 - (Real.log 2 / γ_N) * β_eff 0 =
          Real.log 2 - (Real.log 2 / γ_N) * βstar := by
        field_simp [hγ.ne']
        ring
      linarith
    calc (2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ_N) * β_eff 0)
        = Real.exp ((K : ℝ) * Real.log 2 - (Real.log 2 / γ_N) * β_eff 0) := by
          rw [hpow, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log 2 - (Real.log 2 / γ_N) * βstar) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (Real.log 2) * Real.exp (-(Real.log 2 / γ_N) * βstar) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = 2 * Real.exp (-(Real.log 2 / γ_N) * βstar) := by rw [Real.exp_log h2pos]
  exact ⟨hγ, K, hβK, hD_K, hG_K, hK_le, hscale⟩

theorem abelian_u1_permanently_trapped_behind_barrier
    {β₀ βstar C_D ε : ℝ} {β_eff D C_GTG : ℕ → ℝ}
    (hβstar : 0 < βstar) (hε : 0 < ε)
    (hno_anti : ∀ k, β₀ ≤ β_eff k)
    (hD : ∀ k, D k ≤ C_D / β_eff k)
    (hG : ∀ k, C_GTG k = 0)
    (hlarge : max βstar (C_D / ε) < β₀) :
    ∀ k : ℕ, βstar < β_eff k ∧ D k < ε ∧ C_GTG k = 0 := by
  intro k
  have hβk_gt : βstar < β_eff k :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hlarge) (hno_anti k)
  have hβk_pos : 0 < β_eff k := lt_trans hβstar hβk_gt
  have hCD_lt : C_D / ε < β_eff k :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hlarge) (hno_anti k)
  have hD_lt : D k < ε := by
    have hmul := (div_lt_iff₀ hε).mp hCD_lt
    have hdiv : C_D / β_eff k < ε := (div_lt_iff₀ hβk_pos).mpr (by linarith)
    exact lt_of_le_of_lt (hD k) hdiv
  exact ⟨hβk_gt, hD_lt, hG k⟩

end BreakingOneOverBetaBarrier

section GrandUnification

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

theorem paramagnetic_crossing_to_vacuum_convexity_atMass
    {g : Gauge} {Ref : Reference g} (Q : Theory Ref)
    (F : Vacuum.Family Q.sector)
    {η_para η_dia cA βstar c_D c_G μstar β₀ Δ_lat : ℝ}
    {β_eff D C_GTG : ℕ → ℝ}
    (hdom : η_dia < η_para) (hcA : 0 < cA)
    (hβstar : 0 < βstar) (hcD : 0 < c_D) (hcG : 0 < c_G) (hμ : 0 < μstar)
    (hβpos : ∀ k, 0 < β_eff k) (h0_eq : β_eff 0 = β₀) (h0_ge : βstar ≤ β₀)
    (hstep : ∀ k, βstar < β_eff k → β_eff (k + 1) ≤ β_eff k - (η_para - η_dia) * cA)
    (hD : ∀ k, c_D / β_eff k ≤ D k)
    (hG : ∀ k, c_G / (β_eff k) ^ 2 ≤ C_GTG k)
    (hcross_gap : ∀ k : ℕ, c_G / βstar ^ 2 ≤ C_GTG k → μstar / (2 : ℝ) ^ k ≤ Δ_lat)
    (hsurv : F.Survives (μstar / (2 * Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA)) * βstar)))) :
    let γ_N : ℝ := (η_para - η_dia) * cA
    let τ₀ : ℝ := 2 * Real.exp (-(Real.log 2 / γ_N) * βstar)
    0 < μstar / τ₀ ∧
    μstar / τ₀ ≤ Δ_lat / Real.exp (-(Real.log 2 / γ_N) * β₀) ∧
    ∃ m : ℝ, Final.AtMass Q m ∧ μstar / τ₀ ≤ m := by
  intro γ_N τ₀
  have h0_ge' : βstar ≤ β_eff 0 := by rwa [h0_eq]
  obtain ⟨hγ, K, _, _, hGK, _, hscale⟩ :=
    paramagnetic_blocking_breaks_one_over_beta_barrier hdom hcA hβstar hcD hcG hβpos hstep hD hG h0_ge'
  rw [h0_eq] at hscale
  have hτ0_pos : 0 < τ₀ := by dsimp only [τ₀]; positivity
  have hgap_pos : 0 < μstar / τ₀ := div_pos hμ hτ0_pos
  have ha_pos : 0 < Real.exp (-(Real.log 2 / γ_N) * β₀) := Real.exp_pos _
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hΔ : μstar / (2 : ℝ) ^ K ≤ Δ_lat := hcross_gap K hGK
  have hphys : μstar / τ₀ ≤ Δ_lat / Real.exp (-(Real.log 2 / γ_N) * β₀) := by
    have h1 : μstar / ((2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ_N) * β₀)) ≤
        Δ_lat / Real.exp (-(Real.log 2 / γ_N) * β₀) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hΔ ha_pos.le
    have h2 : μstar / τ₀ ≤ μstar / ((2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ_N) * β₀)) :=
      div_le_div_of_nonneg_left hμ.le (mul_pos h2K_pos ha_pos) hscale
    exact h2.trans h1
  obtain ⟨m, hm, hle⟩ := Final.from_vacuum Q F hgap_pos hsurv
  exact ⟨hgap_pos, hphys, m, hm, hle⟩

theorem paramagnetic_crossing_to_paired_complex_bound_reached (g : Gauge)
    {A : Action g.G} (H : Torus.Sized A (Torus.haar g.G))
    {σ : ℝ} (hσ : σ ≤ 1)
    {r P_max : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A (Torus.haar g.G) k b →
      reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (PairedTorusContourShield A (Torus.haar g.G) k z (P_max B))) :
    StripResponse.Reached g A :=
  paired_gevrey_corridor_reached g H hσ hr hshield

theorem paramagnetic_crossing_to_stripped_reciprocal_gap (C : StrippedContinuum)
    {η_para η_dia cA βstar μstar : ℝ}
    (hμ : 0 < μstar)
    (hrec : ∀ u ∈ C.spec.cyclicSet,
      C.spec.diagMeasure u (Ioi 0) = 0 ∨
      ∃ (S : YMMassGap.Bending.Spectrum),
        S.μ = (C.spec.diagMeasure u).restrict (Ioi 0) ∧
        S.Excited ∧
        ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
          (∀ v ≥ T, ∫ t in T..v, relFlex S t ≤ I) ∧
          μstar / (2 * Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA)) * βstar)) ≤
            (1 / S.M T + I)⁻¹) :
    let δ : ℝ := μstar / (2 * Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA)) * βstar))
    0 < δ ∧
    C.spec.proj (Ioo 0 δ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 := by
  intro δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨hproj, huniq⟩ := stripped_continuum_gap_of_reciprocal_flexibility C hδ hrec
  exact ⟨hδ, hproj, huniq⟩

theorem nonabelian_vs_abelian_multiscale_dichotomy
    (N : ℕ) (hN : 2 ≤ N)
    (F : Vec (N ^ 2 - 1)) (F₁ : Vec 1) (X₁ : Fin 4 → Vec 1)
    {d : ℕ} (L : MetricLieAlg d) {u v : Vec d} (hne : L.bracket u v ≠ 0)
    {ι : Type*} [Fintype ι] (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1) (hnz : ∃ i, ev i ≠ 0) :
    Matrix.trace (((suN N hN).adMat F)ᵀ * (suN N hN).adMat F) = (N : ℝ) * euclInner F F ∧
    Matrix.trace ((u1Alg.adMat F₁)ᵀ * u1Alg.adMat F₁) = 0 ∧
    -((11 * (N : ℝ)) / (24 * Real.pi ^ 2)) < 0 ∧
    blockBCHComm4 u1Alg X₁ = 0 ∧
    (let X : Fin 4 → Vec d := ![u, v, -u, -v]
     blockSum4 X = 0 ∧ 0 < euclInner (blockBCHComm4 L X) (blockBCHComm4 L X)) ∧
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) < 0 := by
  obtain ⟨hsuN, hu1⟩ := suN_vs_u1_paramagnetic_casimir N hN F F₁
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdrift : -((11 * (N : ℝ)) / (24 * Real.pi ^ 2)) < 0 := by
    have hpos : 0 < (11 * (N : ℝ)) / (24 * Real.pi ^ 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    linarith
  obtain ⟨hsum, _, hpos_bch⟩ := bch_2x2_zero_linear_flux_nonzero_commutator L hne
  have hlog := (pm_paired_spectrum_logdet_exact_antiscreening ev hlt).2.2 hnz
  exact ⟨hsuN, hu1, hdrift, bch_2x2_block_commutator_abelian_zero X₁, ⟨hsum, hpos_bch⟩, hlog⟩

end GrandUnification

end YMMassGap.QuantumRigidity.ParamagneticGTGBlocking
