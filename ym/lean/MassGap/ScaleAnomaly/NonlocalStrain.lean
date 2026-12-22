module

public import MassGap.ScaleAnomaly.StrainAudit
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace BigOperators
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.WeakCouplingScaling
open YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.ScaleAnomaly

section SU2QuaternionIdentities

def qReMul (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 - (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)

def qReMulConj (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 + (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)

def qImDot (p q : Fin 4 → ℝ) : ℝ :=
  p 1 * q 1 + p 2 * q 2 + p 3 * q 3

def qImCrossSq (p q : Fin 4 → ℝ) : ℝ :=
  (p 2 * q 3 - p 3 * q 2) ^ 2 + (p 3 * q 1 - p 1 * q 3) ^ 2 + (p 1 * q 2 - p 2 * q 1) ^ 2

def qMul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

def qConj (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0, -p 1, -p 2, -p 3]

theorem su2_im_sq_casimir_split (p : Fin 4 → ℝ)
    (hunit : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1) :
    qImDot p p = 3 / 4 - (1 / 4) * (4 * p 0 ^ 2 - 1) := by
  unfold qImDot
  linarith

theorem su2_im_dot_casimir_split (p q : Fin 4 → ℝ) :
    qImDot p q =
      (3 / 4) * qReMulConj p q - (1 / 2) * (qReMul p q + (1 / 2) * qReMulConj p q) := by
  unfold qImDot qReMul qReMulConj
  ring

theorem su2_commutator_eq_two_cross_sq (p q : Fin 4 → ℝ)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1)
    (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    1 - (qMul (qMul p q) (qMul (qConj p) (qConj q))) 0 = 2 * qImCrossSq p q := by
  unfold qMul qConj qImCrossSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

end SU2QuaternionIdentities

section Stage2CasimirInversion

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

theorem stage2_casimir_luscher_inversion {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {ι : Type*} [Fintype ι]
    {P : A} {β cF c₀ : ℝ} (hcF : cF ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hcasimir : lap C.X P = -((4 * cF) • P))
    (O : ι → A) (a lam : ι → ℝ)
    (hlam_ne : ∀ k : ι, lam k ≠ 0)
    (hO_eig : ∀ k : ι, lap C.X (O k) = -(lam k • O k))
    (hdecomp : grad C.X P P = c₀ • (1 : A) + ∑ k : ι, a k • O k) :
    let u₀ : A := (1 / (4 * cF)) • P
    let u₁ : A := ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • O k
    let v₀ : LieAxis Link d → A := fun i => C.X i u₀
    let v₁ : LieAxis Link d → A := fun i => C.X i u₁
    (-lieDiv C (fun i => v₀ i + v₁ i) =
      (P - C.avg P • (1 : A)) -
        β • (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A))) ∧
    ((4 * cF) * C.avg P = β * (c₀ + ∑ k : ι, a k * C.avg (O k))) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v₀ h - strainForm C v₁ h +
          β * C.avg ((grad C.X h h - f • (h * h)) *
            (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A)))) := by
  intro u₀ u₁ v₀ v₁
  have h4ne : 4 * cF ≠ 0 := mul_ne_zero (by norm_num) hcF

  have hdiv_grad : ∀ u : A,
      -lieDiv C (fun i => C.X i u) = -lap C.X u - β • grad C.X P u := by
    intro u
    have hpos : lieDiv C (fun i => C.X i u) = lap C.X u + β • grad C.X P u := by
      unfold lieDiv lap grad
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hscore i]
      have h2 : (2 : ℝ) • (((β / 2) • C.X i P) * C.X i u) = β • (C.X i P * C.X i u) := by
        rw [smul_mul_assoc, smul_smul]
        congr 1; ring
      rw [h2]
    rw [hpos]; abel

  have havg_div_zero : ∀ v : LieAxis Link d → A, C.avg (lieDiv C v) = 0 := by
    intro v
    have hibp := lieDiv_ibp C (1 : A) v
    rw [one_mul] at hibp
    have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
      have h := C.product i 1 1; simpa using h
    simp [hX1] at hibp
    exact hibp

  have hlap_u0 : -lap C.X u₀ = P := by
    have h : lap C.X u₀ = (1 / (4 * cF)) • lap C.X P := by
      unfold lap u₀
      simp only [map_smul, Finset.smul_sum]
    rw [h, hcasimir, smul_neg, neg_neg, smul_smul,
      show (1 / (4 * cF)) * (4 * cF) = 1 by field_simp [h4ne], one_smul]

  have hgrad_u0 : grad C.X P u₀ = (1 / (4 * cF)) • grad C.X P P := by
    unfold grad u₀
    simp only [map_smul, Algebra.mul_smul_comm, Finset.smul_sum]

  have hlap_u1 : -lap C.X u₁ = (β / (4 * cF)) • ∑ k : ι, a k • O k := by
    have hsum : lap C.X u₁ = ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • lap C.X (O k) := by
      unfold lap u₁
      have hXsum : ∀ i : LieAxis Link d,
          C.X i (C.X i (∑ k : ι, ((β * a k) / (4 * cF * lam k)) • O k)) =
          ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • C.X i (C.X i (O k)) := fun i => by
        simp only [map_sum, map_smul]
      simp_rw [hXsum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.smul_sum]
    rw [hsum]
    have hsimp : ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • lap C.X (O k) =
        -((β / (4 * cF)) • ∑ k : ι, a k • O k) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hO_eig k, smul_neg, smul_smul, smul_smul]
      have hne := hlam_ne k
      congr 2
      field_simp [h4ne, hne]
    rw [hsimp, neg_neg]

  have hsum_v : (fun i => v₀ i + v₁ i) = fun i => C.X i (u₀ + u₁) := by
    funext i; simp only [v₀, v₁, map_add]
  have hdiv_raw : -lieDiv C (fun i => v₀ i + v₁ i) =
      P - ((β * c₀) / (4 * cF)) • (1 : A) - β • grad C.X P u₁ := by
    have hlin_lap : lap C.X (u₀ + u₁) = lap C.X u₀ + lap C.X u₁ := by
      unfold lap; simp only [map_add, Finset.sum_add_distrib]
    have hlin_grad : grad C.X P (u₀ + u₁) = grad C.X P u₀ + grad C.X P u₁ := by
      unfold grad; simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsum_v, hdiv_grad (u₀ + u₁), hlin_lap, hlin_grad, smul_add]
    have hneg_add : -(lap C.X u₀ + lap C.X u₁) = (-lap C.X u₀) + (-lap C.X u₁) := by abel
    rw [hneg_add, hlap_u0, hlap_u1, hgrad_u0, hdecomp, smul_add, smul_add, smul_smul, smul_smul]
    have hcoeff : β * (1 / (4 * cF)) = β / (4 * cF) := by ring
    have hcoeff2 : (β / (4 * cF)) * c₀ = (β * c₀) / (4 * cF) := by ring
    simp only [smul_smul, hcoeff, hcoeff2]
    abel

  have havg_eq : C.avg P - (β * c₀) / (4 * cF) - β * C.avg (grad C.X P u₁) = 0 := by
    have h0 : C.avg (-lieDiv C (fun i => v₀ i + v₁ i)) = 0 := by
      rw [map_neg, havg_div_zero, neg_zero]
    rw [hdiv_raw, map_sub, map_sub, map_smul, map_smul, C.one, smul_eq_mul, smul_eq_mul, mul_one] at h0
    exact h0

  have hsd : (4 * cF) * C.avg P = β * (c₀ + ∑ k : ι, a k * C.avg (O k)) := by
    have h1 := (two_stage_casimir_wilson_strain_split hF hcF hscore hcasimir).2.1
    rw [hdecomp, map_add, map_smul, C.one, smul_eq_mul, mul_one, map_sum] at h1
    have hsum_avg : ∑ k : ι, C.avg (a k • O k) = ∑ k : ι, a k * C.avg (O k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hsum_avg] at h1
    exact h1

  have hcont : -lieDiv C (fun i => v₀ i + v₁ i) =
      (P - C.avg P • (1 : A)) - β • (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A)) := by
    rw [hdiv_raw, smul_sub, smul_smul]
    have hc : (β * c₀) / (4 * cF) = C.avg P - β * C.avg (grad C.X P u₁) := by linarith
    rw [hc, sub_smul]
    abel
  refine ⟨hcont, hsd, fun {h f} heig => ?_⟩
  have hneg_cont : lieDiv C (fun i => v₀ i + v₁ i) =
      -((P - C.avg P • (1 : A)) - β • (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A))) := by
    have := congrArg Neg.neg hcont
    simpa using this
  have htot := lieFrame_coupling_flow_strain hF (fun i => v₀ i + v₁ i) heig hneg_cont
  have hstrain_add : strainForm C (fun i => v₀ i + v₁ i) h =
      strainForm C v₀ h + strainForm C v₁ h := by
    unfold strainForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]; congr 1; rw [map_add, map_add]; ring
  rw [mul_sub, map_sub, Algebra.mul_smul_comm, map_smul, smul_eq_mul, hstrain_add] at htot
  linarith

end Stage2CasimirInversion

section IntegratedWilsonFlow

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

theorem integrated_wilson_flow_continuity_and_sd {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P P_T u_T : A} {β : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (htelescope : grad C.X P u_T = (1 / β) • (P_T - P)) :
    let v_T : LieAxis Link d → A := fun i => C.X i u_T
    (-lieDiv C v_T = (P - P_T) - lap C.X u_T) ∧
    (C.avg (P_T - P) = -C.avg (lap C.X u_T)) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v_T h +
        C.avg ((grad C.X h h - f • (h * h)) * (P_T - C.avg P_T • (1 : A))) +
        C.avg ((grad C.X h h - f • (h * h)) * (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)))) ∧
    (∀ {c_T c_L : ℝ}, P_T = c_T • (1 : A) → lap C.X u_T = c_L • (1 : A) →
      -lieDiv C v_T = P - C.avg P • (1 : A)) := by
  intro v_T
  have hdiv : -lieDiv C v_T = (P - P_T) - lap C.X u_T := by
    have hpos : lieDiv C v_T = lap C.X u_T + β • grad C.X P u_T := by
      unfold lieDiv lap grad v_T
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hscore i]
      have h2 : (2 : ℝ) • (((β / 2) • C.X i P) * C.X i u_T) = β • (C.X i P * C.X i u_T) := by
        rw [smul_mul_assoc, smul_smul]; congr 1; ring
      rw [h2]
    rw [hpos, htelescope, smul_smul, show β * (1 / β) = 1 by field_simp [hβ], one_smul]
    abel
  have havg_div_zero : C.avg (lieDiv C v_T) = 0 := by
    have hibp := lieDiv_ibp C (1 : A) v_T
    rw [one_mul] at hibp
    have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
      have h := C.product i 1 1; simpa using h
    simp [hX1] at hibp
    exact hibp
  have hsd : C.avg (P_T - P) = -C.avg (lap C.X u_T) := by
    have h0 : C.avg (-lieDiv C v_T) = 0 := by rw [map_neg, havg_div_zero, neg_zero]
    rw [hdiv, map_sub, map_sub] at h0
    rw [map_sub]
    linarith
  have havg_rel : C.avg P = C.avg P_T + C.avg (lap C.X u_T) := by
    rw [map_sub] at hsd; linarith
  have hcont_centered :
      lieDiv C v_T =
        -((P - C.avg P • (1 : A)) -
          (P_T - C.avg P_T • (1 : A)) -
          (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A))) := by
    have h1 : -lieDiv C v_T =
        (P - C.avg P • (1 : A)) -
        (P_T - C.avg P_T • (1 : A)) -
        (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)) := by
      rw [hdiv, havg_rel, add_smul]
      abel
    have := congrArg Neg.neg h1
    simpa using this
  refine ⟨hdiv, hsd, fun {h f} heig => ?_, fun {c_T c_L} hPT hL => ?_⟩
  · have htot := lieFrame_coupling_flow_strain hF v_T heig hcont_centered
    rw [mul_sub, mul_sub, map_sub, map_sub] at htot
    linarith
  · have hcT : C.avg P_T = c_T := by rw [hPT, map_smul, C.one, smul_eq_mul, mul_one]
    have hcL : C.avg (lap C.X u_T) = c_L := by rw [hL, map_smul, C.one, smul_eq_mul, mul_one]
    have h1 : -lieDiv C v_T =
        (P - C.avg P • (1 : A)) -
        (P_T - C.avg P_T • (1 : A)) -
        (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)) := by
      rw [hdiv, havg_rel, add_smul]; abel
    rw [h1, hcT, hcL, hPT, hL, sub_self, sub_self, sub_zero, sub_zero]

end IntegratedWilsonFlow

section DynamicExponentZ2

theorem langevin_sqrt_mass_recovery
    {f_Lang lam D₀ E_slice C β : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD₀ : 0 < D₀)
    (hC : 0 < C) (hβ : 0 < β) (hf : 0 ≤ f_Lang)
    (hsusc : f_Lang * (((1 + lam) / (1 - lam)) * D₀) ≤ E_slice)
    (hIR : E_slice ≤ C * β * (1 - lam) * D₀) :
    Real.sqrt (f_Lang / (C * β)) ≤ 1 - lam := by
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1plam : 1 ≤ 1 + lam := by linarith
  have hstep1 : f_Lang * (1 / (1 - lam)) * D₀ ≤ C * β * (1 - lam) * D₀ := by
    have hlow : f_Lang * (1 / (1 - lam)) * D₀ ≤ f_Lang * (((1 + lam) / (1 - lam)) * D₀) := by
      have hfrac : 1 / (1 - lam) ≤ (1 + lam) / (1 - lam) :=
        div_le_div_of_nonneg_right h1plam h1mlam.le
      have hmul := mul_le_mul_of_nonneg_left hfrac hf
      have hmul2 := mul_le_mul_of_nonneg_right hmul hD₀.le
      simpa [mul_assoc] using hmul2
    exact hlow.trans (hsusc.trans hIR)
  have hcancelD : f_Lang * (1 / (1 - lam)) ≤ C * β * (1 - lam) :=
    le_of_mul_le_mul_right hstep1 hD₀
  have hsq : f_Lang / (C * β) ≤ (1 - lam) ^ 2 := by
    have hmul : f_Lang ≤ C * β * (1 - lam) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right hcancelD h1mlam.le
      have hlhs : f_Lang * (1 / (1 - lam)) * (1 - lam) = f_Lang := by field_simp [h1mlam.ne']
      rw [hlhs] at h2
      linarith
    exact (div_le_iff₀ (mul_pos hC hβ)).mpr (by linarith)
  exact (Real.sqrt_le_iff).mpr ⟨h1mlam.le, hsq⟩

theorem su2_langevin_horizontal_headroom :
    (∀ N : ℕ, 2 ≤ N → 2 * suNAsympRate N < (24 : ℝ) / ((N : ℝ) ^ 2 - 1)) ∧
    ((8 / 3 : ℝ) < (1 / 2) * (2 * suNAsympRate 2)) ∧
    ((2 * suNAsympRate 2 - (8 / 3 : ℝ)) / (2 * suNAsympRate 2) > 1 / 2) := by
  have hlocal : ∀ N : ℕ, 2 ≤ N → 2 * suNAsympRate N < (24 : ℝ) / ((N : ℝ) ^ 2 - 1) := by
    intro N hN
    have h := suN_local_flow_exceeds_asymp_rate hN
    have h24 : (24 : ℝ) / ((N : ℝ) ^ 2 - 1) = 2 * ((12 : ℝ) / ((N : ℝ) ^ 2 - 1)) := by ring
    linarith
  have hraz := su2_horizontal_floor_razor_margin.1
  have hc2_pos : 0 < suNAsympRate 2 := by
    unfold suNAsympRate; positivity
  refine ⟨hlocal, by linarith, ?_⟩
  rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
  linarith

end DynamicExponentZ2

end YMMassGap.ScaleAnomaly
