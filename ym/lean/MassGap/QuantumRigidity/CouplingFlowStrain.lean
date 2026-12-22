module

public import MassGap.QuantumRigidity.GeneralVacuum
public import MassGap.QuantumRigidity.SU4StrongCoupling
public import MassGap.QuantumRigidity.WeakCouplingScaling
public import MassGap.Compensation.Flow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix ComplexConjugate RealInnerProductSpace
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.MinimalBridge
open YMMassGap.QuantumRigidity.SU4RP
open YMMassGap.QuantumRigidity.SU4StrongCoupling
open YMMassGap.QuantumRigidity.WeakCouplingScaling

namespace YMMassGap.QuantumRigidity.CouplingFlowStrain

section LieFrameStrain

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

def lieDiv {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) : A :=
  ∑ i : LieAxis Link d, (C.X i (v i) + (2 : ℝ) • (C.X i C.ℓ * v i))

def strainForm {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) (h : A) : ℝ :=
  ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
    C.avg ((C.X i (v j) + C.X j (v i)) * (C.X i h * C.X j h))

theorem lieDiv_ibp {d : ℕ} (C : Core (LieAxis Link d) A)
    (g : A) (v : LieAxis Link d → A) :
    C.avg (g * lieDiv C v) = - ∑ i : LieAxis Link d, C.avg (C.X i g * v i) := by
  unfold lieDiv
  rw [Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hparts := C.parts i (g * v i)
  rw [C.product] at hparts
  rw [map_add] at hparts
  have h1 : g * (C.X i (v i) + (2 : ℝ) • (C.X i C.ℓ * v i)) =
      g * C.X i (v i) + (2 : ℝ) • (C.X i C.ℓ * (g * v i)) := by
    rw [mul_add, Algebra.mul_smul_comm]
    congr 1; congr 1; ring
  rw [h1, map_add, map_smul, smul_eq_mul]
  linarith

theorem core_H_dirichlet {d : ℕ} (C : Core (LieAxis Link d) A) (g f : A) :
    C.avg (g * C.H f) = C.avg (grad C.X g f) := by
  have hH : C.H f = -lieDiv C (fun i => C.X i f) := by
    unfold Core.H lieDiv lap grad
    have hsub : -∑ i : LieAxis Link d, C.X i (C.X i f) -
        (∑ i : LieAxis Link d, C.X i C.ℓ * C.X i f + ∑ i : LieAxis Link d, C.X i C.ℓ * C.X i f) =
        ∑ i : LieAxis Link d, (-(C.X i (C.X i f)) - (C.X i C.ℓ * C.X i f + C.X i C.ℓ * C.X i f)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [hsub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [two_smul]; abel
  rw [hH, mul_neg, map_neg, lieDiv_ibp, neg_neg]
  unfold grad
  rw [map_sum]

lemma lieFrame_comm_quad_zero {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (h : A) (j : LieAxis Link d) :
    ∑ i : LieAxis Link d, C.X i h * lieComm C h j i = 0 := by

  have hsplit :
      ∑ i : LieAxis Link d, C.X i h * lieComm C h j i =
      ∑ a : Fin d, C.X (j.1, a) h * lieComm C h (j.1, j.2) (j.1, a) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j.1]
    · intro e _ he
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsep : lieComm C h j (e, a) = 0 := hF.separate h j (e, a) (Ne.symm he)
      rw [hsep, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j.1) hmem
  rw [hsplit]

  have hexp :
      ∑ a : Fin d, C.X (j.1, a) h * lieComm C h (j.1, j.2) (j.1, a) =
      ∑ a : Fin d, ∑ c : Fin d,
        (L.bracket (eVec j.2) (eVec a) c) • (C.X (j.1, a) h * C.X (j.1, c) h) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hF.bracket h j.1 j.2 a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Algebra.mul_smul_comm]
  rw [hexp]

  have hanti : ∀ a c : Fin d,
      L.bracket (eVec j.2) (eVec a) c = -L.bracket (eVec j.2) (eVec c) a := by
    intro a c
    have had := L.ad_invariant (eVec j.2) (eVec a) (eVec c)
    have h1 : euclInner (L.bracket (eVec j.2) (eVec a)) (eVec c) =
        L.bracket (eVec j.2) (eVec a) c := by
      unfold euclInner eVec
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have h2 : euclInner (eVec a) (L.bracket (eVec j.2) (eVec c)) =
        L.bracket (eVec j.2) (eVec c) a := by
      unfold euclInner eVec
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    rw [h1, h2] at had
    linarith

  set T : A := ∑ a : Fin d, ∑ c : Fin d,
      (L.bracket (eVec j.2) (eVec a) c) • (C.X (j.1, a) h * C.X (j.1, c) h)
  have hneg : T = -T := by
    calc T = ∑ c : Fin d, ∑ a : Fin d,
              (L.bracket (eVec j.2) (eVec a) c) • (C.X (j.1, a) h * C.X (j.1, c) h) :=
            Finset.sum_comm
      _ = ∑ c : Fin d, ∑ a : Fin d,
            - ((L.bracket (eVec j.2) (eVec c) a) • (C.X (j.1, c) h * C.X (j.1, a) h)) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
            rw [hanti a c, neg_smul, mul_comm (C.X (j.1, a) h)]
      _ = -T := by
            simp only [Finset.sum_neg_distrib, T]
  have h2T : (2 : ℝ) • T = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel T]
    exact congrArg (T + ·) hneg
  have hinv := congrArg (fun z : A => ((1 / 2 : ℝ) • z)) h2T
  simpa [smul_smul] using hinv

lemma strainForm_eq_two_mul {d : ℕ} (C : Core (LieAxis Link d) A)
    (v : LieAxis Link d → A) (h : A) :
    strainForm C v h =
      2 * ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (v j) * (C.X i h * C.X j h)) := by
  unfold strainForm
  have hsplit :
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (v j) + C.X j (v i)) * (C.X i h * C.X j h))) =
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (v j) * (C.X i h * C.X j h))) +
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X j (v i) * (C.X i h * C.X j h))) := by
    simp only [add_mul, map_add, Finset.sum_add_distrib]
  rw [hsplit]
  have hswap :
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X j (v i) * (C.X i h * C.X j h))) =
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (v j) * (C.X i h * C.X j h))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1; ring
  rw [hswap]; ring

theorem lieFrame_coupling_flow_strain {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {h S : A} {f : ℝ} (v : LieAxis Link d → A)
    (heig : C.H h = f • h) (hcont : lieDiv C v = -S) :
    C.avg ((grad C.X h h - f • (h * h)) * S) = -strainForm C v h := by

  have hS : S = -lieDiv C v := by rw [hcont, neg_neg]
  have h1 : C.avg ((grad C.X h h - f • (h * h)) * S) =
      ∑ j : LieAxis Link d, C.avg (C.X j (grad C.X h h - f • (h * h)) * v j) := by
    rw [hS, mul_neg, map_neg, lieDiv_ibp, neg_neg]

  have hX_expand : ∀ j : LieAxis Link d,
      C.X j (grad C.X h h - f • (h * h)) =
      (2 : ℝ) • (∑ i : LieAxis Link d, C.X i h * C.X j (C.X i h)) -
        (2 * f) • (h * C.X j h) := by
    intro j
    rw [map_sub, map_smul, C.product]
    unfold grad
    rw [map_sum]
    have hgrad_j : ∑ i : LieAxis Link d, C.X j (C.X i h * C.X i h) =
        (2 : ℝ) • ∑ i : LieAxis Link d, C.X i h * C.X j (C.X i h) := by
      rw [two_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [C.product]; ring
    rw [hgrad_j]
    have h2 : f • (C.X j h * h + h * C.X j h) = (2 * f) • (h * C.X j h) := by
      have : C.X j h * h + h * C.X j h = (2 : ℝ) • (h * C.X j h) := by rw [two_smul]; ring
      rw [this, smul_smul]; ring_nf
    rw [h2]
  have hLHS : C.avg ((grad C.X h h - f • (h * h)) * S) =
      2 * (∑ j : LieAxis Link d, ∑ i : LieAxis Link d,
            C.avg (v j * (C.X i h * C.X j (C.X i h)))) -
      2 * f * (∑ j : LieAxis Link d, C.avg (v j * (h * C.X j h))) := by
    rw [h1]
    have hterm : ∀ j : LieAxis Link d,
        C.avg (C.X j (grad C.X h h - f • (h * h)) * v j) =
        2 * (∑ i : LieAxis Link d, C.avg (v j * (C.X i h * C.X j (C.X i h)))) -
        2 * f * C.avg (v j * (h * C.X j h)) := by
      intro j
      rw [hX_expand j, sub_mul, map_sub, smul_mul_assoc, map_smul, smul_mul_assoc, map_smul,
        smul_eq_mul, smul_eq_mul, Finset.sum_mul, map_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; ring
      · congr 1; congr 1; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

  let φ : A := ∑ j : LieAxis Link d, v j * C.X j h
  have htest := core_H_dirichlet C φ h
  rw [heig, Algebra.mul_smul_comm, map_smul, smul_eq_mul] at htest
  have hφ_left : C.avg (φ * h) = ∑ j : LieAxis Link d, C.avg (v j * (h * C.X j h)) := by
    dsimp [φ]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  have hφ_right : C.avg (grad C.X φ h) =
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (v j) * (C.X i h * C.X j h))) +
      (∑ j : LieAxis Link d, ∑ i : LieAxis Link d,
        C.avg (v j * (C.X i h * C.X i (C.X j h)))) := by
    unfold grad
    rw [map_sum]
    have hinner : ∀ i : LieAxis Link d,
        C.avg (C.X i φ * C.X i h) =
        (∑ j : LieAxis Link d, C.avg (C.X i (v j) * (C.X i h * C.X j h))) +
        (∑ j : LieAxis Link d, C.avg (v j * (C.X i h * C.X i (C.X j h)))) := by
      intro i
      dsimp [φ]
      rw [map_sum, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C.product, add_mul, map_add]
      congr 1 <;> congr 1 <;> ring
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hφ_left, hφ_right] at htest

  have hcomm_zero :
      ∑ j : LieAxis Link d, ∑ i : LieAxis Link d,
        C.avg (v j * (C.X i h * C.X j (C.X i h))) -
      ∑ j : LieAxis Link d, ∑ i : LieAxis Link d,
        C.avg (v j * (C.X i h * C.X i (C.X j h))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    have hsum :
        (∑ i : LieAxis Link d,
          (C.avg (v j * (C.X i h * C.X j (C.X i h))) -
           C.avg (v j * (C.X i h * C.X i (C.X j h))))) =
        C.avg (v j * ∑ i : LieAxis Link d, C.X i h * lieComm C h j i) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sub]
      congr 1
      unfold lieComm
      ring
    rw [hsum, lieFrame_comm_quad_zero hF h j, mul_zero, map_zero]
  rw [hLHS, strainForm_eq_two_mul]
  linarith

theorem strain_invariant_under_div_free {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {h : A} {f : ℝ} (v w : LieAxis Link d → A)
    (heig : C.H h = f • h) (hdiv : lieDiv C w = 0) :
    strainForm C w h = 0 ∧ strainForm C (fun i => v i + w i) h = strainForm C v h := by
  have hw0 : strainForm C w h = 0 := by
    have h0 := lieFrame_coupling_flow_strain hF w heig (S := 0) (by simpa using hdiv)
    simp only [mul_zero, map_zero] at h0
    linarith
  refine ⟨hw0, ?_⟩
  have hadd : strainForm C (fun i => v i + w i) h = strainForm C v h + strainForm C w h := by
    unfold strainForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]
    congr 1
    rw [map_add, map_add]
    ring
  rw [hadd, hw0, add_zero]

theorem heat_flow_strain_eq_bochner_vacuum {d : ℕ}
    (C : Core (LieAxis Link d) A) (h : A) :
    strainForm C (fun i => (-2 : ℝ) • C.X i C.ℓ) h =
      -4 * ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (C.X j C.ℓ) * (C.X i h * C.X j h)) := by
  rw [strainForm_eq_two_mul]
  have hsum :
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i ((-2 : ℝ) • C.X j C.ℓ) * (C.X i h * C.X j h))) =
      (-2) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (C.X j C.ℓ) * (C.X i h * C.X j h))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [hsum]; ring

theorem lieFrame_witten_bochner_flow {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {u s : A} (hpoisson : C.H u = s) :
    lieBending C u + (cA / 4) * C.avg (grad C.X u u) -
      2 * ∑ i : LieAxis Link d, C.mixed u i =
    C.avg (s * s) := by
  have hbal := LieFrame.balance hF hcas u
  rw [hpoisson] at hbal
  linarith

end LieFrameStrain

theorem flow_critical_point_trace_floor {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) (S : ι → ι → ℝ) (ΔP lam_max : ℝ)
    (htrace : ∑ i : ι, S i i = ΔP)
    (hupper : ∀ ξ : ι → ℝ,
      ∑ i : ι, ∑ j : ι, S i j * ξ i * ξ j ≤ lam_max * ∑ i : ι, (ξ i) ^ 2) :
    ΔP / (Fintype.card ι : ℝ) ≤ lam_max := by
  have hdiag : ∀ k : ι, S k k ≤ lam_max := by
    intro k
    let ek : ι → ℝ := Pi.single k (1 : ℝ)
    have hk := hupper ek
    have hlhs : ∑ i : ι, ∑ j : ι, S i j * ek i * ek j = S k k := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [ek, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hrhs : ∑ i : ι, (ek i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro i _ hi; simp [ek, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hlhs, hrhs, mul_one] at hk
    exact hk
  have hsum : ΔP ≤ lam_max * (Fintype.card ι : ℝ) := by
    rw [← htrace]
    calc ∑ i : ι, S i i ≤ ∑ _i : ι, lam_max := Finset.sum_le_sum fun i _ => hdiag i
      _ = lam_max * (Fintype.card ι : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
  exact (div_le_iff₀ hpos).mpr hsum

theorem suN_local_flow_exceeds_asymp_rate {N : ℕ} (hN : 2 ≤ N) :
    suNAsympRate N < (12 : ℝ) / ((N : ℝ) ^ 2 - 1) := by
  unfold suNAsympRate
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by nlinarith
  have hNm1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 11 := by
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  rw [div_lt_div_iff₀ (by positivity) hNm1]
  nlinarith

def plaqCurlSum {N : ℕ} (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Y 0 + Y 1 + Y 2 + Y 3

def plaqCommSum {N : ℕ} (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  matComm (Y 0) (Y 1) + matComm (Y 0) (Y 2) + matComm (Y 0) (Y 3) +
  matComm (Y 1) (Y 2) + matComm (Y 1) (Y 3) + matComm (Y 2) (Y 3)

def plaqHessCurl {N : ℕ} (U_p : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (U_p * (plaqCurlSum Y * plaqCurlSum Y))).re / (N : ℝ)

def plaqHessComm {N : ℕ} (U_p : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (U_p * plaqCommSum Y)).re / (N : ℝ)

def matJet2 {N : ℕ} (t : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + (t : ℂ) • Y + (((t ^ 2 / 2 : ℝ) : ℂ)) • (Y * Y)

lemma ordered_four_factor_second_order {N : ℕ}
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2 + Y 3 * Y 3) +
      (2 : ℂ) • (Y 0 * Y 1 + Y 0 * Y 2 + Y 0 * Y 3 + Y 1 * Y 2 + Y 1 * Y 3 + Y 2 * Y 3) =
    plaqCurlSum Y * plaqCurlSum Y + plaqCommSum Y := by
  unfold plaqCurlSum plaqCommSum matComm
  rw [two_smul]
  noncomm_ring

theorem suN_plaquette_hessian_split {N : ℕ} (U_p : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    let w : ℝ → ℝ := fun t =>
      (Matrix.trace (U_p * (matJet2 t (Y 0) * matJet2 t (Y 1) * matJet2 t (Y 2) * matJet2 t (Y 3)))).re / (N : ℝ)
    HasDerivAt (deriv w) (plaqHessCurl U_p Y + plaqHessComm U_p Y) 0 := by
  intro w

  let c0 : ℝ := (Matrix.trace U_p).re / (N : ℝ)
  let c1 : ℝ := (Matrix.trace (U_p * plaqCurlSum Y)).re / (N : ℝ)
  let M2 : Matrix (Fin N) (Fin N) ℂ :=
    (1 / 2 : ℂ) • (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2 + Y 3 * Y 3) +
      (Y 0 * Y 1 + Y 0 * Y 2 + Y 0 * Y 3 + Y 1 * Y 2 + Y 1 * Y 3 + Y 2 * Y 3)
  let c2 : ℝ := (Matrix.trace (U_p * M2)).re / (N : ℝ)

  have h2c2 : 2 * c2 = plaqHessCurl U_p Y + plaqHessComm U_p Y := by
    have h2M2 : (2 : ℂ) • M2 = plaqCurlSum Y * plaqCurlSum Y + plaqCommSum Y := by
      dsimp only [M2]
      rw [smul_add, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
      exact ordered_four_factor_second_order Y
    have htr : (2 : ℝ) * (Matrix.trace (U_p * M2)).re =
        (Matrix.trace (U_p * (plaqCurlSum Y * plaqCurlSum Y))).re +
        (Matrix.trace (U_p * plaqCommSum Y)).re := by
      have h1 : U_p * ((2 : ℂ) • M2) =
          U_p * (plaqCurlSum Y * plaqCurlSum Y) + U_p * plaqCommSum Y := by
        rw [h2M2, mul_add]
      have h2 := congrArg (fun M => (Matrix.trace M).re) h1
      rw [Algebra.mul_smul_comm, Matrix.trace_smul, Matrix.trace_add, Complex.add_re] at h2
      simpa [Complex.smul_re] using h2
    dsimp only [c2, plaqHessCurl, plaqHessComm]
    rw [← add_div, ← htr]
    ring

  let φ : Matrix (Fin N) (Fin N) ℂ → ℝ := fun M => (Matrix.trace (U_p * M)).re / (N : ℝ)
  have hφ_add : ∀ A B, φ (A + B) = φ A + φ B := fun A B => by
    dsimp only [φ]; rw [mul_add, Matrix.trace_add, Complex.add_re, add_div]
  have hφ_smul : ∀ (r : ℝ) A, φ ((r : ℂ) • A) = r * φ A := fun r A => by
    dsimp only [φ]
    rw [Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

  let A0 := Y 0; let A1 := Y 1; let A2 := Y 2; let A3 := Y 3
  let B0 := A0 * A0; let B1 := A1 * A1; let B2 := A2 * A2; let B3 := A3 * A3

  have hpoly : ∃ (a3 a4 a5 a6 a7 a8 : ℝ),
      ∀ t : ℝ, w t = c0 + c1 * t + c2 * t ^ 2 +
        a3 * t ^ 3 + a4 * t ^ 4 + a5 * t ^ 5 + a6 * t ^ 6 + a7 * t ^ 7 + a8 * t ^ 8 := by
    let P1 : Matrix (Fin N) (Fin N) ℂ := A0 + A1
    let P2 : Matrix (Fin N) (Fin N) ℂ := (1/2 : ℂ) • (B0 + B1) + A0 * A1
    let P3 : Matrix (Fin N) (Fin N) ℂ := (1/2 : ℂ) • (A0 * B1 + B0 * A1)
    let P4 : Matrix (Fin N) (Fin N) ℂ := (1/4 : ℂ) • (B0 * B1)
    let Q1 : Matrix (Fin N) (Fin N) ℂ := A2 + A3
    let Q2 : Matrix (Fin N) (Fin N) ℂ := (1/2 : ℂ) • (B2 + B3) + A2 * A3
    let Q3 : Matrix (Fin N) (Fin N) ℂ := (1/2 : ℂ) • (A2 * B3 + B2 * A3)
    let Q4 : Matrix (Fin N) (Fin N) ℂ := (1/4 : ℂ) • (B2 * B3)
    have hpair : ∀ (X Z : Matrix (Fin N) (Fin N) ℂ) (t : ℝ),
        matJet2 t X * matJet2 t Z =
        1 + (t : ℂ) • (X + Z) +
        ((t ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (X * X + Z * Z) + X * Z) +
        ((t ^ 3 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (X * (Z * Z) + (X * X) * Z)) +
        ((t ^ 4 : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((X * X) * (Z * Z))) := by
      intro X Z t
      dsimp only [matJet2]
      simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_smul, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      module
    let C3 := P3 + P2 * Q1 + P1 * Q2 + Q3
    let C4 := P4 + P3 * Q1 + P2 * Q2 + P1 * Q3 + Q4
    let C5 := P4 * Q1 + P3 * Q2 + P2 * Q3 + P1 * Q4
    let C6 := P4 * Q2 + P3 * Q3 + P2 * Q4
    let C7 := P4 * Q3 + P3 * Q4
    let C8 := P4 * Q4
    refine ⟨φ C3, φ C4, φ C5, φ C6, φ C7, φ C8, fun t => ?_⟩
    have hprod : matJet2 t A0 * matJet2 t A1 * matJet2 t A2 * matJet2 t A3 =
        1 + (t : ℂ) • plaqCurlSum Y + ((t ^ 2 : ℝ) : ℂ) • M2 +
        ((t ^ 3 : ℝ) : ℂ) • C3 + ((t ^ 4 : ℝ) : ℂ) • C4 + ((t ^ 5 : ℝ) : ℂ) • C5 +
        ((t ^ 6 : ℝ) : ℂ) • C6 + ((t ^ 7 : ℝ) : ℂ) • C7 + ((t ^ 8 : ℝ) : ℂ) • C8 := by
      rw [mul_assoc (matJet2 t A0 * matJet2 t A1), hpair A0 A1 t, hpair A2 A3 t]
      have hPQ1 : P1 + Q1 = plaqCurlSum Y := by
        dsimp only [P1, Q1, plaqCurlSum, A0, A1, A2, A3]; abel
      have hPQ2 : P2 + P1 * Q1 + Q2 = M2 := by
        dsimp only [P1, P2, Q1, Q2, M2, B0, B1, B2, B3, A0, A1, A2, A3]
        rw [smul_add, smul_add, smul_add, smul_add, smul_add]
        noncomm_ring
      rw [← hPQ1, ← hPQ2]
      dsimp only [C3, C4, C5, C6, C7, C8, P1, P2, P3, P4, Q1, Q2, Q3, Q4, B0, B1, B2, B3]
      simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_smul, Complex.ofReal_pow]
      module
    have hw_eq : w t = φ (matJet2 t A0 * matJet2 t A1 * matJet2 t A2 * matJet2 t A3) := rfl
    rw [hw_eq, hprod]
    simp only [hφ_add, hφ_smul]
    have h0 : φ 1 = c0 := by dsimp only [φ, c0]; rw [mul_one]
    have h1' : φ (plaqCurlSum Y) = c1 := rfl
    have h2' : φ M2 = c2 := rfl
    rw [h0, h1', h2']
    ring
  obtain ⟨a3, a4, a5, a6, a7, a8, hw_poly⟩ := hpoly

  have hderiv : ∀ t : ℝ, deriv w t =
      c1 + 2 * c2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 +
      5 * a5 * t ^ 4 + 6 * a6 * t ^ 5 + 7 * a7 * t ^ 6 + 8 * a8 * t ^ 7 := by
    intro t
    have hfun : w = fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 +
        a3 * x ^ 3 + a4 * x ^ 4 + a5 * x ^ 5 + a6 * x ^ 6 + a7 * x ^ 7 + a8 * x ^ 8 :=
      funext hw_poly
    rw [hfun]
    have h1 := hasDerivAt_const t c0
    have h2 := (hasDerivAt_id' t).const_mul c1
    have h3 := (hasDerivAt_pow 2 t).const_mul c2
    have h4 := (hasDerivAt_pow 3 t).const_mul a3
    have h5 := (hasDerivAt_pow 4 t).const_mul a4
    have h6 := (hasDerivAt_pow 5 t).const_mul a5
    have h7 := (hasDerivAt_pow 6 t).const_mul a6
    have h8 := (hasDerivAt_pow 7 t).const_mul a7
    have h9 := (hasDerivAt_pow 8 t).const_mul a8
    have hd : HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 +
        a3 * x ^ 3 + a4 * x ^ 4 + a5 * x ^ 5 + a6 * x ^ 6 + a7 * x ^ 7 + a8 * x ^ 8) _ t :=
      (((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
    rw [hd.deriv]; ring
  rw [show deriv w = fun t : ℝ =>
      c1 + 2 * c2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 +
      5 * a5 * t ^ 4 + 6 * a6 * t ^ 5 + 7 * a7 * t ^ 6 + 8 * a8 * t ^ 7 from funext hderiv]
  have h1 := hasDerivAt_const (0 : ℝ) c1
  have h2 := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * c2)
  have h3 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * a3)
  have h4 := (hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * a4)
  have h5 := (hasDerivAt_pow 4 (0 : ℝ)).const_mul (5 * a5)
  have h6 := (hasDerivAt_pow 5 (0 : ℝ)).const_mul (6 * a6)
  have h7 := (hasDerivAt_pow 6 (0 : ℝ)).const_mul (7 * a7)
  have h8 := (hasDerivAt_pow 7 (0 : ℝ)).const_mul (8 * a8)
  have hd2 : HasDerivAt (fun t : ℝ =>
      c1 + 2 * c2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 +
      5 * a5 * t ^ 4 + 6 * a6 * t ^ 5 + 7 * a7 * t ^ 6 + 8 * a8 * t ^ 7) _ 0 :=
    ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8
  refine hd2.congr_deriv ?_
  rw [← h2c2]; ring

theorem abelian_plaquette_hessian_comm_zero {N : ℕ} (U_p : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hcomm : ∀ k l : Fin 4, Y k * Y l = Y l * Y k) :
    plaqHessComm U_p Y = 0 := by
  unfold plaqHessComm plaqCommSum matComm
  simp only [hcomm 0 1, hcomm 0 2, hcomm 0 3, hcomm 1 2, hcomm 1 3, hcomm 2 3,
    sub_self, add_zero, mul_zero, Matrix.trace_zero, Complex.zero_re, zero_div]

theorem suN_plaquette_hessian_at_id_nonpos {N : ℕ}
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hskew : ∀ k : Fin 4, (Y k)ᴴ = -Y k) :
    plaqHessComm (1 : Matrix (Fin N) (Fin N) ℂ) Y = 0 ∧
    plaqHessCurl (1 : Matrix (Fin N) (Fin N) ℂ) Y ≤ 0 := by
  constructor
  · unfold plaqHessComm plaqCommSum matComm
    rw [one_mul]
    have htr : ∀ A B : Matrix (Fin N) (Fin N) ℂ, Matrix.trace (A * B - B * A) = 0 := by
      intro A B; rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    simp only [Matrix.trace_add, htr, add_zero, Complex.zero_re, zero_div]
  · unfold plaqHessCurl
    rw [one_mul]
    let S := plaqCurlSum Y
    have hSskew : Sᴴ = -S := by
      dsimp only [S, plaqCurlSum]
      simp only [Matrix.conjTranspose_add, hskew]
      abel
    have hSS : (Matrix.trace (S * S)).re = - ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (S i j) := by
      have h1 : S * S = -(Sᴴ * S) := by rw [hSskew, neg_mul, neg_neg]
      rw [h1, Matrix.trace_neg, Complex.neg_re]
      congr 1
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp
    rw [hSS]
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (S i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum_nonneg) (Nat.cast_nonneg N)

theorem suN_plaquette_hessian_comm_indefinite {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (_hε : 0 < ε) :
    ∃ (F : Matrix (Fin N) (Fin N) ℂ) (Yp Ym : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
      Fᴴ = -F ∧ Matrix.trace F = 0 ∧
      (∀ k, (Yp k)ᴴ = -Yp k ∧ Matrix.trace (Yp k) = 0) ∧
      (∀ k, (Ym k)ᴴ = -Ym k ∧ Matrix.trace (Ym k) = 0) ∧
      plaqHessComm (1 + (ε : ℂ) • F) Yp = ε / (2 * (N : ℝ)) ∧
      plaqHessComm (1 + (ε : ℂ) • F) Ym = -(ε / (2 * (N : ℝ))) := by

  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let e1 : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun r s =>
    if (r = i0 ∧ s = i1) ∨ (r = i1 ∧ s = i0) then (-Complex.I / 2) else 0
  let e2 : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun r s =>
    if r = i1 ∧ s = i0 then (1 / 2 : ℂ) else if r = i0 ∧ s = i1 then (-1 / 2 : ℂ) else 0
  let e3 : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun r s =>
    if r = i0 ∧ s = i0 then (-Complex.I / 2) else if r = i1 ∧ s = i1 then (Complex.I / 2) else 0
  let F : Matrix (Fin N) (Fin N) ℂ := -e3
  let Yp : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun k =>
    if k = 0 then e1 else if k = 1 then e2 else 0
  let Ym : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun k =>
    if k = 0 then -e1 else if k = 1 then e2 else 0
  have he1_skew : e1ᴴ = -e1 := by
    ext r s; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, e1, Matrix.of_apply]
    by_cases h : (s = i0 ∧ r = i1) ∨ (s = i1 ∧ r = i0)
    · have h' : (r = i0 ∧ s = i1) ∨ (r = i1 ∧ s = i0) := by tauto
      simp [h, h', div_eq_mul_inv]
    · have h' : ¬((r = i0 ∧ s = i1) ∨ (r = i1 ∧ s = i0)) := by tauto
      simp [h, h']
  have he2_skew : e2ᴴ = -e2 := by
    ext r s; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, e2, Matrix.of_apply]
    by_cases h1 : s = i1 ∧ r = i0
    · rcases h1 with ⟨rfl, rfl⟩; simp [h01, h01.symm]; ring
    · by_cases h2 : s = i0 ∧ r = i1
      · rcases h2 with ⟨rfl, rfl⟩; simp [h01, h01.symm]; ring
      · have h1' : ¬(r = i1 ∧ s = i0) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have h2' : ¬(r = i0 ∧ s = i1) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        simp [h1, h2, h1', h2']
  have he3_skew : e3ᴴ = -e3 := by
    ext r s; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, e3, Matrix.of_apply]
    by_cases h1 : s = i0 ∧ r = i0
    · rcases h1 with ⟨rfl, rfl⟩; simp [div_eq_mul_inv]
    · by_cases h2 : s = i1 ∧ r = i1
      · rcases h2 with ⟨rfl, rfl⟩; simp [h01.symm, div_eq_mul_inv]
      · have h1' : ¬(r = i0 ∧ s = i0) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        have h2' : ¬(r = i1 ∧ s = i1) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        simp [h1, h2, h1', h2']
  have hF_skew : Fᴴ = -F := by simp [F, he3_skew]
  have he1_tr : Matrix.trace e1 = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.diag_apply, e1, Matrix.of_apply]
    split_ifs with h
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact absurd h h01
      · exact absurd h h01.symm
    · rfl
  have he2_tr : Matrix.trace e2 = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.diag_apply, e2, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h1.2) h01.symm
    · exact absurd (h2.1.symm.trans h2.2) h01
    · rfl
  have he3_tr : Matrix.trace e3 = 0 := by
    rw [Matrix.trace]
    have hsum : ∑ r : Fin N, Matrix.diag e3 r = e3 i0 i0 + e3 i1 i1 := by
      have hsub : ∀ r : Fin N, r ∉ ({i0, i1} : Finset (Fin N)) → Matrix.diag e3 r = 0 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [e3, hr.1, hr.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N))) (fun r _ hr => hsub r hr)]
      rw [Finset.sum_pair h01]
      rfl
    rw [hsum]
    simp only [e3, Matrix.of_apply, h01.symm, and_self, ↓reduceIte]
    ring
  have hF_tr : Matrix.trace F = 0 := by simp [F, he3_tr]

  have hcomm_e12 : matComm e1 e2 = e3 := by
    ext r s
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, e1, e2, e3, Matrix.of_apply]
    have hsum1 : ∑ k : Fin N,
        (if (r = i0 ∧ k = i1) ∨ (r = i1 ∧ k = i0) then -Complex.I / 2 else 0) *
        (if k = i1 ∧ s = i0 then (1 / 2 : ℂ) else if k = i0 ∧ s = i1 then -1 / 2 else 0) =
        (if r = i0 ∧ s = i0 then (-Complex.I / 4) else if r = i1 ∧ s = i1 then (Complex.I / 4) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N)))]
      · rw [Finset.sum_pair h01]
        by_cases hr0 : r = i0 <;> by_cases hs0 : s = i0 <;>
          by_cases hr1 : r = i1 <;> by_cases hs1 : s = i1 <;>
          simp [hr0, hs0, hr1, hs1, h01, h01.symm] <;> ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
    have hsum2 : ∑ k : Fin N,
        (if r = i1 ∧ k = i0 then (1 / 2 : ℂ) else if r = i0 ∧ k = i1 then -1 / 2 else 0) *
        (if (k = i0 ∧ s = i1) ∨ (k = i1 ∧ s = i0) then -Complex.I / 2 else 0) =
        (if r = i0 ∧ s = i0 then (Complex.I / 4) else if r = i1 ∧ s = i1 then (-Complex.I / 4) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N)))]
      · rw [Finset.sum_pair h01]
        by_cases hr0 : r = i0 <;> by_cases hs0 : s = i0 <;>
          by_cases hr1 : r = i1 <;> by_cases hs1 : s = i1 <;>
          simp [hr0, hs0, hr1, hs1, h01, h01.symm] <;> ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
    rw [hsum1, hsum2]
    by_cases hr0 : r = i0 <;> by_cases hs0 : s = i0 <;>
      by_cases hr1 : r = i1 <;> by_cases hs1 : s = i1 <;>
      simp [hr0, hs0, hr1, hs1, h01, h01.symm] <;> ring

  have htr_Fe3 : Matrix.trace (F * e3) = (1 / 2 : ℂ) := by
    have hdiag : ∀ r : Fin N, (F * e3) r r =
        if r = i0 ∨ r = i1 then (1 / 4 : ℂ) else 0 := by
      intro r
      simp only [F, Matrix.neg_apply, Matrix.mul_apply, e3, Matrix.of_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N)))]
      · rw [Finset.sum_pair h01]
        by_cases hr0 : r = i0
        · subst hr0; simp [h01, h01.symm]; ring_nf; simp [Complex.I_sq]; norm_num
        · by_cases hr1 : r = i1
          · subst hr1; simp [h01, h01.symm]; ring_nf; simp [Complex.I_sq]; norm_num
          · simp [hr0, hr1]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hdiag]
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N)))]
    · rw [Finset.sum_pair h01]; simp; norm_num
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  have hYp_comm : plaqCommSum Yp = e3 := by
    unfold plaqCommSum
    have h0 : Yp 0 = e1 := rfl
    have h1 : Yp 1 = e2 := rfl
    have h2 : Yp 2 = 0 := rfl
    have h3 : Yp 3 = 0 := rfl
    simp only [h0, h1, h2, h3, matComm, mul_zero, zero_mul, sub_self, add_zero]
    exact hcomm_e12
  have hYm_comm : plaqCommSum Ym = -e3 := by
    unfold plaqCommSum
    have h0 : Ym 0 = -e1 := rfl
    have h1 : Ym 1 = e2 := rfl
    have h2 : Ym 2 = 0 := rfl
    have h3 : Ym 3 = 0 := rfl
    simp only [h0, h1, h2, h3, matComm, mul_zero, zero_mul, sub_self, add_zero, neg_mul, mul_neg]
    rw [← hcomm_e12]
    unfold matComm; abel
  refine ⟨F, Yp, Ym, hF_skew, hF_tr, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨he1_skew, he1_tr⟩
    · exact ⟨he2_skew, he2_tr⟩
    · simp [Yp]
    · simp [Yp]
  · intro k
    fin_cases k
    · exact ⟨by simp [Ym, he1_skew], by simp [Ym, he1_tr]⟩
    · exact ⟨he2_skew, he2_tr⟩
    · simp [Ym]
    · simp [Ym]
  · unfold plaqHessComm
    rw [hYp_comm, add_mul, one_mul, Algebra.smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      he3_tr, zero_add, htr_Fe3, smul_eq_mul]
    simp [mul_comm]
    ring
  · unfold plaqHessComm
    rw [hYm_comm, mul_neg, Matrix.trace_neg, Complex.neg_re, neg_div]
    rw [add_mul, one_mul, Algebra.smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      he3_tr, zero_add, htr_Fe3, smul_eq_mul]
    simp [mul_comm]
    ring

theorem langevin_gap_bounds_transfer_susceptibility
    {f_Lang lam D₀ E_slice : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (_hD₀ : 0 ≤ D₀)
    (hpoin : ∀ T : ℕ, 0 < T →
      f_Lang * ((T : ℝ) * D₀ +
        2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (lam ^ k * D₀)) ≤
      (T : ℝ) * E_slice) :
    f_Lang * (((1 + lam) / (1 - lam)) * D₀) ≤ E_slice := by
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hcesaro : ∀ T : ℕ, 0 < T →
      f_Lang * (D₀ + 2 * (∑ k ∈ Finset.Ico 1 T, (1 - (k : ℝ) / (T : ℝ)) * lam ^ k) * D₀) ≤
      E_slice := by
    intro T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h := hpoin T hT
    have hrewrite :
        (T : ℝ) * D₀ + 2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (lam ^ k * D₀) =
        (T : ℝ) * (D₀ + 2 * (∑ k ∈ Finset.Ico 1 T, (1 - (k : ℝ) / (T : ℝ)) * lam ^ k) * D₀) := by
      rw [mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkT : k ≤ T := (Finset.mem_Ico.mp hk).2.le
      rw [Nat.cast_sub hkT]
      field_simp
    rw [hrewrite, ← mul_assoc, mul_comm f_Lang (T : ℝ), mul_assoc] at h
    exact le_of_mul_le_mul_left h hTpos
  have hlim_sum : Tendsto (fun T : ℕ => ∑ k ∈ Finset.Ico 1 T, lam ^ k) atTop (nhds (lam / (1 - lam))) := by
    have hgeom : ∀ T : ℕ, 1 ≤ T →
        ∑ k ∈ Finset.Ico 1 T, lam ^ k = (1 - lam ^ T) / (1 - lam) - 1 := by
      intro T hT
      have h0 := geom_sum_eq hlam1.ne T
      have hsplit : ∑ k ∈ Finset.range T, lam ^ k = 1 + ∑ k ∈ Finset.Ico 1 T, lam ^ k := by
        have : Finset.range T = insert 0 (Finset.Ico 1 T) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [this, Finset.sum_insert (by simp), pow_zero]
      have hneg : (lam ^ T - 1) / (lam - 1) = (1 - lam ^ T) / (1 - lam) := by
        have hne : lam - 1 ≠ 0 := by linarith
        have hne' : 1 - lam ≠ 0 := by linarith
        field_simp; ring
      linarith [h0, hsplit, hneg]
    have hpow : Tendsto (fun T : ℕ => lam ^ T) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1
    have htarget : Tendsto (fun T : ℕ => (1 - lam ^ T) / (1 - lam) - 1) atTop
        (nhds ((1 - 0) / (1 - lam) - 1)) :=
      ((tendsto_const_nhds.sub hpow).div_const (1 - lam)).sub tendsto_const_nhds
    have heq : (1 - 0) / (1 - lam) - 1 = lam / (1 - lam) := by field_simp; ring
    rw [heq] at htarget
    exact htarget.congr' (by filter_upwards [eventually_ge_atTop 1] with T hT; exact (hgeom T hT).symm)
  have htail_zero : Tendsto (fun T : ℕ =>
      ∑ k ∈ Finset.Ico 1 T, ((k : ℝ) / (T : ℝ)) * lam ^ k) atTop (nhds 0) := by
    have hbound : ∀ T : ℕ, ∑ k ∈ Finset.Ico 1 T, (k : ℝ) * lam ^ k ≤ 1 / (1 - lam) ^ 2 := by
      intro T
      have h1 : (1 - lam) * ∑ k ∈ Finset.range T, (k : ℝ) * lam ^ k ≤
          ∑ k ∈ Finset.range T, lam ^ k := by
        induction T with
        | zero => simp
        | succ n _ =>
          have hexact : ∀ m : ℕ, (1 - lam) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * lam ^ k =
              (∑ k ∈ Finset.range (m + 1), lam ^ k) - 1 - (m : ℝ) * lam ^ (m + 1) := by
            intro m
            induction m with
            | zero => simp
            | succ r ihr =>
              rw [Finset.sum_range_succ, mul_add, ihr]
              conv_rhs => rw [Finset.sum_range_succ]
              push_cast
              ring
          rw [hexact n]
          have hnn : 0 ≤ (n : ℝ) * lam ^ (n + 1) := by positivity
          linarith
      have hsum_le : ∑ k ∈ Finset.range T, lam ^ k ≤ 1 / (1 - lam) := by
        rw [geom_sum_eq hlam1.ne]
        have hneg : (lam ^ T - 1) / (lam - 1) = (1 - lam ^ T) / (1 - lam) := by
          have hne : lam - 1 ≠ 0 := by linarith
          have hne' : 1 - lam ≠ 0 := by linarith
          field_simp; ring
        rw [hneg]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlam0 T]) h1mlam.le
      have hsub : ∑ k ∈ Finset.Ico 1 T, (k : ℝ) * lam ^ k ≤ ∑ k ∈ Finset.range T, (k : ℝ) * lam ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
        intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hle : ∑ k ∈ Finset.range T, (k : ℝ) * lam ^ k ≤ 1 / (1 - lam) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1mlam)]
        have h2 := mul_le_mul_of_nonneg_right (h1.trans hsum_le) h1mlam.le
        have hdiv : 1 / (1 - lam) * (1 - lam) = 1 := by field_simp
        rw [hdiv] at h2
        linarith
      exact hsub.trans hle
    refine squeeze_zero' (g := fun T : ℕ => (1 / (1 - lam) ^ 2) / (T : ℝ))
      (Eventually.of_forall fun T => Finset.sum_nonneg fun k _ => by positivity)
      (by
        filter_upwards [eventually_ge_atTop 1] with T hT
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
        have hfac : ∑ k ∈ Finset.Ico 1 T, ((k : ℝ) / (T : ℝ)) * lam ^ k =
            (∑ k ∈ Finset.Ico 1 T, (k : ℝ) * lam ^ k) / (T : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac]
        exact div_le_div_of_nonneg_right (hbound T) hTpos.le)
      (by exact (tendsto_const_nhds (x := 1 / (1 - lam) ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
  have hces_lim : Tendsto (fun T : ℕ =>
      f_Lang * (D₀ + 2 * (∑ k ∈ Finset.Ico 1 T, (1 - (k : ℝ) / (T : ℝ)) * lam ^ k) * D₀))
      atTop (nhds (f_Lang * (((1 + lam) / (1 - lam)) * D₀))) := by
    have hdiff : Tendsto (fun T : ℕ =>
        ∑ k ∈ Finset.Ico 1 T, (1 - (k : ℝ) / (T : ℝ)) * lam ^ k)
        atTop (nhds (lam / (1 - lam) - 0)) := by
      have hcongr : ∀ T : ℕ,
          ∑ k ∈ Finset.Ico 1 T, (1 - (k : ℝ) / (T : ℝ)) * lam ^ k =
          (∑ k ∈ Finset.Ico 1 T, lam ^ k) - ∑ k ∈ Finset.Ico 1 T, ((k : ℝ) / (T : ℝ)) * lam ^ k := by
        intro T; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hcongr]
      exact hlim_sum.sub htail_zero
    rw [sub_zero] at hdiff
    have htot := ((hdiff.const_mul 2).mul_const D₀).const_add D₀ |>.const_mul f_Lang
    have heq : D₀ + 2 * (lam / (1 - lam)) * D₀ = ((1 + lam) / (1 - lam)) * D₀ := by
      field_simp; ring
    rwa [heq] at htot
  exact le_of_tendsto hces_lim (by filter_upwards [eventually_ge_atTop 1] with T hT; exact hcesaro T (by omega))

theorem u1_massless_langevin_gap_collapse {C₁ C₂ : ℝ} (_hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (f_Lang : ℕ → ℝ) (hf_nonneg : ∀ L, 0 ≤ f_Lang L)
    (hphoton : ∀ L : ℕ, 1 ≤ L →
      f_Lang L * (C₂ * (L : ℝ) ^ 4) ≤ C₁ * (2 * Real.pi / (L : ℝ)) ^ 2 * (L : ℝ) ^ 4) :
    (∀ L : ℕ, 1 ≤ L → f_Lang L ≤ (4 * Real.pi ^ 2 * C₁ / C₂) / (L : ℝ) ^ 2) ∧
    Tendsto f_Lang atTop (nhds 0) := by
  have hbound : ∀ L : ℕ, 1 ≤ L → f_Lang L ≤ (4 * Real.pi ^ 2 * C₁ / C₂) / (L : ℝ) ^ 2 := by
    intro L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL4pos : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
    have h := hphoton L hL
    have hcancel : f_Lang L * C₂ ≤ C₁ * (2 * Real.pi / (L : ℝ)) ^ 2 := by
      have h' : (f_Lang L * C₂) * (L : ℝ) ^ 4 ≤ (C₁ * (2 * Real.pi / (L : ℝ)) ^ 2) * (L : ℝ) ^ 4 := by
        linarith
      exact le_of_mul_le_mul_right h' hL4pos
    rw [le_div_iff₀ (sq_pos_of_pos hLpos)]
    have hdiv : f_Lang L ≤ C₁ * (2 * Real.pi / (L : ℝ)) ^ 2 / C₂ := (le_div_iff₀ hC₂).mpr hcancel
    have heq : C₁ * (2 * Real.pi / (L : ℝ)) ^ 2 / C₂ * (L : ℝ) ^ 2 = 4 * Real.pi ^ 2 * C₁ / C₂ := by
      field_simp; ring
    calc f_Lang L * (L : ℝ) ^ 2 ≤ (C₁ * (2 * Real.pi / (L : ℝ)) ^ 2 / C₂) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      _ = 4 * Real.pi ^ 2 * C₁ / C₂ := heq
  refine ⟨hbound, ?_⟩
  refine squeeze_zero' (Eventually.of_forall hf_nonneg)
    (by filter_upwards [eventually_ge_atTop 1] with L hL; exact hbound L hL) ?_
  have hsq : Tendsto (fun L : ℕ => (L : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := 4 * Real.pi ^ 2 * C₁ / C₂)).div_atTop hsq

theorem strain_bound_to_asymptotic_freedom_gap {N : ℕ}
    {Λ β₀ B : ℝ} (hΛ : 0 < Λ)
    {μ μ' c Ψ ψ : ℝ → ℝ}
    (hμ0 : 0 < μ β₀)
    (hdμ : ∀ β, β₀ ≤ β → HasDerivAt μ (μ' β) β)
    (hdΨ : ∀ β, β₀ ≤ β → HasDerivAt Ψ (ψ β) β)
    (hstrain : ∀ β, β₀ ≤ β → -(2 * c β * μ β) ≤ μ' β)
    (hrate : ∀ β, β₀ ≤ β → 2 * c β ≤ suNAsympRate N + ψ β)
    (hμ_nonneg : ∀ β, β₀ ≤ β → 0 ≤ μ β)
    (hΨ_bdd : ∀ β, β₀ ≤ β → Ψ β - Ψ β₀ ≤ B) :
    let δ := μ β₀ * Λ * Real.exp (suNAsympRate N * β₀ - B)
    0 < δ ∧ ∀ β, β₀ ≤ β → δ * latSpacing Λ (suNAsympRate N) β ≤ μ β := by
  intro δ
  have hδ : 0 < δ := by positivity
  refine ⟨hδ, fun β hβ => ?_⟩
  let Γ : ℝ → ℝ := fun s => suNAsympRate N * s + Ψ s
  have hflow := YMMassGap.Compensation.lower_flow
    (f := μ) (f' := μ') (Γ := Γ) (c := fun s => suNAsympRate N + ψ s) hβ
    (fun s hs => hdμ s hs.1)
    (fun s hs => by
      have h1 : HasDerivAt (fun u : ℝ => suNAsympRate N * u) (suNAsympRate N) s := by
        simpa using (hasDerivAt_id' s).const_mul (suNAsympRate N)
      exact h1.add (hdΨ s hs.1))
    (fun s hs => by
      have h1 := hstrain s hs.1
      have h2 := mul_le_mul_of_nonneg_right (hrate s hs.1) (hμ_nonneg s hs.1)
      linarith)
  have hexp_le : Real.exp (-(suNAsympRate N * (β - β₀) + B)) ≤ Real.exp (-(Γ β - Γ β₀)) := by
    apply Real.exp_le_exp.mpr
    dsimp only [Γ]
    linarith [hΨ_bdd β hβ]
  have hlow : μ β₀ * Real.exp (-(suNAsympRate N * (β - β₀) + B)) ≤ μ β :=
    (mul_le_mul_of_nonneg_left hexp_le hμ0.le).trans hflow
  have hident : δ * latSpacing Λ (suNAsympRate N) β =
      μ β₀ * Real.exp (-(suNAsympRate N * (β - β₀) + B)) := by
    dsimp only [δ, latSpacing]
    have hΛne : Λ ≠ 0 := hΛ.ne'
    calc μ β₀ * Λ * Real.exp (suNAsympRate N * β₀ - B) *
            (Λ⁻¹ * Real.exp (-suNAsympRate N * β))
        = μ β₀ * (Λ * Λ⁻¹) *
            (Real.exp (suNAsympRate N * β₀ - B) * Real.exp (-suNAsympRate N * β)) := by ring
      _ = μ β₀ * Real.exp (-(suNAsympRate N * (β - β₀) + B)) := by
            rw [mul_inv_cancel₀ hΛne, mul_one, ← Real.exp_add]
            congr 2; ring
  rw [hident]
  exact hlow

theorem strain_bound_to_su4_bare_reciprocal_budget
    (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {Λ β₀ B : ℝ} (hΛ : 0 < Λ) (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < 1 / 72)
    {μ μ' cFlow Ψ ψ : ℝ → ℝ}
    (hanchor : -Real.log (72 * β₀) ≤ μ β₀)
    (hdμ : ∀ β, β₀ ≤ β → HasDerivAt μ (μ' β) β)
    (hdΨ : ∀ β, β₀ ≤ β → HasDerivAt Ψ (ψ β) β)
    (hstrain : ∀ β, β₀ ≤ β → -(2 * cFlow β * μ β) ≤ μ' β)
    (hrate : ∀ β, β₀ ≤ β → 2 * cFlow β ≤ suNAsympRate 4 + ψ β)
    (hμ_nonneg : ∀ β, β₀ ≤ β → 0 ≤ μ β)
    (hΨ_bdd : ∀ β, β₀ ≤ β → Ψ β - Ψ β₀ ≤ B) :
    let δ := (-Real.log (72 * β₀)) * Λ * Real.exp (suNAsympRate 4 * β₀ - B)
    0 < δ ∧
    ∀ (β : ℝ) (hβ : β₀ ≤ β)
      (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0) (C_env : ℝ),
        0 < C_env →
        (∀ k : ℕ, inner ℝ f (((su4TransferCLM a b c β) ^ k) f) ≤
          C_env * Real.exp (-μ β * (k : ℝ))) →
        let a_lat := latSpacing Λ (suNAsympRate 4) β
        let L := su4BareDiscreteLatticeLaw a b c (hβ₀_pos.le.trans hβ)
                  (latSpacing_pos (c := suNAsympRate 4) hΛ β) f hf
        (∀ k : ℕ, δ ≤ L.stepFlex k) ∧
        (∀ K₀ K : ℕ, K₀ ≤ K →
          ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ 1 / δ - 1 / L.stepFlex K₀) ∧
        (∀ K₀ t₀ : ℕ, Real.log 1000 / δ ≤ (t₀ : ℝ) * a_lat →
          L.D (K₀ + t₀) / L.D K₀ ≤ 1 / 1000) := by
  have hΔ₀ : 0 < -Real.log (72 * β₀) := by
    have h1 : 0 < 72 * β₀ := by positivity
    have h2 : 72 * β₀ < 1 := by linarith
    exact neg_pos.mpr (Real.log_neg h1 h2)
  have hμ0 : 0 < μ β₀ := hΔ₀.trans_le hanchor
  obtain ⟨_hδ_big, hgap_big⟩ := strain_bound_to_asymptotic_freedom_gap (N := 4) hΛ hμ0
    hdμ hdΨ hstrain hrate hμ_nonneg hΨ_bdd
  intro δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ μ β₀ * Λ * Real.exp (suNAsympRate 4 * β₀ - B) := by
    dsimp only [δ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hanchor hΛ.le) (Real.exp_pos _).le
  refine ⟨hδ_pos, ?_⟩
  intro β hβ f hf C_env hC henv a_lat L
  have ha_pos : 0 < a_lat := latSpacing_pos (c := suNAsympRate 4) hΛ β
  have hμ_ge : δ * a_lat ≤ μ β :=
    (mul_le_mul_of_nonneg_right hδ_le ha_pos.le).trans (hgap_big β hβ)
  have henv_phys : ∀ k : ℕ, L.D k ≤ C_env * Real.exp (-δ * ((k : ℝ) * L.a)) := by
    intro k
    refine (henv k).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_right hμ_ge hk0
    change -μ β * (k : ℝ) ≤ -δ * ((k : ℝ) * a_lat)
    linarith
  obtain ⟨hflex, hrecip⟩ := discrete_law_exp_decay_implies_stepFlex_ge L hC hδ_pos henv_phys
  refine ⟨hflex, hrecip, fun K₀ t₀ ht₀ => ?_⟩
  have hpos : ∀ k, K₀ ≤ k → k ≤ K₀ + t₀ → 0 < L.stepFlex k := fun k _ _ =>
    lt_of_lt_of_le hδ_pos (hflex k)
  have hdec := L.discrete_reciprocal_ratio_decay (Nat.le_add_right K₀ t₀)
    (lt_of_lt_of_le hδ_pos (hflex K₀))
    (sub_nonneg.mpr (one_div_le_one_div_of_le hδ_pos (hflex K₀)))
    le_rfl hpos (hrecip K₀ (K₀ + t₀) (Nat.le_add_right K₀ t₀))
  have hsimp : 1 / L.stepFlex K₀ + (1 / δ - 1 / L.stepFlex K₀) = 1 / δ := by ring
  rw [hsimp, Nat.add_sub_cancel_left] at hdec
  have hexp_eq : -((t₀ : ℝ) * L.a) / (1 / δ) = -(δ * ((t₀ : ℝ) * a_lat)) := by
    change -((t₀ : ℝ) * a_lat) / (1 / δ) = _
    field_simp [hδ_pos.ne']
  rw [hexp_eq] at hdec
  refine hdec.trans ?_
  have h1000 : (1 : ℝ) / 1000 = Real.exp (-Real.log 1000) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1000), one_div]
  rw [h1000]
  apply Real.exp_le_exp.mpr
  have hle : Real.log 1000 ≤ (t₀ : ℝ) * a_lat * δ := (div_le_iff₀ hδ_pos).mp ht₀
  linarith

end YMMassGap.QuantumRigidity.CouplingFlowStrain
