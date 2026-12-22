module

public import MassGap.Compensation.Dilation
public import MassGap.Compensation.WilsonFlowGap
public import MassGap.QuantumRigidity.CouplingFlowStrain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.NonabelianRigidity YMMassGap.ClayTrack
open YMMassGap.RotationShear YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.Compensation

section GeneralizedCovariantDiffeo

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def deltaDiffeo (Ξ D_op : Fin D → V →ₗ[ℝ] V) (a : Fin D → V) (μ : Fin D) : V :=
  ∑ ν : Fin D, Ξ ν (D_op ν (a μ) - D_op μ (a ν))

def diffeoStrain (Ξ D_op : Fin D → V →ₗ[ℝ] V) (a : Fin D → V) : ℝ :=
  ∑ μ : Fin D, ⟪a μ, deltaDiffeo Ξ D_op a μ⟫

theorem covariant_diffeo_horizontal_strain
    (Ξ D_op : Fin D → V →ₗ[ℝ] V) (J : Fin D → Fin D → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin D) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hΞ_symm : ∀ (ν : Fin D) (u w : V), ⟪Ξ ν u, w⟫ = ⟪u, Ξ ν w⟫)
    (hJ_symm : ∀ (μ ν : Fin D) (u w : V), ⟪J μ ν u, w⟫ = ⟪u, J μ ν w⟫)
    (hcomm : ∀ (μ ν : Fin D) (u : V), D_op μ (Ξ ν u) - Ξ ν (D_op μ u) = J μ ν u)
    {a : Fin D → V} (hhoriz : IsHorizontal D_op a) :
    diffeoStrain Ξ D_op a =
      (∑ μ : Fin D, ∑ ν : Fin D, (1 / 2 : ℝ) * (⟪a μ, J μ ν (a ν)⟫ + ⟪a μ, J ν μ (a ν)⟫)) -
      (1 / 2 : ℝ) * (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J ν ν (a μ)⟫) := by
  have hsplit : diffeoStrain Ξ D_op a =
      (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, Ξ ν (D_op ν (a μ))⟫) -
      (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, Ξ ν (D_op μ (a ν))⟫) := by
    unfold diffeoStrain deltaDiffeo
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_sub, inner_sub_right]
  rw [hsplit]

  have hrad : ∀ (μ ν : Fin D), ⟪a μ, Ξ ν (D_op ν (a μ))⟫ = -(1 / 2 : ℝ) * ⟪a μ, J ν ν (a μ)⟫ := by
    intro μ ν
    have hc : D_op ν (Ξ ν (a μ)) = J ν ν (a μ) + Ξ ν (D_op ν (a μ)) :=
      eq_add_of_sub_eq (hcomm ν ν (a μ))
    have h1 : ⟪a μ, Ξ ν (D_op ν (a μ))⟫ = -⟪D_op ν (Ξ ν (a μ)), a μ⟫ := by
      rw [← hΞ_symm ν (a μ) (D_op ν (a μ)), hD_anti ν (Ξ ν (a μ)) (a μ), neg_neg]
    rw [hc, inner_add_left, hJ_symm ν ν (a μ) (a μ)] at h1
    have hsym : ⟪Ξ ν (D_op ν (a μ)), a μ⟫ = ⟪a μ, Ξ ν (D_op ν (a μ))⟫ := real_inner_comm _ _
    linarith
  have hpart1 : (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, Ξ ν (D_op ν (a μ))⟫) =
      -(1 / 2 : ℝ) * (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J ν ν (a μ)⟫) := by
    simp_rw [hrad, ← Finset.mul_sum]

  have hdiv_pt : ∀ (μ ν : Fin D),
      ⟪a μ, Ξ ν (D_op μ (a ν))⟫ = -⟪a μ, J μ ν (a ν)⟫ - ⟪Ξ ν (D_op μ (a μ)), a ν⟫ := by
    intro μ ν
    have hc : D_op μ (Ξ ν (a μ)) = J μ ν (a μ) + Ξ ν (D_op μ (a μ)) :=
      eq_add_of_sub_eq (hcomm μ ν (a μ))
    have h1 : ⟪a μ, Ξ ν (D_op μ (a ν))⟫ = -⟪D_op μ (Ξ ν (a μ)), a ν⟫ := by
      rw [← hΞ_symm ν (a μ) (D_op μ (a ν)), hD_anti μ (Ξ ν (a μ)) (a ν), neg_neg]
    rw [hc, inner_add_left, hJ_symm μ ν (a μ) (a ν)] at h1
    linarith
  have hpart2 : -(∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, Ξ ν (D_op μ (a ν))⟫) =
      ∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J μ ν (a ν)⟫ := by
    simp_rw [hdiv_pt]
    rw [Finset.sum_comm]
    have hkill : ∀ ν : Fin D,
        (∑ μ : Fin D, (-⟪a μ, J μ ν (a ν)⟫ - ⟪Ξ ν (D_op μ (a μ)), a ν⟫)) =
          -(∑ μ : Fin D, ⟪a μ, J μ ν (a ν)⟫) := by
      intro ν
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sum_inner, ← map_sum]
      have hhor : ∑ μ : Fin D, D_op μ (a μ) = 0 := hhoriz
      rw [hhor, map_zero, inner_zero_left, sub_zero]
    simp_rw [hkill, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]

  have hsymm_J :
      (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J μ ν (a ν)⟫) =
      ∑ μ : Fin D, ∑ ν : Fin D, (1 / 2 : ℝ) * (⟪a μ, J μ ν (a ν)⟫ + ⟪a μ, J ν μ (a ν)⟫) := by
    have hswap :
        (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J ν μ (a ν)⟫) =
        ∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J μ ν (a ν)⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [← hJ_symm ν μ (a μ) (a ν), real_inner_comm]
    have hsum :
        (∑ μ : Fin D, ∑ ν : Fin D, (1 / 2 : ℝ) * (⟪a μ, J μ ν (a ν)⟫ + ⟪a μ, J ν μ (a ν)⟫)) =
        (1 / 2 : ℝ) * ((∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J μ ν (a ν)⟫) +
          (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J ν μ (a ν)⟫)) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum, hswap]; ring
  linarith

theorem periodic_torus_diffeo_zero_mean_dilation {L : ℕ} [NeZero L]
    (ξ : Fin D → (Fin D → ZMod L) → ℝ) :
    (∑ x : Fin D → ZMod L, ∑ μ : Fin D,
      (ξ μ (Function.update x μ (x μ + 1)) - ξ μ x)) = 0 ∧
    ∀ c : ℝ,
      (∀ x : Fin D → ZMod L,
        (∑ μ : Fin D, (ξ μ (Function.update x μ (x μ + 1)) - ξ μ x)) = c) →
      c = 0 := by
  have hzero : (∑ x : Fin D → ZMod L, ∑ μ : Fin D,
      (ξ μ (Function.update x μ (x μ + 1)) - ξ μ x)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [Finset.sum_sub_distrib]
    let shift : (Fin D → ZMod L) ≃ (Fin D → ZMod L) :=
      { toFun := fun x => Function.update x μ (x μ + 1)
        invFun := fun x => Function.update x μ (x μ - 1)
        left_inv := fun x => by
          ext ν
          by_cases h : ν = μ
          · subst h; simp
          · simp [h]
        right_inv := fun x => by
          ext ν
          by_cases h : ν = μ
          · subst h; simp
          · simp [h] }
    have hbij : (∑ x : Fin D → ZMod L, ξ μ (shift x)) = ∑ x : Fin D → ZMod L, ξ μ x :=
      Fintype.sum_equiv shift (fun x => ξ μ (shift x)) (fun x => ξ μ x) fun _ => rfl
    change (∑ x : Fin D → ZMod L, ξ μ (shift x)) - (∑ x : Fin D → ZMod L, ξ μ x) = 0
    rw [hbij, sub_self]
  refine ⟨hzero, fun c hc => ?_⟩
  have hsum : (∑ _x : Fin D → ZMod L, c) = 0 := by
    calc (∑ _x : Fin D → ZMod L, c)
        = ∑ x : Fin D → ZMod L, ∑ μ : Fin D,
            (ξ μ (Function.update x μ (x μ + 1)) - ξ μ x) :=
          Finset.sum_congr rfl fun x _ => (hc x).symm
      _ = 0 := hzero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin D → ZMod L) : ℝ) := by
    have hpos : 0 < Fintype.card (Fin D → ZMod L) := Fintype.card_pos
    exact_mod_cast hpos
  rcases mul_eq_zero.mp hsum with h0 | hc0
  · exact absurd h0 hcard_pos.ne'
  · exact hc0

end GeneralizedCovariantDiffeo

section LangevinSemigroupCore

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

lemma core_H_eq_neg_lieDiv_grad {d : ℕ} (C : Core (LieAxis Link d) A) (u : A) :
    C.H u = -lieDiv C (fun i => C.X i u) := by
  unfold Core.H lieDiv lap grad
  have hsub : -∑ i : LieAxis Link d, C.X i (C.X i u) -
      (∑ i : LieAxis Link d, C.X i C.ℓ * C.X i u + ∑ i : LieAxis Link d, C.X i C.ℓ * C.X i u) =
      ∑ i : LieAxis Link d, (-(C.X i (C.X i u)) - (C.X i C.ℓ * C.X i u + C.X i C.ℓ * C.X i u)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [hsub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [two_smul]; abel

lemma core_H_symm {d : ℕ} (C : Core (LieAxis Link d) A) (u w : A) :
    C.avg (u * C.H w) = C.avg (C.H u * w) := by
  rw [core_H_dirichlet C u w, C.grad_comm, ← core_H_dirichlet C w u, mul_comm]

lemma core_H_one {d : ℕ} (C : Core (LieAxis Link d) A) : C.H (1 : A) = 0 := by
  have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
    have h := C.product i 1 1; simpa using h
  unfold Core.H lap grad
  simp [hX1]

theorem core_H_sq_eigenmode_identity {ι : Type} [Fintype ι] (C : Core ι A)
    {h : A} {f : ℝ} (heig : C.H h = f • h) :
    C.H (h * h) = (2 : ℝ) • (f • (h * h) - grad C.X h h) := by
  have hgrad_sq : grad C.X C.ℓ (h * h) = (2 : ℝ) • (h * grad C.X C.ℓ h) := by
    unfold grad
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.product i h h, two_smul]
    ring
  have hlap : lap C.X (h * h) = (2 : ℝ) • (h * lap C.X h + grad C.X h h) := by
    rw [C.lap_product h h, two_smul]; ring
  have hHeq : -lap C.X h - (grad C.X C.ℓ h + grad C.X C.ℓ h) = f • h := heig
  unfold Core.H
  rw [hlap, hgrad_sq]
  have hmul : h * (-lap C.X h - (grad C.X C.ℓ h + grad C.X C.ℓ h)) = h * (f • h) :=
    congrArg (h * ·) hHeq
  have hmul2 : h * (f • h) = f • (h * h) := by rw [Algebra.mul_smul_comm]
  rw [hmul2] at hmul
  rw [two_smul, two_smul, two_smul] at *
  linear_combination 2 * hmul

theorem core_eigenmode_fourth_moment_dirichlet {d : ℕ} (C : Core (LieAxis Link d) A)
    {h : A} {f : ℝ} (heig : C.H h = f • h) :
    C.avg ((h * h) * grad C.X h h) = (f / 3) * C.avg (h * h * h * h) ∧
    C.avg (grad C.X (h * h) (h * h)) = (4 * f / 3) * C.avg (h * h * h * h) := by
  have hcube : ∀ i : LieAxis Link d, C.X i (h * h * h) = (3 : ℝ) • (h * h * C.X i h) := by
    intro i
    rw [C.product i (h * h) h, C.product i h h]
    have h3 : (3 : ℝ) • (h * h * C.X i h) =
        (h * h * C.X i h) + (h * h * C.X i h) + (h * h * C.X i h) := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3]; ring
  have hdir := core_H_dirichlet C (h * h * h) h
  rw [heig, Algebra.mul_smul_comm, map_smul, smul_eq_mul] at hdir
  have hgrad3 : grad C.X (h * h * h) h = (3 : ℝ) • ((h * h) * grad C.X h h) := by
    unfold grad
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcube i, smul_mul_assoc]
    congr 1; ring
  rw [hgrad3, map_smul, smul_eq_mul] at hdir
  have h1 : C.avg ((h * h) * grad C.X h h) = (f / 3) * C.avg (h * h * h * h) := by
    have hassoc : h * h * h * h = (h * h * h) * h := rfl
    linarith
  have hgrad_sq : grad C.X (h * h) (h * h) = (4 : ℝ) • ((h * h) * grad C.X h h) := by
    unfold grad
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.product i h h]
    have h4 : (4 : ℝ) • (h * h * (C.X i h * C.X i h)) =
        2 * (2 * (h * h * (C.X i h * C.X i h))) := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul]; ring
    rw [h4]; ring
  have h2 : C.avg (grad C.X (h * h) (h * h)) = (4 * f / 3) * C.avg (h * h * h * h) := by
    rw [hgrad_sq, map_smul, smul_eq_mul, h1]; ring
  exact ⟨h1, h2⟩

theorem langevin_semigroup_exact_strain_split {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : YMMassGap.QuantumRigidity.LieFrame L C)
    {P_c P_rem u_T : A} (hcont : C.H u_T = P_c - P_rem) :
    let v_T : LieAxis Link d → A := fun i => C.X i u_T
    (-lieDiv C v_T = P_c - P_rem) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      -C.avg ((grad C.X h h - f • (h * h)) * P_c) =
        strainForm C v_T h + (1 / 2 : ℝ) * C.avg ((h * h - 1) * C.H P_rem) ∧
      strainForm C v_T h = (1 / 2 : ℝ) * C.avg (C.H (h * h) * (P_c - P_rem))) := by
  intro v_T
  have hdiv : -lieDiv C v_T = P_c - P_rem := by
    rw [← core_H_eq_neg_lieDiv_grad C u_T]; exact hcont
  refine ⟨hdiv, fun {h f} heig => ?_⟩
  have hdiv_neg : lieDiv C v_T = -(P_c - P_rem) := by
    have := congrArg Neg.neg hdiv; simpa using this
  have hstr := lieFrame_coupling_flow_strain hF v_T heig hdiv_neg
  have hsq := core_H_sq_eigenmode_identity C heig
  have hA_eq : grad C.X h h - f • (h * h) = -(1 / 2 : ℝ) • C.H (h * h) := by
    rw [hsq, neg_smul, smul_smul]; norm_num
  have hstr_corr : strainForm C v_T h = (1 / 2 : ℝ) * C.avg (C.H (h * h) * (P_c - P_rem)) := by
    rw [hA_eq, smul_mul_assoc, map_smul, smul_eq_mul] at hstr
    linarith
  have hrem_eq : -C.avg ((grad C.X h h - f • (h * h)) * P_rem) =
      (1 / 2 : ℝ) * C.avg ((h * h - 1) * C.H P_rem) := by
    have h1 : C.avg ((grad C.X h h - f • (h * h)) * P_rem) =
        -(1 / 2 : ℝ) * C.avg (C.H (h * h) * P_rem) := by
      rw [hA_eq, smul_mul_assoc, map_smul, smul_eq_mul]
    rw [h1, ← core_H_symm C (h * h) P_rem]
    have havg_HP : C.avg (C.H P_rem) = 0 := by
      have h0 := core_H_symm C (1 : A) P_rem
      rw [one_mul, core_H_one C, zero_mul, map_zero] at h0
      exact h0
    rw [sub_mul, one_mul, map_sub, havg_HP, sub_zero]
    ring
  have hsplit : -C.avg ((grad C.X h h - f • (h * h)) * P_c) =
      strainForm C v_T h + (1 / 2 : ℝ) * C.avg ((h * h - 1) * C.H P_rem) := by
    rw [mul_sub, map_sub] at hstr
    linarith
  exact ⟨hsplit, hstr_corr⟩

theorem langevin_dyadic_shell_telescoping {d : ℕ} (C : Core (LieAxis Link d) A)
    (K : ℕ) (Δu R : ℕ → A)
    (hshell : ∀ k : ℕ, k < K → C.H (Δu k) = R k - R (k + 1)) (h : A) :
    let u_T : A := ∑ k ∈ Finset.range K, Δu k
    C.H u_T = R 0 - R K ∧
    strainForm C (fun i => C.X i u_T) h =
      ∑ k ∈ Finset.range K, strainForm C (fun i => C.X i (Δu k)) h := by
  intro u_T
  have hH_sum : ∀ n : ℕ, C.H (∑ k ∈ Finset.range n, Δu k) = ∑ k ∈ Finset.range n, C.H (Δu k) := by
    intro n
    unfold Core.H lap grad
    simp only [map_sum, Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have hcomm : (∑ i : LieAxis Link d, ∑ k ∈ Finset.range n, C.X i C.ℓ * C.X i (Δu k)) =
        ∑ k ∈ Finset.range n, ∑ i : LieAxis Link d, C.X i C.ℓ * C.X i (Δu k) := Finset.sum_comm
    rw [hcomm]
  have htele : C.H u_T = R 0 - R K := by
    dsimp only [u_T]
    rw [hH_sum K]
    clear hH_sum
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (fun k hk => hshell k (Nat.lt_trans hk (Nat.lt_succ_self m))),
        hshell m (Nat.lt_succ_self m)]
      abel
  have hstrain : strainForm C (fun i => C.X i u_T) h =
      ∑ k ∈ Finset.range K, strainForm C (fun i => C.X i (Δu k)) h := by
    unfold strainForm
    dsimp only [u_T]
    have hterm : ∀ i j : LieAxis Link d,
        C.avg ((C.X i (C.X j (∑ k ∈ Finset.range K, Δu k)) +
          C.X j (C.X i (∑ k ∈ Finset.range K, Δu k))) * (C.X i h * C.X j h)) =
        ∑ k ∈ Finset.range K,
          C.avg ((C.X i (C.X j (Δu k)) + C.X j (C.X i (Δu k))) * (C.X i h * C.X j h)) := by
      intro i j
      simp only [map_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    simp_rw [hterm]
    trans (∑ i : LieAxis Link d, ∑ k ∈ Finset.range K, ∑ j : LieAxis Link d,
      C.avg ((C.X i (C.X j (Δu k)) + C.X j (C.X i (Δu k))) * (C.X i h * C.X j h)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  exact ⟨htele, hstrain⟩

theorem langevin_iterated_resolvent_exact_split {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : YMMassGap.QuantumRigidity.LieFrame L C)
    (α : ℝ) (m : ℕ) (P_c : A) (r : ℕ → A)
    (hr0 : r 0 = P_c)
    (hres : ∀ j : ℕ, j < m → C.H (r (j + 1)) + α • r (j + 1) = r j) :
    let u_m : A := ∑ j ∈ Finset.range m, (α ^ j) • r (j + 1)
    C.H u_m = P_c - (α ^ m) • r m ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      -C.avg ((grad C.X h h - f • (h * h)) * P_c) =
        strainForm C (fun i => C.X i u_m) h +
        (α ^ m / 2) * C.avg ((h * h - 1) * C.H (r m))) := by
  intro u_m
  have hH_smul : ∀ (c : ℝ) (x : A), C.H (c • x) = c • C.H x := by
    intro c x
    unfold Core.H lap grad
    simp only [map_smul, Algebra.mul_smul_comm, Finset.smul_sum, smul_sub, smul_neg, smul_add]
  have htele := (langevin_dyadic_shell_telescoping C m
    (fun j => (α ^ j) • r (j + 1)) (fun j => (α ^ j) • r j) (fun j hj => by
      rw [hH_smul]
      have h1 : C.H (r (j + 1)) = r j - α • r (j + 1) := eq_sub_of_add_eq (hres j hj)
      rw [h1, smul_sub, smul_smul, ← pow_succ]) (0 : A)).1
  simp only [pow_zero, one_smul, hr0] at htele
  refine ⟨htele, fun {h f} heig => ?_⟩
  have h1 := ((langevin_semigroup_exact_strain_split hF htele).2 heig).1
  rw [hH_smul, Algebra.mul_smul_comm, map_smul, smul_eq_mul] at h1
  linarith

theorem langevin_semigroup_witten_bochner_ricci_identity {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : YMMassGap.QuantumRigidity.LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {P_c P_rem u_T : A} (hcont : C.H u_T = P_c - P_rem) :
    lieBending C u_T + (cA / 4) * C.avg (grad C.X u_T u_T) -
      2 * ∑ i : LieAxis Link d, C.mixed u_T i =
    C.avg ((P_c - P_rem) * (P_c - P_rem)) :=
  lieFrame_witten_bochner_flow hF hcas hcont

theorem langevin_polarized_bochner_strain_identity {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : YMMassGap.QuantumRigidity.LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {h P_c P_rem u_T : A} {f : ℝ}
    (heig : C.H h = f • h) (hcont : C.H u_T = P_c - P_rem) :
    strainForm C (fun i => C.X i u_T) h =
      (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (h * (C.X i (C.X j h) + C.X j (C.X i h)) *
          (C.X i (C.X j u_T) + C.X j (C.X i u_T)))) +
      (cA / 4) * C.avg ((h * h - 1) * (P_c - P_rem)) -
      2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (h * (C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i h * C.X j u_T))) := by
  let u : A := h * h
  let w : A := u_T

  have hbuw := YMMassGap.QuantumRigidity.LieFrame.balance hF hcas (u + w)
  have hbu := YMMassGap.QuantumRigidity.LieFrame.balance hF hcas u
  have hbw := YMMassGap.QuantumRigidity.LieFrame.balance hF hcas w
  have hH_add : C.H (u + w) = C.H u + C.H w := by
    unfold Core.H lap grad
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel
  have hlhs_pol :
      C.avg (C.H (u + w) * C.H (u + w)) - C.avg (C.H u * C.H u) - C.avg (C.H w * C.H w) =
        2 * C.avg (C.H u * C.H w) := by
    rw [hH_add]
    have hrew : (C.H u + C.H w) * (C.H u + C.H w) =
        C.H u * C.H u + C.H w * C.H w + (2 : ℝ) • (C.H u * C.H w) := by
      rw [two_smul]; ring
    rw [hrew, map_add, map_add, map_smul, smul_eq_mul]
    ring
  have hbend_pol :
      lieBending C (u + w) - lieBending C u - lieBending C w =
        (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j u) + C.X j (C.X i u)) *
            (C.X i (C.X j w) + C.X j (C.X i w)))) := by
    unfold lieBending
    have hnum :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j (u + w)) + C.X j (C.X i (u + w))) *
            (C.X i (C.X j (u + w)) + C.X j (C.X i (u + w))))) -
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j u) + C.X j (C.X i u)) *
            (C.X i (C.X j u) + C.X j (C.X i u)))) -
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j w) + C.X j (C.X i w)) *
            (C.X i (C.X j w) + C.X j (C.X i w)))) =
        2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j u) + C.X j (C.X i u)) *
            (C.X i (C.X j w) + C.X j (C.X i w)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_add]
      have hexp :
          ((C.X i (C.X j u) + C.X i (C.X j w)) + (C.X j (C.X i u) + C.X j (C.X i w))) *
          ((C.X i (C.X j u) + C.X i (C.X j w)) + (C.X j (C.X i u) + C.X j (C.X i w))) =
          (C.X i (C.X j u) + C.X j (C.X i u)) * (C.X i (C.X j u) + C.X j (C.X i u)) +
          (C.X i (C.X j w) + C.X j (C.X i w)) * (C.X i (C.X j w) + C.X j (C.X i w)) +
          (2 : ℝ) • ((C.X i (C.X j u) + C.X j (C.X i u)) * (C.X i (C.X j w) + C.X j (C.X i w))) := by
        rw [two_smul]; ring
      rw [hexp, map_add, map_add, map_smul, smul_eq_mul]
      ring
    linarith
  have hgrad_pol :
      C.avg (grad C.X (u + w) (u + w)) - C.avg (grad C.X u u) - C.avg (grad C.X w w) =
        2 * C.avg (grad C.X u w) := by
    have hexp : grad C.X (u + w) (u + w) = grad C.X u u + grad C.X w w + (2 : ℝ) • grad C.X u w := by
      unfold grad
      rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, two_smul]; ring
    rw [hexp, map_add, map_add, map_smul, smul_eq_mul]
    ring
  have hmix_pol :
      2 * (∑ i : LieAxis Link d, C.mixed (u + w) i) -
        2 * (∑ i : LieAxis Link d, C.mixed u i) -
        2 * (∑ i : LieAxis Link d, C.mixed w i) =
      2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i u * C.X j w))) := by
    have hdiff :
        (∑ i : LieAxis Link d, C.mixed (u + w) i) -
          (∑ i : LieAxis Link d, C.mixed u i) -
          (∑ i : LieAxis Link d, C.mixed w i) =
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X j (C.X i C.ℓ) * (C.X i u * C.X j w))) +
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X j (C.X i C.ℓ) * (C.X i w * C.X j u))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Core.mixed Core.score grad
      simp only [map_add, Finset.mul_sum, map_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : (C.X i u + C.X i w) * (C.X j (C.X i C.ℓ) * (C.X j u + C.X j w)) =
          C.X i u * (C.X j (C.X i C.ℓ) * C.X j u) +
          C.X i w * (C.X j (C.X i C.ℓ) * C.X j w) +
          C.X j (C.X i C.ℓ) * (C.X i u * C.X j w) +
          C.X j (C.X i C.ℓ) * (C.X i w * C.X j u) := by ring
      rw [hexp, map_add, map_add, map_add]
      ring
    have hswap :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X j (C.X i C.ℓ) * (C.X i w * C.X j u))) =
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X i (C.X j C.ℓ) * (C.X i u * C.X j w)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    have hcomb :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X j (C.X i C.ℓ) * (C.X i u * C.X j w))) +
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X i (C.X j C.ℓ) * (C.X i u * C.X j w))) =
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i u * C.X j w)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_add]; congr 1; ring
    linarith
  have hric_pol :
      (cA / 4) * C.avg (grad C.X (u + w) (u + w)) -
      (cA / 4) * C.avg (grad C.X u u) -
      (cA / 4) * C.avg (grad C.X w w) =
      2 * ((cA / 4) * C.avg (grad C.X u w)) := by
    rw [← mul_sub, ← mul_sub, hgrad_pol]; ring
  have hpol : C.avg (C.H u * C.H w) =
      (1 / 4 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (C.X j u) + C.X j (C.X i u)) *
          (C.X i (C.X j w) + C.X j (C.X i w)))) +
      (cA / 4) * C.avg (grad C.X u w) -
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i u * C.X j w))) := by
    linarith

  have h1_lhs : C.avg (C.H u * C.H w) = 2 * strainForm C (fun i => C.X i u_T) h := by
    have hstr := ((langevin_semigroup_exact_strain_split hF hcont).2 heig).2
    dsimp only [u, w]
    rw [hcont]; linarith
  have h2_bend :
      (1 / 4 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (C.X j u) + C.X j (C.X i u)) *
          (C.X i (C.X j w) + C.X j (C.X i w)))) =
      strainForm C (fun i => C.X i u_T) h +
      (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (h * (C.X i (C.X j h) + C.X j (C.X i h)) *
          (C.X i (C.X j u_T) + C.X j (C.X i u_T)))) := by
    have hpt : ∀ i j : LieAxis Link d,
        C.X i (C.X j u) + C.X j (C.X i u) =
          (4 : ℝ) • (C.X i h * C.X j h) +
          (2 : ℝ) • (h * (C.X i (C.X j h) + C.X j (C.X i h))) := by
      intro i j
      dsimp only [u]
      rw [C.product j h h, C.product i h h, map_add, map_add,
        C.product i (C.X j h) h, C.product i h (C.X j h),
        C.product j (C.X i h) h, C.product j h (C.X i h)]
      rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul, two_smul]
      ring
    unfold strainForm
    have hsum :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j u) + C.X j (C.X i u)) *
            (C.X i (C.X j w) + C.X j (C.X i w)))) =
        4 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (C.X j u_T) + C.X j (C.X i u_T)) * (C.X i h * C.X j h))) +
        2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (h * (C.X i (C.X j h) + C.X j (C.X i h)) *
            (C.X i (C.X j u_T) + C.X j (C.X i u_T)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpt i j, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      dsimp only [w]
      have hcomm1 : (C.X i h * C.X j h) * (C.X i (C.X j u_T) + C.X j (C.X i u_T)) =
          (C.X i (C.X j u_T) + C.X j (C.X i u_T)) * (C.X i h * C.X j h) := by ring
      rw [hcomm1]
    linarith
  have h3_ricci : C.avg (grad C.X u w) = C.avg ((h * h - 1) * (P_c - P_rem)) := by
    rw [← core_H_dirichlet C u w]
    dsimp only [u, w]
    have havg_Hw : C.avg (C.H u_T) = 0 := by
      have h0 := core_H_symm C (1 : A) u_T
      rw [one_mul, core_H_one C, zero_mul, map_zero] at h0
      exact h0
    rw [sub_mul, one_mul, map_sub, ← hcont, havg_Hw, sub_zero]
  have h4_mix :
      (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i u * C.X j w))) =
      2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (h * (C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i h * C.X j u_T))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u, w]
    have hXi : C.X i (h * h) = (2 : ℝ) • (h * C.X i h) := by
      rw [C.product i h h, two_smul]; ring
    rw [hXi, smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
    congr 2; ring
  rw [h1_lhs, h2_bend, h3_ricci, h4_mix] at hpol
  linarith

end LangevinSemigroupCore

section SpectralMultipliersAndClosure

theorem spectral_half_power_exp_tail_bound {f lam T : ℝ}
    (hf : 0 < f) (hlam : f ≤ lam) (hT : 1 / (2 * f) ≤ T) :
    Real.sqrt lam * Real.exp (-lam * T) ≤ Real.sqrt f * Real.exp (-f * T) := by
  have h2Tf : 1 ≤ 2 * T * f := by
    have h := mul_le_mul_of_nonneg_right hT (show 0 ≤ 2 * f by positivity)
    have hlhs : 1 / (2 * f) * (2 * f) = 1 := by field_simp [hf.ne']
    linarith
  have hdiff_nn : 0 ≤ lam - f := sub_nonneg.mpr hlam
  have hlin : lam / f ≤ 1 + 2 * T * (lam - f) := by
    rw [div_le_iff₀ hf]
    have hmul : 1 * (lam - f) ≤ (2 * T * f) * (lam - f) :=
      mul_le_mul_of_nonneg_right h2Tf hdiff_nn
    linarith
  have hexp_ge : lam / f ≤ Real.exp (2 * T * (lam - f)) :=
    hlin.trans (by linarith [Real.add_one_le_exp (2 * T * (lam - f))])
  have hsq : (Real.sqrt lam * Real.exp (-lam * T)) ^ 2 ≤ (Real.sqrt f * Real.exp (-f * T)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hf.le.trans hlam), Real.sq_sqrt hf.le]
    have hlam_le : lam ≤ f * Real.exp (2 * T * (lam - f)) := by
      rw [mul_comm]; exact (div_le_iff₀ hf).mp hexp_ge
    have hmul := mul_le_mul_of_nonneg_right hlam_le (sq_nonneg (Real.exp (-lam * T)))
    have hcomb : Real.exp (2 * T * (lam - f)) * Real.exp (-lam * T) ^ 2 = Real.exp (-f * T) ^ 2 := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc lam * Real.exp (-lam * T) ^ 2
        ≤ f * Real.exp (2 * T * (lam - f)) * Real.exp (-lam * T) ^ 2 := hmul
      _ = f * (Real.exp (2 * T * (lam - f)) * Real.exp (-lam * T) ^ 2) := by ring
      _ = f * Real.exp (-f * T) ^ 2 := by rw [hcomb]
  exact le_of_sq_le_sq hsq (by positivity)

theorem spectral_linear_exp_tail_bound {f lam T : ℝ}
    (hf : 0 < f) (hlam : f ≤ lam) (hT : 1 / f ≤ T) :
    lam * Real.exp (-lam * T) ≤ f * Real.exp (-f * T) := by
  have hTf : 1 ≤ T * f := by
    have h := mul_le_mul_of_nonneg_right hT hf.le
    have hlhs : 1 / f * f = 1 := by field_simp [hf.ne']
    linarith
  have hdiff_nn : 0 ≤ lam - f := sub_nonneg.mpr hlam
  have hlin : lam / f ≤ 1 + T * (lam - f) := by
    rw [div_le_iff₀ hf]
    have hmul : 1 * (lam - f) ≤ (T * f) * (lam - f) :=
      mul_le_mul_of_nonneg_right hTf hdiff_nn
    linarith
  have hexp_ge : lam / f ≤ Real.exp (T * (lam - f)) :=
    hlin.trans (by linarith [Real.add_one_le_exp (T * (lam - f))])
  have hlam_le : lam ≤ f * Real.exp (T * (lam - f)) := by
    rw [mul_comm]; exact (div_le_iff₀ hf).mp hexp_ge
  have hmul := mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos (-lam * T)).le
  have hcomb : Real.exp (T * (lam - f)) * Real.exp (-lam * T) = Real.exp (-f * T) := by
    rw [← Real.exp_add]; congr 1; ring
  calc lam * Real.exp (-lam * T)
      ≤ f * Real.exp (T * (lam - f)) * Real.exp (-lam * T) := hmul
    _ = f * (Real.exp (T * (lam - f)) * Real.exp (-lam * T)) := by ring
    _ = f * Real.exp (-f * T) := by rw [hcomb]

def langevinMixingTime (f M₄ V_P ε : ℝ) : ℝ :=
  (1 / f) * max (1 / 2) (Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)))

theorem logarithmic_mixing_time_ir_closure_sharp {f M₄ V_P ε : ℝ}
    (hf : 0 < f) (hM₄ : 0 < M₄) (hVP : 0 < V_P) (hε : 0 < ε) :
    let T_star := langevinMixingTime f M₄ V_P ε
    1 / (2 * f) ≤ T_star ∧
    (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-f * T_star) ≤ ε ∧
    ∀ {S_HF S_Lang : ℝ},
      S_HF ≤ S_Lang + ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-f * T_star)) * f →
      S_HF ≤ S_Lang + ε * f := by
  intro T_star
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hMV_pos : 0 < Real.sqrt (M₄ * V_P) := Real.sqrt_pos.mpr (mul_pos hM₄ hVP)
  have hrat_pos : 0 < Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε) := by positivity
  have hT_ge : 1 / (2 * f) ≤ T_star := by
    dsimp only [T_star, langevinMixingTime]
    have h1 : (1 / f) * (1 / 2) ≤ (1 / f) *
        max (1 / 2) (Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε))) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hrew : (1 / f) * (1 / 2) = 1 / (2 * f) := by ring
    linarith
  have hfT : f * T_star = max (1 / 2) (Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε))) := by
    dsimp only [T_star, langevinMixingTime]
    field_simp [hf.ne']
  have hlog_le : Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)) ≤ f * T_star := by
    rw [hfT]; exact le_max_right _ _
  have hexp_le : Real.exp (-f * T_star) ≤ (2 * Real.sqrt 3 * ε) / Real.sqrt (M₄ * V_P) := by
    have hneg : -f * T_star ≤ -Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)) := by linarith
    have h1 := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log hrat_pos, inv_div] at h1
    exact h1
  have hbound : (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-f * T_star) ≤ ε := by
    calc (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-f * T_star)
        ≤ (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) *
            ((2 * Real.sqrt 3 * ε) / Real.sqrt (M₄ * V_P)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ε := by field_simp [hs3.ne', hMV_pos.ne']
  refine ⟨hT_ge, hbound, fun {S_HF S_Lang} hS => ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hbound hf.le
  linarith

theorem iterated_resolvent_logarithmic_depth_closure {α f M₄ V_P ε : ℝ} {m : ℕ}
    (hα : 0 < α) (hf : 0 < f) (hM₄ : 0 < M₄) (hVP : 0 < V_P) (hε : 0 < ε) :
    (α / (α + f)) ^ m ≤ Real.exp (-(f / (α + f)) * (m : ℝ)) ∧
    (((α + f) / f) * Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)) ≤ (m : ℝ) →
      (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * (α / (α + f)) ^ m ≤ ε) := by
  have hsum_pos : 0 < α + f := by linarith
  have hbase : α / (α + f) ≤ Real.exp (-(f / (α + f))) := by
    have h1 : α / (α + f) = -(f / (α + f)) + 1 := by field_simp [hsum_pos.ne']; ring
    rw [h1]
    exact Real.add_one_le_exp (-(f / (α + f)))
  have hpow : (α / (α + f)) ^ m ≤ Real.exp (-(f / (α + f)) * (m : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase m
    rw [← Real.exp_natCast_mul] at h1
    have heq : (m : ℝ) * -(f / (α + f)) = -(f / (α + f)) * (m : ℝ) := by ring
    rwa [heq] at h1
  refine ⟨hpow, fun hm => ?_⟩
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hMV_pos : 0 < Real.sqrt (M₄ * V_P) := Real.sqrt_pos.mpr (mul_pos hM₄ hVP)
  have hrat_pos : 0 < Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε) := by positivity
  have hlog_le : Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)) ≤
      (f / (α + f)) * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ f / (α + f) by positivity)
    have hcancel : (f / (α + f)) * (((α + f) / f) *
        Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε))) =
        Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)) := by
      field_simp [hf.ne', hsum_pos.ne']
    linarith
  have hexp_le : Real.exp (-(f / (α + f)) * (m : ℝ)) ≤ (2 * Real.sqrt 3 * ε) / Real.sqrt (M₄ * V_P) := by
    have hneg : -(f / (α + f)) * (m : ℝ) ≤ -Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)) := by
      linarith
    have h1 := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log hrat_pos, inv_div] at h1
    exact h1
  calc (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * (α / (α + f)) ^ m
      ≤ (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-(f / (α + f)) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) *
          ((2 * Real.sqrt 3 * ε) / Real.sqrt (M₄ * V_P)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ε := by field_simp [hs3.ne', hMV_pos.ne']

end SpectralMultipliersAndClosure

section ContinuumBridge

end ContinuumBridge

section AllBetaInfinityContinuation

theorem nonabelian_ricci_assisted_strain_margin {Link A : Type} [Fintype Link] [CommRing A]
    [Algebra ℝ A] {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : YMMassGap.QuantumRigidity.LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {h P_c P_rem u_T : A} {f η C_crit : ℝ}
    (hcA : 0 ≤ cA) (heig : C.H h = f • h) (hcont : C.H u_T = P_c - P_rem)
    (hcorr : C.avg ((h * h - 1) * (P_c - P_rem)) ≤ -(η * f))
    (hBM : (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (h * (C.X i (C.X j h) + C.X j (C.X i h)) *
          (C.X i (C.X j u_T) + C.X j (C.X i u_T)))) -
      2 * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (h * (C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i h * C.X j u_T))) ≤
      (C_crit + (cA / 4) * η) * f) :
    strainForm C (fun i => C.X i u_T) h ≤ C_crit * f := by
  rw [langevin_polarized_bochner_strain_identity hF hcas heig hcont]
  have hric : (cA / 4) * C.avg ((h * h - 1) * (P_c - P_rem)) ≤ -((cA / 4) * η * f) := by
    have hmul := mul_le_mul_of_nonneg_left hcorr (show 0 ≤ cA / 4 by linarith)
    linarith
  linarith

end AllBetaInfinityContinuation

end YMMassGap.Compensation
