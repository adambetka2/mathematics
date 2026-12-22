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

theorem langevin_dirichlet_energy_uniform_bound {f lam T : ℝ}
    (hf : 0 < f) (hlam : f ≤ lam) (hT : 0 ≤ T) :
    (1 - Real.exp (-lam * T)) ^ 2 / lam ≤ min T (1 / f) := by
  have hlam_pos : 0 < lam := hf.trans_le hlam
  have harg_nn : 0 ≤ lam * T := mul_nonneg hlam_pos.le hT
  have hexp_le1 : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1m_nn : 0 ≤ 1 - Real.exp (-lam * T) := sub_nonneg.mpr hexp_le1
  have h1m_le1 : 1 - Real.exp (-lam * T) ≤ 1 := by linarith [Real.exp_pos (-lam * T)]
  have h1m_le_arg : 1 - Real.exp (-lam * T) ≤ lam * T := by
    have h := Real.add_one_le_exp (-lam * T)
    linarith
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hlam_pos]
    have hsq : (1 - Real.exp (-lam * T)) ^ 2 ≤ 1 * (lam * T) := by
      rw [sq]
      exact mul_le_mul h1m_le1 h1m_le_arg h1m_nn (by norm_num)
    linarith
  · calc (1 - Real.exp (-lam * T)) ^ 2 / lam
        ≤ 1 ^ 2 / lam := div_le_div_of_nonneg_right (pow_le_pow_left₀ h1m_nn h1m_le1 2) hlam_pos.le
      _ = 1 / lam := by ring
      _ ≤ 1 / f := div_le_div_of_nonneg_left (by norm_num) hf hlam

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

theorem su2_asymptotic_scaling_of_langevin_semigroup_strain
    {f S_HF S_Lang M₄ V_P ε : ℝ → ℝ} {q β₀ β₁ a₀ : ℝ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (h01 : β₀ ≤ β₁) (ha₀ : 0 < a₀)
    (hanchor : su2PoincareGap4D β₀ ≤ f β₀)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * S_HF β) β)
    (hf_pos : ∀ β ∈ Icc β₀ β₁, 0 < f β)
    (hM₄_pos : ∀ β ∈ Icc β₀ β₁, 0 < M₄ β)
    (hVP_pos : ∀ β ∈ Icc β₀ β₁, 0 < V_P β)
    (hε_pos : ∀ β ∈ Icc β₀ β₁, 0 < ε β)
    (hsplit : ∀ β ∈ Icc β₀ β₁,
      S_HF β ≤ S_Lang β +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ β * V_P β) *
          Real.exp (-f β * langevinMixingTime (f β) (M₄ β) (V_P β) (ε β))) * f β)
    (hlang_bd : ∀ β ∈ Icc β₀ β₁,
      S_Lang β + ε β * f β ≤ (3 * Real.pi ^ 2 / 11 + q / (2 * β)) * f β) :
    3 * (1 - 3 * Real.sqrt 3 * β₀) * (β₀ / β₁) ^ q *
        Real.exp (-(6 * Real.pi ^ 2 / 11) * (β₁ - β₀)) ≤ f β₁ ∧
    (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) *
        (a₀ * (β₀ / β₁) ^ (q / 2) * Real.exp (-(3 * Real.pi ^ 2 / 11) * (β₁ - β₀))) ≤
      Real.sqrt (f β₁) := by
  refine su2_asymptotic_scaling_of_strain_bound hβ₀_pos hβ₀_lt h01 ha₀ hanchor df fun β hβ => ?_
  have hcl := (logarithmic_mixing_time_ir_closure_sharp
    (hf_pos β hβ) (hM₄_pos β hβ) (hVP_pos β hβ) (hε_pos β hβ)).2.2 (hsplit β hβ)
  exact hcl.trans (hlang_bd β hβ)

theorem su2_langevin_semigroup_to_continuum_gap_and_shear
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_HF S_Lang M₄ V_P ε : ℝ → ℝ} {q β₀ a₀ : ℝ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β₀ ≤ β k)
    (hanchor : su2PoincareGap4D β₀ ≤ f β₀)
    (df : ∀ k, ∀ u ∈ Icc β₀ (β k), HasDerivAt f (-2 * S_HF u) u)
    (hf_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < f u)
    (hM₄_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < M₄ u)
    (hVP_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < V_P u)
    (hε_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < ε u)
    (hsplit : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_HF u ≤ S_Lang u +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ u * V_P u) *
          Real.exp (-f u * langevinMixingTime (f u) (M₄ u) (V_P u) (ε u))) * f u)
    (hlang_bd : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_Lang u + ε u * f u ≤ (3 * Real.pi ^ 2 / 11 + q / (2 * u)) * f u)
    (hTune : ∀ k, a k ≤ a₀ * (β₀ / β k) ^ (q / 2) *
      Real.exp (-(3 * Real.pi ^ 2 / 11) * (β k - β₀)))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    0 < Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S)
      (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  refine su2_strain_flow_to_continuum_gap_and_shear hScale hTransfer hβ₀_pos hβ₀_lt ha₀ hβ_ge
    hanchor df (fun k u hu => ?_) hTune hMass
  have hcl := (logarithmic_mixing_time_ir_closure_sharp
    (hf_pos k u hu) (hM₄_pos k u hu) (hVP_pos k u hu) (hε_pos k u hu)).2.2 (hsplit k u hu)
  exact hcl.trans (hlang_bd k u hu)

theorem all_simple_groups_langevin_semigroup_to_continuum_gap_and_shear (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_HF S_Lang M₄ V_P ε : ℝ → ℝ} {κ q β₀ f₀ a₀ : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β₀ ≤ β k)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ k, ∀ u ∈ Icc β₀ (β k), HasDerivAt f (-2 * S_HF u) u)
    (hf_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < f u)
    (hM₄_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < M₄ u)
    (hVP_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < V_P u)
    (hε_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < ε u)
    (hsplit : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_HF u ≤ S_Lang u +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ u * V_P u) *
          Real.exp (-f u * langevinMixingTime (f u) (M₄ u) (V_P u) (ε u))) * f u)
    (hlang_bd : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_Lang u + ε u * f u ≤ euclScalingStrain κ (afBetaSlope g) q u * f u)
    (hTune : ∀ k, a k ≤ euclScalingSpacing κ (afBetaSlope g) q β₀ a₀ (β k))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    0 < Real.sqrt f₀ / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt f₀ / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  refine strain_flow_to_continuum_gap_and_shear g hScale hTransfer hκ hβ₀ hf₀ ha₀ hβ_ge hanchor df
    (fun k u hu => ?_) hTune hMass
  have hcl := (logarithmic_mixing_time_ir_closure_sharp
    (hf_pos k u hu) (hM₄_pos k u hu) (hVP_pos k u hu) (hε_pos k u hu)).2.2 (hsplit k u hu)
  exact hcl.trans (hlang_bd k u hu)

end ContinuumBridge

section AllBetaInfinityContinuation

theorem all_beta_infinity_langevin_semigroup_scaling (g : Gauge)
    {f S_HF S_Lang M₄ V_P ε Ψ ψ : ℝ → ℝ} {κ q β₀ f₀ a₀ B_UV : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ β ∈ Ici β₀, HasDerivAt f (-2 * S_HF β) β)
    (hf_pos : ∀ β ∈ Ici β₀, 0 < f β)
    (hM₄_pos : ∀ β ∈ Ici β₀, 0 < M₄ β)
    (hVP_pos : ∀ β ∈ Ici β₀, 0 < V_P β)
    (hε_pos : ∀ β ∈ Ici β₀, 0 < ε β)
    (hsplit : ∀ β ∈ Ici β₀,
      S_HF β ≤ S_Lang β +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ β * V_P β) *
          Real.exp (-f β * langevinMixingTime (f β) (M₄ β) (V_P β) (ε β))) * f β)
    (dΨ : ∀ β ∈ Ici β₀, HasDerivAt Ψ (ψ β) β)
    (hΨ_bd : ∀ β ∈ Ici β₀, Ψ β - Ψ β₀ ≤ B_UV)
    (hlang_bd : ∀ β ∈ Ici β₀,
      S_Lang β + ε β * f β ≤ (euclScalingStrain κ (afBetaSlope g) q β + ψ β) * f β) :
    ∀ β ∈ Ici β₀,
      f₀ * Real.exp (-2 * B_UV) * (β₀ / β) ^ q *
          Real.exp (-(β - β₀) / (κ * afBetaSlope g)) ≤ f β ∧
      (Real.sqrt f₀ * Real.exp (-B_UV) / a₀) *
          euclScalingSpacing κ (afBetaSlope g) q β₀ a₀ β ≤ Real.sqrt (f β) := by
  have hb₀ : 0 < afBetaSlope g := (gauge_universal_nonabelian_invariants g).2.2.2.1
  intro β hβ
  have h01 : β₀ ≤ β := hβ
  have hβ_pos : 0 < β := hβ₀.trans_le h01
  let Γ : ℝ → ℝ := fun u => u / (2 * κ * afBetaSlope g) + (q / 2) * Real.log u + Ψ u
  have dΓ : ∀ u ∈ Icc β₀ β, HasDerivAt Γ (euclScalingStrain κ (afBetaSlope g) q u + ψ u) u := by
    intro u hu
    have hu_pos : 0 < u := hβ₀.trans_le hu.1
    have d1 : HasDerivAt (fun x : ℝ => x / (2 * κ * afBetaSlope g))
        (1 / (2 * κ * afBetaSlope g)) u :=
      (hasDerivAt_id' u).div_const (2 * κ * afBetaSlope g)
    have d2 : HasDerivAt (fun x : ℝ => (q / 2) * Real.log x) ((q / 2) * u⁻¹) u :=
      (Real.hasDerivAt_log hu_pos.ne').const_mul (q / 2)
    refine ((d1.add d2).add (dΨ u hu.1)).congr_deriv ?_
    unfold euclScalingStrain
    field_simp [hκ.ne', hb₀.ne', hu_pos.ne']
  have hstretch : ∀ u ∈ Icc β₀ β,
      S_HF u ≤ (euclScalingStrain κ (afBetaSlope g) q u + ψ u) * f u := by
    intro u hu
    have hcl := (logarithmic_mixing_time_ir_closure_sharp
      (hf_pos u hu.1) (hM₄_pos u hu.1) (hVP_pos u hu.1) (hε_pos u hu.1)).2.2 (hsplit u hu.1)
    exact hcl.trans (hlang_bd u hu.1)
  have hprop := LieFrame.strain_gap_lower_bound h01 (fun u hu => df u hu.1) dΓ hstretch
  have hexp_split : Real.exp (-2 * (Γ β - Γ β₀)) =
      Real.exp (-2 * (Ψ β - Ψ β₀)) * ((β₀ / β) ^ q * Real.exp (-(β - β₀) / (κ * afBetaSlope g))) := by
    have harg : -2 * (Γ β - Γ β₀) =
        -2 * (Ψ β - Ψ β₀) + (Real.log (β₀ / β) * q + (-(β - β₀) / (κ * afBetaSlope g))) := by
      dsimp only [Γ]
      rw [Real.log_div hβ₀.ne' hβ_pos.ne']
      field_simp [hκ.ne', hb₀.ne']
      ring
    rw [harg, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (div_pos hβ₀ hβ_pos) q]
  have hB_exp : Real.exp (-2 * B_UV) ≤ Real.exp (-2 * (Ψ β - Ψ β₀)) :=
    Real.exp_le_exp.mpr (by linarith [hΨ_bd β hβ])
  have hgap : f₀ * Real.exp (-2 * B_UV) * (β₀ / β) ^ q *
      Real.exp (-(β - β₀) / (κ * afBetaSlope g)) ≤ f β := by
    have hstep1 : f₀ * Real.exp (-2 * B_UV) *
        ((β₀ / β) ^ q * Real.exp (-(β - β₀) / (κ * afBetaSlope g))) ≤
        f β₀ * Real.exp (-2 * (Γ β - Γ β₀)) := by
      rw [hexp_split]
      have hm1 : f₀ * Real.exp (-2 * B_UV) ≤ f β₀ * Real.exp (-2 * (Ψ β - Ψ β₀)) :=
        mul_le_mul hanchor hB_exp (Real.exp_pos _).le (hf₀.le.trans hanchor)
      calc f₀ * Real.exp (-2 * B_UV) *
            ((β₀ / β) ^ q * Real.exp (-(β - β₀) / (κ * afBetaSlope g)))
          ≤ f β₀ * Real.exp (-2 * (Ψ β - Ψ β₀)) *
            ((β₀ / β) ^ q * Real.exp (-(β - β₀) / (κ * afBetaSlope g))) :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = f β₀ * (Real.exp (-2 * (Ψ β - Ψ β₀)) *
            ((β₀ / β) ^ q * Real.exp (-(β - β₀) / (κ * afBetaSlope g)))) := by ring
    linarith [hstep1.trans hprop]
  have hf₀'_pos : 0 < f₀ * Real.exp (-2 * B_UV) := by positivity
  have hsqrt := sqrt_scaling_floor_of_gap_bound hf₀'_pos hκ hb₀ hβ₀ h01 ha₀ hgap
  have hsqrt_rew : Real.sqrt (f₀ * Real.exp (-2 * B_UV)) = Real.sqrt f₀ * Real.exp (-B_UV) := by
    rw [Real.sqrt_mul hf₀.le]
    have hsq : Real.exp (-2 * B_UV) = Real.exp (-B_UV) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqrt_rew] at hsqrt
  exact ⟨hgap, hsqrt⟩

theorem all_beta_infinity_of_inv_sq_uv_defect (g : Gauge)
    {f S_HF S_Lang M₄ V_P ε : ℝ → ℝ} {κ q β₀ f₀ a₀ C_UV : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀) (hC : 0 ≤ C_UV)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ β ∈ Ici β₀, HasDerivAt f (-2 * S_HF β) β)
    (hf_pos : ∀ β ∈ Ici β₀, 0 < f β)
    (hM₄_pos : ∀ β ∈ Ici β₀, 0 < M₄ β)
    (hVP_pos : ∀ β ∈ Ici β₀, 0 < V_P β)
    (hε_pos : ∀ β ∈ Ici β₀, 0 < ε β)
    (hsplit : ∀ β ∈ Ici β₀,
      S_HF β ≤ S_Lang β +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ β * V_P β) *
          Real.exp (-f β * langevinMixingTime (f β) (M₄ β) (V_P β) (ε β))) * f β)
    (hlang_bd : ∀ β ∈ Ici β₀,
      S_Lang β + ε β * f β ≤ (euclScalingStrain κ (afBetaSlope g) q β + C_UV / β ^ 2) * f β) :
    ∀ β ∈ Ici β₀,
      f₀ * Real.exp (-2 * (C_UV / β₀)) * (β₀ / β) ^ q *
          Real.exp (-(β - β₀) / (κ * afBetaSlope g)) ≤ f β ∧
      (Real.sqrt f₀ * Real.exp (-(C_UV / β₀)) / a₀) *
          euclScalingSpacing κ (afBetaSlope g) q β₀ a₀ β ≤ Real.sqrt (f β) := by
  refine all_beta_infinity_langevin_semigroup_scaling g hκ hβ₀ hf₀ ha₀ hanchor df hf_pos hM₄_pos
    hVP_pos hε_pos hsplit (Ψ := fun u => -C_UV * u⁻¹) (ψ := fun u => C_UV / u ^ 2)
    (B_UV := C_UV / β₀) ?_ ?_ hlang_bd
  · intro u hu
    have hu_pos : 0 < u := hβ₀.trans_le hu
    have h1 := ((hasDerivAt_id' u).inv hu_pos.ne').const_mul (-C_UV)
    refine h1.congr_deriv ?_
    field_simp [hu_pos.ne']
  · intro u hu
    have hu_pos : 0 < u := hβ₀.trans_le hu
    have hnn : 0 ≤ C_UV / u := div_nonneg hC hu_pos.le
    have heq : -C_UV * u⁻¹ - -C_UV * β₀⁻¹ = C_UV / β₀ - C_UV / u := by
      field_simp [hβ₀.ne', hu_pos.ne']; ring
    linarith

theorem two_scale_crossover_to_infinity_langevin_bridge (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_HF S_Lang S_UV S_IR M₄ V_P ε : ℝ → ℝ} {κ q β₀ β_cr f₀ a_cr M_cr C_UV : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (h0cr : β₀ ≤ β_cr) (hf₀ : 0 < f₀) (ha_cr : 0 < a_cr)
    (hC_UV : 0 ≤ C_UV)
    (hβ_ge : ∀ k, β_cr ≤ β k)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ u ∈ Ici β₀, HasDerivAt f (-2 * S_HF u) u)
    (hf_pos : ∀ u ∈ Ici β₀, 0 < f u)
    (hM₄_pos : ∀ u ∈ Ici β₀, 0 < M₄ u)
    (hVP_pos : ∀ u ∈ Ici β₀, 0 < V_P u)
    (hε_pos : ∀ u ∈ Ici β₀, 0 < ε u)
    (hsplit : ∀ u ∈ Ici β₀,
      S_HF u ≤ S_Lang u +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ u * V_P u) *
          Real.exp (-f u * langevinMixingTime (f u) (M₄ u) (V_P u) (ε u))) * f u)
    (hcrossover : ∀ u ∈ Icc β₀ β_cr, S_Lang u + ε u * f u ≤ M_cr * f u)
    (htwo_scale : ∀ u ∈ Ici β_cr, S_Lang u = S_UV u + S_IR u)
    (hweak : ∀ u ∈ Ici β_cr,
      S_UV u + S_IR u + ε u * f u ≤ (euclScalingStrain κ (afBetaSlope g) q u + C_UV / u ^ 2) * f u)
    (hTune : ∀ k, a k ≤ euclScalingSpacing κ (afBetaSlope g) q β_cr a_cr (β k))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    let Δ := Real.sqrt f₀ * Real.exp (-M_cr * (β_cr - β₀) - C_UV / β_cr) / a_cr
    0 < Δ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  intro Δ
  have hβ_cr_pos : 0 < β_cr := hβ₀.trans_le h0cr

  have dΓ_cr : ∀ u ∈ Icc β₀ β_cr, HasDerivAt (fun x : ℝ => M_cr * x) M_cr u := fun u _ => by
    simpa [mul_one] using (hasDerivAt_id' u).const_mul M_cr
  have hstr_cr : ∀ u ∈ Icc β₀ β_cr, S_HF u ≤ M_cr * f u := fun u hu =>
    ((logarithmic_mixing_time_ir_closure_sharp
      (hf_pos u hu.1) (hM₄_pos u hu.1) (hVP_pos u hu.1) (hε_pos u hu.1)).2.2 (hsplit u hu.1)).trans
      (hcrossover u hu)
  have hprop_cr := LieFrame.strain_gap_lower_bound h0cr (fun u hu => df u hu.1) dΓ_cr hstr_cr
  set f_cr : ℝ := f₀ * Real.exp (-2 * M_cr * (β_cr - β₀))
  have hf_cr_pos : 0 < f_cr := by positivity
  have hanchor_cr : f_cr ≤ f β_cr := by
    have heq : -2 * (M_cr * β_cr - M_cr * β₀) = -2 * M_cr * (β_cr - β₀) := by ring
    rw [heq] at hprop_cr
    exact (mul_le_mul_of_nonneg_right hanchor (Real.exp_pos _).le).trans hprop_cr

  have hweak_lang : ∀ u ∈ Ici β_cr,
      S_Lang u + ε u * f u ≤ (euclScalingStrain κ (afBetaSlope g) q u + C_UV / u ^ 2) * f u := by
    intro u hu
    rw [htwo_scale u hu]
    exact hweak u hu
  have hinf := all_beta_infinity_of_inv_sq_uv_defect g hκ hβ_cr_pos hf_cr_pos ha_cr hC_UV
    hanchor_cr (fun u hu => df u (h0cr.trans hu)) (fun u hu => hf_pos u (h0cr.trans hu))
    (fun u hu => hM₄_pos u (h0cr.trans hu)) (fun u hu => hVP_pos u (h0cr.trans hu))
    (fun u hu => hε_pos u (h0cr.trans hu)) (fun u hu => hsplit u (h0cr.trans hu)) hweak_lang
  have hΔ_eq : Real.sqrt f_cr * Real.exp (-(C_UV / β_cr)) / a_cr = Δ := by
    dsimp only [Δ, f_cr]
    rw [Real.sqrt_mul hf₀.le]
    have hsq : Real.exp (-2 * M_cr * (β_cr - β₀)) = Real.exp (-M_cr * (β_cr - β₀)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hfreq : ∃ᶠ k in atTop, Δ * a k ≤ m k := by
    refine Frequently.of_forall fun k => ?_
    have hk := (hinf (β k) (hβ_ge k)).2
    rw [hΔ_eq] at hk
    calc Δ * a k
        ≤ Δ * euclScalingSpacing κ (afBetaSlope g) q β_cr a_cr (β k) :=
          mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      _ ≤ Real.sqrt (f (β k)) := hk
      _ ≤ m k := hMass k
  have hContGap : HasContinuousGap (osContSemigroup S) (osContVac S) Δ :=
    Survival.of_frequent hScale hTransfer hΔ_pos hfreq
  refine ⟨hΔ_pos, hContGap, fun S₀ hr hl => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hContGap S₀ hr hl
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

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
