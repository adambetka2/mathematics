module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset

namespace HaldaneFull.SLegLadder

section CouplingMatrix

def couplingMat (S : ℕ) (α : ℝ) (a b : Fin S) : ℝ :=
  if a = b then 1 else α

theorem s_leg_coupling_quadratic_identity (S : ℕ) (α : ℝ) (v : Fin S → ℝ) :
    (∑ a : Fin S, ∑ b : Fin S, couplingMat S α a b * v a * v b) =
      (1 - α) * (∑ a : Fin S, v a ^ 2) + α * (∑ a : Fin S, v a) ^ 2 := by
  have hsplit : ∀ a b : Fin S,
      couplingMat S α a b * v a * v b =
        (if a = b then (1 - α) * v a ^ 2 else 0) + α * (v a * v b) := by
    intro a b
    unfold couplingMat
    split_ifs with hab
    · subst hab; ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : (∑ a : Fin S, ∑ b : Fin S, if a = b then (1 - α) * v a ^ 2 else 0) =
      (1 - α) * ∑ a : Fin S, v a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have hsq : (∑ a : Fin S, ∑ b : Fin S, α * (v a * v b)) = α * (∑ a : Fin S, v a) ^ 2 := by
    have h1 : (∑ a : Fin S, v a) ^ 2 = ∑ a : Fin S, ∑ b : Fin S, v a * v b := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hdiag, hsq]

theorem s_leg_coupling_psd_iff {S : ℕ} (hS : 2 ≤ S) (α : ℝ) :
    (∀ v : Fin S → ℝ, 0 ≤ ∑ a : Fin S, ∑ b : Fin S, couplingMat S α a b * v a * v b) ↔
      -(1 : ℝ) / ((S : ℝ) - 1) ≤ α ∧ α ≤ 1 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hSm1_pos : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  constructor
  · intro hpsd
    constructor
    ·
      have h1 := hpsd (fun _ => 1)
      rw [s_leg_coupling_quadratic_identity] at h1
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h1
      have hlin : 0 ≤ 1 + ((S : ℝ) - 1) * α := by
        have hfac : (1 - α) * (S : ℝ) + α * (S : ℝ) ^ 2 = (S : ℝ) * (1 + ((S : ℝ) - 1) * α) := by
          ring
        rw [hfac] at h1
        exact nonneg_of_mul_nonneg_right h1 hS_pos
      rw [div_le_iff₀ hSm1_pos]
      linarith
    ·
      let e0 : Fin S := ⟨0, by omega⟩
      let e1 : Fin S := ⟨1, by omega⟩
      have hne : e0 ≠ e1 := by
        intro h
        have := congrArg Fin.val h
        simp [e0, e1] at this
      let v : Fin S → ℝ := fun a => if a = e0 then 1 else if a = e1 then -1 else 0
      have hv := hpsd v
      rw [s_leg_coupling_quadratic_identity] at hv
      have hsum0 : (∑ a : Fin S, v a) = 0 := by
        have h1 : ∀ a : Fin S, v a = (if a = e0 then (1 : ℝ) else 0) +
            (if a = e1 then (-1 : ℝ) else 0) := by
          intro a; dsimp only [v]
          split_ifs with h0 h1
          · exact absurd (h0.symm.trans h1) hne
          · ring
          · ring
          · ring
        simp_rw [h1, Finset.sum_add_distrib]
        simp
      have hsq2 : (∑ a : Fin S, v a ^ 2) = 2 := by
        have h1 : ∀ a : Fin S, v a ^ 2 = (if a = e0 then (1 : ℝ) else 0) +
            (if a = e1 then (1 : ℝ) else 0) := by
          intro a; dsimp only [v]
          split_ifs with h0 h1
          · exact absurd (h0.symm.trans h1) hne
          · ring
          · ring
          · ring
        simp_rw [h1, Finset.sum_add_distrib]
        simp; norm_num
      rw [hsum0, hsq2] at hv
      linarith
  · rintro ⟨hlo, hhi⟩ v
    rw [s_leg_coupling_quadratic_identity]
    by_cases hα : 0 ≤ α
    ·
      have h1 : 0 ≤ (1 - α) * ∑ a : Fin S, v a ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hhi) (Finset.sum_nonneg fun a _ => sq_nonneg (v a))
      have h2 : 0 ≤ α * (∑ a : Fin S, v a) ^ 2 := mul_nonneg hα (sq_nonneg _)
      linarith
    ·
      have hα_neg : α ≤ 0 := le_of_not_ge hα
      have hcs : (∑ a : Fin S, v a) ^ 2 ≤ (S : ℝ) * ∑ a : Fin S, v a ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin S)) (fun _ => (1 : ℝ)) v
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h
        exact h
      have h1 : α * ((S : ℝ) * ∑ a : Fin S, v a ^ 2) ≤ α * (∑ a : Fin S, v a) ^ 2 :=
        mul_le_mul_of_nonpos_left hcs hα_neg
      have hcoeff : 0 ≤ 1 + ((S : ℝ) - 1) * α := by
        have := (div_le_iff₀ hSm1_pos).mp hlo
        linarith
      have hsum_nn : 0 ≤ ∑ a : Fin S, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (v a)
      have h2 : 0 ≤ (1 + ((S : ℝ) - 1) * α) * ∑ a : Fin S, v a ^ 2 := mul_nonneg hcoeff hsum_nn
      linarith

theorem s_leg_stoquastic_and_rp_interval (S : ℕ) {α Jperp : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hJ : 0 ≤ Jperp) :
    (0 ≤ (1 - α)) ∧ (0 ≤ α) ∧ (0 ≤ Jperp) ∧
    (∀ v : Fin S → ℝ, 0 ≤ ∑ a : Fin S, ∑ b : Fin S, couplingMat S α a b * v a * v b) := by
  refine ⟨by linarith, hα0, hJ, fun v => ?_⟩
  rw [s_leg_coupling_quadratic_identity]
  have h1 : 0 ≤ (1 - α) * ∑ a : Fin S, v a ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => sq_nonneg (v a))
  have h2 : 0 ≤ α * (∑ a : Fin S, v a) ^ 2 := mul_nonneg hα0 (sq_nonneg _)
  linarith

end CouplingMatrix

section PerronSectorLocking

variable {X : Type*} [Fintype X]

def rInner (u v : X → ℝ) : ℝ := ∑ x : X, u x * v x

def quadForm (H : X → X → ℝ) (u : X → ℝ) : ℝ :=
  ∑ x : X, u x * ∑ y : X, H x y * u y

theorem perron_frobenius_symmetry_locking [Nonempty X] (H : X → X → ℝ) (Ω : X → ℝ) (E₀ : ℝ)
    (hΩ_pos : ∀ x, 0 < Ω x)
    (hgs_min : ∀ u : X → ℝ, E₀ * rInner u u ≤ quadForm H u)
    (hgs_eq : quadForm H Ω = E₀ * rInner Ω Ω)
    (hgs_uniq : ∀ u : X → ℝ, quadForm H u = E₀ * rInner u u → ∃ c : ℝ, ∀ x, u x = c * Ω x)
    (π : X ≃ X) (hcomm : ∀ x y, H (π x) (π y) = H x y) :
    (∀ x, Ω (π x) = Ω x) ∧
    (∀ φ : X → ℝ, rInner φ Ω = 0 → (∃ x, φ x ≠ 0) → E₀ * rInner φ φ < quadForm H φ) := by
  let Ωπ : X → ℝ := fun x => Ω (π x)
  have hnorm_eq : rInner Ωπ Ωπ = rInner Ω Ω := by
    unfold rInner
    exact Equiv.sum_comp π (fun z => Ω z * Ω z)
  have hquad_eq : quadForm H Ωπ = quadForm H Ω := by
    unfold quadForm
    have hinner : ∀ x : X, ∑ y : X, H x y * Ω (π y) = ∑ y' : X, H (π x) y' * Ω y' := by
      intro x
      calc ∑ y : X, H x y * Ω (π y)
          = ∑ y : X, H (π x) (π y) * Ω (π y) := by
            refine Finset.sum_congr rfl fun y _ => by rw [hcomm x y]
        _ = ∑ y' : X, H (π x) y' * Ω y' :=
            Equiv.sum_comp π (fun y' => H (π x) y' * Ω y')
    simp_rw [Ωπ, hinner]
    exact Equiv.sum_comp π (fun z => Ω z * ∑ y' : X, H z y' * Ω y')
  have hΩπ_eq : quadForm H Ωπ = E₀ * rInner Ωπ Ωπ := by rw [hquad_eq, hnorm_eq, hgs_eq]
  obtain ⟨c, hc⟩ := hgs_uniq Ωπ hΩπ_eq

  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hc_pos : 0 < c := by
    have h1 : 0 < Ωπ x₀ := hΩ_pos (π x₀)
    have h2 : 0 < Ω x₀ := hΩ_pos x₀
    rw [hc x₀] at h1
    exact pos_of_mul_pos_left h1 h2.le

  have hnorm_pos : 0 < rInner Ω Ω := by
    unfold rInner
    refine Finset.sum_pos (fun x _ => mul_pos (hΩ_pos x) (hΩ_pos x)) Finset.univ_nonempty
  have hc_sq : c ^ 2 * rInner Ω Ω = rInner Ω Ω := by
    have h1 : rInner Ωπ Ωπ = c ^ 2 * rInner Ω Ω := by
      unfold rInner
      simp_rw [hc]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hc_sq1 : c ^ 2 = 1 := mul_right_cancel₀ hnorm_pos.ne' (by linarith)
  have hc_one : c = 1 := by nlinarith
  have hinv : ∀ x, Ω (π x) = Ω x := by
    intro x
    have h := hc x
    rw [hc_one, one_mul] at h
    exact h
  refine ⟨hinv, ?_⟩
  intro φ horth ⟨x₁, hx₁⟩
  have hge := hgs_min φ
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · obtain ⟨k, hk⟩ := hgs_uniq φ heq.symm
    have h0 : k * rInner Ω Ω = 0 := by
      have : rInner φ Ω = k * rInner Ω Ω := by
        unfold rInner; simp_rw [hk]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hk0 : k = 0 := (mul_eq_zero.mp h0).resolve_right hnorm_pos.ne'
    have hφ0 : φ x₁ = 0 := by rw [hk x₁, hk0, zero_mul]
    exact absurd hφ0 hx₁

theorem perron_symmetry_gap_le_restricted (H : X → X → ℝ) (Ω ψ₁ : X → ℝ) (E₀ Δ_full : ℝ)
    (hgap_full : ∀ ψ : X → ℝ, rInner ψ Ω = 0 →
      (E₀ + Δ_full) * rInner ψ ψ ≤ quadForm H ψ)
    (hψ₁_orth : rInner ψ₁ Ω = 0)
    (hψ₁_norm : rInner ψ₁ ψ₁ = 1) :
    Δ_full ≤ quadForm H ψ₁ - E₀ := by
  have h := hgap_full ψ₁ hψ₁_orth
  rw [hψ₁_norm, mul_one] at h
  linarith

end PerronSectorLocking

section EndpointCompression

theorem s_leg_maximal_spin_compression_slope {S : ℕ} (hS : 1 ≤ S) (E₀ E₁ : ℝ) :
    let w_leg : ℝ := ∑ _a : Fin S, ((1 : ℝ) / (S : ℝ)) * ((1 : ℝ) / (S : ℝ))
    let w_cross : ℝ := ∑ a : Fin S, ∑ b : Fin S,
      if a = b then (0 : ℝ) else ((1 : ℝ) / (S : ℝ)) * ((1 : ℝ) / (S : ℝ))
    w_leg = 1 / (S : ℝ) ∧
    w_cross = ((S : ℝ) - 1) / (S : ℝ) ∧
    w_leg + w_cross = 1 ∧
    (w_cross * E₁ - w_cross * E₀ = (((S : ℝ) - 1) / (S : ℝ)) * (E₁ - E₀)) := by
  intro w_leg w_cross
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hw_leg : w_leg = 1 / (S : ℝ) := by
    dsimp only [w_leg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hS_pos.ne']
  have hw_tot : w_leg + w_cross = 1 := by
    have hsum : w_leg + w_cross =
        ∑ a : Fin S, ∑ b : Fin S, ((1 : ℝ) / (S : ℝ)) * ((1 : ℝ) / (S : ℝ)) := by
      dsimp only [w_leg, w_cross]
      have hdiag : (∑ a : Fin S, ((1 : ℝ) / (S : ℝ)) * ((1 : ℝ) / (S : ℝ))) =
          ∑ a : Fin S, ∑ b : Fin S,
            if a = b then ((1 : ℝ) / (S : ℝ)) * ((1 : ℝ) / (S : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b <;> simp [hab]
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hS_pos.ne']
  have hw_cross : w_cross = ((S : ℝ) - 1) / (S : ℝ) := by
    have : w_cross = 1 - 1 / (S : ℝ) := by linarith
    rw [this]; field_simp [hS_pos.ne']
  refine ⟨hw_leg, hw_cross, hw_tot, ?_⟩
  rw [hw_cross]; ring

end EndpointCompression

end HaldaneFull.SLegLadder
