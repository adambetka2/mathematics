import ym_mass_gap.quantum_rigidity.dgtg_orbit_stein

/-!
Independent statement audit for `ym_mass_gap.quantum_rigidity.dgtg_orbit_stein`.
-/
noncomputable section
set_option autoImplicit false

open Finset Filter Topology Real MeasureTheory intervalIntegral
open YMMassGap.QuantumRigidity.DGTGOrbitStein
open scoped BigOperators RealInnerProductSpace

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S₁ S₂ H : E} {α : ℝ}
    (horth : ⟪S₁ - S₂, S₂⟫ = 0) (hcent : ⟪S₂, H⟫ = 0) (hibp : ⟪S₁, H⟫ = α) :
    α ^ 2 ≤ ‖H‖ ^ 2 * (‖S₁‖ ^ 2 - ‖S₂‖ ^ 2) ∧
    (0 < ‖H‖ ^ 2 → α ^ 2 / ‖H‖ ^ 2 ≤ ‖S₁‖ ^ 2 - ‖S₂‖ ^ 2) :=
  orbit_stein_fisher_loss_single horth hcent hibp

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} {S₁ S₂ : E} {H : Fin r → E} {α : Fin r → ℝ} {L : ℝ} (hL : 0 < L)
    (horth : ⟪S₁ - S₂, S₂⟫ = 0) (hcent : ∀ i, ⟪S₂, H i⟫ = 0)
    (hibp : ∀ i, ⟪S₁, H i⟫ = α i) (hrows : ∀ i : Fin r, ∑ j : Fin r, |⟪H i, H j⟫| ≤ L) :
    (∑ i : Fin r, (α i) ^ 2) / L ≤ ‖S₁‖ ^ 2 - ‖S₂‖ ^ 2 :=
  orbit_stein_fisher_loss_packed hL horth hcent hibp hrows

example {I₁ I₂ L_stein gradSq Δ_pred : ℝ}
    (hI₂ : 0 < I₂) (hΔ : 0 ≤ Δ_pred)
    (hbridge : gradSq ≤ I₂ * Δ_pred) (hstein : L_stein ≤ I₁ - I₂) :
    0 < I₁ - L_stein ∧ gradSq / (I₁ - L_stein) ≤ Δ_pred :=
  stress_drop_of_orbit_stein hI₂ hΔ hbridge hstein

example {a b : ℝ} {S₁ S₁' p p' v v' : ℝ → ℝ}
    (hS_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt S₁ (S₁' x) x)
    (hp_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p' x) x)
    (hv_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hint_lhs : IntervalIntegrable (fun x => S₁ x * -(v' x * p x + v x * p' x)) volume a b)
    (hint_rhs : IntervalIntegrable (fun x => S₁' x * v x * p x) volume a b)
    (hbd_a : v a * p a = 0) (hbd_b : v b * p b = 0) :
    ∫ x in a..b, S₁ x * -(v' x * p x + v x * p' x) =
      ∫ x in a..b, S₁' x * v x * p x :=
  orbit_class_stein_ibp hS_deriv hp_deriv hv_deriv hint_lhs hint_rhs hbd_a hbd_b

example {S₁ S₁' p p' v v' H : ℝ → ℝ} {c : ℝ}
    (hS_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt S₁ (S₁' x) x)
    (hp_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt p (p' x) x)
    (hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' x) x)
    (hp_nn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ p x)
    (hH_def : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, H x * p x = -(v' x * p x + v x * p' x))
    (hbd_0 : v 0 * p 0 = 0) (hbd_pi : v Real.pi * p Real.pi = 0)
    (hint_Hp : IntervalIntegrable (fun x => H x * p x) volume 0 Real.pi)
    (hint_SHp : IntervalIntegrable (fun x => S₁ x * (H x * p x)) volume 0 Real.pi)
    (hint_S'vp : IntervalIntegrable (fun x => S₁' x * v x * p x) volume 0 Real.pi)
    (hint_sqS : IntervalIntegrable (fun x => (S₁ x - c) ^ 2 * p x) volume 0 Real.pi)
    (hint_sqH : IntervalIntegrable (fun x => (H x) ^ 2 * p x) volume 0 Real.pi)
    (hint_cross : IntervalIntegrable (fun x => (S₁ x - c) * H x * p x) volume 0 Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, S₁' x * v x * p x) ^ 2 ≤
      (∫ x in (0 : ℝ)..Real.pi, (H x) ^ 2 * p x) *
        (∫ x in (0 : ℝ)..Real.pi, (S₁ x - c) ^ 2 * p x) :=
  su2_class_stein_fisher_loss hS_deriv hp_deriv hv_deriv hp_nn hH_def hbd_0 hbd_pi
    hint_Hp hint_SHp hint_S'vp hint_sqS hint_sqH hint_cross

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ℕ → E) (horth : ∀ k, ⟪S k - S (k + 1), S (k + 1)⟫ = 0) (h : ℕ) :
    ‖S 0‖ ^ 2 - ‖S h‖ ^ 2 = ∑ k ∈ Finset.range h, ‖S k - S (k + 1)‖ ^ 2 :=
  fisher_info_telescoping S horth h

example {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let I₁ := ρ ^ 2 / (1 - ρ ^ 2)
    let I₂ := ρ ^ 4 / (1 - ρ ^ 4)
    0 < I₁ ∧ 0 < I₂ ∧ I₁ - I₂ = ρ ^ 2 / (1 - ρ ^ 4) ∧
    (I₁ - I₂) / I₁ = 1 / (1 + ρ ^ 2) ∧ (1 / 2 : ℝ) < (I₁ - I₂) / I₁ :=
  gaussian_markov_fisher_loss_exact hρ0 hρ1
