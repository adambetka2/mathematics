module

public import MassGap.Compensation.WilsonFlowGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.RotationShear

namespace YMMassGap.Compensation

section TwoScalePoincare

theorem naive_two_scale_poincare_sqrt_loss
    {Var_h E_VarFib Var_bar E_dir E_coarse γ f_bar κ_fluct Λsq : ℝ}
    (hγ : 0 < γ) (hf : 0 < f_bar) (hκ : 0 < κ_fluct) (hΛ : 0 < Λsq)
    (htot : Var_h = E_VarFib + Var_bar)
    (hfib : E_VarFib ≤ E_dir / κ_fluct)
    (hcoarse : Var_bar ≤ E_coarse / f_bar)
    (hyoung : ∀ θ : ℝ, 0 < θ →
      E_coarse ≤ (1 + θ) * γ * E_dir + (1 + θ⁻¹) * Λsq * E_VarFib) :
    Var_h ≤ (γ * (1 + Real.sqrt (Λsq / (γ * κ_fluct))) ^ 2 / f_bar + 1 / κ_fluct) * E_dir := by
  set ρ : ℝ := Λsq / (γ * κ_fluct)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  set θ : ℝ := Real.sqrt ρ
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hρ_pos
  have hθ_sq : θ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have hEc_step1 : E_coarse ≤ ((1 + θ) * γ + (1 + θ⁻¹) * (Λsq / κ_fluct)) * E_dir := by
    have hy := hyoung θ hθ_pos
    have hmul : (1 + θ⁻¹) * Λsq * E_VarFib ≤ (1 + θ⁻¹) * Λsq * (E_dir / κ_fluct) :=
      mul_le_mul_of_nonneg_left hfib (by positivity)
    have hrew : (1 + θ) * γ * E_dir + (1 + θ⁻¹) * Λsq * (E_dir / κ_fluct) =
        ((1 + θ) * γ + (1 + θ⁻¹) * (Λsq / κ_fluct)) * E_dir := by ring
    linarith
  have hcoef : (1 + θ) * γ + (1 + θ⁻¹) * (Λsq / κ_fluct) = γ * (1 + θ) ^ 2 := by
    have hΛκ : Λsq / κ_fluct = γ * θ ^ 2 := by
      rw [hθ_sq]; dsimp only [ρ]; field_simp [hγ.ne', hκ.ne']
    rw [hΛκ]
    field_simp [hθ_pos.ne']
    ring
  rw [hcoef] at hEc_step1
  have hVb : Var_bar ≤ (γ * (1 + θ) ^ 2 / f_bar) * E_dir := by
    have h1 := div_le_div_of_nonneg_right hEc_step1 hf.le
    have h2 : γ * (1 + θ) ^ 2 * E_dir / f_bar = (γ * (1 + θ) ^ 2 / f_bar) * E_dir := by ring
    linarith
  have hVf : E_VarFib ≤ (1 / κ_fluct) * E_dir := by linarith [show E_dir / κ_fluct = (1 / κ_fluct) * E_dir by ring]
  linarith

theorem pythagorean_fiber_poisson_transport_lift :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (v_horiz v_vert g : E) (Cov_psi : ℝ),
      ⟪v_horiz, v_vert⟫ = 0 →
      Cov_psi = -⟪v_vert, g⟫ →
      (⟪v_horiz, g⟫ + Cov_psi) ^ 2 ≤ (‖v_horiz‖ ^ 2 + ‖v_vert‖ ^ 2) * ‖g‖ ^ 2) ∧
    (∀ {Var_h E_VarFib Var_bar E_dir E_coarse γ ρ_fib f_bar κ_fluct : ℝ},
      0 < f_bar →
      Var_h = E_VarFib + Var_bar →
      E_VarFib ≤ E_dir / κ_fluct →
      Var_bar ≤ E_coarse / f_bar →
      E_coarse ≤ (γ + ρ_fib) * E_dir →
      Var_h ≤ ((γ + ρ_fib) / f_bar + 1 / κ_fluct) * E_dir) := by
  constructor
  · intro E _ _ v_horiz v_vert g Cov_psi horth hcancel
    have hrew : ⟪v_horiz, g⟫ + Cov_psi = ⟪v_horiz - v_vert, g⟫ := by
      rw [hcancel, inner_sub_left]; ring
    rw [hrew]
    have hcs : ⟪v_horiz - v_vert, g⟫ ^ 2 ≤ (‖v_horiz - v_vert‖ * ‖g‖) ^ 2 := by
      have habs : |⟪v_horiz - v_vert, g⟫| ≤ ‖v_horiz - v_vert‖ * ‖g‖ :=
        abs_real_inner_le_norm (v_horiz - v_vert) g
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    have hpyth : ‖v_horiz - v_vert‖ ^ 2 = ‖v_horiz‖ ^ 2 + ‖v_vert‖ ^ 2 := by
      rw [norm_sub_sq_real, horth]; ring
    rw [mul_pow, hpyth] at hcs
    exact hcs
  · intro Var_h E_VarFib Var_bar E_dir E_coarse γ ρ_fib f_bar κ_fluct hf htot hfib hcoarse hpyth
    have hVb : Var_bar ≤ ((γ + ρ_fib) / f_bar) * E_dir := by
      have h1 := div_le_div_of_nonneg_right hpyth hf.le
      have h2 : (γ + ρ_fib) * E_dir / f_bar = ((γ + ρ_fib) / f_bar) * E_dir := by ring
      linarith
    have hVf : E_VarFib ≤ (1 / κ_fluct) * E_dir := by
      linarith [show E_dir / κ_fluct = (1 / κ_fluct) * E_dir by ring]
    linarith

theorem rg_lift_dimension_factor_4d :
    (∀ D : ℕ, (∑ _e : Fin (2 ^ D), ((1 / 2 : ℝ) ^ 2)) = ((2 : ℝ) ^ D) / 4) ∧
    (∑ _e : Fin (2 ^ 4), ((1 / 2 : ℝ) ^ 2)) = 4 := by
  have hD : ∀ D : ℕ, (∑ _e : Fin (2 ^ D), ((1 / 2 : ℝ) ^ 2)) = ((2 : ℝ) ^ D) / 4 := by
    intro D
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  refine ⟨hD, ?_⟩
  rw [hD 4]; norm_num

end TwoScalePoincare

section InfiniteRGLadder

theorem explicit_inv_sq_rg_ladder_sum_bound {C β₀ Δβ : ℝ}
    (hC : 0 ≤ C) (hβ₀ : 0 < β₀) (hΔβ : 0 < Δβ) (n : ℕ) :
    (∑ k ∈ Finset.range n, C / (β₀ + (k : ℝ) * Δβ) ^ 2) ≤
      C * (1 / β₀ ^ 2 + 1 / (β₀ * Δβ)) := by
  have hunit : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, 1 / (β₀ + (k : ℝ) * Δβ) ^ 2) ≤ 1 / β₀ ^ 2 + 1 / (β₀ * Δβ) := by
    intro m
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ r =>
      have htele : ∀ j : ℕ,
          (∑ k ∈ Finset.range j, 1 / (β₀ + ((k + 1 : ℕ) : ℝ) * Δβ) ^ 2) ≤
            (1 / Δβ) * (1 / β₀ - 1 / (β₀ + (j : ℝ) * Δβ)) := by
        intro j
        induction j with
        | zero => simp
        | succ t ih =>
          rw [Finset.sum_range_succ]
          have hpos_t : 0 < β₀ + (t : ℝ) * Δβ := by positivity
          have hpos_t1 : 0 < β₀ + ((t + 1 : ℕ) : ℝ) * Δβ := by positivity
          have hstep : 1 / (β₀ + ((t + 1 : ℕ) : ℝ) * Δβ) ^ 2 ≤
              (1 / Δβ) * (1 / (β₀ + (t : ℝ) * Δβ) - 1 / (β₀ + ((t + 1 : ℕ) : ℝ) * Δβ)) := by
            have hdiff : (1 / Δβ) * (1 / (β₀ + (t : ℝ) * Δβ) - 1 / (β₀ + ((t + 1 : ℕ) : ℝ) * Δβ)) =
                1 / ((β₀ + (t : ℝ) * Δβ) * (β₀ + ((t + 1 : ℕ) : ℝ) * Δβ)) := by
              push_cast
              field_simp [hΔβ.ne', hpos_t.ne', hpos_t1.ne']
              ring
            rw [hdiff]
            refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hpos_t hpos_t1) ?_
            have hle : β₀ + (t : ℝ) * Δβ ≤ β₀ + ((t + 1 : ℕ) : ℝ) * Δβ := by
              push_cast; linarith
            rw [sq]
            exact mul_le_mul_of_nonneg_right hle hpos_t1.le
          linarith
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have ht := htele r
      have hpos_r : 0 < β₀ + (r : ℝ) * Δβ := by positivity
      have hnonneg_tail : 0 ≤ (1 / Δβ) * (1 / (β₀ + (r : ℝ) * Δβ)) := by positivity
      have hrew : (1 / Δβ) * (1 / β₀) = 1 / (β₀ * Δβ) := by field_simp [hβ₀.ne', hΔβ.ne']
      linarith
  have hfac : (∑ k ∈ Finset.range n, C / (β₀ + (k : ℝ) * Δβ) ^ 2) =
      C * ∑ k ∈ Finset.range n, 1 / (β₀ + (k : ℝ) * Δβ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac]
  exact mul_le_mul_of_nonneg_left (hunit n) hC

private lemma geom_quarter_sum_le (k : ℕ) :
    (∑ j ∈ Finset.range k, ((1 / 4 : ℝ) ^ (j + 1))) ≤ 1 / 3 := by
  have hexact : ∀ m : ℕ, 3 * (∑ j ∈ Finset.range m, ((1 / 4 : ℝ) ^ (j + 1))) = 1 - (1 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h1 := hexact k
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  linarith

theorem infinite_rg_ladder_to_beta_infinity
    {f δ κ : ℕ → ℝ} {κ₀ B₁ a₀ : ℝ}
    (hκ₀ : 0 < κ₀) (ha₀ : 0 < a₀)
    (hf_pos : ∀ k : ℕ, 0 < f k)
    (hδ_nn : ∀ k : ℕ, 0 ≤ δ k)
    (hκ_ge : ∀ k : ℕ, κ₀ ≤ κ k)
    (hrec : ∀ k : ℕ, 1 / f (k + 1) ≤ (4 * (1 + δ k)) / f k + 1 / κ k)
    (hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, δ j) ≤ B₁) :
    ∀ k : ℕ,
      1 / ((4 : ℝ) ^ k * f k) ≤ Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) ∧
      ((1 / 4 : ℝ) ^ k) * (Real.exp (-B₁) / (1 / f 0 + 1 / (3 * κ₀))) ≤ f k ∧
      (Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))) * (a₀ / (2 : ℝ) ^ k) ≤
        Real.sqrt (f k) := by
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, δ j
  let A : ℕ → ℝ := fun k => (1 / ((4 : ℝ) ^ k * f k)) * Real.exp (-(S k))
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k =>
    Finset.sum_nonneg fun j _ => hδ_nn j
  have hA_step : ∀ k : ℕ, A (k + 1) ≤ A k + (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) := by
    intro k
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
    have hdiv := div_le_div_of_nonneg_right (hrec k) h4k_pos.le
    have h1 : (1 / f (k + 1)) / (4 : ℝ) ^ (k + 1) = 1 / ((4 : ℝ) ^ (k + 1) * f (k + 1)) := by
      field_simp [h4k_pos.ne', (hf_pos (k + 1)).ne']
    have h2 : ((4 * (1 + δ k)) / f k + 1 / κ k) / (4 : ℝ) ^ (k + 1) =
        (1 + δ k) * (1 / ((4 : ℝ) ^ k * f k)) + (1 / κ k) * (1 / 4 : ℝ) ^ (k + 1) := by
      rw [one_div_pow, pow_succ']
      field_simp [(show (4 : ℝ) ^ k ≠ 0 by positivity), (hf_pos k).ne',
        (lt_of_lt_of_le hκ₀ (hκ_ge k)).ne']
    rw [h1, h2] at hdiv
    have hκ_inv : 1 / κ k ≤ 1 / κ₀ := div_le_div_of_nonneg_left (by norm_num) hκ₀ (hκ_ge k)
    have hdiv2 : 1 / ((4 : ℝ) ^ (k + 1) * f (k + 1)) ≤
        Real.exp (δ k) * (1 / ((4 : ℝ) ^ k * f k)) + (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) := by
      have hm1 : (1 + δ k) * (1 / ((4 : ℝ) ^ k * f k)) ≤
          Real.exp (δ k) * (1 / ((4 : ℝ) ^ k * f k)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (δ k)]) (by have := hf_pos k; positivity)
      have hm2 : (1 / κ k) * (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hκ_inv (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv2 (Real.exp_pos (-(S (k + 1)))).le
    have hS_succ : S (k + 1) = S k + δ k := Finset.sum_range_succ δ k
    have hexp_cancel : Real.exp (δ k) * (1 / ((4 : ℝ) ^ k * f k)) * Real.exp (-(S (k + 1))) = A k := by
      dsimp only [A]
      rw [hS_succ, mul_right_comm, ← Real.exp_add]
      have : δ k + -(S k + δ k) = -(S k) := by ring
      rw [this, mul_comm]
    have hexp_le1 : Real.exp (-(S (k + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hS_nn (k + 1)])
    have htail : (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) * Real.exp (-(S (k + 1))) ≤
        (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) := by
      calc (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) * Real.exp (-(S (k + 1)))
          ≤ (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = (1 / κ₀) * (1 / 4 : ℝ) ^ (k + 1) := mul_one _
    dsimp only [A] at *
    rw [add_mul] at hmul
    linarith
  have hA_bound : ∀ k : ℕ, A k ≤ 1 / f 0 + 1 / (3 * κ₀) := by
    have hsum_A : ∀ k : ℕ, A k ≤ A 0 + (1 / κ₀) * ∑ j ∈ Finset.range k, ((1 / 4 : ℝ) ^ (j + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hA_step m]
    intro k
    have hA0 : A 0 = 1 / f 0 := by dsimp only [A, S]; simp
    have hg := mul_le_mul_of_nonneg_left (geom_quarter_sum_le k) (show 0 ≤ 1 / κ₀ by positivity)
    have h3 : (1 / κ₀) * (1 / 3 : ℝ) = 1 / (3 * κ₀) := by ring
    linarith [hsum_A k]
  intro k
  have hM_pos : 0 < 1 / f 0 + 1 / (3 * κ₀) := by have := hf_pos 0; positivity
  have hinv_bd : 1 / ((4 : ℝ) ^ k * f k) ≤ Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) := by
    have h1 := mul_le_mul_of_nonneg_right (hA_bound k) (Real.exp_pos (S k)).le
    have hcancel : A k * Real.exp (S k) = 1 / ((4 : ℝ) ^ k * f k) := by
      dsimp only [A]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hcancel] at h1
    have hEB : Real.exp (S k) ≤ Real.exp B₁ := Real.exp_le_exp.mpr (hsum k)
    calc 1 / ((4 : ℝ) ^ k * f k)
        ≤ (1 / f 0 + 1 / (3 * κ₀)) * Real.exp (S k) := h1
      _ ≤ (1 / f 0 + 1 / (3 * κ₀)) * Real.exp B₁ := mul_le_mul_of_nonneg_left hEB hM_pos.le
      _ = Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) := mul_comm _ _
  have hfk_lb : ((1 / 4 : ℝ) ^ k) * (Real.exp (-B₁) / (1 / f 0 + 1 / (3 * κ₀))) ≤ f k := by
    have h4fk_pos : 0 < (4 : ℝ) ^ k * f k := by have := hf_pos k; positivity
    have hprod : 1 ≤ Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) * ((4 : ℝ) ^ k * f k) :=
      (div_le_iff₀ h4fk_pos).mp hinv_bd
    have hden_pos : 0 < Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) * (4 : ℝ) ^ k := by positivity
    have hdiv := (div_le_iff₀ hden_pos).mpr (by linarith : 1 ≤ f k * (Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) * (4 : ℝ) ^ k))
    have hrew : 1 / (Real.exp B₁ * (1 / f 0 + 1 / (3 * κ₀)) * (4 : ℝ) ^ k) =
        ((1 / 4 : ℝ) ^ k) * (Real.exp (-B₁) / (1 / f 0 + 1 / (3 * κ₀))) := by
      rw [Real.exp_neg, one_div_pow]
      field_simp [(Real.exp_pos B₁).ne', hM_pos.ne', (show (4 : ℝ) ^ k ≠ 0 by positivity)]
    linarith
  have hsqrt_lb :
      (Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))) * (a₀ / (2 : ℝ) ^ k) ≤
        Real.sqrt (f k) := by
    have hlhs_nn : 0 ≤ (Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))) *
        (a₀ / (2 : ℝ) ^ k) := by positivity
    have hsq : ((Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))) *
        (a₀ / (2 : ℝ) ^ k)) ^ 2 =
        ((1 / 4 : ℝ) ^ k) * (Real.exp (-B₁) / (1 / f 0 + 1 / (3 * κ₀))) := by
      have hexp2 : Real.exp (-B₁ / 2) ^ 2 = Real.exp (-B₁) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hcancel : (Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))) *
          (a₀ / (2 : ℝ) ^ k) =
          Real.exp (-B₁ / 2) / (Real.sqrt (1 / f 0 + 1 / (3 * κ₀)) * (2 : ℝ) ^ k) := by
        field_simp [ha₀.ne', (Real.sqrt_pos.mpr hM_pos).ne', (show (2 : ℝ) ^ k ≠ 0 by positivity)]
      rw [hcancel, div_pow, mul_pow, hexp2, Real.sq_sqrt hM_pos.le, h2k, one_div_pow]
      field_simp [hM_pos.ne', (show (4 : ℝ) ^ k ≠ 0 by positivity)]
    rw [← Real.sqrt_sq hlhs_nn, hsq]
    exact Real.sqrt_le_sqrt hfk_lb
  exact ⟨hinv_bd, hfk_lb, hsqrt_lb⟩

theorem two_scale_rg_ladder_to_continuum_gap_and_shear
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m f κ : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {C β₀ Δβ κ₀ a₀ : ℝ}
    (hC : 0 ≤ C) (hβ₀ : 0 < β₀) (hΔβ : 0 < Δβ) (hκ₀ : 0 < κ₀) (ha₀ : 0 < a₀)
    (hf_pos : ∀ k : ℕ, 0 < f k)
    (hκ_ge : ∀ k : ℕ, κ₀ ≤ κ k)
    (hrec : ∀ k : ℕ,
      1 / f (k + 1) ≤ (4 * (1 + C / (β₀ + (k : ℝ) * Δβ) ^ 2)) / f k + 1 / κ k)
    (hTune : ∀ k : ℕ, a k ≤ a₀ / (2 : ℝ) ^ k)
    (hMass : ∀ k : ℕ, Real.sqrt (f k) ≤ m k) :
    let B₁ := C * (1 / β₀ ^ 2 + 1 / (β₀ * Δβ))
    let Δ := Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))
    0 < Δ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  intro B₁ Δ
  have hM_pos : 0 < 1 / f 0 + 1 / (3 * κ₀) := by have := hf_pos 0; positivity
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hinf := infinite_rg_ladder_to_beta_infinity (δ := fun k => C / (β₀ + (k : ℝ) * Δβ) ^ 2)
    hκ₀ ha₀ hf_pos (fun k => by positivity) hκ_ge hrec
    (fun k => explicit_inv_sq_rg_ladder_sum_bound hC hβ₀ hΔβ k)
  have hfreq : ∃ᶠ k in atTop, Δ * a k ≤ m k := by
    refine Frequently.of_forall fun k => ?_
    have hk := (hinf k).2.2
    calc Δ * a k
        ≤ Δ * (a₀ / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      _ ≤ Real.sqrt (f k) := hk
      _ ≤ m k := hMass k
  have hContGap : HasContinuousGap (osContSemigroup S) (osContVac S) Δ :=
    Survival.of_frequent hScale hTransfer hΔ_pos hfreq
  refine ⟨hΔ_pos, hContGap, fun S₀ hr hl => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hContGap S₀ hr hl
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

theorem abelian_zero_rg_drift_collapses_gap {f : ℕ → ℝ} {f₀ : ℝ}
    (hf : ∀ k : ℕ, f k = f₀ / (4 : ℝ) ^ k) :
    Tendsto f atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => ((1 / 4 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun k : ℕ => f₀ * ((1 / 4 : ℝ) ^ k)) atTop (𝓝 (f₀ * 0)) :=
    hpow.const_mul f₀
  rw [mul_zero] at hmul
  refine hmul.congr fun k => ?_
  rw [hf k, one_div_pow]
  ring

end InfiniteRGLadder

end YMMassGap.Compensation
