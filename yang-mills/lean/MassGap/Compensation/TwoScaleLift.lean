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

end TwoScalePoincare

section InfiniteRGLadder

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

end InfiniteRGLadder

end YMMassGap.Compensation
