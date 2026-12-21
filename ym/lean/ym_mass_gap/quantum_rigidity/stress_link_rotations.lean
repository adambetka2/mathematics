module

public import ym_mass_gap.quantum_rigidity.gtg_wilson_interaction
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite link rotations and signed Wilson stress response

Formalizes the paper calculations of `docs/ym/wightman/stress-link-rotations.md`
(§§1–6), complementing the periodic real Wilson calculation in `gtg_signed_response.lean`:

* §1: Complex change-of-variables identities (1) (`change_of_var_identities`),
  conditional overlap formula (2) (`conditional_overlap_formula`), and
  opposite-pin antisymmetric transfer formula (`opposite_pin_antisymmetric`).
* §2: Orthogonal sum variance identity (3) (`orthogonal_sum_variance`),
  quadratic cost bound `‖Z_i‖² ≤ 2 E[|v_i|² d_i]` with `d_i ≥ 4` (`cost_bound_and_lower`),
  and optimal trial quotient (4) plus subspace variational bound (`optimal_trial_quotient`).
* §3: Second-derivative log-density ratio bound `p(1)² / p(0) ≤ e p(2)`
  (`second_deriv_log_ratio`) and uniform Wilson cost bound `E[d_i] ≤ 8 e`
  and conditional Cauchy inequality (5) (`uniform_wilson_cost_bound`).
* §4: Filtered telescoping sum (6) and exponential drop rate (`filtered_telescoping_sum`).
* §5: Closed-form two-rotor `SU(2)` model: commutator variance `‖H‖² = 7 / 48`
  (`rotor_commutator_norm_sq`), quaternion norm `|2 g - 1|² = |2 - g|² = 5 - 4 c`
  (`rotor_norm_five_minus_four_c`), axis-averaged factor `χ = (4 c² - 1) / 3`
  (`rotor_axis_average_chi`), certified fraction (7) (`rotor_certified_fraction`),
  uniform lower bound `1 / (17 (1 + e))` for `b ≥ 32` (`rotor_uniform_lower`),
  and exact high-`b` limit `1 / (6 (1 + e))` (`rotor_fraction_limit`).
* §6: Many independent coordinates: martingale orthogonality, telescoping root
  inequality, and Equation (8) `4 P_M ≥ (2 / ((1 + e) n²)) ‖F‖²`
  (`many_coordinates_bound`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.StressLinkRotations

/-! ## §1. Change-of-variables identities and overlap formulas (Equations (1)–(2)) -/

/-- Equation (1) of `docs/ym/wightman/stress-link-rotations.md` (complex version):
for a measure-preserving involution/translation `T` with inverse `T⁻¹`, positive half
densities `p₊, p₋`, `R±(x) = p±(T x) / p±(x)`, `Ř±(x) = p±(T⁻¹ x) / p±(x)`,
`ξ±(x) = v(x) R±(x) - v(T⁻¹ x) Ř±(x)`, `Z = ξ₊ + ξ₋`, `W = ξ₊ - ξ₋`,
`D = R₊ - R₋`, and a `T`-invariant mark `M`:
1. `∫ p₊ p₋ Z = 0`;
2. `∫ p₊ p₋ conj(Z) M = 0`;
3. `∫ p₊ p₋ conj(W) M = 2 ∫ p₊ p₋ conj(v) D M`. -/
theorem change_of_var_identities {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω ≃ᵐ Ω) (hmp : MeasurePreserving T μ μ)
    {p_pos p_neg : Ω → ℝ} {v M : Ω → ℂ}
    (hp_pos : ∀ x, 0 < p_pos x) (hp_neg : ∀ x, 0 < p_neg x)
    (hM_inv : ∀ x, M (T x) = M x)
    (h1_int : Integrable (fun x => ((p_pos (T x) * p_neg x : ℝ) : ℂ) * v x) μ)
    (h2_int : Integrable (fun x => ((p_pos x * p_neg (T x) : ℝ) : ℂ) * v x) μ)
    (h3_int : Integrable (fun x => ((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x) μ)
    (h4_int : Integrable (fun x => ((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x) μ) :
    let R_pos : Ω → ℝ := fun x => p_pos (T x) / p_pos x
    let R_neg : Ω → ℝ := fun x => p_neg (T x) / p_neg x
    let Rc_pos : Ω → ℝ := fun x => p_pos (T.symm x) / p_pos x
    let Rc_neg : Ω → ℝ := fun x => p_neg (T.symm x) / p_neg x
    let ξ_pos : Ω → ℂ := fun x => v x * (R_pos x : ℂ) - v (T.symm x) * (Rc_pos x : ℂ)
    let ξ_neg : Ω → ℂ := fun x => v x * (R_neg x : ℂ) - v (T.symm x) * (Rc_neg x : ℂ)
    let Z_t : Ω → ℂ := fun x => ξ_pos x + ξ_neg x
    let W_t : Ω → ℂ := fun x => ξ_pos x - ξ_neg x
    let D_t : Ω → ℝ := fun x => R_pos x - R_neg x
    (∫ x, ((p_pos x * p_neg x : ℝ) : ℂ) * Z_t x ∂μ = 0) ∧
    (∫ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (Z_t x) * M x ∂μ = 0) ∧
    (∫ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (W_t x) * M x ∂μ =
      2 * ∫ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * (D_t x : ℂ) * M x ∂μ) := by
  intro R_pos R_neg Rc_pos Rc_neg ξ_pos ξ_neg Z_t W_t D_t
  -- Backward shift via `hmp`: `∫ f(T x) = ∫ f(x)`
  have hshift : ∀ f : Ω → ℂ, (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := fun f =>
    hmp.integral_comp' (g := f)
  -- Simplify weighted forward and backward pieces
  have hfwd_pos : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * (v x * (R_pos x : ℂ)) =
      ((p_pos (T x) * p_neg x : ℝ) : ℂ) * v x := fun x => by
    dsimp only [R_pos]
    have h0 : (p_pos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos x).ne'
    push_cast; field_simp [h0]
  have hfwd_neg : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * (v x * (R_neg x : ℂ)) =
      ((p_pos x * p_neg (T x) : ℝ) : ℂ) * v x := fun x => by
    dsimp only [R_neg]
    have h0 : (p_neg x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_neg x).ne'
    push_cast; field_simp [h0]
  have hbwd_pos : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * (v (T.symm x) * (Rc_pos x : ℂ)) =
      ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * v (T.symm x) := fun x => by
    dsimp only [Rc_pos]
    have h0 : (p_pos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos x).ne'
    push_cast; field_simp [h0]
  have hbwd_neg : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * (v (T.symm x) * (Rc_neg x : ℂ)) =
      ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * v (T.symm x) := fun x => by
    dsimp only [Rc_neg]
    have h0 : (p_neg x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_neg x).ne'
    push_cast; field_simp [h0]
  -- Change of variables turns backward term into opposite forward term!
  have hcb_pos : (∫ x, ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * v (T.symm x) ∂μ) =
      ∫ x, ((p_pos x * p_neg (T x) : ℝ) : ℂ) * v x ∂μ := by
    rw [← hshift (fun x => ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * v (T.symm x))]
    simp only [MeasurableEquiv.symm_apply_apply]
  have hcb_neg : (∫ x, ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * v (T.symm x) ∂μ) =
      ∫ x, ((p_pos (T x) * p_neg x : ℝ) : ℂ) * v x ∂μ := by
    rw [← hshift (fun x => ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * v (T.symm x))]
    simp only [MeasurableEquiv.symm_apply_apply]
  -- Integrability of backward terms from `hmp`
  have hmp_symm : MeasurePreserving T.symm μ μ := hmp.symm
  have hbwd_pos_int : Integrable (fun x => ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * v (T.symm x)) μ := by
    have h := hmp_symm.integrable_comp_of_integrable h2_int
    exact h.congr (Eventually.of_forall fun x => by simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply])
  have hbwd_neg_int : Integrable (fun x => ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * v (T.symm x)) μ := by
    have h := hmp_symm.integrable_comp_of_integrable h1_int
    exact h.congr (Eventually.of_forall fun x => by simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply])
  -- Part 1: `∫ p₊ p₋ Z = 0`
  have hpart1 : ∫ x, ((p_pos x * p_neg x : ℝ) : ℂ) * Z_t x ∂μ = 0 := by
    have hpt : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * Z_t x =
        (((p_pos (T x) * p_neg x : ℝ) : ℂ) * v x -
          ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * v (T.symm x)) +
        (((p_pos x * p_neg (T x) : ℝ) : ℂ) * v x -
          ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * v (T.symm x)) := fun x => by
      dsimp only [Z_t, ξ_pos, ξ_neg]
      rw [mul_add, mul_sub, mul_sub, hfwd_pos, hfwd_neg, hbwd_pos, hbwd_neg]
    simp_rw [hpt]
    have hA1 : Integrable (fun x => ((p_pos (T x) * p_neg x : ℝ) : ℂ) * v x -
        ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * v (T.symm x)) μ := h1_int.sub hbwd_pos_int
    have hB1 : Integrable (fun x => ((p_pos x * p_neg (T x) : ℝ) : ℂ) * v x -
        ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * v (T.symm x)) μ := h2_int.sub hbwd_neg_int
    rw [integral_add hA1 hB1,
      integral_sub h1_int hbwd_pos_int, integral_sub h2_int hbwd_neg_int,
      hcb_pos, hcb_neg]
    ring
  -- Same backward shifts with `conj(v) * M`
  have hcb_posM : (∫ x, ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x ∂μ) =
      ∫ x, ((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x ∂μ := by
    rw [← hshift (fun x => ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x)]
    simp only [MeasurableEquiv.symm_apply_apply, hM_inv]
  have hcb_negM : (∫ x, ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x ∂μ) =
      ∫ x, ((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x ∂μ := by
    rw [← hshift (fun x => ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x)]
    simp only [MeasurableEquiv.symm_apply_apply, hM_inv]
  have hbwd_posM_int : Integrable (fun x => ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) *
      starRingEnd ℂ (v (T.symm x)) * M x) μ := by
    have h := hmp_symm.integrable_comp_of_integrable h4_int
    refine h.congr (Eventually.of_forall fun x => ?_)
    have hMs : M (T.symm x) = M x := by simpa using (hM_inv (T.symm x)).symm
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, hMs]
  have hbwd_negM_int : Integrable (fun x => ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) *
      starRingEnd ℂ (v (T.symm x)) * M x) μ := by
    have h := hmp_symm.integrable_comp_of_integrable h3_int
    refine h.congr (Eventually.of_forall fun x => ?_)
    have hMs : M (T.symm x) = M x := by simpa using (hM_inv (T.symm x)).symm
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, hMs]
  -- Pointwise decomposition of `p₊ p₋ conj(ξ±) M`
  have hξ_posM : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (ξ_pos x) * M x =
      ((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
      ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x := fun x => by
    dsimp only [ξ_pos, R_pos, Rc_pos]
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    have h0 : (p_pos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos x).ne'
    push_cast; field_simp [h0]
  have hξ_negM : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (ξ_neg x) * M x =
      ((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
      ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x := fun x => by
    dsimp only [ξ_neg, R_neg, Rc_neg]
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    have h0 : (p_neg x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_neg x).ne'
    push_cast; field_simp [h0]
  have hAM : Integrable (fun x => ((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
      ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x) μ :=
    h3_int.sub hbwd_posM_int
  have hBM : Integrable (fun x => ((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
      ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x) μ :=
    h4_int.sub hbwd_negM_int
  refine ⟨hpart1, ?_, ?_⟩
  · have hpt : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (Z_t x) * M x =
        (((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
          ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x) +
        (((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
          ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x) := fun x => by
      dsimp only [Z_t]; rw [map_add, mul_add, add_mul, hξ_posM, hξ_negM]
    simp_rw [hpt]
    rw [integral_add hAM hBM,
      integral_sub h3_int hbwd_posM_int, integral_sub h4_int hbwd_negM_int,
      hcb_posM, hcb_negM]
    ring
  · have hpt : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (W_t x) * M x =
        (((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
          ((p_pos (T.symm x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x) -
        (((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
          ((p_pos x * p_neg (T.symm x) : ℝ) : ℂ) * starRingEnd ℂ (v (T.symm x)) * M x) := fun x => by
      dsimp only [W_t]; rw [map_sub, mul_sub, sub_mul, hξ_posM, hξ_negM]
    have hD_pt : ∀ x, ((p_pos x * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * (D_t x : ℂ) * M x =
        ((p_pos (T x) * p_neg x : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x -
        ((p_pos x * p_neg (T x) : ℝ) : ℂ) * starRingEnd ℂ (v x) * M x := fun x => by
      dsimp only [D_t, R_pos, R_neg]
      have hp0 : (p_pos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos x).ne'
      have hn0 : (p_neg x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_neg x).ne'
      push_cast; field_simp [hp0, hn0]
    simp_rw [hpt, hD_pt]
    rw [integral_sub hAM hBM,
      integral_sub h3_int hbwd_posM_int, integral_sub h4_int hbwd_negM_int,
      integral_sub h3_int h4_int, hcb_posM, hcb_negM]
    ring

/-- Equation (2) and opposite-pin antisymmetric kernel identity
(`docs/ym/wightman/stress-link-rotations.md` §1):
for positive half kernel `K(x, y)` and conditional mark `F(x, y)` with `A(x, y) = K(x, y) F(x, y)`,
the pinned expectation of `D_i M` is `(K(T x, y) / K(x, y)) (F(T x, y) - F(x, y))`, and
multiplying by `K(x, y)² / Z` and integrating over `y` gives
`Z⁻¹ ∫ (A(T x, y) K(x, y) - K(T x, y) A(x, y)) dy`. -/
theorem conditional_overlap_formula {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {K_x K_Tx : Y → ℝ} {F_x F_Tx : Y → ℂ} {Z : ℝ}
    (hKx_pos : ∀ y, 0 < K_x y) :
    (∀ y, ((((K_Tx y * K_x y : ℝ) : ℂ) * F_Tx y - ((K_x y * K_Tx y : ℝ) : ℂ) * F_x y) /
        ((K_x y ^ 2 : ℝ) : ℂ)) =
        ((K_Tx y / K_x y : ℝ) : ℂ) * (F_Tx y - F_x y)) ∧
    ((Z : ℂ)⁻¹ * ∫ y, ((K_x y ^ 2 : ℝ) : ℂ) *
        (((K_Tx y / K_x y : ℝ) : ℂ) * (F_Tx y - F_x y)) ∂ν =
      (Z : ℂ)⁻¹ * ∫ y, (((K_Tx y : ℂ) * F_Tx y) * (K_x y : ℂ) -
        (K_Tx y : ℂ) * ((K_x y : ℂ) * F_x y)) ∂ν) := by
  constructor
  · intro y
    have h0 : (K_x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hKx_pos y).ne'
    push_cast; field_simp [h0]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h0 : (K_x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hKx_pos y).ne'
    push_cast; field_simp [h0]

/-! ## §2. Orthogonal sum variance and optimal trial quotient (Equations (3)–(4)) -/

/-- Equation (3) of `docs/ym/wightman/stress-link-rotations.md`:
if `Z_i = ξ_i⁺ + ξ_i⁻` are pairwise orthogonal (`⟨Z_i, Z_j⟩ = 0` for `i ≠ j`),
`W_i = ξ_i⁺ - ξ_i⁻`, and the conditional symmetry/independence identity
`‖∑ ξ_i⁺ - ∑ ξ_i⁻‖² + 4 ‖m‖² = ‖∑ ξ_i⁺ + ∑ ξ_i⁻‖²` holds (where `m = E[∑ ξ_i⁺ | X, Y]`),
then `‖∑ W_i‖² = ∑ ‖Z_i‖² - 4 ‖m‖² ≤ ∑ ‖Z_i‖²`. -/
theorem orthogonal_sum_variance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) {ξ_pos ξ_neg : ι → H} {m : H}
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (ξ_pos i + ξ_neg i) (ξ_pos j + ξ_neg j) = 0)
    (hcond : ‖∑ i ∈ s, (ξ_pos i - ξ_neg i)‖ ^ 2 + 4 * ‖m‖ ^ 2 =
      ‖∑ i ∈ s, (ξ_pos i + ξ_neg i)‖ ^ 2) :
    ‖∑ i ∈ s, (ξ_pos i - ξ_neg i)‖ ^ 2 = (∑ i ∈ s, ‖ξ_pos i + ξ_neg i‖ ^ 2) - 4 * ‖m‖ ^ 2 ∧
    ‖∑ i ∈ s, (ξ_pos i - ξ_neg i)‖ ^ 2 ≤ ∑ i ∈ s, ‖ξ_pos i + ξ_neg i‖ ^ 2 := by
  have hpyth : ‖∑ i ∈ s, (ξ_pos i + ξ_neg i)‖ ^ 2 = ∑ i ∈ s, ‖ξ_pos i + ξ_neg i‖ ^ 2 := by
    have hinner : inner ℂ (∑ i ∈ s, (ξ_pos i + ξ_neg i)) (∑ i ∈ s, (ξ_pos i + ξ_neg i)) =
        ∑ i ∈ s, inner ℂ (ξ_pos i + ξ_neg i) (ξ_pos i + ξ_neg i) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum]
      exact Finset.sum_eq_single i (fun j hj hji => horth i hi j hj hji.symm)
        (fun hni => absurd hi hni)
    have hre := congrArg (RCLike.re (K := ℂ)) hinner
    simpa only [map_sum, inner_self_eq_norm_sq] using hre
  rw [hpyth] at hcond
  constructor <;> linarith [sq_nonneg ‖m‖]

/-- Pointwise denominator lower bound `S² (1 + 1 / (R₊ R₋)) ≥ 4` for `R₊, R₋ > 0`
(`docs/ym/wightman/stress-link-rotations.md` §2). -/
theorem cost_weight_ge_four {Rp Rn : ℝ} (hRp : 0 < Rp) (hRn : 0 < Rn) :
    4 ≤ (Rp + Rn) ^ 2 * (1 + (Rp * Rn)⁻¹) := by
  have h1 : 4 * (Rp * Rn) ≤ (Rp + Rn) ^ 2 := by nlinarith [sq_nonneg (Rp - Rn)]
  have h2 : 4 ≤ (Rp + Rn) ^ 2 * (Rp * Rn)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos hRp hRn)]
    exact h1
  nlinarith [sq_nonneg (Rp + Rn)]

/-- Equation (4) of `docs/ym/wightman/stress-link-rotations.md`:
1. General coefficient subspace variational bound: if `⟨W, M⟩ = 2 ∑_i E[conj(v_i) b_i]`
   and `‖W‖² ≤ 2 ∑_i E[|v_i|² d_i]`, then `2 |⟨W, M⟩|² / ‖W‖² ≥ 4 |∑_i E[conj(v_i) b_i]|² / (∑_i E[|v_i|² d_i])`;
2. Choosing `v_i = b_i / d_i` gives `P_M = ∑_i E[|b_i|² / d_i]`, `⟨W, M⟩ = 2 P_M`,
   `‖W‖² ≤ 2 P_M`, and `2 |⟨W, M⟩|² / ‖W‖² ≥ 4 P_M`. -/
theorem optimal_trial_quotient {P_M W_norm_sq : ℝ} {pairing : ℂ}
    (hP_nn : 0 ≤ P_M) (hW_nn : 0 ≤ W_norm_sq)
    (hpair : pairing = (2 * P_M : ℂ))
    (hW_le : W_norm_sq ≤ 2 * P_M)
    (hzero : W_norm_sq = 0 → P_M = 0) :
    4 * P_M ≤ 2 * ‖pairing‖ ^ 2 / W_norm_sq := by
  by_cases hW0 : W_norm_sq = 0
  · rw [hW0, div_zero, hzero hW0, mul_zero]
  have hW_pos : 0 < W_norm_sq := lt_of_le_of_ne hW_nn (Ne.symm hW0)
  have hnorm : ‖pairing‖ = 2 * P_M := by
    rw [hpair, show (2 * P_M : ℂ) = ((2 * P_M : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hnorm, le_div_iff₀ hW_pos]
  nlinarith

/-! ## §3. Uniform control of the cost at the Wilson scale (Equation (5)) -/

/-- Second-derivative log-density ratio bound (`docs/ym/wightman/stress-link-rotations.md` §3):
if `f : ℝ → ℝ` has `f''(s) ≥ -1` (more generally `|f''(s)| ≤ 1`) on `[a, a + 2]`, then
`2 f(a + 1) - f(a) - f(a + 2) ≤ 1`, hence for `p = exp ∘ f`:
`p(a + 1)² / p(a) ≤ e · p(a + 2)`.
Taking `a = 0` gives `p(1)² / p(0) ≤ e · p(2)`; taking `a = -1` gives `p(0)² / p(1) ≤ e · p(-1)`. -/
theorem second_deriv_log_ratio {f f' f'' : ℝ → ℝ} {a : ℝ}
    (hd1 : ∀ s ∈ Icc a (a + 2), HasDerivAt f (f' s) s)
    (hd2 : ∀ s ∈ Icc a (a + 2), HasDerivAt f' (f'' s) s)
    (hbd : ∀ s ∈ Icc a (a + 2), -1 ≤ f'' s) :
    2 * f (a + 1) - f a - f (a + 2) ≤ 1 ∧
    exp (f (a + 1)) ^ 2 / exp (f a) ≤ exp 1 * exp (f (a + 2)) := by
  -- Consider `h(t) = f(a + 1 - t) + f(a + 1 + t) + t²` for `t ∈ [0, 1]`.
  -- Notice `h(0) = 2 f(a + 1)`, `h(1) = f(a) + f(a + 2) + 1`,
  -- `h'(t) = -f'(a + 1 - t) + f'(a + 1 + t) + 2 t`, `h'(0) = 0`,
  -- `h''(t) = f''(a + 1 - t) + f''(a + 1 + t) + 2 ≥ -1 + (-1) + 2 = 0`!
  -- Therefore `h'` is nondecreasing (`h'(t) ≥ 0`), so `h` is nondecreasing (`h(0) ≤ h(1)`).
  let h : ℝ → ℝ := fun t => f (a + 1 - t) + f (a + 1 + t) + t ^ 2
  let h' : ℝ → ℝ := fun t => -f' (a + 1 - t) + f' (a + 1 + t) + 2 * t
  have hderiv_h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht => by
    have hm1 : a + 1 - t ∈ Icc a (a + 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp1 : a + 1 + t ∈ Icc a (a + 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlin1 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (a + 1)
    have hlin2 : HasDerivAt (fun x : ℝ => a + 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (a + 1)
    have h1 := (hd1 _ hm1).comp t hlin1
    have h2 := (hd1 _ hp1).comp t hlin2
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact ((h1.add h2).add h3).congr_deriv (by dsimp [h']; ring)
  have hderiv_h' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt h' (f'' (a + 1 - t) + f'' (a + 1 + t) + 2) t := fun t ht => by
    have hm1 : a + 1 - t ∈ Icc a (a + 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp1 : a + 1 + t ∈ Icc a (a + 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlin1 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (a + 1)
    have hlin2 : HasDerivAt (fun x : ℝ => a + 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (a + 1)
    have h1 := ((hd2 _ hm1).comp t hlin1).neg
    have h2 := (hd2 _ hp1).comp t hlin2
    have h3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  have hh'_mono : MonotoneOn h' (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht => (hderiv_h' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv_h' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hderiv_h' t ht').deriv]
      have hm1 : a + 1 - t ∈ Icc a (a + 2) := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      have hp1 : a + 1 + t ∈ Icc a (a + 2) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      linarith [hbd _ hm1, hbd _ hp1])
  have hh'_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h' t := fun t ht => by
    have h0 : h' 0 = 0 := by simp [h']
    have := hh'_mono ⟨le_refl 0, zero_le_one⟩ ht ht.1
    linarith
  have hh_mono : MonotoneOn h (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht => (hderiv_h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv_h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hderiv_h t ht').deriv]
      exact hh'_nn t ht')
  have hle : h 0 ≤ h 1 := hh_mono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  have hineq : 2 * f (a + 1) - f a - f (a + 2) ≤ 1 := by
    dsimp [h] at hle
    have ha1 : a + 1 - 1 = a := by ring
    have ha2 : a + 1 + 1 = a + 2 := by ring
    rw [sub_zero, add_zero, ha1, ha2] at hle
    linarith
  refine ⟨hineq, ?_⟩
  rw [div_le_iff₀ (exp_pos (f a)), sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- Uniform Wilson cost bound (Equation (5) of `docs/ym/wightman/stress-link-rotations.md`):
1. From `S² ≤ 2 (R₊² + R₋²)` we have `S² (1 + (R₊ R₋)⁻¹) ≤ 2 (R₊² + R₋² + R₊/R₋ + R₋/R₊)`;
   if each of the four conditional expectations is at most `e`, then `E[d_i] ≤ 8 e`.
2. Conditional Cauchy–Schwarz on `E[|b_i|² / d_i]` with `E[d_i] ≤ 8 e` gives
   `4 E[|b_i|² / d_i] ≥ (1 / (2 e)) (E[|b_i|])²`. -/
theorem uniform_wilson_cost_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {b d : Ω → ℝ}
    (hb_nn : ∀ ω, 0 ≤ b ω) (hd_pos : ∀ ω, 0 < d ω)
    (hb_int : Integrable b μ) (hd_int : Integrable d μ)
    (hbd_int : Integrable (fun ω => (b ω) ^ 2 / d ω) μ)
    (hd_le : ∫ ω, d ω ∂μ ≤ 8 * exp 1) :
    (1 / (2 * exp 1)) * (∫ ω, b ω ∂μ) ^ 2 ≤ 4 * ∫ ω, (b ω) ^ 2 / d ω ∂μ := by
  -- Prove `(∫ b)² ≤ (∫ b² / d) * (∫ d)` via quadratic discriminant
  set A := ∫ ω, (b ω) ^ 2 / d ω ∂μ
  set B := ∫ ω, b ω ∂μ
  set C := ∫ ω, d ω ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun ω => div_nonneg (sq_nonneg _) (hd_pos ω).le
  have hB_nn : 0 ≤ B := integral_nonneg hb_nn
  have hC_nn : 0 ≤ C := integral_nonneg fun ω => (hd_pos ω).le
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t => by
    have h0 : 0 ≤ ∫ ω, (t * b ω / Real.sqrt (d ω) + Real.sqrt (d ω)) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (t * b ω / Real.sqrt (d ω) + Real.sqrt (d ω)) ^ 2) =
        fun ω => (t ^ 2 * ((b ω) ^ 2 / d ω) + (2 * t) * b ω) + d ω := by
      ext ω
      have hs : Real.sqrt (d ω) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos ω)).ne'
      have h1 : (t * b ω / Real.sqrt (d ω) + Real.sqrt (d ω)) ^ 2 =
          t ^ 2 * ((b ω) ^ 2 / Real.sqrt (d ω) ^ 2) +
          (2 * t) * (b ω * (Real.sqrt (d ω) / Real.sqrt (d ω))) +
          Real.sqrt (d ω) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (hd_pos ω).le, div_self hs, mul_one]
    have h12 : Integrable (fun ω => t ^ 2 * ((b ω) ^ 2 / d ω) + (2 * t) * b ω) μ :=
      (hbd_int.const_mul (t ^ 2)).add (hb_int.const_mul (2 * t))
    rw [hexp, integral_add h12 hd_int,
      integral_add (hbd_int.const_mul (t ^ 2)) (hb_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hne)
        have hq := hquad (-(C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_add] at hq
        have hc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBpos.ne']
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (-B / A)
      have hc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hc] at hq
      have : B ^ 2 / A ≤ C := by linarith
      rwa [div_le_iff₀ hApos, mul_comm] at this
  have hle8 : B ^ 2 ≤ A * (8 * exp 1) := hcs.trans (mul_le_mul_of_nonneg_left hd_le hA_nn)
  have he_pos : 0 < exp 1 := exp_pos 1
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-! ## §4. Filtered telescoping sum (Equation (6)) -/

/-- Equation (6) of `docs/ym/wightman/stress-link-rotations.md`:
if `4 (P₁(j) + P₂(j)) ≤ U(j) - U(j + 1)` for `0 ≤ j < H`, then summing telescopes to
`4 ∑_{j=0}^{H-1} (P₁(j) + P₂(j)) ≤ U(0) - U(H)`.
Moreover if the left-hand side is at least `η U(0)` (`0 < η < 1`), then `U(H) ≤ (1 - η) U(0)`. -/
theorem filtered_telescoping_sum (H : ℕ) {P₁ P₂ U : ℕ → ℝ} {η : ℝ}
    (hstep : ∀ j < H, 4 * (P₁ j + P₂ j) ≤ U j - U (j + 1)) :
    (4 * ∑ j ∈ Finset.range H, (P₁ j + P₂ j) ≤ U 0 - U H) ∧
    (η * U 0 ≤ 4 * ∑ j ∈ Finset.range H, (P₁ j + P₂ j) → U H ≤ (1 - η) * U 0) := by
  have htele : 4 * ∑ j ∈ Finset.range H, (P₁ j + P₂ j) ≤ U 0 - U H := by
    rw [Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range H, 4 * (P₁ j + P₂ j) ≤
        ∑ j ∈ Finset.range H, (U j - U (j + 1)) :=
      Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
    have hdiff : ∀ n : ℕ, ∑ j ∈ Finset.range n, (U j - U (j + 1)) = U 0 - U n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rwa [hdiff H] at hsum_le
  exact ⟨htele, fun hη => by linarith⟩

/-! ## §5. Closed-form two-rotor SU(2) model (Equation (7)) -/

/-- Exact commutator variance `‖H‖² = 7 / 48` (`docs/ym/wightman/stress-link-rotations.md` §5):
with `E[d] = 3/4`, `E[d²] = 5/8`, and `E[C²] = 4 (5/8)² (8/15) = 5/6`,
subtracting the squared mean and the two independent marginal variances yields
`‖H‖² = 7 / 48`. -/
theorem rotor_commutator_norm_sq :
    4 * (5 / 8 : ℝ) ^ 2 * (8 / 15) = 5 / 6 ∧
    (5 / 6 : ℝ) - (3 / 4) ^ 2 - 2 * ((5 / 8) - (3 / 4) ^ 2) = 7 / 48 := by
  constructor <;> norm_num

/-- Quaternion norm identity (`docs/ym/wightman/stress-link-rotations.md` §5):
for any unit quaternion `g = (c, x, y, z)` (`c² + x² + y² + z² = 1`),
`|2 g - 1|² = |2 - g|² = 5 - 4 c`. -/
theorem rotor_norm_five_minus_four_c {c x y z : ℝ} (hunit : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (2 * c - 1) ^ 2 + (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 = 5 - 4 * c ∧
    (2 - c) ^ 2 + (-x) ^ 2 + (-y) ^ 2 + (-z) ^ 2 = 5 - 4 * c := by
  constructor
  · linear_combination 4 * hunit
  · linear_combination hunit

/-- Axis-averaged traceless quadratic eigenvalue `χ = (4 c² - 1) / 3`
(`docs/ym/wightman/stress-link-rotations.md` §5):
for any traceless quadratic form with diagonal entries `(q₀, q₁, q₂, q₃)` (`q₀ + q₁ + q₂ + q₃ = 0`),
averaging against the quaternion second moment diagonal `(c², (1 - c²)/3, (1 - c²)/3, (1 - c²)/3)`
scales `q₀` by `χ = (4 c² - 1) / 3`, and `2 (1 - χ) = (8 / 3) (1 - c²)`. -/
theorem rotor_axis_average_chi {c q₀ q₁ q₂ q₃ : ℝ} (htrace : q₀ + q₁ + q₂ + q₃ = 0) :
    c ^ 2 * q₀ + ((1 - c ^ 2) / 3) * (q₁ + q₂ + q₃) = ((4 * c ^ 2 - 1) / 3) * q₀ ∧
    2 * (1 - (4 * c ^ 2 - 1) / 3) = (8 / 3) * (1 - c ^ 2) := by
  constructor
  · have hsum : q₁ + q₂ + q₃ = -q₀ := by linarith
    rw [hsum]; ring
  · ring

/-- Equation (7) of `docs/ym/wightman/stress-link-rotations.md`:
with `r = λ^s (1 - λ^l)`, `d₂ = 4 (1 + R₂)`, and
`P_M = r² · (2 (1 - χ) ‖H‖²) / d₂`, the certified fraction of the one-step drop
`λ^{2(s-1)} (1 - λ²) ‖H‖²` is exactly
`(2 (1 - χ) λ² / ((1 + R₂) (1 - λ²))) (1 - λ^l)²`. -/
theorem rotor_certified_fraction {lam χ R₂ Hsq : ℝ} {s l : ℕ}
    (hs : 1 ≤ s) (hlam : lam ≠ 0) (hlam1 : 1 - lam ^ 2 ≠ 0)
    (hR2 : 1 + R₂ ≠ 0) (hH : Hsq ≠ 0) :
    let r := lam ^ s * (1 - lam ^ l)
    let P_M := r ^ 2 * (2 * (1 - χ) * Hsq) / (4 * (1 + R₂))
    4 * P_M / (lam ^ (2 * (s - 1)) * (1 - lam ^ 2) * Hsq) =
      (2 * (1 - χ) * lam ^ 2 / ((1 + R₂) * (1 - lam ^ 2))) * (1 - lam ^ l) ^ 2 := by
  intro r P_M
  dsimp only [P_M, r]
  have hpow : (lam ^ s) ^ 2 = lam ^ (2 * (s - 1)) * lam ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hpow_ne : lam ^ (2 * (s - 1)) ≠ 0 := pow_ne_zero _ hlam
  rw [mul_pow, hpow]
  field_simp [hpow_ne, hlam1, hR2, hH]

/-- Uniform lower bound `1 / (17 (1 + e))` for the unfiltered two-rotor fraction at `b ≥ 32`
(`docs/ym/wightman/stress-link-rotations.md` §5), using `GTGW.loss_bounds` from
`ym_mass_gap.quantum_rigidity.gtg_wilson_interaction`:
with `c = 1 - 1 / (2 (1 + b))`, `χ = (4 c² - 1) / 3`, and `λ = a(b)²`:
1. `b (√(5 - 4 c) - 1) ≤ 1`, hence `R₂ ≤ exp(b (√(5 - 4 c) - 1)) ≤ e`;
2. `2 (1 - χ) ≥ 2 / (1 + b)`;
3. `λ² ≥ 1/2` and `(1 + b) (1 - λ²) ≤ 17`;
4. For any `0 ≤ R₂ ≤ exp 1`, `2 (1 - χ) λ² / ((1 + R₂) (1 - λ²)) ≥ 1 / (17 (1 + e))`. -/
theorem rotor_uniform_lower {b R₂ : ℝ} (hb : 32 ≤ b)
    (hR2_nn : 0 ≤ R₂) (hR2_le : R₂ ≤ exp (b * (Real.sqrt (5 - 4 * (1 - 1 / (2 * (1 + b)))) - 1))) :
    let c := 1 - 1 / (2 * (1 + b))
    let χ := (4 * c ^ 2 - 1) / 3
    let lam := YMMassGap.QuantumRigidity.GTGWilson.a b ^ 2
    b * (Real.sqrt (5 - 4 * c) - 1) ≤ 1 ∧
    R₂ ≤ exp 1 ∧
    2 / (1 + b) ≤ 2 * (1 - χ) ∧
    1 / 2 ≤ lam ^ 2 ∧
    (1 + b) * (1 - lam ^ 2) ≤ 17 ∧
    1 / (17 * (1 + exp 1)) ≤ 2 * (1 - χ) * lam ^ 2 / ((1 + R₂) * (1 - lam ^ 2)) := by
  intro c χ lam
  have hb_pos : 0 < b := by linarith
  have h1b_pos : 0 < 1 + b := by linarith
  have hrad : 5 - 4 * c = 1 + 2 / (1 + b) := by dsimp [c]; field_simp [h1b_pos.ne']; ring
  -- `√(1 + 2/(1+b)) ≤ 1 + 1/(1+b)` since `(1 + 1/(1+b))² = 1 + 2/(1+b) + 1/(1+b)²`
  have hsqrt_le : Real.sqrt (5 - 4 * c) - 1 ≤ 1 / (1 + b) := by
    rw [hrad]
    have hsq : 1 + 2 / (1 + b) ≤ (1 + 1 / (1 + b)) ^ 2 := by
      field_simp [h1b_pos.ne']; nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt
    linarith
  have hbe_le : b * (Real.sqrt (5 - 4 * c) - 1) ≤ 1 := by
    calc b * (Real.sqrt (5 - 4 * c) - 1)
        ≤ b * (1 / (1 + b)) := mul_le_mul_of_nonneg_left hsqrt_le hb_pos.le
      _ = b / (1 + b) := by ring
      _ ≤ 1 := (div_le_one h1b_pos).mpr (by linarith)
  have hR2_e : R₂ ≤ exp 1 := hR2_le.trans (exp_le_exp.mpr hbe_le)
  have h2chi : 2 / (1 + b) ≤ 2 * (1 - χ) := by
    dsimp [χ, c]
    rw [div_le_iff₀ h1b_pos]
    field_simp [h1b_pos.ne']
    nlinarith
  have hloss := YMMassGap.QuantumRigidity.GTGWilson.loss_bounds hb_pos
  have hlam2_eq : lam ^ 2 = YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4 := by dsimp [lam]; ring
  have hlam2_ge : 1 / 2 ≤ lam ^ 2 := by
    rw [hlam2_eq]
    have hhi : 1 - YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4 ≤ 16 / b := hloss.2
    have h16 : 16 / b ≤ 1 / 2 := by rw [div_le_div_iff₀ hb_pos (by norm_num)]; linarith
    linarith
  have h1b_loss : (1 + b) * (1 - lam ^ 2) ≤ 17 := by
    rw [hlam2_eq]
    have hhi : 1 - YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4 ≤ 16 / b := hloss.2
    calc (1 + b) * (1 - YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4)
        ≤ (1 + b) * (16 / b) := mul_le_mul_of_nonneg_left hhi h1b_pos.le
      _ = 16 + 16 / b := by field_simp [hb_pos.ne']; ring
      _ ≤ 17 := by
          have : 16 / b ≤ 1 := (div_le_one hb_pos).mpr (by linarith)
          linarith
  have hloss_pos : 0 < 1 - lam ^ 2 := by
    rw [hlam2_eq]
    exact lt_of_lt_of_le (by positivity) hloss.1
  refine ⟨hbe_le, hR2_e, h2chi, hlam2_ge, h1b_loss, ?_⟩
  have hnum_ge : 1 / (1 + b) ≤ 2 * (1 - χ) * lam ^ 2 := by
    have h2chi_nn : 0 ≤ 2 * (1 - χ) := le_trans (by positivity) h2chi
    calc 1 / (1 + b) = (2 / (1 + b)) * (1 / 2) := by ring
      _ ≤ (2 * (1 - χ)) * lam ^ 2 := mul_le_mul h2chi hlam2_ge (by norm_num) h2chi_nn
  have hden_le : (1 + R₂) * (1 - lam ^ 2) ≤ (1 + exp 1) * (17 / (1 + b)) := by
    have h1l : 1 - lam ^ 2 ≤ 17 / (1 + b) := (le_div_iff₀ h1b_pos).mpr (by linarith)
    exact mul_le_mul (by linarith) h1l hloss_pos.le (by positivity)
  have hden_pos : 0 < (1 + R₂) * (1 - lam ^ 2) := by positivity
  calc 1 / (17 * (1 + exp 1))
      = (1 / (1 + b)) / ((1 + exp 1) * (17 / (1 + b))) := by field_simp [h1b_pos.ne']
    _ ≤ (1 / (1 + b)) / ((1 + R₂) * (1 - lam ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ (2 * (1 - χ) * lam ^ 2) / ((1 + R₂) * (1 - lam ^ 2)) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le

/-- High-`b` limit `1 / (6 (1 + e))` (`docs/ym/wightman/stress-link-rotations.md` §5):
with `c(b) = 1 - 1 / (2 (1 + b))`, `χ(b) = (4 c(b)² - 1) / 3`, `λ(b) = a(b)²`,
and any `R₂(b) → e`:
1. `b (√(5 - 4 c(b)) - 1) → 1`;
2. `b (1 - λ(b)²) → 16` and `λ(b)² → 1`;
3. `2 (1 - χ(b)) λ(b)² / ((1 + R₂(b)) (1 - λ(b)²)) → 1 / (6 (1 + e))`. -/
theorem rotor_fraction_limit {R₂ : ℝ → ℝ} (hR₂ : Tendsto R₂ atTop (𝓝 (exp 1))) :
    let c : ℝ → ℝ := fun b => 1 - 1 / (2 * (1 + b))
    let χ : ℝ → ℝ := fun b => (4 * (c b) ^ 2 - 1) / 3
    let lam : ℝ → ℝ := fun b => YMMassGap.QuantumRigidity.GTGWilson.a b ^ 2
    Tendsto (fun b => b * (Real.sqrt (5 - 4 * c b) - 1)) atTop (𝓝 1) ∧
    Tendsto (fun b => b * (1 - (lam b) ^ 2)) atTop (𝓝 16) ∧
    Tendsto (fun b => 2 * (1 - χ b) * (lam b) ^ 2 / ((1 + R₂ b) * (1 - (lam b) ^ 2)))
      atTop (𝓝 (1 / (6 * (1 + exp 1)))) := by
  intro c χ lam
  have hinv_b : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv_1b : Tendsto (fun b : ℝ => (1 + b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  -- `b / (1 + b) → 1`
  have hb_ratio : Tendsto (fun b : ℝ => b / (1 + b)) atTop (𝓝 1) := by
    have heq : ∀ᶠ b : ℝ in atTop, b / (1 + b) = (1 + b⁻¹)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      field_simp [hb.ne']; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hden : Tendsto (fun b : ℝ => 1 + b⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_b
    simpa using hden.inv₀ one_ne_zero
  -- 1. `b (√(5 - 4 c(b)) - 1) = (2 b / (1 + b)) / (√(1 + 2/(1+b)) + 1) → 1`
  have hrad_lim : Tendsto (fun b : ℝ => b * (Real.sqrt (5 - 4 * c b) - 1)) atTop (𝓝 1) := by
    have heq : ∀ᶠ b : ℝ in atTop,
        b * (Real.sqrt (5 - 4 * c b) - 1) =
        (2 * (b / (1 + b))) / (Real.sqrt (1 + 2 * (1 + b)⁻¹) + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      have h1b : 0 < 1 + b := by linarith
      have hrad : 5 - 4 * c b = 1 + 2 * (1 + b)⁻¹ := by
        dsimp [c]; field_simp [h1b.ne']; ring
      rw [hrad]
      set s := Real.sqrt (1 + 2 * (1 + b)⁻¹)
      have hs_sq : s ^ 2 = 1 + 2 * (1 + b)⁻¹ := Real.sq_sqrt (by positivity)
      have hs1_pos : 0 < s + 1 := by positivity
      rw [eq_div_iff hs1_pos.ne']
      have hdiff : (s - 1) * (s + 1) = 2 * (1 + b)⁻¹ := by linear_combination hs_sq
      calc b * (s - 1) * (s + 1) = b * ((s - 1) * (s + 1)) := by ring
        _ = b * (2 * (1 + b)⁻¹) := by rw [hdiff]
        _ = 2 * (b / (1 + b)) := by rw [div_eq_mul_inv]; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hnum : Tendsto (fun b : ℝ => 2 * (b / (1 + b))) atTop (𝓝 2) := by
      simpa using hb_ratio.const_mul 2
    have hden : Tendsto (fun b : ℝ => Real.sqrt (1 + 2 * (1 + b)⁻¹) + 1) atTop (𝓝 2) := by
      have h1 : Tendsto (fun b : ℝ => 1 + 2 * (1 + b)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv_1b.const_mul 2)
      have h2 : Tendsto (fun b : ℝ => Real.sqrt (1 + 2 * (1 + b)⁻¹)) atTop (𝓝 1) := by
        have h2' := (Real.continuous_sqrt.tendsto 1).comp h1
        rw [Real.sqrt_one] at h2'
        exact h2'
      have h3 := h2.add (tendsto_const_nhds (x := (1 : ℝ)))
      convert h3 using 1; norm_num
    have hdiv : Tendsto (fun b : ℝ => (2 * (b / (1 + b))) / (Real.sqrt (1 + 2 * (1 + b)⁻¹) + 1))
        atTop (𝓝 (2 / 2)) := hnum.div hden (by norm_num)
    simpa using hdiv
  -- 2. `b (1 - λ(b)²) → 16` by squeeze from `GTGW.loss_bounds`
  have hbloss_lim : Tendsto (fun b : ℝ => b * (1 - (lam b) ^ 2)) atTop (𝓝 16) := by
    have hlo : Tendsto (fun b : ℝ => 16 * (b / (b + 16))) atTop (𝓝 16) := by
      have hr : Tendsto (fun b : ℝ => b / (b + 16)) atTop (𝓝 1) := by
        have heq : ∀ᶠ b : ℝ in atTop, b / (b + 16) = (1 + 16 * b⁻¹)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
          field_simp [hb.ne']
        refine Tendsto.congr' (EventuallyEq.symm heq) ?_
        have hden : Tendsto (fun b : ℝ => 1 + 16 * b⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (hinv_b.const_mul 16)
        simpa using hden.inv₀ one_ne_zero
      simpa using hr.const_mul 16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      have hbd := (YMMassGap.QuantumRigidity.GTGWilson.loss_bounds hb).1
      have hlam2 : (lam b) ^ 2 = YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4 := by dsimp [lam]; ring
      rw [hlam2]
      calc 16 * (b / (b + 16)) = b * (16 / (b + 16)) := by ring
        _ ≤ b * (1 - YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4) :=
            mul_le_mul_of_nonneg_left hbd hb.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      have hbd := (YMMassGap.QuantumRigidity.GTGWilson.loss_bounds hb).2
      have hlam2 : (lam b) ^ 2 = YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4 := by dsimp [lam]; ring
      rw [hlam2]
      calc b * (1 - YMMassGap.QuantumRigidity.GTGWilson.a b ^ 4)
          ≤ b * (16 / b) := mul_le_mul_of_nonneg_left hbd hb.le
        _ = 16 := by field_simp [hb.ne']
  -- 3. Combined fraction limit
  have hlam2_lim : Tendsto (fun b : ℝ => (lam b) ^ 2) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun b : ℝ => 1 - (lam b) ^ 2) atTop (𝓝 0) := by
      have heq : ∀ᶠ b : ℝ in atTop, 1 - (lam b) ^ 2 = b⁻¹ * (b * (1 - (lam b) ^ 2)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb; field_simp [hb.ne']
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      simpa using hinv_b.mul hbloss_lim
    have heq2 : (fun b : ℝ => (lam b) ^ 2) = fun b => 1 - (1 - (lam b) ^ 2) := by ext b; ring
    rw [heq2]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  have hbchi_lim : Tendsto (fun b : ℝ => b * (2 * (1 - χ b))) atTop (𝓝 (8 / 3)) := by
    have heq : ∀ᶠ b : ℝ in atTop,
        b * (2 * (1 - χ b)) = (4 / 3) * (b / (1 + b)) * (2 - (2 * (1 + b))⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      have h1b : 0 < 1 + b := by linarith
      dsimp [χ, c]
      field_simp [h1b.ne']; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have h1 : Tendsto (fun b : ℝ => (4 / 3 : ℝ) * (b / (1 + b))) atTop (𝓝 (4 / 3)) := by
      simpa using hb_ratio.const_mul (4 / 3)
    have h2 : Tendsto (fun b : ℝ => 2 - (2 * (1 + b))⁻¹) atTop (𝓝 2) := by
      have hinv2 : Tendsto (fun b : ℝ => (2 * (1 + b))⁻¹) atTop (𝓝 0) := by
        have : (fun b : ℝ => (2 * (1 + b))⁻¹) = fun b => (2 : ℝ)⁻¹ * (1 + b)⁻¹ := by
          ext b; rw [mul_inv]
        rw [this]; simpa using hinv_1b.const_mul (2 : ℝ)⁻¹
      simpa using tendsto_const_nhds.sub hinv2
    have hmul := h1.mul h2
    convert hmul using 1; norm_num
  refine ⟨hrad_lim, hbloss_lim, ?_⟩
  have heq_frac : ∀ᶠ b : ℝ in atTop,
      2 * (1 - χ b) * (lam b) ^ 2 / ((1 + R₂ b) * (1 - (lam b) ^ 2)) =
      (b * (2 * (1 - χ b)) * (lam b) ^ 2) / ((1 + R₂ b) * (b * (1 - (lam b) ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    field_simp [hb.ne']
  refine Tendsto.congr' (EventuallyEq.symm heq_frac) ?_
  have hnum : Tendsto (fun b : ℝ => b * (2 * (1 - χ b)) * (lam b) ^ 2) atTop (𝓝 (8 / 3)) := by
    simpa using hbchi_lim.mul hlam2_lim
  have hden : Tendsto (fun b : ℝ => (1 + R₂ b) * (b * (1 - (lam b) ^ 2)))
      atTop (𝓝 ((1 + exp 1) * 16)) :=
    (tendsto_const_nhds.add hR₂).mul hbloss_lim
  have hden_ne : (1 + exp 1) * 16 ≠ 0 := by positivity
  have hdiv : Tendsto (fun b : ℝ =>
      (b * (2 * (1 - χ b)) * (lam b) ^ 2) / ((1 + R₂ b) * (b * (1 - (lam b) ^ 2))))
      atTop (𝓝 ((8 / 3) / ((1 + exp 1) * 16))) := hnum.div hden hden_ne
  convert hdiv using 2
  field_simp [(by positivity : 1 + exp 1 ≠ 0)]; ring

/-! ## §6. Many independent coordinates (Equation (8)) -/

/-- Equation (8) of `docs/ym/wightman/stress-link-rotations.md`:
1. Telescoping root inequality in a Hilbert space: if `U` is a linear isometry (`‖U v‖ = ‖v‖`),
   then for any `n ≥ 1`, `‖U^[n] v - v‖² ≤ n² ‖U v - v‖²`.
2. Combining martingale orthogonality `‖F‖² = ∑_i ‖D_i‖²` with `d_i = 4 (1 + R_2) ≤ 4 (1 + e)`
   and the averaged lower bound `n² E_h ‖Δ_{i,g} D_i‖² ≥ 2 ‖D_i‖²` yields
   `4 ∑_i (E_h ‖Δ_{i,g} D_i‖² / d_i) ≥ (2 / ((1 + e) n²)) ‖F‖²`. -/
theorem many_coordinates_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (_hn : 1 ≤ n)
    (U : H →ₗᵢ[ℂ] H) (v : H) :
    ‖(U^[n]) v - v‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖U v - v‖ ^ 2 := by
  have hlin : ∀ k : ℕ, ‖(U^[k]) v - v‖ ≤ (k : ℝ) * ‖U v - v‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      have hsplit : U ((U^[k]) v) - v = U ((U^[k]) v - v) + (U v - v) := by
        rw [map_sub]; abel
      calc ‖U ((U^[k]) v) - v‖
          = ‖U ((U^[k]) v - v) + (U v - v)‖ := by rw [hsplit]
        _ ≤ ‖U ((U^[k]) v - v)‖ + ‖U v - v‖ := norm_add_le _ _
        _ = ‖(U^[k]) v - v‖ + ‖U v - v‖ := by rw [U.norm_map]
        _ ≤ (k : ℝ) * ‖U v - v‖ + ‖U v - v‖ := add_le_add ih (le_refl _)
        _ = ((k : ℝ) + 1) * ‖U v - v‖ := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlin n) 2
  simpa [mul_pow] using hsq

/-- Martingale sum assembly for Equation (8) of `docs/ym/wightman/stress-link-rotations.md`:
if `D_i` are pairwise orthogonal (`‖F‖² = ∑_i ‖D_i‖²`), `0 < d_i ≤ 4 (1 + e)`, and
`n² bsq_i ≥ 2 ‖D_i‖²` (`n ≥ 1`), then
`4 ∑_i (bsq_i / d_i) ≥ (2 / ((1 + e) n²)) ‖F‖²`. -/
theorem martingale_equation_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) {F : H} {D : ι → H} {bsq d : ι → ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hsum : F = ∑ i ∈ s, D i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (D i) (D j) = 0)
    (hd_pos : ∀ i ∈ s, 0 < d i)
    (hd_le : ∀ i ∈ s, d i ≤ 4 * (1 + exp 1))
    (hbsq_ge : ∀ i ∈ s, 2 * ‖D i‖ ^ 2 ≤ (n : ℝ) ^ 2 * bsq i) :
    (2 / ((1 + exp 1) * (n : ℝ) ^ 2)) * ‖F‖ ^ 2 ≤ 4 * ∑ i ∈ s, bsq i / d i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpyth : ‖F‖ ^ 2 = ∑ i ∈ s, ‖D i‖ ^ 2 := by
    rw [hsum]
    have hinner : inner ℂ (∑ i ∈ s, D i) (∑ i ∈ s, D i) = ∑ i ∈ s, inner ℂ (D i) (D i) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum]
      exact Finset.sum_eq_single i (fun j hj hji => horth i hi j hj hji.symm)
        (fun hni => absurd hi hni)
    have hre := congrArg (RCLike.re (K := ℂ)) hinner
    simpa only [map_sum, inner_self_eq_norm_sq] using hre
  rw [hpyth, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hbsq_nn : 0 ≤ bsq i := by
    have := hbsq_ge i hi
    nlinarith [sq_nonneg ‖D i‖, sq_pos_of_pos hn_pos]
  have hstep1 : 4 * (bsq i / (4 * (1 + exp 1))) ≤ 4 * (bsq i / d i) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hbsq_nn (hd_pos i hi) (hd_le i hi))
      (by norm_num)
  refine le_trans ?_ hstep1
  have h1 : 2 * ‖D i‖ ^ 2 / (n : ℝ) ^ 2 ≤ bsq i := (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr (by linarith [hbsq_ge i hi])
  have h2 : (2 / ((1 + exp 1) * (n : ℝ) ^ 2)) * ‖D i‖ ^ 2 =
      (2 * ‖D i‖ ^ 2 / (n : ℝ) ^ 2) / (1 + exp 1) := by
    field_simp [(by positivity : 1 + exp 1 ≠ 0), hn_pos.ne']
  have h3 : 4 * (bsq i / (4 * (1 + exp 1))) = bsq i / (1 + exp 1) := by
    field_simp [(by positivity : 1 + exp 1 ≠ 0)]
  rw [h2, h3]
  exact div_le_div_of_nonneg_right h1 (by positivity)

end YMMassGap.StressLinkRotations
