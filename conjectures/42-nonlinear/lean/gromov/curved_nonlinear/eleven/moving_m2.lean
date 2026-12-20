module

public import gromov.curved_nonlinear.eleven.prescribe5
public import gromov.curved_nonlinear.eleven.moving_m1
public import gromov.curved_nonlinear.eleven.hidden21_l
public import gromov.curved_nonlinear.eleven.moving_m2_cert
public import gromov.curved_nonlinear.moving_ten_fifty_six
public import gromov.curved_nonlinear.cases_result

@[expose] public section

/-! # Unconditional Stationary-Ratio & Moving-Prime Exclusion at `loss = 5` (`11 → 67` and `InLoss5Region`)

Completes the moving-branch elimination at `loss = 5` (`11 ≤ n`, `slots n < q`,
`n ≤ 2(q - slots n) + 9`, covering `11 → 67`, `13 → 93`, and the full boundary
`n = 2r + 9, q = slots n + r`):

1. **Exact `axial = slope` identity** (`axial_blockB_eq_slope`):
   `axial (blockB B k r) i = slope (info B k) r i`.
2. **Repeated-root exclusion (`no_repeated_root_loss5`)**:
   If `∀ i, slope U r i = 0`, we do NOT classify symmetric `B₀`. Instead:
   - when `∀ i, U.2.2 i = 0`, six proposals (`spike 0..2`, `adjust r (arrow (unit 0..2))`)
     give an immediate contradiction via `root_eq` + differentiating `slope = 0`;
   - when `∃ i0, U.2.2 i0 ≠ 0`, six proposals (`(adjust r I₃, H₀₁)`, `spike 0..2`,
     `adjust r (arrow (unit (nxt i0)))`, `adjust r (arrow (unit (prv i0)))`) isolate
     `δ r = 0, δ B₀ = x₁ • I₃, δ T₀ = x₁ • H₀₁ (x₁ ≠ 0)`; `Hidden21L.simultaneous_pole_limit21`
     descends directly to `Hidden21L I₃ H₀₁ w̄ (w̄ ≠ 0)`, contradicting `hidden21L_I3_H01_zero`.
3. **All five simple-root `GL₃` orbits closed under `CanMove4`** (`∃ i, axial B0 i ≠ 0`):
   - **Invertible (`det3 B0 ≠ 0`)**: `B1b`, `B2b`, `s • Blam λ` via `fixedB_pole_limit4` and
     `hidden4_B1b_Cs4_zero`, `hidden4_B2b_Cs4_zero`, `hidden4_Blam_Cs4_zero` (single chart);
   - **Rank 1 (`cof3 B0 = 0`)**: `E01K` killed directly by 4 `B`-proposals via `dcof3`;
   - **Subcase 4a (`det3 = 0, cof3 ≠ 0, cof3 = cof3ᵀ`)**: `classify_4a_full` reduces to
     `B4aParZ` or `s • B4aLam λ (λ² + 1 ≠ 0)`; 3 `B`-proposals fix `B0, G, s, λ` and 1
     `T`-proposal (`TB4aZ`) feeds `fixedB_pole_limit21_single` → `hidden21L_B4a_par_zero` /
     `hidden21L_B4a_lam_zero`;
   - **Subcase 4b (`det3 = 0, cof3 ≠ 0, cof3 ≠ cof3ᵀ, trBtAdj ≠ 0`)**: `γ' • Brk2` with
     `E20Z` + `Cs3_Brk2` → `fixedB_pole_limit4` + `hidden4_Brk2_Cs3_zero`;
   - **Subcase 4c (`det3 = 0, cof3 ≠ 0, cof3 ≠ cof3ᵀ, trBtAdj = 0`)**: `B4c` killed directly
     by `ddet3`, `dtrBtAdj`, and both covariants `(conjT G T0 1 0 = 0, conjT G T0 1 2 = 0)`
     from `MovingM2R3.B4c_covariant_zero`.
4. **Top-level persistence reduction**:
   `no_stationary_loss5`, `no_direction_loss5`, `exclude_loss5`,
   `no_displacement_loss5`, `no_displacement_11_67`,
   `persistent_only_loss5`, `persistent_only_loss5_boundary`,
   `eleven_sixty_seven_persistent_only`, `eleven_sixty_seven_not_dilation_lift`,
   `case42_11_67_of_dilation_lift`, `nonlinear_case42_11_67_of_dilation_lift`. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial Slice
open Many Mixed Coupled Polynomial IsLocalRing
open Gromov.CurvedNonlinear.MovingM1 (hamilton_with_pulse)
open Gromov.CurvedNonlinear.MovingM2Cert (castBlock B1bZ B2bZ Brk2Z Blam H01Z H12Z E02Z E12Z E10Z E20Z)
open Gromov.CurvedNonlinear.MovingM2R3 (matMul3 matT3 det3 cof3 adj3 trBtAdj conjB conjT conjState
  conjState_ne_zero mul_adj3 adj3_mul matT3_mul_cof3 axial_conjB trBtAdj_conjB test_axial_conjB
  test_axial_B4c B4c B4c_covariant_zero stationary_witness_R3 deriv_inv_eq_zero)
open Gromov.CurvedNonlinear.MovingM2 (AlgOver algOver_entry algOver_zero algOver_one algOver_int
  algOver_nat algOver_add algOver_neg algOver_sub algOver_mul algOver_inv algOver_div algOver_sq
  algOver_matMul3 algOver_conjB algOver_unit algOver_ofMat3 algOver_ofRows residue_int ofMat3
  ofRows cross3 unconjB unconjT conjB_unconjB unconjB_conjB conjT_unconjT traceless_unconjT
  conjB_mul det3_mul det3_conjB cof3_conjB conjB_add conjB_smul conjT_add conjT_smul
  deriv_conjT_const ddet3 dcof3 dtrBtAdj deriv_det3 deriv_cof3 deriv_trBtAdj ddet3_conjB
  dcof3_conjB dtrBtAdj_conjB E01K classify_rank1 classify_4b classify_4c classify_invertible
  exists_sqrt traceless_E02 traceless_E12 traceless_E20 traceless_E10 traceless_H01 traceless_H12
  traceless_zero)
open Gromov.CurvedNonlinear.Next42 (Hidden4)
open Gromov.CurvedNonlinear.Next42.Hidden4Cert (stationary_witness4 hidden4_scale H02Z E01Z)
open Gromov.CurvedNonlinear.Eleven.Hidden21L (I3Z B4aParZ TB4aZ B4aLam stationary_witness21L
  Hidden21L_conj conjState21 conjState21_ne_zero hidden21L_scale_BT fixedB_pole_limit21_single
  simultaneous_pole_limit21 hidden21L_I3_H01_zero hidden21L_B4a_par_zero hidden21L_B4a_lam_zero)
open Gromov.CurvedNonlinear.Eleven.MovingM2Cert (hidden4_conj fixedB_pole_limit4
  Cs4_B1b Cs4_B2b Cs3_Brk2 Cs4_Blam hidden4_B1b_Cs4_zero hidden4_B2b_Cs4_zero
  hidden4_Brk2_Cs3_zero hidden4_Blam_Cs4_zero)

/-! ### 1. Exact `axial = slope`, `Free6.no_zero`, and `B₄ₐ` Full Classification -/

section Helpers

variable {K : Type} [Field K] [CharZero K]

private lemma nxt_0 : nxt 0 = 1 := rfl
private lemma nxt_1 : nxt 1 = 2 := rfl
private lemma nxt_2 : nxt 2 = 0 := rfl
private lemma prv_0 : prv 0 = 2 := rfl
private lemma prv_1 : prv 1 = 0 := rfl
private lemma prv_2 : prv 2 = 1 := rfl

/-- Exact algebraic identity `axial (blockB B k r) i = Mixed.slope (info B k) r i`. -/
lemma axial_blockB_eq_slope {n q d : ℕ} {ν : Type} [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}
    (B : Quadratic.Board A ξ d) (k : Bool) (r : K) (i : H) :
    axial (blockB B k r) i = Mixed.slope (info B k) r i := by
  have hout (a b : H) :
      eval₂Hom p ξ (poisson (horizontal q) (column B (!k) a) (column B (!k) b)) =
      skewOf (info B k).2.2 a b :=
    outer_skew (f := column B k) anti a b
  simp only [axial, blockB, read_cross, hout, Mixed.slope, info]
  fin_cases i <;> simp [skewOf, nxt, prv] <;> ring

/-- At `loss = 5`, a `Free6` data triple `U` cannot vanish identically. -/
lemma Free6.no_zero {U : Data K} (h : Free6 U)
    (h1 : U.1 = 0) (h2 : U.2.1 = 0) (h3 : U.2.2 = 0) : False := by
  obtain ⟨x1, x2, x3, x4, x5, x6, δ, hnz, hv⟩ :=
    h (Mixed.spike 0) (Mixed.spike 1) (Mixed.spike 2)
      (adjust 0 (arrow (Mixed.unit 0)))
      (adjust 0 (arrow (Mixed.unit 1)))
      (adjust 0 (arrow (Mixed.unit 2)))
  have hq0 : ∀ i, quadLine U 0 i = 0 := fun i => by simp [quadLine, h1]
  have hsl0 : ∀ i, Mixed.slope U 0 i = 0 := fun i => by simp [Mixed.slope, axial, h2, h3]
  have hrt := root_eq hv hq0
  simp only [line_add, line_scale, spike_value, adjust_zero, hsl0, mul_zero, add_zero] at hrt
  have hx1 : x1 = 0 := by simpa [Mixed.unit] using hrt 0
  have hx2 : x2 = 0 := by simpa [Mixed.unit] using hrt 1
  have hx3 : x3 = 0 := by simpa [Mixed.unit] using hrt 2
  have hax (i : H) : axial (x4 • arrow (Mixed.unit (K := K) 0) +
      x5 • arrow (Mixed.unit (K := K) 1) + x6 • arrow (Mixed.unit (K := K) 2)) i = 0 := by
    have hd := hv.ax i
    have h0 : δ (axial U.2.1 i) = 0 := by simp [axial, h2]
    rw [h0] at hd
    simpa [hx1, hx2, hx3, Mixed.spike, adjust, axial_add, axial_scale, axial_arrow] using hd.symm
  have hx4 : x4 = 0 := by simpa [axial_add, axial_scale, axial_arrow, Mixed.unit] using hax 0
  have hx5 : x5 = 0 := by simpa [axial_add, axial_scale, axial_arrow, Mixed.unit] using hax 1
  have hx6 : x6 = 0 := by simpa [axial_add, axial_scale, axial_arrow, Mixed.unit] using hax 2
  simp [hx1, hx2, hx3, hx4, hx5, hx6] at hnz

omit [CharZero K] in
private lemma castBlock_I3Z : castBlock (K := K) I3Z = ofMat3 1 0 0 0 1 0 0 0 1 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, I3Z, ofMat3]

omit [CharZero K] in
private lemma castBlock_B4aParZ : castBlock (K := K) B4aParZ = ofMat3 1 1 0 (-1) 0 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, B4aParZ, ofMat3]

omit [CharZero K] in
private lemma B4aLam_eq (lam : K) : B4aLam lam = ofMat3 lam 1 0 (-1) lam 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

omit [CharZero K] in
private lemma castBlock_Brk2Z : castBlock (K := K) Brk2Z = ofMat3 0 0 1 0 1 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, Brk2Z, ofMat3]

omit [CharZero K] in
private lemma castBlock_E02Z : castBlock (K := K) E02Z = ofMat3 0 0 1 0 0 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E02Z, ofMat3]

omit [CharZero K] in
private lemma castBlock_E12Z : castBlock (K := K) E12Z = ofMat3 0 0 0 0 0 1 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E12Z, ofMat3]

omit [CharZero K] in
private lemma castBlock_E20Z : castBlock (K := K) E20Z = ofMat3 0 0 0 0 0 0 1 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E20Z, ofMat3]

omit [CharZero K] in
private lemma castBlock_E10Z : castBlock (K := K) E10Z = ofMat3 0 0 0 1 0 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E10Z, ofMat3]

omit [CharZero K] in
private lemma Blam_eq (lam : K) : Blam lam = ofMat3 lam 1 0 (-1) lam 0 0 0 1 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

omit [CharZero K] in
private lemma B4c_eq : (B4c : Block K) = ofMat3 0 1 0 0 0 1 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

omit [CharZero K] in
private lemma traceless_H02 : traceless (castBlock (K := K) H02Z) := by
  simp [traceless, castBlock, H02Z]

omit [CharZero K] in
private lemma traceless_E01 : traceless (castBlock (K := K) E01Z) := by
  simp [traceless, castBlock, E01Z]

omit [CharZero K] in
private lemma traceless_TB4a : traceless (castBlock (K := K) TB4aZ) := by
  simp [traceless, castBlock, TB4aZ]

omit [CharZero K] in
private lemma hidden4_scale_BT {B T : Block K} {v : Mixed.State K} (s : K) (hh : Hidden4 B T v) :
    Hidden4 (s • B) (s • T) v := by
  simpa only [one_smul] using hidden4_scale s (1 : K) hh

private def diag3 (d0 d1 d2 : K) : H → K
  | 0 => d0
  | 1 => d1
  | 2 => d2

omit [CharZero K] in
private lemma conjB_diag (d0 d1 d2 : K) (M : Block K) (i j : H) :
    conjB (ofMat3 d0 0 0 0 d1 0 0 0 d2) M i j =
      diag3 d0 d1 d2 i * M i j * diag3 d0 d1 d2 j := by
  have hfin (x : H) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three, ofMat3, diag3] <;> ring

private lemma classify_2x2_sym [IsAlgClosed K] {B0 : Block K} {m00 m01 m11 : K}
    (hm00_alg : AlgOver B0 m00) (hm01_alg : AlgOver B0 m01) (hm11_alg : AlgOver B0 m11)
    (hΔ : m00 * m11 - m01 ^ 2 ≠ 0) :
    ∃ (r00 r01 r10 r11 : K),
      AlgOver B0 r00 ∧ AlgOver B0 r01 ∧ AlgOver B0 r10 ∧ AlgOver B0 r11 ∧
      r00 * r11 - r01 * r10 ≠ 0 ∧
      r00 * r00 * m00 + 2 * r00 * r01 * m01 + r01 * r01 * m11 = 1 ∧
      r00 * r10 * m00 + (r00 * r11 + r01 * r10) * m01 + r01 * r11 * m11 = 0 ∧
      r10 * r10 * m00 + 2 * r10 * r11 * m01 + r11 * r11 * m11 = 1 := by
  let Δ := m00 * m11 - m01 ^ 2
  have hΔ_alg : AlgOver B0 Δ :=
    algOver_sub (algOver_mul hm00_alg hm11_alg) (by simpa only [sq] using algOver_mul hm01_alg hm01_alg)
  by_cases hm00 : m00 ≠ 0
  · obtain ⟨s1, hs1⟩ := exists_sqrt m00
    obtain ⟨s2, hs2⟩ := exists_sqrt Δ
    have hs1_ne : s1 ≠ 0 := fun h0 => hm00 (by rw [← hs1, h0]; ring)
    have hs2_ne : s2 ≠ 0 := fun h0 => hΔ (by change Δ = 0; rw [← hs2, h0]; ring)
    have hs1_alg : AlgOver B0 s1 := algOver_sq hs1 hm00_alg
    have hs2_alg : AlgOver B0 s2 := algOver_sq hs2 hΔ_alg
    refine ⟨s1⁻¹, 0, -(m01 * s1⁻¹ * s2⁻¹), s1 * s2⁻¹,
      algOver_inv hs1_alg, algOver_zero B0,
      algOver_neg (algOver_mul (algOver_mul hm01_alg (algOver_inv hs1_alg)) (algOver_inv hs2_alg)),
      algOver_mul hs1_alg (algOver_inv hs2_alg), ?_, ?_, ?_, ?_⟩
    · have : s1⁻¹ * (s1 * s2⁻¹) - 0 * -(m01 * s1⁻¹ * s2⁻¹) = s2⁻¹ := by field_simp [hs1_ne, hs2_ne]; ring
      rw [this]; exact inv_ne_zero hs2_ne
    · field_simp [hs1_ne]; rw [hs1]; ring
    · field_simp [hs1_ne, hs2_ne]; linear_combination m01 * hs1
    · field_simp [hs1_ne, hs2_ne]
      have h1 : m00 = s1 ^ 2 := hs1.symm
      have h3 : m00 * m11 - m01 ^ 2 = s2 ^ 2 := hs2.symm
      rw [h1] at h3 ⊢
      linear_combination s1 ^ 2 * h3
  · push Not at hm00
    by_cases hm11 : m11 ≠ 0
    · obtain ⟨s1, hs1⟩ := exists_sqrt m11
      obtain ⟨s2, hs2⟩ := exists_sqrt Δ
      have hs1_ne : s1 ≠ 0 := fun h0 => hm11 (by rw [← hs1, h0]; ring)
      have hs2_ne : s2 ≠ 0 := fun h0 => hΔ (by change Δ = 0; rw [← hs2, h0]; ring)
      have hs1_alg : AlgOver B0 s1 := algOver_sq hs1 hm11_alg
      have hs2_alg : AlgOver B0 s2 := algOver_sq hs2 hΔ_alg
      refine ⟨0, s1⁻¹, s1 * s2⁻¹, -(m01 * s1⁻¹ * s2⁻¹),
        algOver_zero B0, algOver_inv hs1_alg,
        algOver_mul hs1_alg (algOver_inv hs2_alg),
        algOver_neg (algOver_mul (algOver_mul hm01_alg (algOver_inv hs1_alg)) (algOver_inv hs2_alg)),
        ?_, ?_, ?_, ?_⟩
      · have : 0 * -(m01 * s1⁻¹ * s2⁻¹) - s1⁻¹ * (s1 * s2⁻¹) = -s2⁻¹ := by field_simp [hs1_ne, hs2_ne]; ring
        rw [this]; exact neg_ne_zero.mpr (inv_ne_zero hs2_ne)
      · field_simp [hs1_ne]; rw [hs1]; ring
      · field_simp [hs1_ne, hs2_ne]; rw [hm00]; linear_combination m01 * hs1
      · field_simp [hs1_ne, hs2_ne]
        have h2 : -m01 ^ 2 = s2 ^ 2 := by simpa [Δ, hm00] using hs2.symm
        rw [hm00, hs1]; linear_combination m11 * h2
    · push Not at hm11
      have hm01 : m01 ≠ 0 := fun h0 => hΔ (by simp [hm00, hm11, h0])
      obtain ⟨s, hs⟩ := exists_sqrt (2 * m01)
      obtain ⟨iu, hiu⟩ := exists_sqrt (-1 : K)
      have hs_ne : s ≠ 0 := fun h0 => mul_ne_zero two_ne_zero hm01 (by rw [← hs, h0]; ring)
      have hiu_ne : iu ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hiu; norm_num at hiu
      have hs_alg : AlgOver B0 s := algOver_sq hs (algOver_mul (algOver_nat B0 2) hm01_alg)
      have hiu_alg : AlgOver B0 iu := algOver_sq hiu (algOver_neg (algOver_one B0))
      refine ⟨s⁻¹, s⁻¹, iu * s⁻¹, -(iu * s⁻¹),
        algOver_inv hs_alg, algOver_inv hs_alg,
        algOver_mul hiu_alg (algOver_inv hs_alg),
        algOver_neg (algOver_mul hiu_alg (algOver_inv hs_alg)), ?_, ?_, ?_, ?_⟩
      · have : s⁻¹ * -(iu * s⁻¹) - s⁻¹ * (iu * s⁻¹) = -(2 * iu * s⁻¹ * s⁻¹) := by ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hiu_ne)
          (inv_ne_zero hs_ne)) (inv_ne_zero hs_ne))
      · rw [hm00, hm11]; field_simp [hs_ne]; rw [hs]; ring
      · rw [hm00, hm11]; ring
      · rw [hm00, hm11]; field_simp [hs_ne]; linear_combination -m01 * 2 * hiu - hs

/-- Rational `GL₃` reduction for Subcase 4a keeping `AlgOver B0` on `G`. -/
private lemma classify_4a_alg {B0 : Block K} (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0)
    (hsym : cof3 B0 = matT3 (cof3 B0)) :
    ∃ G : Block K, det3 G ≠ 0 ∧ (∀ i j, AlgOver B0 (G i j)) ∧
      (∀ i : H, conjB G B0 i 2 = 0) ∧ (∀ j : H, conjB G B0 2 j = 0) ∧
      cof3 (conjB G B0) 2 2 ≠ 0 := by
  have hne : ∃ a0 b0 : H, cof3 B0 a0 b0 ≠ 0 := by
    by_contra! h; apply hcof; funext a b; exact h a b
  obtain ⟨a0, b0, hab⟩ := hne
  let w2 : H → K := fun i => cof3 B0 a0 i
  have hw2_ne : w2 b0 ≠ 0 := hab
  have hw2_alg (i : H) : AlgOver B0 (w2 i) :=
    algOver_sub (algOver_mul (algOver_entry B0 _ _) (algOver_entry B0 _ _))
      (algOver_mul (algOver_entry B0 _ _) (algOver_entry B0 _ _))
  have hBw2 (i : H) : ∑ j : H, B0 i j * w2 j = 0 := by
    have h := mul_adj3 B0 i a0
    rw [hdet, ite_self] at h
    simpa only [matMul3, adj3, matT3, w2] using h
  have hw2B (j : H) : ∑ i : H, w2 i * B0 i j = 0 := by
    have h := adj3_mul B0 a0 j
    rw [hdet, ite_self] at h
    have hsym' (i : H) : cof3 B0 a0 i = cof3 B0 i a0 := congrFun (congrFun hsym a0) i
    simpa only [matMul3, adj3, matT3, w2, hsym'] using h
  let G : Block K := ofRows (Mixed.unit (nxt b0)) (Mixed.unit (prv b0)) w2
  have hG : det3 G ≠ 0 := by
    rw [MovingM2.det3_ofRows]
    have hsum : ∑ i : H, cross3 (Mixed.unit (nxt b0)) (Mixed.unit (prv b0)) i * w2 i = w2 b0 := by
      fin_cases b0 <;>
        simp [Fin.sum_univ_three, cross3, Mixed.unit, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]
    rw [hsum]; exact hw2_ne
  have hG_alg (i j : H) : AlgOver B0 (G i j) :=
    algOver_ofRows (algOver_unit B0 (nxt b0)) (algOver_unit B0 (prv b0)) hw2_alg i j
  have hcol2 (i : H) : conjB G B0 i 2 = 0 := by
    have hrew : conjB G B0 i 2 = ∑ l : H, G i l * ∑ k : H, B0 l k * w2 k := by
      simp only [conjB, matMul3, matT3, G, ofRows, Fin.sum_univ_three]; ring
    rw [hrew]; exact Finset.sum_eq_zero fun l _ => by rw [hBw2 l, mul_zero]
  have hrow2 (j : H) : conjB G B0 2 j = 0 := by
    simp only [conjB, matMul3, matT3, G, ofRows]
    exact Finset.sum_eq_zero fun k _ => by rw [hw2B k, zero_mul]
  refine ⟨G, hG, hG_alg, hcol2, hrow2, ?_⟩
  have hfin (x : H) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  have hzero_other : ∀ r c : H, (r ≠ 2 ∨ c ≠ 2) → cof3 (conjB G B0) r c = 0 := by
    intro r c hrc
    rcases hfin r with rfl | rfl | rfl <;> rcases hfin c with rfl | rfl | rfl
    all_goals first
      | (exfalso; exact hrc.elim (fun h => h rfl) (fun h => h rfl))
      | (simp only [cof3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, hcol2, hrow2]; ring)
  intro h22
  have hcz : cof3 (conjB G B0) = 0 := by
    funext r c
    by_cases hr : r = 2
    · by_cases hc : c = 2
      · subst hr hc; exact h22
      · exact hzero_other r c (Or.inr hc)
    · exact hzero_other r c (Or.inl hr)
  rw [cof3_conjB] at hcz
  have hdet_cof : det3 (cof3 G) ≠ 0 := by
    have h : det3 (cof3 G) = (det3 G) ^ 2 := by
      simp only [det3, cof3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]; ring
    rw [h]; exact pow_ne_zero 2 hG
  have h0' := congrArg (unconjB (cof3 G)) hcz
  rw [unconjB_conjB hdet_cof] at h0'
  apply hcof; rw [h0']; funext r c; simp [unconjB, conjB, matMul3]

/-- Full `GL₃` normal form for Subcase 4a (`det3 = 0, cof3 ≠ 0, cof3 = cof3ᵀ, axial ≠ 0`):
either `B4aParZ` or `s • B4aLam λ` with `λ² + 1 ≠ 0` and all parameters algebraic over `B0`. -/
inductive B4aForm (B0 : Block K) : Prop where
  | par (G : Block K) : det3 G ≠ 0 → (∀ i j, AlgOver B0 (G i j)) →
      conjB G B0 = castBlock B4aParZ → B4aForm B0
  | lam (G : Block K) (s lam : K) : det3 G ≠ 0 → s ≠ 0 → lam ^ 2 + 1 ≠ 0 →
      (∀ i j, AlgOver B0 (G i j)) → AlgOver B0 s → AlgOver B0 lam →
      conjB G B0 = s • B4aLam lam → B4aForm B0

/-- Classification of Subcase 4a with nonzero axial vector over `[IsAlgClosed K]`. -/
lemma classify_4a_full [IsAlgClosed K] {B0 : Block K}
    (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0) (hsym : cof3 B0 = matT3 (cof3 B0))
    (hax : ∃ i, axial B0 i ≠ 0) :
    B4aForm B0 := by
  obtain ⟨G0, hG0, hG0_alg, hcol2, hrow2, hcof22⟩ := classify_4a_alg hdet hcof hsym
  let B1 := conjB G0 B0
  have hB1_alg (i j : H) : AlgOver B0 (B1 i j) := algOver_conjB hG0_alg (algOver_entry B0) i j
  let a : K := (B1 0 1 - B1 1 0) / 2
  have ha_alg : AlgOver B0 a :=
    algOver_div (algOver_sub (hB1_alg 0 1) (hB1_alg 1 0)) (algOver_nat B0 2)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hax1 (i : H) : axial B1 i = 0 := by
      fin_cases i <;>
        simp [axial, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
          show ∀ r, B1 r 2 = 0 from hcol2, show ∀ c, B1 2 c = 0 from hrow2]
      have : B1 0 1 - B1 1 0 = 0 := by
        have := congrArg (· * (2 : K)) ha0; simp only [a] at this; field_simp at this; simpa using this
      linear_combination -this
    obtain ⟨i0, hi0⟩ := hax
    have h0 : ∑ i : H, G0 i i0 * axial B1 i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hax1 i, mul_zero]
    have hsum : ∑ i : H, G0 i i0 * axial B1 i = det3 G0 * axial B0 i0 := by
      simp_rw [B1, axial_conjB, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hr (r : H) : ∑ i : H, G0 i i0 * (cof3 G0 i r * axial B0 r) =
          matMul3 (matT3 G0) (cof3 G0) i0 r * axial B0 r := by
        simp only [matMul3, matT3, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hr, matT3_mul_cof3]; simp
    rw [hsum] at h0
    exact mul_ne_zero hG0 hi0 h0
  let D1 : Block K := ofMat3 1 0 0 0 a⁻¹ 0 0 0 1
  have hD1_alg : ∀ i j : H, AlgOver B0 (D1 i j) :=
    algOver_ofMat3 (algOver_one B0) (algOver_zero B0) (algOver_zero B0)
      (algOver_zero B0) (algOver_inv ha_alg) (algOver_zero B0)
      (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
  have hD1 : det3 D1 ≠ 0 := by
    have : det3 D1 = a⁻¹ := by simp only [det3, D1, ofMat3]; ring
    rw [this]; exact inv_ne_zero ha_ne
  let G1 := matMul3 D1 G0
  have hG1 : det3 G1 ≠ 0 := by rw [det3_mul]; exact mul_ne_zero hD1 hG0
  have hG1_alg (i j : H) : AlgOver B0 (G1 i j) := algOver_matMul3 hD1_alg hG0_alg i j
  let B2 := conjB G1 B0
  have hB2_eq : B2 = conjB D1 B1 := conjB_mul D1 G0 B0
  have hB2_alg (i j : H) : AlgOver B0 (B2 i j) := algOver_conjB hG1_alg (algOver_entry B0) i j
  have h01_sub : B2 0 1 - B2 1 0 = 2 := by
    rw [hB2_eq]; simp only [D1, conjB_diag, diag3]
    have ha2 : B1 0 1 - B1 1 0 = 2 * a := by simp only [a]; ring
    field_simp [ha_ne]; linear_combination ha2
  have h02 : B2 0 2 = 0 := by rw [hB2_eq]; simp only [D1, conjB_diag, diag3, show B1 0 2 = 0 from hcol2 0]; ring
  have h12 : B2 1 2 = 0 := by rw [hB2_eq]; simp only [D1, conjB_diag, diag3, show B1 1 2 = 0 from hcol2 1]; ring
  have h20 : B2 2 0 = 0 := by rw [hB2_eq]; simp only [D1, conjB_diag, diag3, show B1 2 0 = 0 from hrow2 0]; ring
  have h21 : B2 2 1 = 0 := by rw [hB2_eq]; simp only [D1, conjB_diag, diag3, show B1 2 1 = 0 from hrow2 1]; ring
  have h22 : B2 2 2 = 0 := by rw [hB2_eq]; simp only [D1, conjB_diag, diag3, show B1 2 2 = 0 from hrow2 2]; ring
  let m00 := B2 0 0
  let m01 := (B2 0 1 + B2 1 0) / 2
  let m11 := B2 1 1
  have hm00_alg : AlgOver B0 m00 := hB2_alg 0 0
  have hm01_alg : AlgOver B0 m01 :=
    algOver_div (algOver_add (hB2_alg 0 1) (hB2_alg 1 0)) (algOver_nat B0 2)
  have hm11_alg : AlgOver B0 m11 := hB2_alg 1 1
  have hB2_01 : B2 0 1 = m01 + 1 := by dsimp [m01]; linear_combination h01_sub / 2
  have hB2_10 : B2 1 0 = m01 - 1 := by dsimp [m01]; linear_combination -h01_sub / 2
  have hcofB2_ne : cof3 B2 2 2 ≠ 0 := by
    have h1 : cof3 B2 2 2 = (a⁻¹) ^ 2 * cof3 B1 2 2 := by
      rw [hB2_eq]
      simp only [cof3, nxt_2, prv_2, D1, conjB_diag, diag3]; ring
    rw [h1]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha_ne)) hcof22
  let Δ := m00 * m11 - m01 ^ 2
  by_cases hΔ : Δ = 0
  · by_cases hm00 : m00 = 0
    · have hm01 : m01 = 0 := by
        have : m01 ^ 2 = 0 := by linear_combination -hΔ + hm00 * m11
        exact sq_eq_zero_iff.mp this
      by_cases hm11 : m11 = 0
      · refine B4aForm.lam G1 1 0 hG1 one_ne_zero (by norm_num) hG1_alg
          (algOver_one B0) (algOver_zero B0) ?_
        rw [one_smul, B4aLam_eq]
        change B2 = _
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [ofMat3, hB2_01, hB2_10, h02, h12, h20, h21, h22,
            show B2 0 0 = 0 from hm00, show B2 1 1 = 0 from hm11, hm01]
      · obtain ⟨s, hs⟩ := exists_sqrt m11
        have hs_ne : s ≠ 0 := fun h0 => hm11 (by rw [← hs, h0]; ring)
        have hs_alg : AlgOver B0 s := algOver_sq hs hm11_alg
        let R : Block K := ofMat3 0 s⁻¹ 0 (-s) 0 0 0 0 1
        have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
          algOver_ofMat3 (algOver_zero B0) (algOver_inv hs_alg) (algOver_zero B0)
            (algOver_neg hs_alg) (algOver_zero B0) (algOver_zero B0)
            (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
        have hR : det3 R ≠ 0 := by
          have : det3 R = 1 := by simp only [det3, R, ofMat3]; field_simp [hs_ne]; ring
          rw [this]; exact one_ne_zero
        refine B4aForm.par (matMul3 R G1) (by rw [det3_mul]; exact mul_ne_zero hR hG1)
          (algOver_matMul3 hR_alg hG1_alg) ?_
        rw [show conjB (matMul3 R G1) B0 = conjB R B2 from conjB_mul R G1 B0, castBlock_B4aParZ]
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3,
            hB2_01, hB2_10, h02, h12, h20, h21, h22,
            show B2 0 0 = 0 from hm00, show B2 1 1 = m11 from rfl, hm01] <;>
          (field_simp [hs_ne]; (try rw [hs]); ring)
    · obtain ⟨s, hs⟩ := exists_sqrt m00
      have hs_ne : s ≠ 0 := fun h0 => hm00 (by rw [← hs, h0]; ring)
      have hs_alg : AlgOver B0 s := algOver_sq hs hm00_alg
      let R : Block K := ofMat3 s⁻¹ 0 0 (-(m01 * s⁻¹)) s 0 0 0 1
      have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
        algOver_ofMat3 (algOver_inv hs_alg) (algOver_zero B0) (algOver_zero B0)
          (algOver_neg (algOver_mul hm01_alg (algOver_inv hs_alg))) hs_alg (algOver_zero B0)
          (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
      have hR : det3 R ≠ 0 := by
        have : det3 R = 1 := by simp only [det3, R, ofMat3]; field_simp [hs_ne]; ring
        rw [this]; exact one_ne_zero
      refine B4aForm.par (matMul3 R G1) (by rw [det3_mul]; exact mul_ne_zero hR hG1)
        (algOver_matMul3 hR_alg hG1_alg) ?_
      have hΔ' : s ^ 2 * m11 - m01 ^ 2 = 0 := by rwa [hs]
      rw [show conjB (matMul3 R G1) B0 = conjB R B2 from conjB_mul R G1 B0, castBlock_B4aParZ]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3,
          hB2_01, hB2_10, h02, h12, h20, h21, h22,
          show B2 0 0 = s ^ 2 from hs.symm, show B2 1 1 = m11 from rfl] <;>
        (field_simp [hs_ne]; first | linear_combination | linear_combination hΔ' | linear_combination s * hΔ')
  · obtain ⟨r00, r01, r10, r11, hr00, hr01, hr10, hr11, hdetR2, he00, he01, he11⟩ :=
      classify_2x2_sym hm00_alg hm01_alg hm11_alg hΔ
    let dR := r00 * r11 - r01 * r10
    have hdR_alg : AlgOver B0 dR :=
      algOver_sub (algOver_mul hr00 hr11) (algOver_mul hr01 hr10)
    let R : Block K := ofMat3 r00 r01 0 r10 r11 0 0 0 1
    have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
      algOver_ofMat3 hr00 hr01 (algOver_zero B0) hr10 hr11 (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
    have hR : det3 R ≠ 0 := by
      have : det3 R = dR := by simp only [det3, R, ofMat3, dR]; ring
      rw [this]; exact hdetR2
    let G := matMul3 R G1
    have hG : det3 G ≠ 0 := by rw [det3_mul]; exact mul_ne_zero hR hG1
    have hconj_eq : conjB R B2 = dR • B4aLam dR⁻¹ := by
      rw [B4aLam_eq]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3, Pi.smul_apply, smul_eq_mul,
          hB2_01, hB2_10, h02, h12, h20, h21, h22,
          show B2 0 0 = m00 from rfl, show B2 1 1 = m11 from rfl, dR]
      · rw [mul_inv_cancel₀ hdetR2]; linear_combination he00
      · linear_combination he01
      · ring
      · linear_combination he01
      · rw [mul_inv_cancel₀ hdetR2]; linear_combination he11
      · ring
      · ring
      · ring
      · ring
    have hlam_ne : (dR⁻¹) ^ 2 + 1 ≠ 0 := by
      have hc1 : cof3 (conjB R B2) 2 2 = dR ^ 2 * cof3 B2 2 2 := by
        rw [cof3_conjB]
        simp only [conjB, matMul3, matT3, cof3, R, ofMat3, dR,
          nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three]
        ring
      have hc2 : cof3 (dR • B4aLam dR⁻¹) 2 2 = dR ^ 2 * ((dR⁻¹) ^ 2 + 1) := by
        rw [B4aLam_eq]
        simp only [cof3, nxt_2, prv_2, Pi.smul_apply, smul_eq_mul, ofMat3]; ring
      rw [hconj_eq, hc2] at hc1
      intro hz
      rw [hz, mul_zero] at hc1
      exact mul_ne_zero (pow_ne_zero 2 hdetR2) hcofB2_ne hc1.symm
    refine B4aForm.lam G dR dR⁻¹ hG hdetR2 hlam_ne (algOver_matMul3 hR_alg hG1_alg)
      hdR_alg (algOver_inv hdR_alg) ?_
    exact (conjB_mul R G1 B0).trans hconj_eq

end Helpers

/-! ### 2. Repeated-Root Exclusion at `loss = 5` (Zero Symmetric `B₀` Classification!) -/

section RepeatedRoot5

variable {K : Type} [Field K] [CharZero K]

/-- At `loss = 5`, a repeated stationary root (`∀ i, slope U r i = 0`) is excluded directly:
- if `∀ i, U.2.2 i = 0`, 6 proposals (`spike 0..2`, `adjust r (arrow (unit 0..2))`) give a
  direct contradiction;
- if `∃ i0, U.2.2 i0 ≠ 0`, 6 proposals isolate `δ r = 0, δ B0 = x1 • I₃, δ T0 = x1 • H₀₁ (x1 ≠ 0)`,
  and `simultaneous_pole_limit21` descends to `Hidden21L I₃ H₀₁ wbar`, contradicting `hidden21L_I3_H01_zero`. -/
theorem no_repeated_root_loss5 {n q d : ℕ} {ν : Type} [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Quadratic.Board A ξ d)
    (k : Bool) (r : K) {b c : Sym n K} {t : SymSlot n}
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 5) (hf : Slice.Freedom p ξ)
    (hz : ∀ i, quadLine (info B k) r i = 0)
    (hsl : ∀ i, Mixed.slope (info B k) r i = 0)
    {v21 : State21 K} (hv21 : v21 ≠ 0)
    (hh21 : Hidden21L (blockB B k r) (blockT B k r) v21) : False := by
  let U := info B k
  have hslU : ∀ i, Mixed.slope U r i = 0 := hsl
  have hSix : Six U (blockT B k r) r := Six.lift B k r hn hq h hf
  by_cases hc0 : ∀ i : H, U.2.2 i = 0
  · obtain ⟨x1, x2, x3, x4, x5, x6, δ, hnz, hv, _⟩ :=
      hSix (Mixed.spike 0) (Mixed.spike 1) (Mixed.spike 2)
        (adjust r (arrow (Mixed.unit 0)))
        (adjust r (arrow (Mixed.unit 1)))
        (adjust r (arrow (Mixed.unit 2)))
        0 0 0 0 traceless_zero traceless_zero traceless_zero traceless_zero
    have hrt := root_eq hv hz
    simp only [line_add, line_scale, spike_value, adjust_zero, hslU, mul_zero, add_zero] at hrt
    have hx1 : x1 = 0 := by simpa [Mixed.unit] using hrt 0
    have hx2 : x2 = 0 := by simpa [Mixed.unit] using hrt 1
    have hx3 : x3 = 0 := by simpa [Mixed.unit] using hrt 2
    have hax (j : H) : axial (x4 • arrow (Mixed.unit (K := K) 0) +
        x5 • arrow (Mixed.unit (K := K) 1) + x6 • arrow (Mixed.unit (K := K) 2)) j = 0 := by
      have hd := congrArg δ (hslU j)
      simp only [Mixed.slope, map_zero, hv.ax, hc0, mul_zero, add_zero] at hd
      simpa [hx1, hx2, hx3, Mixed.spike, adjust, axial_add, axial_scale, axial_arrow] using hd
    have hx4 : x4 = 0 := by simpa [axial_add, axial_scale, axial_arrow, Mixed.unit] using hax 0
    have hx5 : x5 = 0 := by simpa [axial_add, axial_scale, axial_arrow, Mixed.unit] using hax 1
    have hx6 : x6 = 0 := by simpa [axial_add, axial_scale, axial_arrow, Mixed.unit] using hax 2
    simp [hx1, hx2, hx3, hx4, hx5, hx6] at hnz
  · push Not at hc0
    obtain ⟨i0, hi0⟩ := hc0
    obtain ⟨hn', hp', hnp⟩ := cycle i0
    obtain ⟨x1, x2, x3, x4, x5, x6, δ, hnz, hv, ht⟩ :=
      hSix (adjust r (castBlock I3Z)) (Mixed.spike 0) (Mixed.spike 1) (Mixed.spike 2)
        (adjust r (arrow (Mixed.unit (nxt i0))))
        (adjust r (arrow (Mixed.unit (prv i0))))
        (castBlock H01Z) 0 0 0 traceless_H01 traceless_zero traceless_zero traceless_zero
    have hrt := root_eq hv hz
    simp only [line_add, line_scale, spike_value, adjust_zero, hslU, mul_zero, add_zero, zero_add] at hrt
    have hx2 : x2 = 0 := by simpa [Mixed.unit] using hrt 0
    have hx3 : x3 = 0 := by simpa [Mixed.unit] using hrt 1
    have hx4 : x4 = 0 := by simpa [Mixed.unit] using hrt 2
    have hax_I3 (j : H) : axial (castBlock (K := K) I3Z) j = 0 := by
      rw [castBlock_I3Z]
      fin_cases j <;> simp [axial, ofMat3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]
    have hds (j : H) :
        x5 * Mixed.unit (nxt i0) j + x6 * Mixed.unit (prv i0) j + 2 * δ r * U.2.2 j = 0 := by
      have hd := congrArg δ (hslU j)
      have htwo : δ (2 : K) = 0 := by
        rw [show (2 : K) = 1 + 1 by ring, map_add, Derivation.map_one_eq_zero, add_zero]
      have hV22 : (x1 • adjust r (castBlock I3Z) + x2 • Mixed.spike 0 + x3 • Mixed.spike 1 +
          x4 • Mixed.spike 2 + x5 • adjust r (arrow (Mixed.unit (nxt i0))) +
          x6 • adjust r (arrow (Mixed.unit (prv i0)))).2.2 j = 0 := by
        simp [Mixed.spike, adjust]
      simp only [Mixed.slope, map_add, map_zero, Derivation.leibniz, smul_eq_mul, hv.ax, hv.2.2,
        htwo, hV22, mul_zero, zero_add, add_zero] at hd
      have haxV : axial (x1 • adjust r (castBlock I3Z) + x2 • Mixed.spike 0 + x3 • Mixed.spike 1 +
          x4 • Mixed.spike 2 + x5 • adjust r (arrow (Mixed.unit (nxt i0))) +
          x6 • adjust r (arrow (Mixed.unit (prv i0)))).2.1 j =
          x5 * Mixed.unit (nxt i0) j + x6 * Mixed.unit (prv i0) j := by
        simp only [hx2, hx3, hx4, zero_smul, add_zero, Prod.snd_add, Prod.fst_add,
          Prod.smul_snd, Prod.smul_fst, adjust, axial_add, axial_scale, hax_I3, mul_zero, zero_add,
          axial_arrow]
      rw [haxV] at hd
      linear_combination hd
    have hδr : δ r = 0 := by
      have h0 := hds i0
      simp only [Mixed.unit, Pi.single_apply, Ne.symm hn', Ne.symm hp', ↓reduceIte,
        mul_zero, add_zero, zero_add] at h0
      have h2r : (2 : K) * δ r = 0 := (mul_eq_zero.mp h0).resolve_right hi0
      exact (mul_eq_zero.mp h2r).resolve_left two_ne_zero
    have hx5 : x5 = 0 := by
      have h0 := hds (nxt i0)
      simpa [hδr, Mixed.unit, hnp] using h0
    have hx6 : x6 = 0 := by
      have h0 := hds (prv i0)
      simpa [hδr, Mixed.unit, Ne.symm hnp] using h0
    have hx1 : x1 ≠ 0 := by
      simpa [hx2, hx3, hx4, hx5, hx6] using hnz
    have hB_d (i j : H) : δ (blockB B k r i j) = x1 * castBlock I3Z i j := by
      have hc := cross_change anti hv hδr (fun m => by simp [Mixed.spike, adjust]) i j
      simpa [blockB, hx2, hx3, hx4, hx5, hx6, adjust] using hc
    have hT_d (i j : H) : δ (blockT B k r i j) = x1 * castBlock H01Z i j := by
      simpa [hx2, hx3, hx4] using ht hδr i j
    obtain ⟨V, _, wbar, hwbar, hh_bar⟩ :=
      simultaneous_pole_limit21 (B1 := I3Z) (T1 := H01Z) 0 0 hB_d hT_d rfl hx1 hv21 hh21
    exact hwbar (hidden21L_I3_H01_zero hh_bar)

end RepeatedRoot5

/-! ### 3. Simple-Root `CanMove4` Exclusions for All Five `GL₃` Orbits -/

section SimpleRoot5

variable {K : Type} [Field K] [CharZero K]

/-- Generic 4-parameter fixed-`B` pole descent for `Hidden4` (`B1b`, `B2b`, `Blam`). -/
private lemma exclude_fixed_four {B0 T0 Bstd : Block K} {Cs : Fin 4 → Block ℤ} {v : Mixed.State K}
    {e : ℕ} (G : Block K) (s : K) (entries : Fin 4 → H × H) (extras : Fin e → K)
    (hM : CanMove4 B0 T0) (hG : det3 G ≠ 0) (hs : s ≠ 0)
    (hG_alg : ∀ i j, AlgOver B0 (G i j)) (hs_alg : AlgOver B0 s)
    (hBG : conjB G B0 = s • Bstd) (hBstd_alg : ∀ i j, AlgOver B0 (Bstd i j))
    (htr : ∀ m : Fin 4, traceless (castBlock (K := K) (Cs m)))
    (hent_mat : ∀ m k : Fin 4,
      (Cs k (entries m).1 (entries m).2 : K) = if k = m then 1 else 0)
    (hex : ∀ r, AlgOver B0 (extras r) ∧ extras r ≠ 0)
    (hv : v ≠ 0) (hh : Hidden4 B0 T0 v) :
    ∃ (V : ValuationSubring K) (hV : ∀ a, AlgOver B0 a → a ∈ V)
      (_ : CharZero (ResidueField V)) (cbar : Fin 4 → ResidueField V)
      (wbar : Mixed.State (ResidueField V)),
      (∃ m, cbar m ≠ 0) ∧ wbar ≠ 0 ∧
      (∀ r, residue V ⟨extras r, hV _ (hex r).1⟩ ≠ 0) ∧
      Hidden4 (fun i j => residue V ⟨Bstd i j, hV _ (hBstd_alg i j)⟩)
        (fun i j => ∑ m : Fin 4, cbar m * (Cs m i j : ResidueField V)) wbar := by
  let T1 := unconjT G (castBlock (Cs 0))
  let T2 := unconjT G (castBlock (Cs 1))
  let T3 := unconjT G (castBlock (Cs 2))
  let T4 := unconjT G (castBlock (Cs 3))
  obtain ⟨δ, x, y, z, w, hnz, hB, hT⟩ := hM 0 0 0 0 T1 T2 T3 T4
    (traceless_unconjT hG (htr 0)) (traceless_unconjT hG (htr 1))
    (traceless_unconjT hG (htr 2)) (traceless_unconjT hG (htr 3))
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hs_const : δ s = 0 := hs_alg δ hB0_const
  let Ttilde : Block K := s⁻¹ • conjT G T0
  let vtilde : Mixed.State K := conjState G v
  have hh_tilde : Hidden4 Bstd Ttilde vtilde := by
    have h1 : Hidden4 (s • Bstd) (conjT G T0) vtilde := by
      rw [← hBG]; exact hidden4_conj G B0 T0 hh
    have h2 := hidden4_scale_BT s⁻¹ h1
    have hB_eq : s⁻¹ • (s • Bstd) = Bstd := by
      funext i j; simp [inv_mul_cancel_left₀ hs]
    rwa [hB_eq] at h2
  let cvec : Fin 4 → K := ![s⁻¹ * x, s⁻¹ * y, s⁻¹ * z, s⁻¹ * w]
  have hTtilde (i j : H) : δ (Ttilde i j) = ∑ m : Fin 4, cvec m * (Cs m i j : K) := by
    have hd_conj : δ (conjT G T0 i j) =
        (x • castBlock (K := K) (Cs 0) + y • castBlock (K := K) (Cs 1) +
          z • castBlock (K := K) (Cs 2) + w • castBlock (K := K) (Cs 3)) i j := by
      rw [deriv_conjT_const δ hG_const]
      have hf : (fun a b => δ (T0 a b)) = x • T1 + y • T2 + z • T3 + w • T4 :=
        funext fun a => funext fun b => hT a b
      rw [hf, conjT_add, conjT_add, conjT_add, conjT_smul, conjT_smul, conjT_smul, conjT_smul,
        conjT_unconjT hG, conjT_unconjT hG, conjT_unconjT hG, conjT_unconjT hG]
    simp [Ttilde, Derivation.leibniz, deriv_inv_eq_zero hs_const,
      hd_conj, Fin.sum_univ_four, cvec, castBlock]
    ring
  have hent (m : Fin 4) : δ (Ttilde (entries m).1 (entries m).2) = cvec m := by
    rw [hTtilde]
    simp_rw [hent_mat m]
    simp
  have hc_ne : ∃ m : Fin 4, cvec m ≠ 0 := by
    rcases hnz with hx | hy | hz | hw
    · exact ⟨0, mul_ne_zero (inv_ne_zero hs) hx⟩
    · exact ⟨1, mul_ne_zero (inv_ne_zero hs) hy⟩
    · exact ⟨2, mul_ne_zero (inv_ne_zero hs) hz⟩
    · exact ⟨3, mul_ne_zero (inv_ne_zero hs) hw⟩
  obtain ⟨V, hV, hcz, cbar, wbar, hcbar, hwbar, hex_bar, hh_bar⟩ :=
    fixedB_pole_limit4 (Cs := Cs) (entries := entries) (extras := extras)
      (fun i j => hBstd_alg i j δ hB0_const) hTtilde hent hc_ne
      (fun r => ⟨(hex r).1 δ hB0_const, (hex r).2⟩) (conjState_ne_zero hG hv) hh_tilde
  exact ⟨V, fun a ha => hV a (ha δ hB0_const), hcz, cbar, wbar, hcbar, hwbar, hex_bar, hh_bar⟩

/-- **Orbit 2 (`det3 B0 ≠ 0 ∧ axial B0 ≠ 0`)**: closed completely via `classify_invertible` +
`Eleven.MovingM2Cert` (`B1b`, `B2b`, single-chart `Blam λ`). -/
theorem exclude_invertible5 [IsAlgClosed K] {B0 T0 : Block K} {v : Mixed.State K}
    (hM : CanMove4 B0 T0) (hdet : det3 B0 ≠ 0) (hax : ∃ i, axial B0 i ≠ 0)
    (hv : v ≠ 0) (hh : Hidden4 B0 T0 v) : False := by
  rcases classify_invertible hdet hax with ⟨G, hG, hG_alg, hBG⟩ | ⟨G, hG, hG_alg, hBG⟩ |
      ⟨G, s, lam, hG, hs, hlam, hG_alg, hs_alg, hlam_alg, hBG⟩
  · have htr : ∀ m : Fin 4, traceless (castBlock (K := K) (Cs4_B1b m)) := by
      intro m; fin_cases m
      · exact traceless_H02
      · exact traceless_H12
      · exact traceless_E01
      · exact traceless_E02
    have hent : ∀ m k : Fin 4,
        (Cs4_B1b k ((![((0 : H), (0 : H)), (1, 1), (0, 1), (0, 2)] m).1)
          ((![((0 : H), (0 : H)), (1, 1), (0, 1), (0, 2)] m).2) : K) = if k = m then 1 else 0 := by
      intro m k; fin_cases m <;> fin_cases k <;>
        simp [Cs4_B1b, H02Z, Next42.Hidden4Cert.H12Z, E01Z, Next42.Hidden4Cert.E02Z]
    obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, _, hh_bar⟩ :=
      exclude_fixed_four (Bstd := castBlock B1bZ) (Cs := Cs4_B1b) G 1
        ![(0, 0), (1, 1), (0, 1), (0, 2)] ![] hM hG one_ne_zero hG_alg (algOver_one B0)
        (by rw [one_smul]; exact hBG) (fun i j => algOver_int B0 (B1bZ i j))
        htr hent (fun r => Fin.elim0 r) hv hh
    have hB_bar : (fun i j => residue V ⟨castBlock (K := K) B1bZ i j,
        hV _ (algOver_int B0 (B1bZ i j))⟩) = castBlock B1bZ := by
      funext i j; exact residue_int V (B1bZ i j) _
    rw [hB_bar] at hh_bar
    exact hwbar (hidden4_B1b_Cs4_zero hcbar hh_bar)
  · have htr : ∀ m : Fin 4, traceless (castBlock (K := K) (Cs4_B2b m)) := by
      intro m; fin_cases m
      · exact traceless_H01
      · exact traceless_E01
      · exact traceless_E02
      · exact traceless_E12
    have hent : ∀ m k : Fin 4,
        (Cs4_B2b k ((![((0 : H), (0 : H)), (0, 1), (0, 2), (1, 2)] m).1)
          ((![((0 : H), (0 : H)), (0, 1), (0, 2), (1, 2)] m).2) : K) = if k = m then 1 else 0 := by
      intro m k; fin_cases m <;> fin_cases k <;> simp [Cs4_B2b, H01Z, E01Z, E02Z, E12Z]
    obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, _, hh_bar⟩ :=
      exclude_fixed_four (Bstd := castBlock B2bZ) (Cs := Cs4_B2b) G 1
        ![(0, 0), (0, 1), (0, 2), (1, 2)] ![] hM hG one_ne_zero hG_alg (algOver_one B0)
        (by rw [one_smul]; exact hBG) (fun i j => algOver_int B0 (B2bZ i j))
        htr hent (fun r => Fin.elim0 r) hv hh
    have hB_bar : (fun i j => residue V ⟨castBlock (K := K) B2bZ i j,
        hV _ (algOver_int B0 (B2bZ i j))⟩) = castBlock B2bZ := by
      funext i j; exact residue_int V (B2bZ i j) _
    rw [hB_bar] at hh_bar
    exact hwbar (hidden4_B2b_Cs4_zero hcbar hh_bar)
  · have hBlam_alg (i j : H) : AlgOver B0 (Blam lam i j) := by
      rw [Blam_eq]
      exact algOver_ofMat3 hlam_alg (algOver_one B0) (algOver_zero B0)
        (algOver_neg (algOver_one B0)) hlam_alg (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) (algOver_one B0) i j
    have hlam2_alg : AlgOver B0 (lam ^ 2 + 1) :=
      algOver_add (by rw [sq]; exact algOver_mul hlam_alg hlam_alg) (algOver_one B0)
    have htr : ∀ m : Fin 4, traceless (castBlock (K := K) (Cs4_Blam m)) := by
      intro m; fin_cases m
      · exact traceless_H01
      · exact traceless_E01
      · exact traceless_E02
      · exact traceless_E20
    have hent : ∀ m k : Fin 4,
        (Cs4_Blam k ((![((0 : H), (0 : H)), (0, 1), (0, 2), (2, 0)] m).1)
          ((![((0 : H), (0 : H)), (0, 1), (0, 2), (2, 0)] m).2) : K) = if k = m then 1 else 0 := by
      intro m k; fin_cases m <;> fin_cases k <;> simp [Cs4_Blam, H01Z, E01Z, E02Z, E20Z]
    have hex : ∀ r : Fin 1, AlgOver B0 (![lam ^ 2 + 1] r) ∧ ![lam ^ 2 + 1] r ≠ 0 := by
      intro r; fin_cases r; exact ⟨hlam2_alg, hlam⟩
    obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, hex_bar, hh_bar⟩ :=
      exclude_fixed_four (Bstd := Blam lam) (Cs := Cs4_Blam) G s
        ![(0, 0), (0, 1), (0, 2), (2, 0)] ![lam ^ 2 + 1] hM hG hs hG_alg hs_alg hBG
        hBlam_alg htr hent hex hv hh
    let lbar : ResidueField V := residue V ⟨lam, hV lam hlam_alg⟩
    have hlbar2 : lbar ^ 2 + 1 ≠ 0 := by
      have h0 := hex_bar 0
      have heq : residue V ⟨lam ^ 2 + 1, hV _ (hex 0).1⟩ = lbar ^ 2 + 1 := by
        have : (⟨lam ^ 2 + 1, hV _ (hex 0).1⟩ : V) = ⟨lam, hV lam hlam_alg⟩ ^ 2 + 1 :=
          Subtype.ext (by simp)
        rw [this, map_add, map_pow, map_one]
      rwa [← heq]
    have hB_bar : (fun i j => residue V ⟨Blam lam i j, hV _ (hBlam_alg i j)⟩) = Blam lbar := by
      funext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hB_bar] at hh_bar
    exact hwbar (hidden4_Blam_Cs4_zero hlbar2 hcbar hh_bar)

/-- **Orbit 3 (`cof3 B0 = 0 ∧ axial B0 ≠ 0`, rank 1)**: ruled out directly via 4 `dcof3` entries. -/
theorem exclude_rank1_5 {B0 T0 : Block K} (hM : CanMove4 B0 T0)
    (hcof : cof3 B0 = 0) (hax : ∃ i, axial B0 i ≠ 0) : False := by
  obtain ⟨G, hG, hBG⟩ := classify_rank1 hcof hax
  let E22K : Block K := ofMat3 0 0 0 0 0 0 0 0 1
  let B1 := unconjB G (castBlock E10Z)
  let B2 := unconjB G (castBlock E12Z)
  let B3 := unconjB G (castBlock E20Z)
  let B4 := unconjB G E22K
  obtain ⟨δ, x, y, z, w, hnz, hB, _⟩ :=
    hM B1 B2 B3 B4 0 0 0 0 traceless_zero traceless_zero traceless_zero traceless_zero
  have hdcof0 : dcof3 B0 (fun i j => δ (B0 i j)) = 0 := by
    funext i j
    have h := congrArg δ (congrFun (congrFun hcof i) j)
    rw [deriv_cof3, Pi.zero_apply, Pi.zero_apply, map_zero] at h
    exact h
  have hM_eq : conjB G (fun i j => δ (B0 i j)) =
      x • castBlock (K := K) E10Z + y • castBlock (K := K) E12Z +
        z • castBlock (K := K) E20Z + w • E22K := by
    have hf : (fun i j => δ (B0 i j)) = x • B1 + y • B2 + z • B3 + w • B4 :=
      funext fun i => funext fun j => hB i j
    rw [hf, conjB_add, conjB_add, conjB_add, conjB_smul, conjB_smul, conjB_smul, conjB_smul,
      conjB_unconjB hG, conjB_unconjB hG, conjB_unconjB hG, conjB_unconjB hG]
  have hd_conj : dcof3 E01K (x • castBlock (K := K) E10Z + y • castBlock (K := K) E12Z +
      z • castBlock (K := K) E20Z + w • E22K) = 0 := by
    rw [← hBG, ← hM_eq, dcof3_conjB, hdcof0]
    funext i j; simp [conjB, matMul3]
  have hE01 : (E01K : Block K) = ofMat3 0 1 0 0 0 0 0 0 0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [E01K, ofMat3]
  have hx : x = 0 := by
    have h := congrFun (congrFun hd_conj 2) 2
    simp only [dcof3, hE01, E22K, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_2, prv_2, Pi.zero_apply] at h
    linear_combination -h
  have hy : y = 0 := by
    have h := congrFun (congrFun hd_conj 2) 0
    simp only [dcof3, hE01, E22K, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_0, nxt_2, prv_0, prv_2, Pi.zero_apply] at h
    linear_combination h
  have hz : z = 0 := by
    have h := congrFun (congrFun hd_conj 1) 2
    simp only [dcof3, hE01, E22K, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_1, nxt_2, prv_1, prv_2, Pi.zero_apply] at h
    linear_combination h
  have hw : w = 0 := by
    have h := congrFun (congrFun hd_conj 1) 0
    simp only [dcof3, hE01, E22K, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_0, nxt_1, prv_0, prv_1, Pi.zero_apply] at h
    linear_combination -h
  simp [hx, hy, hz, hw] at hnz

/-- Helper for Subcase 4a: 3 `B`-proposals kill `x = y = z = 0` (`δ B0 = 0`), leaving `w ≠ 0`
along `unconjT G (castBlock TB4aZ)`. -/
private lemma fixB_4a {B0 T0 Bstd : Block K} {v21 : State21 K} {e : ℕ}
    (G : Block K) (s : K) (extras : Fin e → K)
    (hM : CanMove4 B0 T0) (hdet : det3 B0 = 0) (hsym : cof3 B0 = matT3 (cof3 B0))
    (hG : det3 G ≠ 0) (hs : s ≠ 0)
    (hG_alg : ∀ i j, AlgOver B0 (G i j)) (hs_alg : AlgOver B0 s)
    (hBG : conjB G B0 = s • Bstd) (hBstd_alg : ∀ i j, AlgOver B0 (Bstd i j))
    (hcol2 : ∀ i : H, Bstd i 2 = 0) (hrow2 : ∀ j : H, Bstd 2 j = 0)
    (hcof22 : cof3 Bstd 2 2 ≠ 0)
    (hex : ∀ r, AlgOver B0 (extras r) ∧ extras r ≠ 0)
    (hv21 : v21 ≠ 0) (hh21 : Hidden21L B0 T0 v21) :
    ∃ (V : ValuationSubring K) (hV : ∀ a, AlgOver B0 a → a ∈ V)
      (_ : CharZero (ResidueField V)) (wbar : State21 (ResidueField V)),
      wbar ≠ 0 ∧
      (∀ r, residue V ⟨extras r, hV _ (hex r).1⟩ ≠ 0) ∧
      Hidden21L (fun i j => residue V ⟨Bstd i j, hV _ (hBstd_alg i j)⟩)
        (castBlock TB4aZ) wbar := by
  let E22K : Block K := ofMat3 0 0 0 0 0 0 0 0 1
  let B1 := unconjB G E22K
  let B2 := unconjB G (castBlock E02Z)
  let B3 := unconjB G (castBlock E12Z)
  let T4 := unconjT G (castBlock TB4aZ)
  obtain ⟨δ, x, y, z, w, hnz, hB, hT⟩ :=
    hM B1 B2 B3 0 0 0 0 T4 traceless_zero traceless_zero traceless_zero
      (traceless_unconjT hG traceless_TB4a)
  let Bt := conjB G B0
  let Mt := x • E22K + y • castBlock (K := K) E02Z + z • castBlock (K := K) E12Z
  have hBt_col2 (i : H) : Bt i 2 = 0 := by simp [Bt, hBG, hcol2 i]
  have hBt_row2 (j : H) : Bt 2 j = 0 := by simp [Bt, hBG, hrow2 j]
  have hBt_cof22 : cof3 Bt 2 2 ≠ 0 := by
    have h1 : cof3 Bt 2 2 = s ^ 2 * cof3 Bstd 2 2 := by
      simp only [Bt, hBG, cof3, nxt_2, prv_2, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]; exact mul_ne_zero (pow_ne_zero 2 hs) hcof22
  have hM_eq : conjB G (fun i j => δ (B0 i j)) = Mt := by
    have hf : (fun i j => δ (B0 i j)) = x • B1 + y • B2 + z • B3 := by
      funext i j; simp [hB i j]
    rw [hf, conjB_add, conjB_add, conjB_smul, conjB_smul, conjB_smul,
      conjB_unconjB hG, conjB_unconjB hG, conjB_unconjB hG]
  have hddet0 : ddet3 Bt Mt = 0 := by
    have h0 := congrArg δ hdet
    rw [deriv_det3, map_zero] at h0
    rw [← hM_eq, ddet3_conjB, h0, mul_zero]
  have hx : x = 0 := by
    have h : ddet3 Bt Mt = cof3 Bt 2 2 * x := by
      simp only [ddet3, Mt, E22K, castBlock_E02Z, castBlock_E12Z, ofMat3,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, cof3,
        nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three,
        hBt_col2, hBt_row2]
      ring
    rw [h] at hddet0
    exact (mul_eq_zero.mp hddet0).resolve_left hBt_cof22
  have hdcof_sym : dcof3 Bt Mt = matT3 (dcof3 Bt Mt) := by
    have h0 : dcof3 B0 (fun i j => δ (B0 i j)) = matT3 (dcof3 B0 (fun i j => δ (B0 i j))) := by
      funext i j
      have h := congrArg δ (congrFun (congrFun hsym i) j)
      simpa only [matT3, deriv_cof3] using h
    rw [← hM_eq, dcof3_conjB]
    have hT' (A X : Block K) : matT3 (conjB A X) = conjB A (matT3 X) := by
      unfold conjB
      rw [MovingM2.matT3_matMul3, MovingM2.matT3_matMul3, show matT3 (matT3 A) = A from rfl,
        MovingM2R3.matMul3_assoc]
    rw [hT', ← h0]
  have h20 : dcof3 Bt Mt 2 0 = dcof3 Bt Mt 0 2 := congrFun (congrFun hdcof_sym 2) 0
  have h21 : dcof3 Bt Mt 2 1 = dcof3 Bt Mt 1 2 := congrFun (congrFun hdcof_sym 2) 1
  simp only [dcof3, Mt, hx, zero_smul, zero_add, castBlock_E02Z, castBlock_E12Z, ofMat3,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
    hBt_col2, hBt_row2] at h20 h21
  have hΔ_eq : cof3 Bt 2 2 = Bt 0 0 * Bt 1 1 - Bt 0 1 * Bt 1 0 := by
    simp only [cof3, nxt_2, prv_2]
  have hy : y = 0 := by
    have h : cof3 Bt 2 2 * y = 0 := by rw [hΔ_eq]; linear_combination -Bt 0 0 * h20 - Bt 0 1 * h21
    exact (mul_eq_zero.mp h).resolve_left hBt_cof22
  have hz : z = 0 := by
    have h : cof3 Bt 2 2 * z = 0 := by rw [hΔ_eq]; linear_combination -Bt 1 0 * h20 - Bt 1 1 * h21
    exact (mul_eq_zero.mp h).resolve_left hBt_cof22
  have hw : w ≠ 0 := by simpa [hx, hy, hz] using hnz
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j, hx, hy, hz]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hs_const : δ s = 0 := hs_alg δ hB0_const
  let Ttilde : Block K := s⁻¹ • conjT G T0
  let vtilde : State21 K := conjState21 G v21
  have hh_tilde : Hidden21L Bstd Ttilde vtilde := by
    have h1 : Hidden21L (s • Bstd) (conjT G T0) vtilde := by
      rw [← hBG]; exact Hidden21L_conj G B0 T0 hh21
    have h2 := hidden21L_scale_BT s⁻¹ h1
    have hB_eq : s⁻¹ • (s • Bstd) = Bstd := by
      funext i j; simp [inv_mul_cancel_left₀ hs]
    rwa [hB_eq] at h2
  have hTtilde (i j : H) : δ (Ttilde i j) = (s⁻¹ * w) * castBlock TB4aZ i j := by
    have hd_conj : δ (conjT G T0 i j) = (w • castBlock (K := K) TB4aZ) i j := by
      rw [deriv_conjT_const δ hG_const]
      have hf : (fun a b => δ (T0 a b)) = w • T4 := by funext a b; simp [hT a b]
      rw [hf, conjT_smul, conjT_unconjT hG]
    simp [Ttilde, Derivation.leibniz, deriv_inv_eq_zero hs_const, hd_conj]
    ring
  obtain ⟨V, hV, hcz, wbar, hwbar, hex_bar, hh_bar⟩ :=
    fixedB_pole_limit21_single (C0 := TB4aZ) 0 2 extras
      (fun i j => hBstd_alg i j δ hB0_const) hTtilde rfl
      (mul_ne_zero (inv_ne_zero hs) hw)
      (fun r => ⟨(hex r).1 δ hB0_const, (hex r).2⟩)
      (conjState21_ne_zero hG hv21) hh_tilde
  exact ⟨V, fun a ha => hV a (ha δ hB0_const), hcz, wbar, hwbar, hex_bar, hh_bar⟩

/-- **Orbit 4a (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 = matT3 (cof3 B0) ∧ axial B0 ≠ 0`)**:
closed via `classify_4a_full` + `fixB_4a` + `hidden21L_B4a_par_zero` / `hidden21L_B4a_lam_zero`. -/
theorem exclude_4a_5 [IsAlgClosed K] {B0 T0 : Block K} {v21 : State21 K}
    (hM : CanMove4 B0 T0) (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0)
    (hsym : cof3 B0 = matT3 (cof3 B0)) (hax : ∃ i, axial B0 i ≠ 0)
    (hv21 : v21 ≠ 0) (hh21 : Hidden21L B0 T0 v21) : False := by
  rcases classify_4a_full hdet hcof hsym hax with
      ⟨G, hG, hG_alg, hBG⟩ | ⟨G, s, lam, hG, hs, hlam, hG_alg, hs_alg, hlam_alg, hBG⟩
  · have hcol2 (i : H) : castBlock (K := K) B4aParZ i 2 = 0 := by fin_cases i <;> simp [castBlock, B4aParZ]
    have hrow2 (j : H) : castBlock (K := K) B4aParZ 2 j = 0 := by fin_cases j <;> simp [castBlock, B4aParZ]
    have hcof22 : cof3 (castBlock (K := K) B4aParZ) 2 2 ≠ 0 := by
      simp [cof3, castBlock_B4aParZ, ofMat3, nxt_2, prv_2]
    obtain ⟨V, hV, _, wbar, hwbar, _, hh_bar⟩ :=
      fixB_4a (Bstd := castBlock B4aParZ) G 1 ![] hM hdet hsym hG one_ne_zero hG_alg
        (algOver_one B0) (by rw [one_smul]; exact hBG) (fun i j => algOver_int B0 (B4aParZ i j))
        hcol2 hrow2 hcof22 (fun r => Fin.elim0 r) hv21 hh21
    have hB_bar : (fun i j => residue V ⟨castBlock (K := K) B4aParZ i j,
        hV _ (algOver_int B0 (B4aParZ i j))⟩) = castBlock B4aParZ := by
      funext i j; exact residue_int V (B4aParZ i j) _
    rw [hB_bar] at hh_bar
    exact hwbar (hidden21L_B4a_par_zero hh_bar)
  · have hB4a_alg (i j : H) : AlgOver B0 (B4aLam lam i j) := by
      rw [B4aLam_eq]
      exact algOver_ofMat3 hlam_alg (algOver_one B0) (algOver_zero B0)
        (algOver_neg (algOver_one B0)) hlam_alg (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) (algOver_zero B0) i j
    have hlam2_alg : AlgOver B0 (lam ^ 2 + 1) :=
      algOver_add (by rw [sq]; exact algOver_mul hlam_alg hlam_alg) (algOver_one B0)
    have hcol2 (i : H) : B4aLam lam i 2 = 0 := by fin_cases i <;> rfl
    have hrow2 (j : H) : B4aLam lam 2 j = 0 := by fin_cases j <;> rfl
    have hcof22 : cof3 (B4aLam lam) 2 2 ≠ 0 := by
      have : cof3 (B4aLam lam) 2 2 = lam ^ 2 + 1 := by
        rw [B4aLam_eq]; simp only [cof3, nxt_2, prv_2, ofMat3]; ring
      rwa [this]
    have hex : ∀ r : Fin 1, AlgOver B0 (![lam ^ 2 + 1] r) ∧ ![lam ^ 2 + 1] r ≠ 0 := by
      intro r; fin_cases r; exact ⟨hlam2_alg, hlam⟩
    obtain ⟨V, hV, _, wbar, hwbar, hex_bar, hh_bar⟩ :=
      fixB_4a (Bstd := B4aLam lam) G s ![lam ^ 2 + 1] hM hdet hsym hG hs hG_alg hs_alg hBG
        hB4a_alg hcol2 hrow2 hcof22 hex hv21 hh21
    let lbar : ResidueField V := residue V ⟨lam, hV lam hlam_alg⟩
    have hlbar2 : lbar ^ 2 + 1 ≠ 0 := by
      have h0 := hex_bar 0
      have heq : residue V ⟨lam ^ 2 + 1, hV _ (hex 0).1⟩ = lbar ^ 2 + 1 := by
        have : (⟨lam ^ 2 + 1, hV _ (hex 0).1⟩ : V) = ⟨lam, hV lam hlam_alg⟩ ^ 2 + 1 :=
          Subtype.ext (by simp)
        rw [this, map_add, map_pow, map_one]
      rwa [← heq]
    have hB_bar : (fun i j => residue V ⟨B4aLam lam i j, hV _ (hB4a_alg i j)⟩) = B4aLam lbar := by
      funext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hB_bar] at hh_bar
    exact hwbar (hidden21L_B4a_lam_zero hlbar2 hh_bar)

/-- **Orbit 4b (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0) ∧ trBtAdj B0 ≠ 0`)**:
differentiating `det3 = 0` kills `x = 0`, then `fixedB_pole_limit4` + `hidden4_Brk2_Cs3_zero` closes it. -/
theorem exclude_4b_5 {B0 T0 : Block K} {v : Mixed.State K} (hM : CanMove4 B0 T0)
    (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0) (hnsym : cof3 B0 ≠ matT3 (cof3 B0))
    (htr : trBtAdj B0 ≠ 0) (hv : v ≠ 0) (hh : Hidden4 B0 T0 v) : False := by
  obtain ⟨G, γ', hG, hγ', hG_alg, hγ'_alg, hBG⟩ := classify_4b hdet hcof hnsym htr
  let B1 := unconjB G (castBlock E20Z)
  let T2 := unconjT G (castBlock (Cs3_Brk2 0))
  let T3 := unconjT G (castBlock (Cs3_Brk2 1))
  let T4 := unconjT G (castBlock (Cs3_Brk2 2))
  obtain ⟨δ, x, y, z, w, hnz, hB, hT⟩ := hM B1 0 0 0 0 T2 T3 T4 traceless_zero
    (traceless_unconjT hG traceless_H12)
    (traceless_unconjT hG traceless_E02)
    (traceless_unconjT hG traceless_E10)
  have hx : x = 0 := by
    have h0 := congrArg δ hdet
    rw [deriv_det3, map_zero] at h0
    have hM_eq : conjB G (fun i j => δ (B0 i j)) = x • castBlock (K := K) E20Z := by
      have hf : (fun i j => δ (B0 i j)) = x • B1 := by funext i j; simp [hB i j]
      rw [hf, conjB_smul, conjB_unconjB hG]
    have hdd : ddet3 (γ' • castBlock (K := K) Brk2Z) (x • castBlock (K := K) E20Z) = 0 := by
      rw [← hBG, ← hM_eq, ddet3_conjB, h0, mul_zero]
    have hval : ddet3 (γ' • castBlock (K := K) Brk2Z) (x • castBlock (K := K) E20Z) = -(γ' ^ 2 * x) := by
      simp only [ddet3, cof3, Pi.smul_apply, smul_eq_mul, castBlock_Brk2Z, castBlock_E20Z, ofMat3,
        nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three]
      ring
    rw [hval] at hdd
    exact (mul_eq_zero.mp (neg_eq_zero.mp hdd)).resolve_left (pow_ne_zero 2 hγ')
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j, hx]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hγ'_const : δ γ' = 0 := hγ'_alg δ hB0_const
  have hyzw : y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 := by simpa [hx] using hnz
  let Ttilde : Block K := γ'⁻¹ • conjT G T0
  let vtilde : Mixed.State K := conjState G v
  have hh_tilde : Hidden4 (castBlock Brk2Z) Ttilde vtilde := by
    have h1 : Hidden4 (γ' • castBlock Brk2Z) (conjT G T0) vtilde := by
      rw [← hBG]; exact hidden4_conj G B0 T0 hh
    have h2 := hidden4_scale_BT γ'⁻¹ h1
    have hB_eq : γ'⁻¹ • (γ' • castBlock (K := K) Brk2Z) = castBlock Brk2Z := by
      funext i j; simp [inv_mul_cancel_left₀ hγ']
    rwa [hB_eq] at h2
  let cvec : Fin 3 → K := ![γ'⁻¹ * y, γ'⁻¹ * z, γ'⁻¹ * w]
  have hTtilde (i j : H) : δ (Ttilde i j) = ∑ m : Fin 3, cvec m * (Cs3_Brk2 m i j : K) := by
    have hd_conj : δ (conjT G T0 i j) =
        (y • castBlock (K := K) (Cs3_Brk2 0) + z • castBlock (K := K) (Cs3_Brk2 1) +
          w • castBlock (K := K) (Cs3_Brk2 2)) i j := by
      rw [deriv_conjT_const δ hG_const]
      have hf : (fun a b => δ (T0 a b)) = y • T2 + z • T3 + w • T4 := by
        funext a b; simp [hT a b]
      rw [hf, conjT_add, conjT_add, conjT_smul, conjT_smul, conjT_smul,
        conjT_unconjT hG, conjT_unconjT hG, conjT_unconjT hG]
    simp [Ttilde, Derivation.leibniz, deriv_inv_eq_zero hγ'_const,
      hd_conj, Fin.sum_univ_three, cvec, castBlock]
    ring
  have hent (m : Fin 3) :
      δ (Ttilde ((![((1 : H), (1 : H)), (0, 2), (1, 0)] m).1)
        ((![((1 : H), (1 : H)), (0, 2), (1, 0)] m).2)) = cvec m := by
    fin_cases m <;> simp [hTtilde, Fin.sum_univ_three, Cs3_Brk2, H12Z, E02Z, E10Z, cvec]
  have hc_ne : ∃ m : Fin 3, cvec m ≠ 0 := by
    rcases hyzw with hy | hz | hw
    · exact ⟨0, mul_ne_zero (inv_ne_zero hγ') hy⟩
    · exact ⟨1, mul_ne_zero (inv_ne_zero hγ') hz⟩
    · exact ⟨2, mul_ne_zero (inv_ne_zero hγ') hw⟩
  obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, _, hh_bar⟩ :=
    fixedB_pole_limit4 (Cs := Cs3_Brk2) (entries := ![(1, 1), (0, 2), (1, 0)]) (extras := ![])
      (fun i j => by simp [castBlock]) hTtilde hent hc_ne (fun r => Fin.elim0 r)
      (conjState_ne_zero hG hv) hh_tilde
  have hB_bar : (fun i j => residue V ⟨castBlock (K := K) Brk2Z i j,
      hV (castBlock (K := K) Brk2Z i j) (by simp [castBlock])⟩) = castBlock Brk2Z := by
    funext i j; exact residue_int V (Brk2Z i j) _
  rw [hB_bar] at hh_bar
  exact hwbar (hidden4_Brk2_Cs3_zero hcbar hh_bar)

/-- **Orbit 4c (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0) ∧ trBtAdj B0 = 0`)**:
differentiating `det3 = 0` and `trBtAdj = 0` kills `x = y = 0`, and differentiating BOTH
`conjT G T0 1 0 = 0` and `conjT G T0 1 2 = 0` (from `B4c_covariant_zero`) kills `z = w = 0`. -/
theorem exclude_4c_5 {B0 T0 : Block K} (hM : CanMove4 B0 T0)
    (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0) (hnsym : cof3 B0 ≠ matT3 (cof3 B0))
    (htr : trBtAdj B0 = 0)
    (hR3 : test B0 (axial B0) = 0 →
      ∃ z : Mixed.State K, z ≠ 0 ∧ Hidden B0 T0 z ∧ MovingM2R3.R3Symm B0 T0 z) : False := by
  obtain ⟨G, hG, hG_alg, hBG⟩ := classify_4c hdet hcof hnsym htr
  have hax0 : test B0 (axial B0) = 0 := by
    have h := test_axial_conjB G B0
    rw [hBG, test_axial_B4c] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hG)
  obtain ⟨w0, hw0_ne, hw0_hid, hw0_r3⟩ := hR3 hax0
  obtain ⟨hT10, hT12⟩ := B4c_covariant_zero hG hBG hw0_ne hw0_hid hw0_r3
  let B1 := unconjB G (castBlock E20Z)
  let B2 := unconjB G (castBlock E02Z)
  let T3 := unconjT G (castBlock E10Z)
  let T4 := unconjT G (castBlock E12Z)
  obtain ⟨δ, x, y, z, w, hnz, hB, hT⟩ := hM B1 B2 0 0 0 0 T3 T4
    traceless_zero traceless_zero
    (traceless_unconjT hG traceless_E10) (traceless_unconjT hG traceless_E12)
  have hM_eq : conjB G (fun i j => δ (B0 i j)) =
      x • castBlock (K := K) E20Z + y • castBlock (K := K) E02Z := by
    have hf : (fun i j => δ (B0 i j)) = x • B1 + y • B2 := by funext i j; simp [hB i j]
    rw [hf, conjB_add, conjB_smul, conjB_smul, conjB_unconjB hG, conjB_unconjB hG]
  have hx : x = 0 := by
    have h0 := congrArg δ hdet
    rw [deriv_det3, map_zero] at h0
    have hdd : ddet3 B4c (x • castBlock (K := K) E20Z + y • castBlock (K := K) E02Z) = 0 := by
      rw [← hBG, ← hM_eq, ddet3_conjB, h0, mul_zero]
    have hval : ddet3 B4c (x • castBlock (K := K) E20Z + y • castBlock (K := K) E02Z) = x := by
      simp only [ddet3, cof3, B4c_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        castBlock_E20Z, castBlock_E02Z, ofMat3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
        Fin.sum_univ_three]
      ring
    rwa [hval] at hdd
  have hy : y = 0 := by
    have h0 := congrArg δ htr
    rw [deriv_trBtAdj, map_zero] at h0
    have hdt : dtrBtAdj B4c (y • castBlock (K := K) E02Z) = 0 := by
      have hM_y : conjB G (fun i j => δ (B0 i j)) = y • castBlock (K := K) E02Z := by
        simpa [hx] using hM_eq
      rw [← hBG, ← hM_y, dtrBtAdj_conjB, h0, mul_zero]
    have hval : dtrBtAdj B4c (y • castBlock (K := K) E02Z) = y := by
      simp only [dtrBtAdj, cof3, dcof3, B4c_eq, Pi.smul_apply, smul_eq_mul,
        castBlock_E02Z, ofMat3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three]
      ring
    rwa [hval] at hdt
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j, hx, hy]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hfT : (fun a b => δ (T0 a b)) = z • T3 + w • T4 := by funext a b; simp [hT a b]
  have hT_conj : conjT G (fun a b => δ (T0 a b)) =
      z • castBlock (K := K) E10Z + w • castBlock (K := K) E12Z := by
    rw [hfT, conjT_add, conjT_smul, conjT_smul, conjT_unconjT hG, conjT_unconjT hG]
  have hz : z = 0 := by
    have h0 := congrArg δ hT10
    rw [deriv_conjT_const δ hG_const, map_zero, hT_conj] at h0
    simpa [castBlock_E10Z, castBlock_E12Z, ofMat3] using h0
  have hw : w = 0 := by
    have h0 := congrArg δ hT12
    rw [deriv_conjT_const δ hG_const, map_zero, hT_conj] at h0
    simpa [castBlock_E10Z, castBlock_E12Z, ofMat3] using h0
  simp [hx, hy, hz, hw] at hnz

end SimpleRoot5

/-! ### 4. Complete Stationary Exclusion, Moving-Prime Exclusion, and Persistence Reduction -/

section CompleteMoving5

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
variable {d : ℕ} {A : Adapter p ν} (B : Quadratic.Board A ξ d)

/-- **Complete Stationary-Ratio Exclusion (M2) at `loss = 5`** (`11 ≤ n`, `0 < q`, `[IsAlgClosed K]`):
eliminates every stationary projective ratio (`atAxis = 0`) at a Poisson-closed prime. -/
theorem no_stationary_loss5 [IsAlgClosed K] (k : Bool) (r : K)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 5) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : Quadratic.RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r)
    (hz : ∀ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i = 0) : False := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, hEv, hD⟩ := hamilton_with_pulse hd hj (he k) (he (!k))
  obtain ⟨v4, hv4_ne, hv4_hid⟩ := stationary_witness4 hd hEv hz
  obtain ⟨v21, hv21_ne, hv21_hid⟩ := stationary_witness21L hd hEv hD hz
  have hz_quad : ∀ i, quadLine (info B k) r i = 0 := by
    simpa only [info, read_axis anti] using hz
  by_cases hsl : ∀ i : H, Mixed.slope (info B k) r i = 0
  · exact no_repeated_root_loss5 B k r hn hq h hf hz_quad hsl hv21_ne hv21_hid
  · push Not at hsl
    have hM : CanMove4 (blockB B k r) (blockT B k r) :=
      canMove4_of_board B k r hn hq h hf hz_quad hsl
    have hax : ∃ i : H, axial (blockB B k r) i ≠ 0 := by
      obtain ⟨i, hi⟩ := hsl
      exact ⟨i, by rwa [axial_blockB_eq_slope]⟩
    let B0 := blockB B k r
    let T0 := blockT B k r
    by_cases hdet : det3 B0 ≠ 0
    · exact exclude_invertible5 hM hdet hax hv4_ne hv4_hid
    · push Not at hdet
      by_cases hcof : cof3 B0 = 0
      · exact exclude_rank1_5 hM hcof hax
      · by_cases hsym : cof3 B0 = matT3 (cof3 B0)
        · exact exclude_4a_5 hM hdet hcof hsym hax hv21_ne hv21_hid
        · by_cases htr : trBtAdj B0 ≠ 0
          · exact exclude_4b_5 hM hdet hcof hsym htr hv4_ne hv4_hid
          · push Not at htr
            exact exclude_4c_5 hM hdet hcof hsym htr fun hax0 =>
              stationary_witness_R3 anti hd hEv hD (he (!k)) hz hax0

/-- Neither a varying ratio nor a stationary ratio can occur at a loss-5 Poisson-closed prime. -/
theorem no_direction_loss5 [IsAlgClosed K] (k : Bool) (r : K)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 5) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : Quadratic.RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r) : False := by
  by_cases hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i ≠ 0
  · exact no_moving_loss5 B k r hn hq h hf hj hd hh
  · push Not at hh
    exact no_stationary_loss5 B k r hn hq h hf hj hd hh

include B in
/-- Exclusion of any Poisson-closed prime through the characteristic point at `loss = 5` (`11 ≤ n`). -/
theorem exclude_loss5 [IsAlgClosed K] {J : Ideal (Quadratic.RingS n q)}
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 5) (hf : Slice.Freedom p ξ)
    (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hj : Quadratic.Closed (horizontal q) J)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) : False := by
  obtain ⟨E, hE, w, hw, _⟩ := fraction_at J hp
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (Quadratic.RingS n q))).injective).mp inferInstance
  have ht : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker, hw]; exact hs s
  have hn' : w B.Z.det ≠ 0 := fun he => B.determinant (hl (by rw [← hw]; exact he))
  obtain ⟨x, y, hu, he⟩ := B.reduce w hn' ht
  have hm (i j) : w (column B false i) * w (column B true j) =
      w (column B false j) * w (column B true i) := by
    unfold Mixed.column
    rcases hu with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w (B.out j true) * he i - w (B.out i true) * he j
    · apply mul_left_cancel₀ hb
      linear_combination w (B.out i false) * he j - w (B.out j false) * he i
  have hv : ∃ i, w (column B false i) ≠ 0 ∨ w (column B true i) ≠ 0 := by
    by_contra! hh
    have hz (j) : column B false j ∈ J := by rw [← hw]; exact (hh j).1
    have hu' (j) : column B true j ∈ J := by rw [← hw]; exact (hh j).2
    have h1 : (info B false).1 = 0 := by
      funext i; exact hl (hj _ (hz (nxt i)) _ (hz (prv i)))
    have h2 : (info B false).2.1 = 0 := by
      funext i j; exact hl (hj _ (hz i) _ (hu' j))
    have h3 : (info B false).2.2 = 0 := by
      funext i; exact hl (hj _ (hu' (nxt i)) _ (hu' (prv i)))
    exact (Six.lift B false 0 hn hq h hf).plain.no_zero h1 h2 h3
  rw [← hw] at hj hl
  rcases orient hl hm hv with ⟨u, r, hd⟩ | ⟨u, r, hd⟩
  · exact no_direction_loss5 B false r hn hq h hf hj hd
  · exact no_direction_loss5 B true r hn hq h hf hj hd

end CompleteMoving5

/-! ### 5. Top-Level Moving-Branch Exclusion and Persistence Reduction (`11 → 67` & `InLoss5Region`) -/

section Boundary5

/-- **Unconditional Moving-Prime Exclusion across `InLoss5Region`** (`11 ≤ n, slots n < q,
n ≤ 2(q - slots n) + 9`, covering `11 → 67`, `13 → 93`, and `n = 2r + 9, q = slots n + r`). -/
theorem no_displacement_loss5 : TargetNoDisplacementLoss5 := by
  intro n q P hreg hp hb ht hi
  have hu : 2 * n ≤ q := two_mul_le_of_loss5 hreg.1 hreg.2.1
  obtain ⟨K, hK, _, _, w, z, ν, hν, A, b, c, t, hf, hz', hbc, hc, Q, hQ, hl⟩ :=
    Mixed.displace_closed (by have := hreg.1; omega) hreg.2.1 hu hp hb ht hi
  have hg := room5_of_loss5 hreg hbc hc hz' (hf.fixed A)
  obtain ⟨d, _, ⟨B⟩⟩ := hg.board (by have := hreg.1; omega)
  apply exclude_loss5 B hreg.1 (by have := hreg.2.1; omega) hg hf (Slice.prime _ hQ.1.1) hl
  · exact fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute
  intro s
  rw [A.sub]
  exact minor_vanishes system hQ _ _ (A.normal_c s)

/-- Specialization of `no_displacement_loss5` to `11 → 67`. -/
theorem no_displacement_11_67 : TargetNoDisplacement11_67 :=
  fun hp hb ht hi => no_displacement_loss5 ⟨by decide, by decide, by decide⟩ hp hb ht hi

/-- **Persistence Reduction across `InLoss5Region`**: any failure of original `Case42 n q`
anywhere in `InLoss5Region` must be persistent (`Coisotropic.Persistent n q`). -/
theorem persistent_only_loss5 : TargetPersistentOnlyLoss5 := by
  intro n q hreg hfail
  rcases split_of_loss5 hreg hfail with hpers | ⟨P, hp, hI, ht, hi⟩
  · exact hpers
  · exact False.elim (no_displacement_loss5 hreg hp hI ht hi)

/-- Specialization of `persistent_only_loss5` to the full loss-five boundary
`n = 2r + 9, q = slots n + r (r ≥ 1)`. -/
theorem persistent_only_loss5_boundary : TargetPersistentOnlyLoss5Boundary := by
  intro r hr
  apply persistent_only_loss5 (loss5BoundaryN r) (loss5BoundaryQ r)
  refine ⟨?_, ?_, ?_⟩
  · unfold loss5BoundaryN; omega
  · unfold loss5BoundaryQ; omega
  · unfold loss5BoundaryQ
    rw [Nat.add_sub_cancel_left]
    unfold loss5BoundaryN
    omega

/-- **At `11 → 67`, any failure of original `Case42 11 67` must be persistent**. -/
theorem eleven_sixty_seven_persistent_only : TargetPersistentOnly11_67 :=
  persistent_only_loss5 11 67 ⟨by decide, by decide, by decide⟩

/-- **At `11 → 67`, any failure of `Case42 11 67` forces `¬Dilation.Lift 11 67`**. -/
theorem eleven_sixty_seven_not_dilation_lift : TargetNotDilationLift11_67 := fun hfail =>
  (Dilation.persistent_iff (by decide) (by decide) (by decide)).mp
    (eleven_sixty_seven_persistent_only hfail)

/-- **Reduction to `Dilation.Lift 11 67`**: a single flat-surviving universal multiplier at
`11 → 67` implies the full original `Gromov.Curved.Case42 11 67`. -/
theorem case42_11_67_of_dilation_lift : TargetCase42OfDilationLift11_67 := fun hlift =>
  Classical.byContradiction fun hfail => eleven_sixty_seven_not_dilation_lift hfail hlift

/-- **Nonlinear upgrade**: `Dilation.Lift 11 67` implies `NonlinearCase42 11 67` via `case42_nonlinear`. -/
theorem nonlinear_case42_11_67_of_dilation_lift : TargetNonlinearOfDilationLift11_67 :=
  fun hlift => case42_nonlinear (case42_11_67_of_dilation_lift hlift)

end Boundary5

end Gromov.CurvedNonlinear.Eleven
end
