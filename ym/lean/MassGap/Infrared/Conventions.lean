module

public import MassGap.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

def hermGen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pauli a

def antiHermGen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • hermGen a

def hermMat (v : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (v a : ℂ) • hermGen a

def antiHermMat (v : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (v a : ℂ) • antiHermGen a

lemma antiHermMat_eq_neg_I_smul (v : Vec 3) :
    antiHermMat v = (-Complex.I) • hermMat v := by
  simp only [antiHermMat, antiHermGen, hermMat, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

theorem trace_hermGen_mul (a b : Fin 3) :
    Matrix.trace (hermGen a * hermGen b) = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [hermGen, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  simp [Complex.I_sq]
  ring

theorem trace_hermMat_sq (v : Vec 3) :
    Matrix.trace (hermMat v * hermMat v) = (((1 / 2 : ℝ) * ∑ a : Fin 3, (v a) ^ 2 : ℝ) : ℂ) := by
  have h0 : Matrix.trace (hermMat v * hermMat v) =
      ∑ a : Fin 3, ∑ b : Fin 3, (v a : ℂ) * (v b : ℂ) * Matrix.trace (hermGen a * hermGen b) := by
    unfold hermMat
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  rw [h0]
  simp only [trace_hermGen_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  push_cast
  simp only [Fin.sum_univ_three]
  ring

theorem trace_antiHermMat_sq (v : Vec 3) :
    -Matrix.trace (antiHermMat v * antiHermMat v) = Matrix.trace (hermMat v * hermMat v) := by
  rw [antiHermMat_eq_neg_I_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [hI]
  ring

theorem antiHermMat_comm (u v : Vec 3) :
    antiHermMat u * antiHermMat v - antiHermMat v * antiHermMat u =
      antiHermMat (su2Bracket u v) := by
  ext i j
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
  fin_cases i <;> fin_cases j <;>
    simp [antiHermMat, antiHermGen, hermGen, pauli, su2Bracket, Fin.sum_univ_three] <;>
    (ring_nf; simp only [Complex.I_sq, hI3]; ring)

theorem hermMat_neg_I_comm (u v : Vec 3) :
    (-Complex.I) • (hermMat u * hermMat v - hermMat v * hermMat u) =
      hermMat (su2Bracket u v) := by
  have h := antiHermMat_comm u v
  rw [antiHermMat_eq_neg_I_smul u, antiHermMat_eq_neg_I_smul v,
    antiHermMat_eq_neg_I_smul (su2Bracket u v)] at h
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, neg_one_smul] at h
  have h2 := congrArg (fun M => Complex.I • M) h
  simp only [smul_sub, smul_neg, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h2
  rw [← h2]
  simp only [smul_sub, neg_smul, sub_neg_eq_add, neg_add_eq_sub]

def fieldStrengthHerm (dA_ij dA_ji A_i A_j : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMat dA_ij - hermMat dA_ji -
    Complex.I • (hermMat A_i * hermMat A_j - hermMat A_j * hermMat A_i)

def fieldStrengthAntiHerm (dA_ij dA_ji A_i A_j : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  antiHermMat dA_ij - antiHermMat dA_ji +
    (antiHermMat A_i * antiHermMat A_j - antiHermMat A_j * antiHermMat A_i)

def fieldStrengthVec (dA_ij dA_ji A_i A_j : Vec 3) : Vec 3 :=
  fun a => dA_ij a - dA_ji a + su2Bracket A_i A_j a

theorem fieldStrengthHerm_eq (dA_ij dA_ji A_i A_j : Vec 3) :
    fieldStrengthHerm dA_ij dA_ji A_i A_j = hermMat (fieldStrengthVec dA_ij dA_ji A_i A_j) := by
  unfold fieldStrengthHerm fieldStrengthVec
  have hc := hermMat_neg_I_comm A_i A_j
  rw [sub_eq_add_neg, ← neg_smul, hc]
  ext p q
  simp only [hermMat, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Fin.sum_univ_three]
  ring

theorem fieldStrengthAntiHerm_eq (dA_ij dA_ji A_i A_j : Vec 3) :
    fieldStrengthAntiHerm dA_ij dA_ji A_i A_j =
      antiHermMat (fieldStrengthVec dA_ij dA_ji A_i A_j) := by
  unfold fieldStrengthAntiHerm fieldStrengthVec
  rw [antiHermMat_comm]
  ext p q
  simp only [antiHermMat, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Fin.sum_univ_three]
  ring

theorem fieldStrength_trace_translation (dA_ij dA_ji A_i A_j : Vec 3) :
    -Matrix.trace (fieldStrengthAntiHerm dA_ij dA_ji A_i A_j *
        fieldStrengthAntiHerm dA_ij dA_ji A_i A_j) =
      Matrix.trace (fieldStrengthHerm dA_ij dA_ji A_i A_j *
        fieldStrengthHerm dA_ij dA_ji A_i A_j) ∧
    Matrix.trace (fieldStrengthHerm dA_ij dA_ji A_i A_j *
        fieldStrengthHerm dA_ij dA_ji A_i A_j) =
      (((1 / 2 : ℝ) * ∑ a : Fin 3, (fieldStrengthVec dA_ij dA_ji A_i A_j a) ^ 2 : ℝ) : ℂ) := by
  rw [fieldStrengthAntiHerm_eq, fieldStrengthHerm_eq]
  exact ⟨trace_antiHermMat_sq _, trace_hermMat_sq _⟩

theorem gnls_current_gauge_invariant {N : ℕ}
    (U dU V dV dVstar A : Matrix (Fin N) (Fin N) ℂ)
    (hV : Vᴴ * V = 1) (hV_prod : V * dVstar + dV * Vᴴ = 0) :
    let U' := V * U
    let dU' := dV * U + V * dU
    let A' := V * A * Vᴴ + V * dVstar
    U'ᴴ * (dU' + A' * U') = Uᴴ * (dU + A * U) := by
  dsimp only
  have h1 : (V * dVstar + dV * Vᴴ) * (V * U) = 0 := by rw [hV_prod, Matrix.zero_mul]
  have h2 : V * dVstar * (V * U) + dV * U = 0 := by
    have hassoc : (V * dVstar + dV * Vᴴ) * (V * U) =
        V * dVstar * (V * U) + dV * (Vᴴ * V) * U := by
      simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hassoc, hV, Matrix.mul_one] at h1
    exact h1
  have h3 : V * A * Vᴴ * (V * U) = V * (A * U) := by
    calc V * A * Vᴴ * (V * U) = V * A * (Vᴴ * V) * U := by simp only [Matrix.mul_assoc]
      _ = V * (A * U) := by rw [hV, Matrix.mul_one, Matrix.mul_assoc]
  have h4 : (dV * U + V * dU) + (V * A * Vᴴ + V * dVstar) * (V * U) =
      V * (dU + A * U) := by
    rw [Matrix.add_mul, h3, Matrix.mul_add]
    have hsum : dV * U + V * dU + (V * (A * U) + V * dVstar * (V * U)) =
        (V * dVstar * (V * U) + dV * U) + (V * dU + V * (A * U)) := by abel
    rw [hsum, h2, zero_add]
  rw [h4, Matrix.conjTranspose_mul, Matrix.mul_assoc Uᴴ Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV,
    Matrix.one_mul]

theorem gnls_integrand_antiHerm_nonneg {N : ℕ}
    (U dU dUstar A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ = -A) (hdUstar : dUᴴ = dUstar) (hU_prod : Uᴴ * dU + dUstar * U = 0) :
    let J := Uᴴ * (dU + A * U)
    Jᴴ = -J ∧
    (-Matrix.trace (J * J)).re = ∑ p : Fin N, ∑ q : Fin N, ‖J p q‖ ^ 2 ∧
    0 ≤ (-Matrix.trace (J * J)).re := by
  dsimp only
  set J := Uᴴ * (dU + A * U)
  have hJ : Jᴴ = -J := by
    dsimp only [J]
    rw [Matrix.mul_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdUstar, hA]
    have h1 : dUstar * U = -(Uᴴ * dU) := eq_neg_of_add_eq_zero_right hU_prod
    rw [h1]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_rev, add_comm]
  have htr : -Matrix.trace (J * J) = Matrix.trace (Jᴴ * J) := by
    rw [hJ, Matrix.neg_mul, Matrix.trace_neg]
  have hre : (-Matrix.trace (J * J)).re = ∑ p : Fin N, ∑ q : Fin N, ‖J p q‖ ^ 2 := by
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq]
    simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    ring
  refine ⟨hJ, hre, ?_⟩
  rw [hre]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _

theorem cornwall_strict_expansion_mass {M g m3 g3 : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hm3 : 0 < m3) (hg3 : 0 < g3)
    (hMass : 2 * M / g ^ 2 = m3 ^ 2 / g3 ^ 2)
    (hMag : 1 / (2 * M * g ^ 2) = 1 / (2 * g3 ^ 2)) :
    g3 ^ 2 = M * g ^ 2 ∧ m3 = Real.sqrt 2 * M := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  have hg32 : 0 < g3 ^ 2 := sq_pos_of_pos hg3
  have h1 : g3 ^ 2 = M * g ^ 2 := by
    have hcross : 2 * g3 ^ 2 = 2 * M * g ^ 2 := by
      have := (div_eq_div_iff (by positivity) (by positivity)).mp hMag
      linarith
    linarith
  have h2 : m3 ^ 2 = 2 * M ^ 2 := by
    rw [h1] at hMass
    have := (div_eq_div_iff hg2.ne' (by positivity)).mp hMass
    nlinarith
  refine ⟨h1, ?_⟩
  have hsq : (Real.sqrt 2 * M) ^ 2 = m3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2]
  have hnonneg : 0 ≤ Real.sqrt 2 * M := by positivity
  nlinarith [hsq, hm3, hnonneg]

theorem cornwall_Z_matching_eq43 {M g Z m3 g3 : ℝ}
    (hM : 0 < M) (hg : 0 < g) (_hZ : 0 < Z) (_hm3 : 0 < m3) (hg3 : 0 < g3) :
    (2 * Z * M / g ^ 2 = m3 ^ 2 / g3 ^ 2 ∧ Z / (M * g ^ 2) = 1 / (2 * g3 ^ 2)) ↔
      (Z * M / g ^ 2 = m3 ^ 2 / (2 * g3 ^ 2) ∧ g ^ 2 = 2 * Z * g3 ^ 2 / M) := by
  have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg).ne'
  have hg32 : g3 ^ 2 ≠ 0 := (sq_pos_of_pos hg3).ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp [hg2, hg32] at h1 ⊢
      linarith
    · field_simp [hM.ne', hg2, hg32] at h2 ⊢
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp [hg2, hg32] at h1 ⊢
      linarith
    · field_simp [hM.ne', hg2, hg32] at h2 ⊢
      linarith

theorem cornwall_Z_implies_m3_eq_M {M g Z m3 g3 : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hZ : 0 < Z) (hm3 : 0 < m3) (hg3 : 0 < g3)
    (h43 : Z * M / g ^ 2 = m3 ^ 2 / (2 * g3 ^ 2) ∧ g ^ 2 = 2 * Z * g3 ^ 2 / M) :
    m3 = M ∧ g ^ 2 = 2 * Z * g3 ^ 2 / m3 := by
  have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg).ne'
  have hg32 : g3 ^ 2 ≠ 0 := (sq_pos_of_pos hg3).ne'
  have hsq : m3 ^ 2 = M ^ 2 := by
    have h1 := h43.1
    have h2 := h43.2
    field_simp [hg2, hg32] at h1
    field_simp [hM.ne'] at h2
    have hprod : m3 ^ 2 * (2 * Z * g3 ^ 2) = M ^ 2 * (2 * Z * g3 ^ 2) := by
      calc m3 ^ 2 * (2 * Z * g3 ^ 2) = m3 ^ 2 * (g ^ 2 * M) := by rw [← h2]
        _ = (g ^ 2 * m3 ^ 2) * M := by ring
        _ = (Z * M * 2 * g3 ^ 2) * M := by rw [← h1]
        _ = M ^ 2 * (2 * Z * g3 ^ 2) := by ring
    exact mul_right_cancel₀ (by positivity : (2 * Z * g3 ^ 2 : ℝ) ≠ 0) hprod
  have hm : m3 = M := by nlinarith
  exact ⟨hm, hm ▸ h43.2⟩

theorem cornwall_Z_cannot_match_taylor {M Z : ℝ} (hM : 0 < M) :
    ¬ (Z * M = M ∧ Z / M = 1 / (2 * M)) ∧
    ¬ (Z ^ 2 * M ^ 2 = M ^ 2 ∧ 2 * Z ^ 2 = 1) := by
  constructor
  · rintro ⟨h0, h2⟩
    have hz1 : Z = 1 := mul_right_cancel₀ hM.ne' (by linarith)
    rw [hz1] at h2
    field_simp [hM.ne'] at h2
    norm_num at h2
  · rintro ⟨h0, h2⟩
    have hzsq : Z ^ 2 = 1 := mul_right_cancel₀ (sq_pos_of_pos hM).ne' (by linarith)
    linarith

theorem cornwall_abelian_fse_defects {M Z k : ℝ} (hM : M ≠ 0) :
    (M + k ^ 2 / (2 * M)) ^ 2 - (M ^ 2 + k ^ 2) = k ^ 4 / (4 * M ^ 2) ∧
    (Z / M * (M ^ 2 + k ^ 2)) ^ 2 - (M ^ 2 + k ^ 2) =
      (Z ^ 2 - 1) * M ^ 2 + (2 * Z ^ 2 - 1) * k ^ 2 + Z ^ 2 / M ^ 2 * k ^ 4 := by
  constructor <;> field_simp [hM] <;> ring

end YMMassGap.Infrared
