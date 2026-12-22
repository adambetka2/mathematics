module

public import MassGap.QuantumRigidity.SUNAlgebra
public import MassGap.QuantumRigidity.GeneralVacuum
public import MassGap.QuantumRigidity.ReciprocalRigidity
public import MassGap.QuantumRigidity.ZNFluxThermal
public import MassGap.Final

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Complex Real Filter Topology Finset Matrix MeasureTheory Set
open YMMassGap.Bending YMMassGap.Vacuum YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.ZNFluxThermal
open Gromov.Quantum.FluxPair Gromov.Quantum.RigidityFeedback.FluxPairSharp
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE
open scoped Matrix

namespace YMMassGap.QuantumRigidity.ThermalVacuumBridge

def hermDefect {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) - ((1 / 2 : ℂ) • (U + Uᴴ))

def antiHermPart {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (U - Uᴴ)

def hsNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2

lemma hsNormSq_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ hsNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hermDefect_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    (hermDefect U)ᴴ = hermDefect U := by
  unfold hermDefect
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp
  rw [hhalf]

lemma antiHermPart_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    (antiHermPart U)ᴴ = -antiHermPart U := by
  unfold antiHermPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp
  rw [hhalf, ← smul_neg, neg_sub]

theorem unitary_defect_identity {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (2 : ℂ) • hermDefect U - (antiHermPart U)ᴴ * antiHermPart U =
      hermDefect U * hermDefect U := by
  rw [antiHermPart_conjTranspose]
  unfold hermDefect antiHermPart
  simp only [smul_sub, smul_add, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hU1, hU2, Matrix.neg_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

lemma trace_conjTranspose_mul_self_re {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (Mᴴ * M)).re = hsNormSq M := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma trace_conjTranspose_mul_self_eq_hs {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (Mᴴ * M) = (hsNormSq M : ℂ) := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  push_cast; rfl

theorem unitary_hs_defect_eq {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    hsNormSq (antiHermPart U) + hsNormSq (hermDefect U) =
      2 * ((N : ℝ) - (Matrix.trace U).re) := by
  have hid := congrArg (fun M => (Matrix.trace M).re) (unitary_defect_identity U hU1 hU2)
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re] at hid
  rw [trace_conjTranspose_mul_self_re] at hid
  have hA2 : (Matrix.trace (hermDefect U * hermDefect U)).re = hsNormSq (hermDefect U) := by
    have hAeq : hermDefect U * hermDefect U = (hermDefect U)ᴴ * hermDefect U := by
      rw [hermDefect_conjTranspose]
    rw [hAeq]
    exact trace_conjTranspose_mul_self_re (hermDefect U)
  rw [hA2] at hid
  have htrA : ((2 : ℂ) • Matrix.trace (hermDefect U)).re = 2 * ((N : ℝ) - (Matrix.trace U).re) := by
    unfold hermDefect
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_conjTranspose, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.sub_re, Complex.natCast_re, Complex.add_re, Complex.star_def, Complex.conj_re]
    norm_num
    ring
  rw [htrA] at hid
  linarith

theorem unitary_antiherm_hs_le_defect {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    hsNormSq (antiHermPart U) ≤ 2 * ((N : ℝ) - (Matrix.trace U).re) := by
  linarith [unitary_hs_defect_eq U hU1 hU2, hsNormSq_nonneg (hermDefect U)]

theorem suN_transverse_sq_le_defect {N : ℕ} (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2) ≤
      (N : ℝ) - (Matrix.trace U).re := by
  let Y : Matrix (Fin N) (Fin N) ℂ := antiHermPart U
  have hYskew : Yᴴ = -Y := antiHermPart_conjTranspose U

  have hre_eq : ∀ a : Fin (N ^ 2 - 1),
      (Matrix.trace (suNGen N hN a * U)).re = (Matrix.trace (suNGen N hN a * Y)).re := by
    intro a
    let Hmat : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (U + Uᴴ)
    have hUsplit : U = Hmat + Y := by
      ext i j
      simp only [Hmat, Y, antiHermPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hHsymm : Hmatᴴ = Hmat := by
      simp only [Hmat, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm]
      have : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [this]
    have hHimag : (Matrix.trace (suNGen N hN a * Hmat)).re = 0 := by
      have hconj : star (Matrix.trace (suNGen N hN a * Hmat)) =
          -Matrix.trace (suNGen N hN a * Hmat) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hHsymm, suNGen_skewHerm,
          Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
      have hre := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    rw [hUsplit, Matrix.mul_add, Matrix.trace_add, Complex.add_re, hHimag, zero_add]

  have hreal_tr : ∀ a : Fin (N ^ 2 - 1),
      ((Matrix.trace (suNGen N hN a * Y)).re : ℂ) = Matrix.trace (suNGen N hN a * Y) := by
    intro a
    have hconj : star (Matrix.trace (suNGen N hN a * Y)) = Matrix.trace (suNGen N hN a * Y) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hYskew, suNGen_skewHerm,
        neg_mul_neg, Matrix.trace_mul_comm]
    have him : (Matrix.trace (suNGen N hN a * Y)).im = 0 := by
      have h' := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h'
      linarith
    apply Complex.ext <;> simp [him]

  have hcomp_complex :
      (∑ a : Fin (N ^ 2 - 1), (Matrix.trace (suNGen N hN a * Y)) ^ 2) =
        (-1 / 2 : ℂ) * (Matrix.trace (Y * Y) - (1 / (N : ℂ)) * (Matrix.trace Y) ^ 2) := by
    have hexp : (∑ a : Fin (N ^ 2 - 1), (Matrix.trace (suNGen N hN a * Y)) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l) *
            (Y j i * Y l k) := by
      have hterm : ∀ a : Fin (N ^ 2 - 1),
          (Matrix.trace (suNGen N hN a * Y)) ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              (suNGen N hN a i j * suNGen N hN a k l) * (Y j i * Y l k) := by
        intro a
        rw [sq]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
    rw [hexp]
    simp_rw [suN_completeness hN]
    have hsplit : ∀ i j k l : Fin N,
        ((-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
          (1 / (N : ℂ)) * (if i = j ∧ k = l then (1 : ℂ) else 0))) * (Y j i * Y l k) =
        (-1 / 2 : ℂ) * ((if i = l ∧ j = k then Y j i * Y l k else 0) -
          (1 / (N : ℂ)) * (if i = j ∧ k = l then Y j i * Y l k else 0)) := by
      intro i j k l; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    ·
      have h1 : ∀ i j : Fin N,
          (∑ k : Fin N, ∑ l : Fin N, if i = l ∧ j = k then Y j i * Y l k else 0) =
            Y j i * Y i j := by
        intro i j
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hl; simp [hl.symm]
          · simp
        · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk.symm]
        · simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    ·
      congr 1
      have h2 : ∀ i : Fin N,
          (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, if i = j ∧ k = l then Y j i * Y l k else 0) =
            Y i i * Matrix.trace Y := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [true_and]
          have hinner : ∀ k : Fin N, (∑ l : Fin N, if k = l then Y i i * Y l k else 0) =
              Y i i * Y k k := by
            intro k
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hl; simp [hl.symm]
            · simp
          simp_rw [hinner, ← Finset.mul_sum]
          rfl
        · intro j _ hj
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [hj.symm]
        · simp
      simp_rw [h2, ← Finset.sum_mul, sq]
      rfl

  have hYsq : Matrix.trace (Y * Y) = -(hsNormSq Y : ℂ) := by
    have : Y * Y = -(Yᴴ * Y) := by rw [hYskew, Matrix.neg_mul, neg_neg]
    rw [this, Matrix.trace_neg, trace_conjTranspose_mul_self_eq_hs]
  have hYtr_re : (Matrix.trace Y).re = 0 := by
    have hconj : star (Matrix.trace Y) = -Matrix.trace Y := by
      rw [← Matrix.trace_conjTranspose, hYskew, Matrix.trace_neg]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hsum_eq : (∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2) =
      (1 / 2 : ℝ) * (hsNormSq Y - (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2) := by
    have hcast : ((∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2 : ℝ) : ℂ) =
        ∑ a : Fin (N ^ 2 - 1), (Matrix.trace (suNGen N hN a * Y)) ^ 2 := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hre_eq a, hreal_tr a]
    have hre := congrArg Complex.re (hcast.trans hcomp_complex)
    rw [Complex.ofReal_re, hYsq] at hre
    have htrsq : (Matrix.trace Y) ^ 2 = -(((Matrix.trace Y).im ^ 2 : ℝ) : ℂ) := by
      have hz : Matrix.trace Y = ((Matrix.trace Y).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hYtr_re]
      conv_lhs => rw [hz]
      rw [mul_pow, Complex.I_sq]
      push_cast; ring
    rw [htrsq] at hre
    have hsimp : ((-1 / 2 : ℂ) * (-(hsNormSq Y : ℂ) -
        1 / (N : ℂ) * -(((Matrix.trace Y).im ^ 2 : ℝ) : ℂ))).re =
        (1 / 2 : ℝ) * (hsNormSq Y - (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2) := by
      have hcast2 : (-1 / 2 : ℂ) * (-(hsNormSq Y : ℂ) -
          1 / (N : ℂ) * -(((Matrix.trace Y).im ^ 2 : ℝ) : ℂ)) =
          (((1 / 2 : ℝ) * (hsNormSq Y - (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast2, Complex.ofReal_re]
    exact hre.trans hsimp
  rw [hsum_eq]
  have him_nonneg : 0 ≤ (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2 := by positivity
  have hhs := unitary_antiherm_hs_le_defect U hU1 hU2
  linarith

theorem suN_six_plaquette_transverse_bound {N : ℕ} (hN : 2 ≤ N)
    (U : Fin 6 → Matrix (Fin N) (Fin N) ℂ)
    (hU1 : ∀ j, (U j)ᴴ * U j = 1) (hU2 : ∀ j, U j * (U j)ᴴ = 1) :
    (∑ a : Fin (N ^ 2 - 1),
      (∑ j : Fin 6, (1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2) ≤
      (6 / (N : ℝ)) * ∑ j : Fin 6, (1 - (1 / (N : ℝ)) * (Matrix.trace (U j)).re) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)

  have hcs : ∀ x : Fin 6 → ℝ, (∑ j : Fin 6, x j) ^ 2 ≤ 6 * ∑ j : Fin 6, x j ^ 2 := by
    intro x
    have hnn : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : (∑ i : Fin 6, ∑ j : Fin 6, (x i - x j) ^ 2) =
        2 * (6 * (∑ j : Fin 6, x j ^ 2) - (∑ j : Fin 6, x j) ^ 2) := by
      simp only [Fin.sum_univ_six]; ring
    linarith
  calc
    (∑ a : Fin (N ^ 2 - 1),
        (∑ j : Fin 6, (1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2)
        ≤ ∑ a : Fin (N ^ 2 - 1),
            6 * ∑ j : Fin 6, ((1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2 :=
          Finset.sum_le_sum fun a _ => hcs _
    _ = 6 * (1 / (N : ℝ) ^ 2) *
          ∑ j : Fin 6, ∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U j)).re) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hpull : ∀ j : Fin 6,
              (∑ a : Fin (N ^ 2 - 1),
                ((1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2) =
              (1 / (N : ℝ) ^ 2) *
                ∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U j)).re) ^ 2 := by
            intro j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          simp_rw [hpull, ← Finset.mul_sum]
          ring
    _ ≤ 6 * (1 / (N : ℝ) ^ 2) * ∑ j : Fin 6, ((N : ℝ) - (Matrix.trace (U j)).re) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun j _ => suN_transverse_sq_le_defect hN (U j) (hU1 j) (hU2 j)
    _ = (6 / (N : ℝ)) * ∑ j : Fin 6, (1 - (1 / (N : ℝ)) * (Matrix.trace (U j)).re) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hNpos.ne']

theorem floor_formula_large_N {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ =>
      ((N : ℝ) ^ 2 - 1) / (12 * ((N : ℝ) ^ 2 / lam) + ((N : ℝ) ^ 2 - 1)))
      atTop (𝓝 (lam / (12 + lam))) := by
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [one_div] using hsq
  have hnum : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ) ^ 2) * lam) atTop (𝓝 ((1 - 0) * lam)) :=
    (tendsto_const_nhds.sub hinv).mul_const lam
  have hden : Tendsto (fun N : ℕ => 12 + (1 - 1 / (N : ℝ) ^ 2) * lam) atTop
      (𝓝 (12 + (1 - 0) * lam)) :=
    tendsto_const_nhds.add hnum
  have hquot := hnum.div hden (by linarith : (12 + (1 - 0) * lam) ≠ 0)
  rw [sub_zero, one_mul] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hd1 : 0 < 12 + (1 - 1 / (N : ℝ) ^ 2) * lam := by
    have h1 : 1 / (N : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hN1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith
  have hd2 : 0 < 12 * ((N : ℝ) ^ 2 / lam) + ((N : ℝ) ^ 2 - 1) := by positivity
  dsimp only [Pi.div_apply]
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  field_simp [hNpos.ne', hlam.ne']

end YMMassGap.QuantumRigidity.ThermalVacuumBridge
