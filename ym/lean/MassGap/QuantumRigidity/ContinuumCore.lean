module

public import MassGap.QuantumRigidity.ThermalVacuum
public import MassGap.ThermalBridge.Pressure
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Complex Real Filter Topology Finset Matrix MeasureTheory Set
open YMMassGap.ThermalBridge YMMassGap.Bending.ThermalSteps
open YMMassGap.QuantumRigidity.ThermalVacuumBridge
open Gromov.Quantum.Thermal
open scoped BigOperators Matrix

namespace YMMassGap.QuantumRigidity.StrippedContinuumCore

section FaithfulMatrixBounds

variable {d : ℕ}

theorem hsNormSq_eq_trace_re (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq A = (Matrix.trace (Aᴴ * A)).re := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (star (A j i) * A j i).re = ‖A j i‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact h.symm

theorem hsNormSq_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq Aᴴ = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

theorem hsNormSq_unitary_mul {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

theorem hsNormSq_mul_unitary {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (A * U) = hsNormSq A := by
  rw [← hsNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul,
    hsNormSq_unitary_mul (by simpa using hU), hsNormSq_conjTranspose]

theorem hsNormSq_mul_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (A * B) ≤ hsNormSq A * hsNormSq B := by
  unfold hsNormSq
  have hpt : ∀ i k : Fin d,
      ‖(A * B) i k‖ ^ 2 ≤ (∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ j : Fin d, ‖B j k‖ ^ 2) := by
    intro i k
    have htri : ‖(A * B) i k‖ ≤ ∑ j : Fin d, ‖A i j‖ * ‖B j k‖ := by
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
    have hsq : ‖(A * B) i k‖ ^ 2 ≤ (∑ j : Fin d, ‖A i j‖ * ‖B j k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖B j k‖))
  calc
    ∑ i : Fin d, ∑ k : Fin d, ‖(A * B) i k‖ ^ 2
        ≤ ∑ i : Fin d, ∑ k : Fin d, (∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ j : Fin d, ‖B j k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ k : Fin d, ∑ j : Fin d, ‖B j k‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ j : Fin d, ∑ k : Fin d, ‖B j k‖ ^ 2) := by
          congr 1; exact Finset.sum_comm

theorem unitary_wilson_eq_hs_defect {U : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hU : Uᴴ * U = 1) :
    1 - (Matrix.trace U).re / (d : ℝ) = hsNormSq (U - 1) / (2 * (d : ℝ)) := by
  have htr : hsNormSq (U - 1) = 2 * ((d : ℝ) - (Matrix.trace U).re) := by
    rw [hsNormSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, hU]
    simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
      Complex.natCast_re, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
    ring
  rw [htr]
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hdne]

theorem unitary_adjoint_comm_hs_le {U : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hU1 : Uᴴ * U = 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (U * X * Uᴴ - X) ≤ 4 * hsNormSq (U - 1) * hsNormSq X ∧
    hsNormSq (U * X * Uᴴ - X) ≤ 8 * (d : ℝ) * (1 - (Matrix.trace U).re / (d : ℝ)) * hsNormSq X := by
  have hdecomp : U * X * Uᴴ - X = (U - 1) * X * Uᴴ + X * (Uᴴ - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hadd_sq : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
      hsNormSq (A + B) ≤ 2 * hsNormSq A + 2 * hsNormSq B := by
    intro A B
    unfold hsNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := by
      rw [Matrix.add_apply]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]
  have h1 : hsNormSq ((U - 1) * X * Uᴴ) ≤ hsNormSq (U - 1) * hsNormSq X := by
    rw [hsNormSq_mul_unitary (by simpa using hU1)]
    exact hsNormSq_mul_le (U - 1) X
  have h2 : hsNormSq (X * (Uᴴ - 1)) ≤ hsNormSq (U - 1) * hsNormSq X := by
    have hsub : hsNormSq (Uᴴ - 1) = hsNormSq (U - 1) := by
      have : Uᴴ - 1 = (U - 1)ᴴ := by simp
      rw [this, hsNormSq_conjTranspose]
    calc
      hsNormSq (X * (Uᴴ - 1)) ≤ hsNormSq X * hsNormSq (Uᴴ - 1) := hsNormSq_mul_le X (Uᴴ - 1)
      _ = hsNormSq (U - 1) * hsNormSq X := by rw [hsub, mul_comm]
  have hbound : hsNormSq (U * X * Uᴴ - X) ≤ 4 * hsNormSq (U - 1) * hsNormSq X := by
    rw [hdecomp]
    linarith [hadd_sq ((U - 1) * X * Uᴴ) (X * (Uᴴ - 1)), h1, h2]
  refine ⟨hbound, ?_⟩
  have hw := unitary_wilson_eq_hs_defect hd hU1
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have heq : 8 * (d : ℝ) * (1 - (Matrix.trace U).re / (d : ℝ)) = 4 * hsNormSq (U - 1) := by
    rw [hw]; field_simp [hdne]; ring
  rw [heq]
  exact hbound

section SkewExpBounds
open scoped Matrix.Norms.Frobenius

theorem exp_smul_skew_unitary {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) (s : ℝ) :
    (NormedSpace.exp (s • X))ᴴ * NormedSpace.exp (s • X) = 1 := by
  have hstar : (NormedSpace.exp (s • X))ᴴ = NormedSpace.exp (-(s • X)) := by
    rw [← Matrix.exp_conjTranspose (s • X), Matrix.conjTranspose_smul, star_trivial, hX, smul_neg]
  rw [hstar, ← Matrix.exp_add_of_commute (-(s • X)) (s • X) (Commute.neg_left (Commute.refl _)),
    neg_add_cancel, NormedSpace.exp_zero]

theorem unitary_exp_sub_one_hs_le {X : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hX : Xᴴ = -X) :
    hsNormSq (NormedSpace.exp X - 1) ≤ hsNormSq X ∧
    1 - (Matrix.trace (NormedSpace.exp X)).re / (d : ℝ) ≤ hsNormSq X / (2 * (d : ℝ)) := by
  have hnorm_sq : ∀ A : Matrix (Fin d) (Fin d) ℂ, ‖A‖ ^ 2 = hsNormSq A := fun A => by
    unfold hsNormSq
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
    norm_num
  let f : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => NormedSpace.exp (s • X)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f s * X) (Icc 0 1) s := fun s _ =>
    (hasDerivAt_exp_smul_const X s).hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s * X‖ ≤ ‖X‖ := by
    intro s _
    have hsq_eq : ‖f s * X‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [hnorm_sq, hnorm_sq]
      exact hsNormSq_unitary_mul (exp_smul_skew_unitary hX s) X
    nlinarith [norm_nonneg (f s * X), norm_nonneg X]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) 1) (f := f) (f' := fun s => f s * X) (C := ‖X‖)
    (fun s hs => hderiv s hs) (fun s hs => hbound s hs) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hf1 : f 1 = NormedSpace.exp X := by simp [f]
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf1, hf0, sub_zero, norm_one, mul_one] at hmvt
  have hhs : hsNormSq (NormedSpace.exp X - 1) ≤ hsNormSq X := by
    rw [← hnorm_sq, ← hnorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hmvt 2
  refine ⟨hhs, ?_⟩
  have hU : (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 := by
    simpa using exp_smul_skew_unitary hX 1
  rw [unitary_wilson_eq_hs_defect hd hU]
  have h2d : 0 < 2 * (d : ℝ) := by positivity
  exact div_le_div_of_nonneg_right hhs h2d.le

end SkewExpBounds

end FaithfulMatrixBounds

section OpenAIOddMeshLadder

variable {Z : ThermalBridge.Table} (H : Tori Z)

theorem pressure_threshold_1900 {t : ℕ} (ht : 3 ≤ t)
    (small : pressure Z t ≤ 151 / 100000) :
    excess H t ≤ 1 / 1900 := by
  have hdef : defect Z t ≤ 151 / 150000 := by
    linarith [pressure_controls H ht]
  have hb : Real.exp (defect Z t) - 1 ≤ 102 / 100000 := by
    refine sub_le_iff_le_add.mpr ((Real.exp_monotone hdef).trans ?_)
    refine (Real.exp_bound' (x := 151 / 150000) (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have ha : 0 ≤ excess H t :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (H.box.nonneg ht))
  have hs : excess H t ≤ 102 / 100000 :=
    (sub_le_sub (Real.exp_monotone (ThermalBridge.partition H ht).1) (le_refl 1)).trans hb
  have hc := (purity H ht).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  nlinarith [pow_le_pow_left₀ ha hs 2]

theorem openai_mesh_rates_1900 {t : ℕ} (ht : 2000 ≤ t)
    (small : pressure Z t ≤ 151 / 100000) :
    let w := Real.exp (Real.log (96 / 1900 : ℝ) / (t : ℝ))
    0 < w ∧ w ≤ 1 ∧ w ^ t = 96 / 1900 ∧
      (∀ m : ℕ, t ≤ m → excess H m ≤ (1 / 96 : ℝ) * w ^ m) ∧
      (∀ n : ℕ, 3 * t ≤ n →
        (∀ i, H.r n n n i ≤ w) ∧
        Real.exp (H.thermal n n n n) - 1 ≤ (1 / 96 : ℝ) * w ^ n) := by
  let w := Real.exp (Real.log (96 / 1900 : ℝ) / (t : ℝ))
  have hp : 0 < w := Real.exp_pos _
  have hu : w ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (by norm_num) (by norm_num)) (by positivity))
  have hw : w ^ t = 96 / 1900 := by
    have ht₀ : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    rw [show w = _ from rfl, ← Real.exp_natCast_mul, mul_div_cancel₀ _ ht₀, Real.exp_log (by norm_num)]
  have he : Real.exp (seed H.thermal t) - 1 ≤ (1 / 96 : ℝ) * w ^ t := by
    rw [hw]
    exact (pressure_threshold_1900 H (by omega) small).trans (by norm_num)
  exact ⟨hp, hu, hw,
    fun _ hm => propagate H ht hm hp.le hu he,
    fun _ hn => all_larger H ht hn hp.le hu he⟩

include H in

theorem openai_mesh_reserve_all_multiples {t s : ℕ} (ht : 2000 ≤ t)
    (hs_ge : 3 * t ≤ s) (hs_div : 3 ∣ s)
    (small : pressure Z t ≤ 151 / 100000) :
    pressure Z s ≤ 1 / 2000 := by
  obtain ⟨m, rfl⟩ := hs_div
  have hm_ge : t ≤ m := by omega
  obtain ⟨hp, hu, hw, hprop, _⟩ := openai_mesh_rates_1900 H ht small
  have hex := hprop m hm_ge
  have hwpow : Real.exp (Real.log (96 / 1900 : ℝ) / (t : ℝ)) ^ m ≤ 96 / 1900 := by
    have hmono := pow_le_pow_of_le_one hp.le hu hm_ge
    linarith [hmono, hw]
  have hseed_le : seed H.thermal m ≤ 1 / 1900 := by
    have h1 := Real.add_one_le_exp (seed H.thermal m)
    have h2 : excess H m ≤ 1 / 1900 := by
      calc excess H m ≤ (1 / 96 : ℝ) * Real.exp (Real.log (96 / 1900 : ℝ) / (t : ℝ)) ^ m := hex
        _ ≤ (1 / 96 : ℝ) * (96 / 1900 : ℝ) := mul_le_mul_of_nonneg_left hwpow (by norm_num)
        _ = 1 / 1900 := by norm_num
    unfold excess at h2
    linarith
  exact symmetric_of_seed H (by omega) hseed_le

theorem openai_signed_pressure_integral {P uL u3L : ℝ → ℝ} {L b : ℝ}
    (h0 : P 0 = 0)
    (hderiv : ∀ x ∈ uIcc 0 b, HasDerivAt P (486 * L ^ 4 * (uL x - u3L x)) x)
    (hint : IntervalIntegrable (fun x => uL x - u3L x) volume 0 b) :
    P b = 486 * L ^ 4 * ∫ x in (0 : ℝ)..b, (uL x - u3L x) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.const_mul (486 * L ^ 4))
  rw [h0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

end OpenAIOddMeshLadder

section StrippedContinuumInterface

structure StrippedSpectralCore where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  Ω : H
  unitVac : ‖Ω‖ = 1

  cyclicSet : Set H
  cyclicDense : Dense (Submodule.span ℂ cyclicSet : Set H)

  proj : Set ℝ → H →L[ℂ] H
  proj_empty : proj ∅ = 0
  proj_selfAdjoint : ∀ {S : Set ℝ}, MeasurableSet S → (proj S).adjoint = proj S
  proj_idem : ∀ {S : Set ℝ}, MeasurableSet S → (proj S).comp (proj S) = proj S
  proj_mono : ∀ {S T : Set ℝ}, MeasurableSet S → MeasurableSet T → S ⊆ T →
    ∀ u : H, (inner ℂ u (proj S u)).re ≤ (inner ℂ u (proj T u)).re

  diagMeasure : H → Measure ℝ
  diag_finite : ∀ u : H, IsFiniteMeasure (diagMeasure u)
  diag_nonneg : ∀ u : H, ∀ᵐ E ∂diagMeasure u, 0 ≤ E
  diag_identity : ∀ {S : Set ℝ}, MeasurableSet S → ∀ u : H,
    ((diagMeasure u).real S : ℂ) = inner ℂ u (proj S u)

attribute [instance] StrippedSpectralCore.normed StrippedSpectralCore.hilbert
  StrippedSpectralCore.complete

structure StrippedContinuum where
  spec : StrippedSpectralCore

  Word : Type

  Character : Type
  [charMetric : MetricSpace Character]
  [charMeas : MeasurableSpace Character]
  [charBorel : BorelSpace Character]
  [charCompact : CompactSpace Character]
  phaseMeasure : Measure Character
  [phaseProb : IsProbabilityMeasure phaseMeasure]
  [phaseFullSupport : phaseMeasure.IsOpenPosMeasure]
  selected : Character

  unselected : Word → ℂ
  sig : Character → Word → ℂ
  sig_cont : ∀ w : Word, Continuous (fun χ => sig χ w)
  sig_injective : Function.Injective sig
  mixture : ∀ w : Word, (∫ χ, sig χ w ∂phaseMeasure) = unselected w

  trainCorr : Word → ℕ → ℂ
  train_tendsto : ∀ w : Word,
    Tendsto (fun j : ℕ => trainCorr w j) atTop
      (𝓝 (∫ χ, star (sig χ w) * sig χ w ∂phaseMeasure))

  nontrivial_excited : ∃ u : spec.H, spec.diagMeasure u (Ioi 0) ≠ 0

attribute [instance] StrippedContinuum.charMetric StrippedContinuum.charMeas
  StrippedContinuum.charBorel StrippedContinuum.charCompact
  StrippedContinuum.phaseProb StrippedContinuum.phaseFullSupport

end StrippedContinuumInterface

end YMMassGap.QuantumRigidity.StrippedContinuumCore
