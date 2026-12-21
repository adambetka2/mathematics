module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Pólya's Conjecture for Dirichlet Eigenvalues — Problem Statement and Core Infrastructure

This module defines the fundamental constants, box Dirichlet spectra, and abstract spectral
interfaces for **ProofAtlas Open Problem #295**
(`problem.polya-s-conjecture-for-dirichlet-eigenvalues`, Pólya 1954 / 1961):

- `omega_d d`: volume of the Euclidean unit ball in `ℝ^d`, together with its exact Gamma formula
  `omega_d d = π^(d/2) / Γ(d/2 + 1)` and positivity.
- `weylConst d vol` and `weylCount d vol Λ`: the Weyl–Pólya spectral constant
  `(2π)^2 / (ω_d * vol)^(2/d)` and counting function `(2π)^(-d) * ω_d * vol * Λ^(d/2)`, with
  exact algebraic equivalence between the counting and eigenvalue inequalities.
- `openBox L`, `boxEigval L m`, `boxCount L Λ`, `boxEigvalOrdered L k`: exact Dirichlet
  Laplacian spectrum on `d`-dimensional rectangular boxes (orthotopes) `∏ i, (0, L i)`.
- `DirichletCountingSystem d` and `DirichletSpectrum d S Ω`: abstract monotone, isometry-invariant,
  disjoint-union-additive Dirichlet counting systems for Pólya's 1961 tiling theorem.
- `fourierNorm d φ ξ` and `DirichletEigenfamily d k Ω`: Fourier–Plancherel eigenfunction systems
  supported on an arbitrary bounded measurable domain `Ω ⊂ ℝ^d` for the Berezin–Li–Yau theorem.
-/

@[expose] public section
set_option autoImplicit false

namespace PolyaEigenvalues

open MeasureTheory Real

section UnitBallVolume

/-- Volume of the open unit ball in `d`-dimensional Euclidean space `ℝ^d`. -/
noncomputable def omega_d (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

lemma omega_d_zero : omega_d 0 = 1 := by
  unfold omega_d
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
    ext x
    simp [Subsingleton.elim x 0]
  have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
    ext x
    simp
  rw [hball, ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ, huniv, volume_pi_pi]
  simp

lemma omega_d_eq_gamma (d : ℕ) :
    omega_d d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [omega_d_zero]
    simp [Real.Gamma_one]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    unfold omega_d
    rw [EuclideanSpace.volume_ball (Fin d) 0 1]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hsqrt : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
      congr 1
      ring
    rw [hsqrt, ENNReal.toReal_ofReal (by positivity)]

lemma omega_d_pos (d : ℕ) : 0 < omega_d d := by
  rw [omega_d_eq_gamma]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))

lemma omega_d_nonneg (d : ℕ) : 0 ≤ omega_d d := (omega_d_pos d).le

lemma volume_ball_eq_omega_d {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    volume (Metric.ball x r) = ENNReal.ofReal (omega_d d * r ^ d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball (Fin d) x r]
  simp only [Fintype.card_fin]
  have hsqrt : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  rw [hsqrt, ← omega_d_eq_gamma d, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d),
    mul_comm]

lemma volume_ball_toReal_eq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    (volume (Metric.ball x r)).toReal = omega_d d * r ^ d := by
  rw [volume_ball_eq_omega_d hd hr x,
    ENNReal.toReal_ofReal (mul_nonneg (omega_d_nonneg d) (pow_nonneg hr d))]

lemma volume_closedBall_eq_omega_d {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (omega_d d * r ^ d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_eq_omega_d hd hr x]

lemma omega_d_one : omega_d 1 = 2 := by
  rw [omega_d_eq_gamma 1]
  have h1 : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = √Real.pi := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [h2]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

lemma omega_d_two : omega_d 2 = Real.pi := by
  rw [omega_d_eq_gamma 2]
  have h1 : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one]

lemma omega_d_three : omega_d 3 = 4 / 3 * Real.pi := by
  rw [omega_d_eq_gamma 3]
  have h32 : ((3 : ℕ) : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 := by norm_num
  have h12 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), h12, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hpi3 : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
    have hsplit : (((3 : ℕ) : ℝ) / 2) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpi3]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  ring

end UnitBallVolume

section WeylPolyaConstants

/-- The Weyl–Pólya constant `(2π)^2 / (ω_d * vol)^(2/d)` appearing in Pólya's eigenvalue
lower bound `λ_k(Ω) ≥ weylConst d (vol Ω) * k^(2/d)`. -/
noncomputable def weylConst (d : ℕ) (vol : ℝ) : ℝ :=
  (2 * Real.pi) ^ 2 / (omega_d d * vol) ^ ((2 : ℝ) / d)

/-- The Weyl–Pólya counting bound `(2π)^(-d) * ω_d * vol * Λ^(d/2)` appearing in Pólya's
eigenvalue counting inequality `N(Λ; Ω) ≤ weylCount d (vol Ω) Λ`. -/
noncomputable def weylCount (d : ℕ) (vol Λ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * vol * Λ ^ ((d : ℝ) / 2)

lemma weylCount_nonneg {d : ℕ} {vol Λ : ℝ} (hvol : 0 ≤ vol) (hΛ : 0 ≤ Λ) :
    0 ≤ weylCount d vol Λ := by
  unfold weylCount
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2pi.le _) (omega_d_nonneg d)) hvol)
    (Real.rpow_nonneg hΛ _)

lemma weylCount_pos {d : ℕ} {vol Λ : ℝ} (hvol : 0 < vol) (hΛ : 0 < Λ) :
    0 < weylCount d vol Λ := by
  unfold weylCount
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h2pi _) (omega_d_pos d)) hvol)
    (Real.rpow_pos_of_pos hΛ _)

lemma weylConst_mul_rpow_eq {d : ℕ} {vol k : ℝ} (hvol : 0 < vol) (hk : 0 ≤ k) :
    weylConst d vol * k ^ ((2 : ℝ) / d) =
      (2 * Real.pi) ^ 2 * (k / (omega_d d * vol)) ^ ((2 : ℝ) / d) := by
  unfold weylConst
  have hden : 0 ≤ omega_d d * vol := mul_nonneg (omega_d_nonneg d) hvol.le
  rw [Real.div_rpow hk hden]
  ring

/-- Algebraic inversion: Pólya's counting inequality `k ≤ weylCount d vol Λ` implies
Pólya's eigenvalue lower bound `(2π)^2 * (k / (ω_d * vol))^(2/d) ≤ Λ`. -/
lemma polya_eigenvalue_of_counting {d : ℕ} (hd : 1 ≤ d) {vol Λ k : ℝ}
    (hvol : 0 < vol) (hΛ : 0 ≤ Λ) (hk : 0 ≤ k)
    (h : k ≤ weylCount d vol Λ) :
    (2 * Real.pi) ^ 2 * (k / (omega_d d * vol)) ^ ((2 : ℝ) / d) ≤ Λ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hden : 0 < omega_d d * vol := mul_pos (omega_d_pos d) hvol
  have h1 : k / (omega_d d * vol) ≤ (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ ((d : ℝ) / 2) := by
    rw [div_le_iff₀ hden]
    calc k ≤ (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * vol * Λ ^ ((d : ℝ) / 2) := h
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ ((d : ℝ) / 2) * (omega_d d * vol) := by ring
  have h2 : (k / (omega_d d * vol)) ^ ((2 : ℝ) / d) ≤
      ((2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) :=
    Real.rpow_le_rpow (div_nonneg hk hden.le) h1 (by positivity)
  have h3 : ((2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) =
      (2 * Real.pi) ^ (-2 : ℝ) * Λ := by
    rw [Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.rpow_nonneg hΛ _),
      ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hΛ]
    have e1 : -(d : ℝ) * ((2 : ℝ) / d) = -2 := by field_simp [hd_ne]
    have e2 : (d : ℝ) / 2 * ((2 : ℝ) / d) = 1 := by field_simp [hd_ne]
    rw [e1, e2, Real.rpow_one]
  rw [h3] at h2
  have hmul : (2 * Real.pi) ^ 2 * (k / (omega_d d * vol)) ^ ((2 : ℝ) / d) ≤
      (2 * Real.pi) ^ 2 * ((2 * Real.pi) ^ (-2 : ℝ) * Λ) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hcancel : (2 * Real.pi) ^ 2 * (2 * Real.pi) ^ (-2 : ℝ) = 1 := by
    rw [show ((2 * Real.pi) ^ 2 : ℝ) = (2 * Real.pi) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add h2pi]
    norm_num
  linarith [show (2 * Real.pi) ^ 2 * ((2 * Real.pi) ^ (-2 : ℝ) * Λ) = Λ by
    rw [← mul_assoc, hcancel, one_mul]]

/-- Converse algebraic equivalence: Pólya's eigenvalue lower bound implies the counting bound. -/
lemma polya_counting_of_eigenvalue {d : ℕ} (hd : 1 ≤ d) {vol Λ k : ℝ}
    (hvol : 0 < vol) (hΛ : 0 ≤ Λ) (hk : 0 ≤ k)
    (h : (2 * Real.pi) ^ 2 * (k / (omega_d d * vol)) ^ ((2 : ℝ) / d) ≤ Λ) :
    k ≤ weylCount d vol Λ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hden : 0 < omega_d d * vol := mul_pos (omega_d_pos d) hvol
  have h1 : (k / (omega_d d * vol)) ^ ((2 : ℝ) / d) ≤ Λ / (2 * Real.pi) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h2pi)]
    linarith
  have h2 : ((k / (omega_d d * vol)) ^ ((2 : ℝ) / d)) ^ ((d : ℝ) / 2) ≤
      (Λ / (2 * Real.pi) ^ 2) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hk hden.le) _) h1 (by positivity)
  have hlhs : ((k / (omega_d d * vol)) ^ ((2 : ℝ) / d)) ^ ((d : ℝ) / 2) =
      k / (omega_d d * vol) := by
    rw [← Real.rpow_mul (div_nonneg hk hden.le)]
    have e : ((2 : ℝ) / d) * ((d : ℝ) / 2) = 1 := by field_simp [hd_ne]
    rw [e, Real.rpow_one]
  have hrhs : (Λ / (2 * Real.pi) ^ 2) ^ ((d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ ((d : ℝ) / 2) := by
    rw [Real.div_rpow hΛ (sq_nonneg _),
      show ((2 * Real.pi) ^ 2 : ℝ) = (2 * Real.pi) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul h2pi.le]
    have e : (2 : ℝ) * ((d : ℝ) / 2) = d := by ring
    rw [e, Real.rpow_neg h2pi.le, div_eq_inv_mul]
  rw [hlhs, hrhs, div_le_iff₀ hden] at h2
  unfold weylCount
  linarith

end WeylPolyaConstants

section RectangularBoxes

/-- Open axis-aligned `d`-dimensional rectangular box (orthotope) `∏ i, (0, L i)` inside
`EuclideanSpace ℝ (Fin d)`. -/
def openBox {d : ℕ} (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 < x i ∧ x i < L i}

lemma isOpen_openBox {d : ℕ} (L : Fin d → ℝ) : IsOpen (openBox L) := by
  have h : openBox L = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
      Set.Ioo 0 (L i) := by
    ext x
    simp [openBox, Set.mem_Ioo]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  exact isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

lemma volume_openBox {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 ≤ L i) :
    volume (openBox L) = ENNReal.ofReal (∏ i : Fin d, L i) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' openBox L =
      Set.univ.pi (fun i => Set.Ioo 0 (L i)) := by
    ext x
    simp [openBox, Set.mem_pi, Set.mem_Ioo]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (isOpen_openBox L).measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
  simp only [Real.volume_Ioo, sub_zero]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hL i)]

lemma volume_openBox_toReal {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 ≤ L i) :
    (volume (openBox L)).toReal = ∏ i : Fin d, L i := by
  rw [volume_openBox hL, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hL i)]

/-- Exact Dirichlet Laplacian eigenvalue indexed by positive mode vector `m + 1 ∈ ℕ₊^d`
on the `d`-dimensional rectangular box `∏ i, (0, L i)`. -/
noncomputable def boxEigval {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℕ) : ℝ :=
  Real.pi ^ 2 * ∑ i : Fin d, ((m i + 1 : ℝ) / L i) ^ 2

lemma boxEigval_nonneg {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℕ) :
    0 ≤ boxEigval L m := by
  unfold boxEigval
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma boxEigval_pos {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (m : Fin d → ℕ) :
    0 < boxEigval L m := by
  unfold boxEigval
  refine mul_pos (sq_pos_of_pos Real.pi_pos) ?_
  have i0 : Fin d := ⟨0, hd⟩
  have hterm : 0 < ((m i0 + 1 : ℝ) / L i0) ^ 2 :=
    sq_pos_of_pos (div_pos (by positivity) (hL i0))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun i : Fin d => ((m i + 1 : ℝ) / L i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i0))

/-- Set of positive integer modes `m ∈ ℕ^d` (representing `m + 1 ∈ ℕ₊^d`) whose Dirichlet
eigenvalue on the box `∏ i, (0, L i)` is at most `Λ`. -/
def boxModesBelow {d : ℕ} (L : Fin d → ℝ) (Λ : ℝ) : Set (Fin d → ℕ) :=
  {m | boxEigval L m ≤ Λ}

lemma boxModesBelow_finite {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (Λ : ℝ) :
    (boxModesBelow L Λ).Finite := by
  let B : Fin d → ℕ := fun i => Nat.floor (L i * Real.sqrt (max Λ 0) / Real.pi)
  have hsub : boxModesBelow L Λ ⊆ Set.univ.pi (fun i => Set.Iic (B i)) := by
    intro m hm i _
    have h1 : Real.pi ^ 2 * ((m i + 1 : ℝ) / L i) ^ 2 ≤ max Λ 0 := by
      calc Real.pi ^ 2 * ((m i + 1 : ℝ) / L i) ^ 2
          ≤ Real.pi ^ 2 * ∑ j : Fin d, ((m j + 1 : ℝ) / L j) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin d => ((m j + 1 : ℝ) / L j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i))
              (sq_nonneg _)
        _ = boxEigval L m := rfl
        _ ≤ Λ := hm
        _ ≤ max Λ 0 := le_max_left _ _
    have h2 : (Real.pi * ((m i + 1 : ℝ) / L i)) ^ 2 ≤ (Real.sqrt (max Λ 0)) ^ 2 := by
      rw [Real.sq_sqrt (le_max_right Λ 0)]
      nlinarith
    have hpos_lhs : 0 ≤ Real.pi * ((m i + 1 : ℝ) / L i) :=
      mul_nonneg Real.pi_pos.le (div_nonneg (by positivity) (hL i).le)
    have h3 : Real.pi * ((m i + 1 : ℝ) / L i) ≤ Real.sqrt (max Λ 0) := by
      nlinarith [Real.sqrt_nonneg (max Λ 0), hpos_lhs]
    have h4 : (m i : ℝ) ≤ L i * Real.sqrt (max Λ 0) / Real.pi := by
      have h5 : (m i + 1 : ℝ) ≤ L i * Real.sqrt (max Λ 0) / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        have hmul := mul_le_mul_of_nonneg_left h3 (hL i).le
        have hlne : L i ≠ 0 := (hL i).ne'
        have hsimp : L i * (Real.pi * ((m i + 1 : ℝ) / L i)) = (m i + 1 : ℝ) * Real.pi := by
          field_simp [hlne]
        linarith
      linarith
    exact Nat.le_floor h4
  exact ((Set.Finite.pi fun i => Set.finite_Iic (B i))).subset hsub

/-- Dirichlet eigenvalue counting function `N(Λ; ∏ i, (0, L i))` on a rectangular box. -/
noncomputable def boxCount {d : ℕ} (L : Fin d → ℝ) (Λ : ℝ) : ℕ :=
  (boxModesBelow L Λ).ncard

lemma boxCount_mono {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {Λ₁ Λ₂ : ℝ} (h : Λ₁ ≤ Λ₂) :
    boxCount L Λ₁ ≤ boxCount L Λ₂ :=
  Set.ncard_le_ncard (fun _ hm => le_trans hm h) (boxModesBelow_finite hL Λ₂)

lemma boxCount_eq_zero_of_lt_zero {d : ℕ} (L : Fin d → ℝ) {Λ : ℝ} (hΛ : Λ < 0) :
    boxCount L Λ = 0 := by
  have hempty : boxModesBelow L Λ = ∅ := by
    ext m
    simp only [boxModesBelow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hΛ (boxEigval_nonneg L m)
  simp [boxCount, hempty]

/-- The `(k + 1)`-st smallest Dirichlet eigenvalue (counted with multiplicity; `k = 0` is `λ₁`)
of the `d`-dimensional rectangular box `∏ i, (0, L i)`. -/
noncomputable def boxEigvalOrdered {d : ℕ} (L : Fin d → ℝ) (k : ℕ) : ℝ :=
  sInf {Λ : ℝ | k + 1 ≤ boxCount L Λ}

private lemma exists_boxCount_ge {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (k : ℕ) : ∃ Λ : ℝ, k + 1 ≤ boxCount L Λ := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  let mode : Fin (k + 1) → (Fin d → ℕ) := fun j i => if i = i0 then j.1 else 0
  have hinj : Function.Injective mode := by
    intro a b hab
    have h := congrFun hab i0
    simp only [mode, ↓reduceIte] at h
    exact Fin.ext h
  let vals : Finset ℝ := (Finset.univ : Finset (Fin (k + 1))).image
    (fun j : Fin (k + 1) => boxEigval L (mode j))
  let Λ : ℝ := vals.max' (Finset.univ_nonempty.image _)
  refine ⟨Λ, ?_⟩
  have hsub : (Set.range mode) ⊆ boxModesBelow L Λ := by
    rintro _ ⟨j, rfl⟩
    exact Finset.le_max' vals _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hcard : (Set.range mode).ncard = k + 1 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc k + 1 = (Set.range mode).ncard := hcard.symm
    _ ≤ (boxModesBelow L Λ).ncard := Set.ncard_le_ncard hsub (boxModesBelow_finite hL Λ)

/-- Complete rank characterization of `boxEigvalOrdered L k`:
1. `k + 1 ≤ boxCount L (boxEigvalOrdered L k)` (the infimum is attained),
2. `boxCount L Λ ≤ k` for every `Λ < boxEigvalOrdered L k`,
3. `boxEigvalOrdered L k` is an actual Dirichlet eigenvalue `boxEigval L m`. -/
theorem boxEigvalOrdered_spec {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (k : ℕ) :
    k + 1 ≤ boxCount L (boxEigvalOrdered L k) ∧
      (∀ Λ < boxEigvalOrdered L k, boxCount L Λ ≤ k) ∧
      ∃ m : Fin d → ℕ, boxEigval L m = boxEigvalOrdered L k := by
  classical
  let S : Set ℝ := {Λ : ℝ | k + 1 ≤ boxCount L Λ}
  obtain ⟨Λ₀, hΛ₀⟩ := exists_boxCount_ge hd hL k
  let F : Finset (Fin d → ℕ) := (boxModesBelow_finite hL Λ₀).toFinset
  have hF_eq : F.card = boxCount L Λ₀ := by
    rw [boxCount, Set.ncard_eq_toFinset_card (boxModesBelow L Λ₀) (boxModesBelow_finite hL Λ₀)]
  have hF_card : ∀ Λ ≤ Λ₀, boxCount L Λ = (F.filter (fun m => boxEigval L m ≤ Λ)).card := by
    intro Λ hΛ
    have hset : boxModesBelow L Λ = ↑(F.filter (fun m => boxEigval L m ≤ Λ)) := by
      ext m
      simp only [boxModesBelow, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, F,
        Set.Finite.mem_toFinset]
      exact ⟨fun hm => ⟨le_trans hm hΛ, hm⟩, fun hm => hm.2⟩
    rw [boxCount, hset, Set.ncard_coe_finset]
  have hF_nonempty : F.Nonempty := by
    have hpos : 0 < F.card := by omega
    exact Finset.card_pos.mp hpos
  let V : Finset ℝ := F.image (boxEigval L)
  let Vk : Finset ℝ := V.filter (fun v => k + 1 ≤ (F.filter (fun m => boxEigval L m ≤ v)).card)
  have hVk_nonempty : Vk.Nonempty := by
    let vmax : ℝ := V.max' (hF_nonempty.image _)
    refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hfilt : F.filter (fun m => boxEigval L m ≤ vmax) = F := by
      refine Finset.filter_true_of_mem fun m hm => ?_
      exact Finset.le_max' V _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    rw [hfilt, hF_eq]
    exact hΛ₀
  let vstar : ℝ := Vk.min' hVk_nonempty
  have hvstar_mem : vstar ∈ Vk := Finset.min'_mem Vk hVk_nonempty
  have hvstar_V : vstar ∈ V := (Finset.mem_filter.mp hvstar_mem).1
  have hvstar_card : k + 1 ≤ (F.filter (fun m => boxEigval L m ≤ vstar)).card :=
    (Finset.mem_filter.mp hvstar_mem).2
  obtain ⟨mstar, hmstar_F, hmstar_eq⟩ := Finset.mem_image.mp hvstar_V
  have hvstar_le_Λ₀ : vstar ≤ Λ₀ := by
    rw [← hmstar_eq]
    exact (Set.Finite.mem_toFinset _).mp hmstar_F
  have hvstar_in_S : vstar ∈ S := by
    change k + 1 ≤ boxCount L vstar
    rw [hF_card vstar hvstar_le_Λ₀]
    exact hvstar_card
  have hvstar_lb : ∀ Λ ∈ S, vstar ≤ Λ := by
    intro Λ hΛ
    by_cases hle : Λ ≤ Λ₀
    · have hcardΛ : k + 1 ≤ (F.filter (fun m => boxEigval L m ≤ Λ)).card := by
        rwa [← hF_card Λ hle]
      have hneΛ : (F.filter (fun m => boxEigval L m ≤ Λ)).Nonempty :=
        Finset.card_pos.mp (by omega)
      let W : Finset ℝ := (F.filter (fun m => boxEigval L m ≤ Λ)).image (boxEigval L)
      let w : ℝ := W.max' (hneΛ.image _)
      have hw_memW : w ∈ W := Finset.max'_mem W _
      obtain ⟨mw, hmw_filt, hmw_eq⟩ := Finset.mem_image.mp hw_memW
      have hw_le_Λ : w ≤ Λ := by
        rw [← hmw_eq]
        exact (Finset.mem_filter.mp hmw_filt).2
      have hw_in_V : w ∈ V :=
        Finset.mem_image.mpr ⟨mw, (Finset.mem_filter.mp hmw_filt).1, hmw_eq⟩
      have hw_in_Vk : w ∈ Vk := by
        refine Finset.mem_filter.mpr ⟨hw_in_V, ?_⟩
        refine le_trans hcardΛ (Finset.card_le_card ?_)
        intro m hm
        have hmF : m ∈ F := (Finset.mem_filter.mp hm).1
        refine Finset.mem_filter.mpr ⟨hmF, ?_⟩
        exact Finset.le_max' W _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
      exact le_trans (Finset.min'_le Vk w hw_in_Vk) hw_le_Λ
    · exact le_trans hvstar_le_Λ₀ (le_of_not_ge hle)
  have hsInf_eq : boxEigvalOrdered L k = vstar :=
    le_antisymm (csInf_le ⟨vstar, hvstar_lb⟩ hvstar_in_S)
      (le_csInf ⟨vstar, hvstar_in_S⟩ hvstar_lb)
  rw [hsInf_eq]
  refine ⟨hvstar_in_S, ?_, ⟨mstar, hmstar_eq⟩⟩
  intro Λ hΛ
  by_contra hgt
  push Not at hgt
  exact not_lt.mpr (hvstar_lb Λ hgt) hΛ

lemma le_boxCount_boxEigvalOrdered {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) (k : ℕ) :
    k + 1 ≤ boxCount L (boxEigvalOrdered L k) :=
  (boxEigvalOrdered_spec hd hL k).1

lemma boxCount_lt_boxEigvalOrdered {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) (k : ℕ) {Λ : ℝ} (hΛ : Λ < boxEigvalOrdered L k) :
    boxCount L Λ ≤ k :=
  (boxEigvalOrdered_spec hd hL k).2.1 Λ hΛ

lemma boxEigvalOrdered_pos {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) (k : ℕ) :
    0 < boxEigvalOrdered L k := by
  obtain ⟨m, hm⟩ := (boxEigvalOrdered_spec hd hL k).2.2
  rw [← hm]
  exact boxEigval_pos hd hL m

lemma boxEigvalOrdered_mono {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) :
    Monotone (boxEigvalOrdered L) := by
  intro k₁ k₂ hk
  by_contra hlt
  push Not at hlt
  have h1 : k₂ + 1 ≤ boxCount L (boxEigvalOrdered L k₂) :=
    le_boxCount_boxEigvalOrdered hd hL k₂
  have h2 : boxCount L (boxEigvalOrdered L k₂) ≤ k₁ :=
    boxCount_lt_boxEigvalOrdered hd hL k₁ hlt
  omega

end RectangularBoxes

section AbstractSpectralInterfaces

/-- An abstract Dirichlet Laplacian eigenvalue counting system on open domains in `ℝ^d`,
capturing the four variational / spectral properties used in Pólya's 1961 tiling proof:
Euclidean congruence invariance, domain monotonicity (Dirichlet bracketing), disjoint-union
additivity, and agreement with the separation-of-variables counting function on rectangular boxes. -/
structure DirichletCountingSystem (d : ℕ) where
  /-- Counting function `N(U, Λ)` for Dirichlet eigenvalues `≤ Λ` on a domain `U ⊆ ℝ^d`. -/
  count : Set (EuclideanSpace ℝ (Fin d)) → ℝ → ℕ
  /-- Euclidean isometry (congruence) invariance of the Dirichlet spectrum. -/
  isometry_inv : ∀ (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))}, IsOpen U → ∀ Λ : ℝ, count (f '' U) Λ = count U Λ
  /-- Domain monotonicity (`U ⊆ V → N(U, Λ) ≤ N(V, Λ)` by Dirichlet bracketing). -/
  mono_domain : ∀ {U V : Set (EuclideanSpace ℝ (Fin d))},
    IsOpen U → IsOpen V → U ⊆ V → ∀ Λ : ℝ, count U Λ ≤ count V Λ
  /-- Disjoint-union additivity of the Dirichlet spectrum on disjoint open sets. -/
  disjoint_union_add : ∀ {U V : Set (EuclideanSpace ℝ (Fin d))},
    IsOpen U → IsOpen V → Disjoint U V → ∀ Λ : ℝ, count (U ∪ V) Λ = count U Λ + count V Λ
  /-- Agreement with the exact rectangular-box counting function `boxCount`. -/
  eq_boxCount : ∀ (L : Fin d → ℝ), (∀ i, 0 < L i) → ∀ Λ : ℝ, count (openBox L) Λ = boxCount L Λ

/-- A discrete nondecreasing Dirichlet spectrum `λ : ℕ → ℝ` (`λ_0 ≤ λ_1 ≤ ...`) on an open domain
`Ω ⊂ ℝ^d` compatible with a `DirichletCountingSystem` in the sense that `k + 1 ≤ N(Ω, λ_k)` for
every `k : ℕ` (with `0 ≤ λ_k`). -/
structure DirichletSpectrum (d : ℕ) (S : DirichletCountingSystem d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Nondecreasing sequence of Dirichlet eigenvalues (`eigval k` = `λ_{k+1}`). -/
  eigval : ℕ → ℝ
  /-- Eigenvalues are nonnegative. -/
  nonneg : ∀ k, 0 ≤ eigval k
  /-- Eigenvalues are listed in nondecreasing order. -/
  mono : Monotone eigval
  /-- At level `Λ = eigval k`, at least `k + 1` eigenvalues lie in `[0, Λ]`. -/
  rank_le_count : ∀ k, k + 1 ≤ S.count Ω (eigval k)

/-- Unitary `L²`-normalized Fourier transform on `ℝ^d`:
`φ̂(ξ) = (2π)^(-d/2) ∫_{ℝ^d} exp(-i ⟨ξ, x⟩) φ(x) dx`. -/
noncomputable def fourierNorm (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * ((inner ℝ ξ x : ℝ) : ℂ)) * φ x

/-- A family of `k` orthonormal Dirichlet eigenfunctions `φ_0, ..., φ_{k-1}` supported in a
measurable domain `Ω ⊂ ℝ^d` with eigenvalues `lam_0, ..., lam_{k-1}`, satisfying the `L²`
orthonormality, Plancherel, and Dirichlet-energy identities. -/
structure DirichletEigenfamily (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- The `k` complex-valued eigenfunctions extended by zero outside `Ω`. -/
  φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ
  /-- The corresponding Dirichlet eigenvalues `λ_j`. -/
  lam : Fin k → ℝ
  /-- Support contained in `Ω`. -/
  support : ∀ j x, x ∉ Ω → φ j x = 0
  /-- Each eigenfunction lies in `L²(ℝ^d)`. -/
  memLp : ∀ j, MemLp (φ j) 2 volume
  /-- `L²(ℝ^d)` orthonormality: `∫ conj(φ_i) φ_j = δ_{ij}`. -/
  orthonormal : ∀ i j : Fin k,
    ∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0
  /-- Plancherel normalization: `∫ ‖φ̂_j(ξ)‖^2 dξ = 1`. -/
  plancherel : ∀ j : Fin k,
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierNorm d (φ j) ξ‖ ^ 2 = 1
  /-- Dirichlet energy identity: `∫ ‖ξ‖^2 ‖φ̂_j(ξ)‖^2 dξ = λ_j`. -/
  energy : ∀ j : Fin k,
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2 = lam j
  /-- Integrability of `‖φ̂_j‖^2`. -/
  integrable_fourier_sq : ∀ j : Fin k,
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖fourierNorm d (φ j) ξ‖ ^ 2)
  /-- Integrability of `‖ξ‖^2 ‖φ̂_j(ξ)‖^2`. -/
  integrable_energy : ∀ j : Fin k,
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2)

end AbstractSpectralInterfaces

end PolyaEigenvalues
