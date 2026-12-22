module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import MassGap.QuantumRigidity.SmallFieldBlock

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators ComplexConjugate
open Finset Real Complex
open YMMassGap YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.SmallFieldBlock

namespace YMMassGap.FrontierVerified

section BalabanOperators4D

def balK (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) : ℝ :=
  p μ + if ℓ μ then Real.pi else 0

def balZ (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) : ℂ :=
  Complex.exp (Complex.I * (balK p ℓ μ : ℂ))

def balD (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) : ℂ :=
  balZ p ℓ μ - 1

def balD2 (p : Fin 4 → ℝ) (μ : Fin 4) : ℂ :=
  Complex.exp (Complex.I * (2 * p μ : ℝ)) - 1

def balLap (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) : ℝ :=
  ∑ μ : Fin 4, (2 - 2 * Real.cos (balK p ℓ μ))

def balQ0 (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) : ℂ :=
  ∏ μ : Fin 4, (1 + balZ p ℓ μ) / 2

def balQ1Str (p : Fin 4 → ℝ) (μ : Fin 4) (idx : (Fin 4 → Bool) × Fin 4) : ℂ :=
  if idx.2 = μ then balQ0 p idx.1 * ((1 + balZ p idx.1 μ) / 2) else 0

def balDDStarD (p : Fin 4 → ℝ) (A : (Fin 4 → Bool) × Fin 4 → ℂ)
    (idx : (Fin 4 → Bool) × Fin 4) : ℂ :=
  (balLap p idx.1 : ℂ) * A idx -
    balD p idx.1 idx.2 * ∑ ν : Fin 4, star (balD p idx.1 ν) * A (idx.1, ν)

def balQ1 (p : Fin 4 → ℝ) (w_ape : ℝ) (A : (Fin 4 → Bool) × Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  ∑ idx : (Fin 4 → Bool) × Fin 4,
    balQ1Str p μ idx * (A idx - (w_ape : ℂ) * balDDStarD p A idx)

private lemma balZ_sq (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) :
    balZ p ℓ μ ^ 2 = Complex.exp (Complex.I * (2 * p μ : ℝ)) := by
  unfold balZ balK
  rw [sq, ← Complex.exp_add]
  cases h : ℓ μ
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1; push_cast; ring
  · simp only [↓reduceIte]
    have hrew : Complex.I * ↑(p μ + Real.pi) + Complex.I * ↑(p μ + Real.pi) =
        Complex.I * ↑(2 * p μ) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [hrew, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma balZ_flip (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) :
    balZ p ℓ μ = (if ℓ μ then -1 else 1) * Complex.exp (Complex.I * (p μ : ℂ)) := by
  unfold balZ balK
  cases h : ℓ μ
  · simp
  · simp only [↓reduceIte]
    have hrew : Complex.I * ↑(p μ + Real.pi) = Complex.I * ↑(p μ) + Real.pi * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

private lemma balD_normSq_eq (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) :
    star (balD p ℓ μ) * balD p ℓ μ = ((2 - 2 * Real.cos (balK p ℓ μ) : ℝ) : ℂ) := by
  unfold balD balZ
  have hst : star (Complex.exp (Complex.I * (balK p ℓ μ : ℂ))) =
      Complex.exp (-(Complex.I * (balK p ℓ μ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [star_sub, star_one, hst]
  have hmul : Complex.exp (-(Complex.I * (balK p ℓ μ : ℂ))) *
      Complex.exp (Complex.I * (balK p ℓ μ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcos : Complex.exp (Complex.I * (balK p ℓ μ : ℂ)) +
      Complex.exp (-(Complex.I * (balK p ℓ μ : ℂ))) = 2 * (Real.cos (balK p ℓ μ) : ℂ) := by
    have h1 : Complex.exp (Complex.I * (balK p ℓ μ : ℂ)) =
        (Real.cos (balK p ℓ μ) : ℂ) + (Real.sin (balK p ℓ μ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (-(Complex.I * (balK p ℓ μ : ℂ))) =
        (Real.cos (balK p ℓ μ) : ℂ) - (Real.sin (balK p ℓ μ) : ℂ) * Complex.I := by
      have he : -(Complex.I * (balK p ℓ μ : ℂ)) = ((-balK p ℓ μ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    rw [h1, h2]; ring
  calc (Complex.exp (-(Complex.I * ↑(balK p ℓ μ))) - 1) *
        (Complex.exp (Complex.I * ↑(balK p ℓ μ)) - 1)
      = Complex.exp (-(Complex.I * ↑(balK p ℓ μ))) * Complex.exp (Complex.I * ↑(balK p ℓ μ)) + 1 -
          (Complex.exp (Complex.I * ↑(balK p ℓ μ)) + Complex.exp (-(Complex.I * ↑(balK p ℓ μ)))) := by ring
    _ = 1 + 1 - 2 * (Real.cos (balK p ℓ μ) : ℂ) := by rw [hmul, hcos]
    _ = ((2 - 2 * Real.cos (balK p ℓ μ) : ℝ) : ℂ) := by push_cast; ring

private lemma one_add_balZ_half_normSq (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) (μ : Fin 4) :
    ‖(1 + balZ p ℓ μ) / 2‖ ^ 2 = (1 + Real.cos (balK p ℓ μ)) / 2 := by
  have hsq : ‖(1 + balZ p ℓ μ) / 2‖ ^ 2 = Complex.normSq ((1 + balZ p ℓ μ) / 2) :=
    Complex.sq_norm _
  rw [hsq]
  unfold balZ
  rw [Complex.normSq_div, Complex.normSq_ofNat]
  have he : Complex.exp (Complex.I * (balK p ℓ μ : ℂ)) =
      Complex.cos (balK p ℓ μ) + Complex.sin (balK p ℓ μ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  rw [he, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.add_im, Complex.one_im, Complex.mul_im]
  have hsc := Real.cos_sq_add_sin_sq (balK p ℓ μ)
  nlinarith

private lemma balQ0_normSq_eq (p : Fin 4 → ℝ) (ℓ : Fin 4 → Bool) :
    ‖balQ0 p ℓ‖ ^ 2 = ∏ μ : Fin 4, (1 + Real.cos (balK p ℓ μ)) / 2 := by
  unfold balQ0
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun μ _ => one_add_balZ_half_normSq p ℓ μ

theorem balaban_q0_normSq_eq_one (p : Fin 4 → ℝ) :
    ∑ ℓ : Fin 4 → Bool, ‖balQ0 p ℓ‖ ^ 2 = 1 := by
  simp_rw [balQ0_normSq_eq, balK]
  have hfact : ∀ (f : Fin 4 → Bool → ℝ),
      ∑ ℓ : Fin 4 → Bool, ∏ μ : Fin 4, f μ (ℓ μ) =
      ∏ μ : Fin 4, (f μ false + f μ true) := by
    intro f
    have h1 := (Fintype.prod_sum (fun (μ : Fin 4) (b : Bool) => f μ b)).symm
    refine h1.trans ?_
    refine Finset.prod_congr rfl fun μ _ => by simp [add_comm]
  rw [hfact (fun μ b => (1 + Real.cos (p μ + if b then Real.pi else 0)) / 2)]
  refine Finset.prod_eq_one fun μ _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Real.cos_add_pi]
  ring

theorem balaban_exact_intertwining_all_p (p : Fin 4 → ℝ) (w_ape : ℝ)
    (φ : (Fin 4 → Bool) → ℂ) :
    let Dφ : (Fin 4 → Bool) × Fin 4 → ℂ := fun idx => balD p idx.1 idx.2 * φ idx.1
    (∀ idx, balDDStarD p Dφ idx = 0) ∧
    (∀ μ : Fin 4, balQ1 p w_ape Dφ μ = (1 / 2 : ℂ) * balD2 p μ * ∑ ℓ : Fin 4 → Bool, balQ0 p ℓ * φ ℓ) := by
  intro Dφ
  have hdd : ∀ idx, balDDStarD p Dφ idx = 0 := by
    intro ⟨ℓ, μ⟩
    unfold balDDStarD
    dsimp only [Dφ]
    have hsum : ∑ ν : Fin 4, star (balD p ℓ ν) * (balD p ℓ ν * φ ℓ) = (balLap p ℓ : ℂ) * φ ℓ := by
      have hrew : ∀ ν : Fin 4, star (balD p ℓ ν) * (balD p ℓ ν * φ ℓ) =
          ((2 - 2 * Real.cos (balK p ℓ ν) : ℝ) : ℂ) * φ ℓ := fun ν => by
        rw [← mul_assoc, balD_normSq_eq]
      simp_rw [hrew, ← Finset.sum_mul, ← Complex.ofReal_sum]
      rfl
    rw [hsum]; ring
  refine ⟨hdd, fun μ => ?_⟩
  unfold balQ1
  simp_rw [hdd, mul_zero, sub_zero]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ ℓ : Fin 4 → Bool,
      ∑ ν : Fin 4, balQ1Str p μ (ℓ, ν) * Dφ (ℓ, ν) =
      (1 / 2 : ℂ) * balD2 p μ * (balQ0 p ℓ * φ ℓ) := fun ℓ => by
    rw [Finset.sum_eq_single μ]
    · dsimp only [Dφ]
      unfold balQ1Str balD2 balD
      simp only [↓reduceIte]
      have hsq := balZ_sq p ℓ μ
      rw [← hsq]; ring
    · intro ν _ hν; unfold balQ1Str; simp [hν]
    · intro h; exact absurd (Finset.mem_univ μ) h
  simp_rw [hinner, ← Finset.mul_sum]

theorem balaban_coarse_gauge_invariance_all_p (p : Fin 4 → ℝ) (w_ape : ℝ)
    (hlap_pos : ∀ ℓ : Fin 4 → Bool, 0 < balLap p ℓ) :
    ∃ φ : (Fin 4 → Bool) → ℂ,
      let u : (Fin 4 → Bool) × Fin 4 → ℂ := fun idx => balD p idx.1 idx.2 * φ idx.1
      (∀ idx, balDDStarD p u idx = 0) ∧
      (∀ ℓ, (∑ ν : Fin 4, star (balD p ℓ ν) * u (ℓ, ν)) -
          star (balQ0 p ℓ) * ∑ ℓ' : Fin 4 → Bool, balQ0 p ℓ' *
            (∑ ν : Fin 4, star (balD p ℓ' ν) * u (ℓ', ν)) = 0) ∧
      (∀ μ : Fin 4, balQ1 p w_ape u μ = balD2 p μ) := by
  set S : ℝ := ∑ ℓ : Fin 4 → Bool, ‖balQ0 p ℓ‖ ^ 2 / balLap p ℓ
  have hS_pos : 0 < S := by
    have hsum1 := balaban_q0_normSq_eq_one p
    have hex : ∃ ℓ₀ : Fin 4 → Bool, 0 < ‖balQ0 p ℓ₀‖ ^ 2 := by
      by_contra h
      push Not at h
      have h0 : ∑ ℓ : Fin 4 → Bool, ‖balQ0 p ℓ‖ ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun ℓ _ => h ℓ
      linarith
    rcases hex with ⟨ℓ₀, hℓ₀⟩
    exact lt_of_lt_of_le (div_pos hℓ₀ (hlap_pos ℓ₀))
      (Finset.single_le_sum (f := fun ℓ => ‖balQ0 p ℓ‖ ^ 2 / balLap p ℓ)
        (fun ℓ _ => div_nonneg (sq_nonneg _) (hlap_pos ℓ).le) (Finset.mem_univ ℓ₀))
  let c : ℂ := (2 / S : ℝ)
  let φ : (Fin 4 → Bool) → ℂ := fun ℓ => c * star (balQ0 p ℓ) / (balLap p ℓ : ℂ)
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact (balaban_exact_intertwining_all_p p w_ape φ).1
  · intro ℓ
    have hdu : ∀ ℓ' : Fin 4 → Bool,
        ∑ ν : Fin 4, star (balD p ℓ' ν) * (balD p ℓ' ν * φ ℓ') = c * star (balQ0 p ℓ') := fun ℓ' => by
      have hrew : ∀ ν : Fin 4, star (balD p ℓ' ν) * (balD p ℓ' ν * φ ℓ') =
          ((2 - 2 * Real.cos (balK p ℓ' ν) : ℝ) : ℂ) * φ ℓ' := fun ν => by
        rw [← mul_assoc, balD_normSq_eq]
      simp_rw [hrew, ← Finset.sum_mul, ← Complex.ofReal_sum]
      change (balLap p ℓ' : ℂ) * (c * star (balQ0 p ℓ') / (balLap p ℓ' : ℂ)) = _
      have hne : (balLap p ℓ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlap_pos ℓ').ne'
      field_simp [hne]
    simp_rw [hdu]
    have hq1 : ∑ ℓ' : Fin 4 → Bool, balQ0 p ℓ' * (c * star (balQ0 p ℓ')) = c := by
      have hrew : ∀ ℓ' : Fin 4 → Bool,
          balQ0 p ℓ' * (c * star (balQ0 p ℓ')) = c * ((‖balQ0 p ℓ'‖ ^ 2 : ℝ) : ℂ) := fun ℓ' => by
        rw [mul_left_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      simp_rw [hrew, ← Finset.mul_sum, ← Complex.ofReal_sum, balaban_q0_normSq_eq_one,
        Complex.ofReal_one, mul_one]
    rw [hq1]; ring
  · intro μ
    rw [(balaban_exact_intertwining_all_p p w_ape φ).2 μ]
    have hqφ : ∑ ℓ : Fin 4 → Bool, balQ0 p ℓ * φ ℓ = 2 := by
      have hrew : ∀ ℓ : Fin 4 → Bool,
          balQ0 p ℓ * φ ℓ = c * ((‖balQ0 p ℓ‖ ^ 2 / balLap p ℓ : ℝ) : ℂ) := fun ℓ => by
        dsimp only [φ]
        rw [Complex.ofReal_div, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
        ring
      simp_rw [hrew, ← Finset.mul_sum, ← Complex.ofReal_sum]
      change ((2 / S : ℝ) : ℂ) * (S : ℂ) = 2
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hS_pos.ne']
      norm_num
    rw [hqφ]; ring

private lemma bernoulli_prod_fin4 (s : Fin 4 → ℝ) (h0 : ∀ μ, 0 ≤ s μ) (h1 : ∀ μ, s μ ≤ 1) :
    1 - ∑ μ : Fin 4, s μ ≤ ∏ μ : Fin 4, (1 - s μ) := by
  have h2 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 1 - (a + b) ≤ (1 - a) * (1 - b) := by
    intro a b ha _ hb _; nlinarith
  have h01 : 0 ≤ 1 - s 0 := by linarith [h1 0]
  have h11 : 0 ≤ 1 - s 1 := by linarith [h1 1]
  have h21 : 0 ≤ 1 - s 2 := by linarith [h1 2]
  have h31 : 0 ≤ 1 - s 3 := by linarith [h1 3]
  have h12 : 1 - (s 0 + s 1) ≤ (1 - s 0) * (1 - s 1) := by nlinarith [h0 0, h0 1]
  have h34 : 1 - (s 2 + s 3) ≤ (1 - s 2) * (1 - s 3) := by nlinarith [h0 2, h0 3]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  have hmid : (1 - (s 0 + s 1)) * (1 - s 2) ≤ (1 - s 0) * (1 - s 1) * (1 - s 2) :=
    mul_le_mul_of_nonneg_right h12 h21
  have hstep3 : 1 - (s 0 + s 1 + s 2) ≤ (1 - s 0) * (1 - s 1) * (1 - s 2) := by
    have : 0 ≤ (s 0 + s 1) * s 2 := mul_nonneg (add_nonneg (h0 0) (h0 1)) (h0 2)
    nlinarith
  have hstep4 : (1 - (s 0 + s 1 + s 2)) * (1 - s 3) ≤
      (1 - s 0) * (1 - s 1) * (1 - s 2) * (1 - s 3) :=
    mul_le_mul_of_nonneg_right hstep3 h31
  have : 0 ≤ (s 0 + s 1 + s 2) * s 3 :=
    mul_nonneg (add_nonneg (add_nonneg (h0 0) (h0 1)) (h0 2)) (h0 3)
  nlinarith

theorem balaban_ghost_spectral_gap_ge_two (p : Fin 4 → ℝ)
    (u : (Fin 4 → Bool) → ℂ) (horth : ∑ ℓ : Fin 4 → Bool, balQ0 p ℓ * u ℓ = 0) :
    2 * ∑ ℓ : Fin 4 → Bool, ‖u ℓ‖ ^ 2 ≤ ∑ ℓ : Fin 4 → Bool, balLap p ℓ * ‖u ℓ‖ ^ 2 := by
  let ℓStar : Fin 4 → Bool := fun μ => decide (Real.cos (p μ) < 0)
  let s : Fin 4 → ℝ := fun μ => (1 - |Real.cos (p μ)|) / 2
  have hcos_star : ∀ μ : Fin 4, Real.cos (balK p ℓStar μ) = |Real.cos (p μ)| := fun μ => by
    unfold balK; dsimp only [ℓStar]
    by_cases hneg : Real.cos (p μ) < 0
    · simp only [decide_eq_true_eq, hneg, ↓reduceIte, Real.cos_add_pi, abs_of_neg hneg]
    · push Not at hneg
      simp only [decide_eq_true_eq, not_lt.mpr hneg, ↓reduceIte, add_zero, abs_of_nonneg hneg]
  have hcos_flip : ∀ (ℓ : Fin 4 → Bool) (μ : Fin 4),
      ℓ μ ≠ ℓStar μ → Real.cos (balK p ℓ μ) = -|Real.cos (p μ)| := fun ℓ μ hne => by
    unfold balK; dsimp only [ℓStar] at hne
    by_cases hneg : Real.cos (p μ) < 0
    · have hℓ : ℓ μ = false := by cases h : ℓ μ <;> simp [h, hneg] at hne ⊢
      simp [hℓ, abs_of_neg hneg]
    · push Not at hneg
      have hℓ : ℓ μ = true := by cases h : ℓ μ <;> simp [h, not_lt.mpr hneg] at hne ⊢
      simp [hℓ, Real.cos_add_pi, abs_of_nonneg hneg]
  have hlap_term_nn : ∀ (ℓ : Fin 4 → Bool) (μ : Fin 4), 0 ≤ 2 - 2 * Real.cos (balK p ℓ μ) := fun ℓ μ => by
    linarith [Real.cos_le_one (balK p ℓ μ)]
  have hlap_star : balLap p ℓStar = 4 * ∑ μ : Fin 4, s μ := by
    unfold balLap; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by rw [hcos_star μ]; dsimp only [s]; ring
  have hlap_ge2_ne : ∀ ℓ : Fin 4 → Bool, ℓ ≠ ℓStar → 2 ≤ balLap p ℓ ∧ 4 ≤ balLap p ℓ + balLap p ℓStar := by
    intro ℓ hne
    have hex : ∃ μ₀ : Fin 4, ℓ μ₀ ≠ ℓStar μ₀ := by
      by_contra h; push Not at h; exact hne (funext h)
    rcases hex with ⟨μ₀, hμ₀⟩
    have ht1 : 2 ≤ 2 - 2 * Real.cos (balK p ℓ μ₀) := by
      rw [hcos_flip ℓ μ₀ hμ₀]; linarith [abs_nonneg (Real.cos (p μ₀))]
    have ht2 : (2 - 2 * Real.cos (balK p ℓ μ₀)) + (2 - 2 * Real.cos (balK p ℓStar μ₀)) = 4 := by
      rw [hcos_flip ℓ μ₀ hμ₀, hcos_star μ₀]; ring
    have hge1 : 2 - 2 * Real.cos (balK p ℓ μ₀) ≤ balLap p ℓ :=
      Finset.single_le_sum (fun μ _ => hlap_term_nn ℓ μ) (Finset.mem_univ μ₀)
    have hge2 : 2 - 2 * Real.cos (balK p ℓStar μ₀) ≤ balLap p ℓStar :=
      Finset.single_le_sum (fun μ _ => hlap_term_nn ℓStar μ) (Finset.mem_univ μ₀)
    exact ⟨ht1.trans hge1, by linarith⟩
  by_cases hcase : 2 ≤ balLap p ℓStar
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hge : 2 ≤ balLap p ℓ := by
      by_cases h : ℓ = ℓStar
      · subst h; exact hcase
      · exact (hlap_ge2_ne ℓ h).1
    exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
  · push Not at hcase
    have hs0 : ∀ μ, 0 ≤ s μ := fun μ => by dsimp only [s]; linarith [Real.abs_cos_le_one (p μ)]
    have hs1 : ∀ μ, s μ ≤ 1 := fun μ => by dsimp only [s]; linarith [abs_nonneg (Real.cos (p μ))]
    have hq_star_ge : 1 - balLap p ℓStar / 4 ≤ ‖balQ0 p ℓStar‖ ^ 2 := by
      rw [balQ0_normSq_eq, hlap_star]
      have hprod : ∏ μ : Fin 4, (1 + Real.cos (balK p ℓStar μ)) / 2 = ∏ μ : Fin 4, (1 - s μ) :=
        Finset.prod_congr rfl fun μ _ => by rw [hcos_star μ]; dsimp only [s]; ring
      rw [hprod]
      have hb := bernoulli_prod_fin4 s hs0 hs1
      linarith
    have hq_gt_half : (1 / 2 : ℝ) < ‖balQ0 p ℓStar‖ ^ 2 := by linarith
    have hq_rest_le : ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖balQ0 p ℓ‖ ^ 2 ≤ ‖balQ0 p ℓStar‖ ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun ℓ => ‖balQ0 p ℓ‖ ^ 2) (Finset.mem_univ ℓStar)
      rw [balaban_q0_normSq_eq_one] at hsplit
      linarith

    have hu_eq : balQ0 p ℓStar * u ℓStar = -∑ ℓ ∈ Finset.univ.erase ℓStar, balQ0 p ℓ * u ℓ := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun ℓ => balQ0 p ℓ * u ℓ) (Finset.mem_univ ℓStar)
      rw [horth] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit
    have hcs_sq : ‖balQ0 p ℓStar‖ ^ 2 * ‖u ℓStar‖ ^ 2 ≤
        (∑ ℓ ∈ Finset.univ.erase ℓStar, ‖balQ0 p ℓ‖ ^ 2) *
        (∑ ℓ ∈ Finset.univ.erase ℓStar, ‖u ℓ‖ ^ 2) := by
      have hnorm : ‖balQ0 p ℓStar‖ * ‖u ℓStar‖ ≤
          ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖balQ0 p ℓ‖ * ‖u ℓ‖ := by
        calc ‖balQ0 p ℓStar‖ * ‖u ℓStar‖
            = ‖balQ0 p ℓStar * u ℓStar‖ := (norm_mul _ _).symm
          _ = ‖∑ ℓ ∈ Finset.univ.erase ℓStar, balQ0 p ℓ * u ℓ‖ := by rw [hu_eq, norm_neg]
          _ ≤ ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖balQ0 p ℓ * u ℓ‖ := norm_sum_le _ _
          _ = ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖balQ0 p ℓ‖ * ‖u ℓ‖ :=
                Finset.sum_congr rfl fun ℓ _ => norm_mul _ _
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm 2
      rw [mul_pow] at hsq
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hu_star_le : ‖u ℓStar‖ ^ 2 ≤ ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖u ℓ‖ ^ 2 := by
      have h1 : ‖balQ0 p ℓStar‖ ^ 2 * ‖u ℓStar‖ ^ 2 ≤
          ‖balQ0 p ℓStar‖ ^ 2 * ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖u ℓ‖ ^ 2 :=
        hcs_sq.trans (mul_le_mul_of_nonneg_right hq_rest_le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact le_of_mul_le_mul_left h1 (by linarith)
    have hdiff_le : (2 - balLap p ℓStar) * ‖u ℓStar‖ ^ 2 ≤
        ∑ ℓ ∈ Finset.univ.erase ℓStar, (balLap p ℓ - 2) * ‖u ℓ‖ ^ 2 := by
      calc (2 - balLap p ℓStar) * ‖u ℓStar‖ ^ 2
          ≤ (2 - balLap p ℓStar) * ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖u ℓ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hu_star_le (by linarith)
        _ = ∑ ℓ ∈ Finset.univ.erase ℓStar, (2 - balLap p ℓStar) * ‖u ℓ‖ ^ 2 := Finset.mul_sum ..
        _ ≤ ∑ ℓ ∈ Finset.univ.erase ℓStar, (balLap p ℓ - 2) * ‖u ℓ‖ ^ 2 := by
            refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            linarith [(hlap_ge2_ne ℓ (Finset.mem_erase.mp hℓ).1).2]
    have hsplit_lhs := Finset.add_sum_erase Finset.univ (fun ℓ => ‖u ℓ‖ ^ 2) (Finset.mem_univ ℓStar)
    have hsplit_rhs := Finset.add_sum_erase Finset.univ (fun ℓ => balLap p ℓ * ‖u ℓ‖ ^ 2) (Finset.mem_univ ℓStar)
    have hsum_sub : ∑ ℓ ∈ Finset.univ.erase ℓStar, (balLap p ℓ - 2) * ‖u ℓ‖ ^ 2 =
        (∑ ℓ ∈ Finset.univ.erase ℓStar, balLap p ℓ * ‖u ℓ‖ ^ 2) -
        2 * ∑ ℓ ∈ Finset.univ.erase ℓStar, ‖u ℓ‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    linarith

end BalabanOperators4D

section QuaternionCoercivityAndBianchi

def su2Exp (a : Fin 3 → ℝ) : SU2 :=
  let r := vecNorm3 a
  if hr : r = 0 then 1
  else
    ⟨![Real.cos (r / 2), (Real.sin (r / 2) / r) * a 0,
       (Real.sin (r / 2) / r) * a 1, (Real.sin (r / 2) / r) * a 2], by
      have hr2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = r ^ 2 := by
        dsimp only [r]; unfold vecNorm3 vecDot3
        rw [Real.sq_sqrt (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)])]; ring
      have hsc := Real.cos_sq_add_sin_sq (r / 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hfac : ((Real.sin (r / 2) / r) * a 0) ^ 2 + ((Real.sin (r / 2) / r) * a 1) ^ 2 +
          ((Real.sin (r / 2) / r) * a 2) ^ 2 = Real.sin (r / 2) ^ 2 := by
        have h1 : ((Real.sin (r / 2) / r) * a 0) ^ 2 + ((Real.sin (r / 2) / r) * a 1) ^ 2 +
            ((Real.sin (r / 2) / r) * a 2) ^ 2 =
            (Real.sin (r / 2) / r) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by ring
        rw [h1, hr2]; field_simp [hr]
      linarith⟩

private lemma vecNorm3_sq_fv (v : Fin 3 → ℝ) : vecNorm3 v ^ 2 = vecDot3 v v :=
  Real.sq_sqrt (by unfold vecDot3; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])

private lemma vecNorm3_nonneg_fv (v : Fin 3 → ℝ) : 0 ≤ vecNorm3 v := Real.sqrt_nonneg _

private lemma vecNorm3_eq_zero_iff (v : Fin 3 → ℝ) : vecNorm3 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : vecDot3 v v = 0 := by rw [← vecNorm3_sq_fv, h, zero_pow (by norm_num)]
    unfold vecDot3 at hsq
    funext i; simp only [Pi.zero_apply]
    match i with
    | 0 => nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    | 1 => nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    | 2 => nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  · rintro rfl; unfold vecNorm3 vecDot3; simp

private lemma vecNorm3_add_le_fv (a b : Fin 3 → ℝ) : vecNorm3 (a + b) ≤ vecNorm3 a + vecNorm3 b := by
  unfold vecNorm3; rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hexp : vecDot3 (a + b) (a + b) = vecDot3 a a + vecDot3 b b + 2 * vecDot3 a b := by
    unfold vecDot3; simp only [Pi.add_apply]; ring
  have hcs : vecDot3 a b ≤ Real.sqrt (vecDot3 a a) * Real.sqrt (vecDot3 b b) := by
    by_cases hneg : vecDot3 a b ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      have hsq : vecDot3 a b ^ 2 ≤ vecDot3 a a * vecDot3 b b := by
        unfold vecDot3
        nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
                   sq_nonneg (a 1 * b 2 - a 2 * b 1)]
      have h2 : vecDot3 a b ^ 2 ≤ (Real.sqrt (vecDot3 a a) * Real.sqrt (vecDot3 b b)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by unfold vecDot3; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]),
          Real.sq_sqrt (by unfold vecDot3; nlinarith [sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)])]
        exact hsq
      have h3 := sq_le_sq.mp h2
      rwa [abs_of_pos hneg, abs_of_nonneg (by positivity)] at h3
  rw [hexp, add_sq, Real.sq_sqrt (by unfold vecDot3; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]),
    Real.sq_sqrt (by unfold vecDot3; nlinarith [sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)])]
  linarith

private lemma vecNorm3_sub_le_fv (a b : Fin 3 → ℝ) : vecNorm3 (a - b) ≤ vecNorm3 a + vecNorm3 b := by
  have hneg : vecNorm3 (-b) = vecNorm3 b := by
    unfold vecNorm3 vecDot3; simp only [Pi.neg_apply]; congr 1; ring
  rw [sub_eq_add_neg]; exact (vecNorm3_add_le_fv a (-b)).trans (by rw [hneg])

private lemma vecNorm3_smul_fv (c : ℝ) (v : Fin 3 → ℝ) : vecNorm3 (c • v) = |c| * vecNorm3 v := by
  unfold vecNorm3 vecDot3
  have heq : (c • v) 0 * (c • v) 0 + (c • v) 1 * (c • v) 1 + (c • v) 2 * (c • v) 2 =
      c ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma vecNorm3_cross_le_fv (a b : Fin 3 → ℝ) :
    vecNorm3 (vecCross3 a b) ≤ vecNorm3 a * vecNorm3 b := by
  have hlag : vecDot3 (vecCross3 a b) (vecCross3 a b) ≤ vecDot3 a a * vecDot3 b b := by
    unfold vecDot3 vecCross3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  unfold vecNorm3
  rw [← Real.sqrt_mul (by unfold vecDot3; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)])]
  exact Real.sqrt_le_sqrt hlag

private lemma sin_div_antiOn {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.sin y / y ≤ Real.sin x / x := by

  have haux : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
    intro t ht
    have hm : MonotoneOn (fun s => Real.sin s - s * Real.cos s) (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · exact (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn
      · intro s hs
        rw [interior_Icc] at hs
        have hd : HasDerivAt (fun r => Real.sin r - r * Real.cos r) (s * Real.sin s) s := by
          have h1 := Real.hasDerivAt_sin s
          have h2 : HasDerivAt (fun r => r * Real.cos r) (1 * Real.cos s + s * -Real.sin s) s :=
            (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
          have h3 := h1.sub h2
          rwa [show Real.cos s - (1 * Real.cos s + s * -Real.sin s) = s * Real.sin s by ring] at h3
        rw [hd.deriv]
        exact mul_nonneg hs.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2]))
    have h0 := hm ⟨le_rfl, by positivity⟩ ht ht.1
    simp only [Real.sin_zero, zero_mul, sub_self] at h0
    linarith
  have hanti : AntitoneOn (fun t => Real.sin t / t) (Set.Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
    · exact Real.continuous_sin.continuousOn.div continuousOn_id fun t ht => (lt_of_lt_of_le hx0 ht.1).ne'
    · exact Real.differentiable_sin.differentiableOn.div differentiableOn_id fun t ht =>
        (lt_of_lt_of_le hx0 (interior_subset ht).1).ne'
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_trans hx0 ht.1
      have hd : HasDerivAt (fun r => Real.sin r / r) ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht_pos.ne'
      rw [hd.deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [haux t ⟨ht_pos.le, by linarith [ht.2]⟩]) (sq_nonneg t)
  exact hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

theorem exact_s3_quaternion_coercivity
    (a₀ a₁ a₂ a₃ : Fin 3 → ℝ) {a_max ε : ℝ}
    (hamax0 : 0 < a_max) (hamax_lt : a_max < Real.pi)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h0 : vecNorm3 a₀ ≤ a_max) (h1 : vecNorm3 a₁ ≤ a_max)
    (h2 : vecNorm3 a₂ ≤ a_max) (h3 : vecNorm3 a₃ ≤ a_max) :
    let U_p := su2Exp a₀ * su2Exp a₁ * (su2Exp a₂)⁻¹ * (su2Exp a₃)⁻¹
    let da := a₀ + a₁ - a₂ - a₃
    let c_min := Real.sin a_max / a_max
    let c_mid := (1 + c_min) / 2
    let gam := (Real.sin (a_max / 2) + (1 - c_min)) ^ 2
    (1 - ε) * c_mid ^ 2 * vecNorm3 da ^ 2 -
        ((1 - ε) / ε) * gam * (vecNorm3 a₀ ^ 2 + vecNorm3 a₁ ^ 2 + vecNorm3 a₂ ^ 2 + vecNorm3 a₃ ^ 2) ≤
      8 * (1 - U_p.1 0) := by
  intro U_p da c_min c_mid gam
  set q₀ := su2Exp a₀; set q₁ := su2Exp a₁; set q₂ := su2Exp a₂; set q₃ := su2Exp a₃

  let cf : (Fin 3 → ℝ) → ℝ := fun a => Real.cos (vecNorm3 a / 2)
  let sf : (Fin 3 → ℝ) → ℝ := fun a =>
    if vecNorm3 a = 0 then 1 else Real.sin (vecNorm3 a / 2) / (vecNorm3 a / 2)
  have hq_parts : ∀ a : Fin 3 → ℝ,
      (su2Exp a).1 0 = cf a ∧ su2ImVec (su2Exp a) = (sf a / 2) • a := fun a => by
    unfold su2Exp su2ImVec cf sf
    by_cases hr : vecNorm3 a = 0
    · have ha0 : a = 0 := (vecNorm3_eq_zero_iff a).mp hr
      subst ha0
      simp only [hr, ↓reduceDIte, ↓reduceIte, zero_div, Real.cos_zero]
      refine ⟨rfl, ?_⟩
      funext i
      match i with
      | 0 => simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Matrix.cons_val_zero]; rfl
      | 1 => simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Matrix.cons_val_one]; rfl
      | 2 => simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, Matrix.cons_val]; rfl
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      refine ⟨rfl, ?_⟩
      funext i
      match i with
      | 0 =>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hr]
      | 1 =>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hr]
      | 2 =>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hr]
  have hcf_bounds : ∀ a : Fin 3 → ℝ, vecNorm3 a ≤ a_max →
      Real.cos (a_max / 2) ≤ cf a ∧ cf a ≤ 1 := fun a ha => by
    dsimp only [cf]
    refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [vecNorm3_nonneg_fv a]) (by linarith) (by linarith),
      Real.cos_le_one _⟩
  have hsf_bounds : ∀ a : Fin 3 → ℝ, vecNorm3 a ≤ a_max →
      Real.sin (a_max / 2) / (a_max / 2) ≤ sf a ∧ sf a ≤ 1 := fun a ha => by
    dsimp only [sf]
    by_cases hr : vecNorm3 a = 0
    · simp only [hr, ↓reduceIte]
      have hhalf : 0 < a_max / 2 := by positivity
      exact ⟨(div_le_one hhalf).mpr (Real.sin_le hhalf.le), le_rfl⟩
    · simp only [hr, ↓reduceIte]
      have hrpos : 0 < vecNorm3 a := lt_of_le_of_ne (vecNorm3_nonneg_fv a) (Ne.symm hr)
      have hhalf : 0 < vecNorm3 a / 2 := by positivity
      exact ⟨sin_div_antiOn hhalf (by linarith) (by linarith),
        (div_le_one hhalf).mpr (Real.sin_le hhalf.le)⟩
  have hcos_half_nn : 0 ≤ Real.cos (a_max / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_half_nn : 0 ≤ Real.sin (a_max / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hprod_cmin : Real.cos (a_max / 2) * (Real.sin (a_max / 2) / (a_max / 2)) = c_min := by
    dsimp only [c_min]
    have h2 : Real.sin a_max = 2 * Real.sin (a_max / 2) * Real.cos (a_max / 2) := by
      have := Real.sin_two_mul (a_max / 2)
      rwa [show 2 * (a_max / 2) = a_max by ring] at this
    rw [h2]; field_simp [hamax0.ne']
  have hα_bounds : ∀ a b : Fin 3 → ℝ, vecNorm3 a ≤ a_max → vecNorm3 b ≤ a_max →
      |cf b * sf a - c_mid| ≤ (1 - c_min) / 2 := fun a b ha hb => by
    have hcb := hcf_bounds b hb
    have hsa := hsf_bounds a ha
    have hlo : c_min ≤ cf b * sf a := by
      rw [← hprod_cmin]
      exact mul_le_mul hcb.1 hsa.1 (by positivity) (hcos_half_nn.trans hcb.1)
    have hhi : cf b * sf a ≤ 1 := by
      have := mul_le_mul hcb.2 hsa.2 (by linarith [hsa.1, show (0 : ℝ) ≤ Real.sin (a_max / 2) / (a_max / 2) by positivity]) (by norm_num)
      linarith
    exact abs_le.mpr ⟨by dsimp only [c_mid]; linarith, by dsimp only [c_mid]; linarith⟩

  set V : Fin 3 → ℝ := (2 : ℝ) • (su2ImVec (q₀ * q₁) - su2ImVec (q₃ * q₂))
  have hstep1 : vecNorm3 V ^ 2 ≤ 8 * (1 - U_p.1 0) := by
    rw [vecNorm3_sq_fv]
    have hq01 : (q₀ * q₁).1 0 ^ 2 + (q₀ * q₁).1 1 ^ 2 + (q₀ * q₁).1 2 ^ 2 + (q₀ * q₁).1 3 ^ 2 = 1 :=
      (q₀ * q₁).2
    have hq32 : (q₃ * q₂).1 0 ^ 2 + (q₃ * q₂).1 1 ^ 2 + (q₃ * q₂).1 2 ^ 2 + (q₃ * q₂).1 3 ^ 2 = 1 :=
      (q₃ * q₂).2
    have hUp_eq : U_p = (q₀ * q₁) * (q₃ * q₂)⁻¹ := by
      dsimp only [U_p, q₀, q₁, q₂, q₃]; group
    have hU0 : U_p.1 0 = (q₀ * q₁).1 0 * (q₃ * q₂).1 0 + (q₀ * q₁).1 1 * (q₃ * q₂).1 1 +
        (q₀ * q₁).1 2 * (q₃ * q₂).1 2 + (q₀ * q₁).1 3 * (q₃ * q₂).1 3 := by
      rw [hUp_eq]
      change SU2.qmul (q₀ * q₁).1 (SU2.qconj (q₃ * q₂).1) 0 = _
      simp only [SU2.qmul, SU2.qconj]; ring
    rw [hU0]
    dsimp only [V, vecDot3, su2ImVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg ((q₀ * q₁).1 0 - (q₃ * q₂).1 0)]

  set R : Fin 3 → ℝ := V - c_mid • da
  have hV_eq : V = c_mid • da + R := by dsimp only [R]; abel

  have hIm_mul : ∀ p q : SU2,
      su2ImVec (p * q) = (q.1 0) • su2ImVec p + (p.1 0) • su2ImVec q + vecCross3 (su2ImVec p) (su2ImVec q) := by
    intro p q
    funext i
    match i with
    | 0 =>
      change SU2.qmul p.1 q.1 1 = _
      simp only [SU2.qmul, su2ImVec, vecCross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    | 1 =>
      change SU2.qmul p.1 q.1 2 = _
      simp only [SU2.qmul, su2ImVec, vecCross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    | 2 =>
      change SU2.qmul p.1 q.1 3 = _
      simp only [SU2.qmul, su2ImVec, vecCross3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hR_eq : R =
      ((cf a₁ * sf a₀ - c_mid) • a₀ + (cf a₀ * sf a₁ - c_mid) • a₁) -
      ((cf a₃ * sf a₂ - c_mid) • a₂ + (cf a₂ * sf a₃ - c_mid) • a₃) +
      ((2 : ℝ) • vecCross3 (su2ImVec q₀) (su2ImVec q₁) - (2 : ℝ) • vecCross3 (su2ImVec q₃) (su2ImVec q₂)) := by
    dsimp only [R, V, da]
    rw [hIm_mul q₀ q₁, hIm_mul q₃ q₂,
      (hq_parts a₀).1, (hq_parts a₀).2, (hq_parts a₁).1, (hq_parts a₁).2,
      (hq_parts a₂).1, (hq_parts a₂).2, (hq_parts a₃).1, (hq_parts a₃).2]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

  have hcross_bd : ∀ a b : Fin 3 → ℝ, vecNorm3 a ≤ a_max → vecNorm3 b ≤ a_max →
      vecNorm3 ((2 : ℝ) • vecCross3 (su2ImVec (su2Exp a)) (su2ImVec (su2Exp b))) ≤
        (Real.sin (a_max / 2) / 2) * (vecNorm3 a + vecNorm3 b) := by
    intro a b ha hb
    have hva : vecNorm3 (su2ImVec (su2Exp a)) = Real.sin (vecNorm3 a / 2) := by
      rw [(hq_parts a).2, vecNorm3_smul_fv]
      by_cases hr : vecNorm3 a = 0
      · rw [hr, zero_div, Real.sin_zero, mul_zero]
      · have hrpos : 0 < vecNorm3 a := lt_of_le_of_ne (vecNorm3_nonneg_fv a) (Ne.symm hr)
        have hsin_nn : 0 ≤ Real.sin (vecNorm3 a / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hsf_eq : sf a / 2 = Real.sin (vecNorm3 a / 2) / vecNorm3 a := by
          dsimp only [sf]; simp only [hr, ↓reduceIte]; field_simp [hr]
        rw [hsf_eq, abs_of_nonneg (div_nonneg hsin_nn hrpos.le), div_mul_cancel₀ _ hr]
    have hvb : vecNorm3 (su2ImVec (su2Exp b)) = Real.sin (vecNorm3 b / 2) := by
      rw [(hq_parts b).2, vecNorm3_smul_fv]
      by_cases hr : vecNorm3 b = 0
      · rw [hr, zero_div, Real.sin_zero, mul_zero]
      · have hrpos : 0 < vecNorm3 b := lt_of_le_of_ne (vecNorm3_nonneg_fv b) (Ne.symm hr)
        have hsin_nn : 0 ≤ Real.sin (vecNorm3 b / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hsf_eq : sf b / 2 = Real.sin (vecNorm3 b / 2) / vecNorm3 b := by
          dsimp only [sf]; simp only [hr, ↓reduceIte]; field_simp [hr]
        rw [hsf_eq, abs_of_nonneg (div_nonneg hsin_nn hrpos.le), div_mul_cancel₀ _ hr]
    have hsa_le1 : Real.sin (vecNorm3 a / 2) ≤ Real.sin (a_max / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [vecNorm3_nonneg_fv a]) (by linarith) (by linarith)
    have hsb_le1 : Real.sin (vecNorm3 b / 2) ≤ Real.sin (a_max / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [vecNorm3_nonneg_fv b]) (by linarith) (by linarith)
    have hsa_le2 : Real.sin (vecNorm3 a / 2) ≤ vecNorm3 a / 2 := Real.sin_le (by linarith [vecNorm3_nonneg_fv a])
    have hsb_le2 : Real.sin (vecNorm3 b / 2) ≤ vecNorm3 b / 2 := Real.sin_le (by linarith [vecNorm3_nonneg_fv b])
    have hsa_nn : 0 ≤ Real.sin (vecNorm3 a / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [vecNorm3_nonneg_fv a]) (by linarith)
    have hsb_nn : 0 ≤ Real.sin (vecNorm3 b / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [vecNorm3_nonneg_fv b]) (by linarith)
    have hp1 : Real.sin (vecNorm3 a / 2) * Real.sin (vecNorm3 b / 2) ≤ Real.sin (a_max / 2) * (vecNorm3 b / 2) :=
      mul_le_mul hsa_le1 hsb_le2 hsb_nn hsin_half_nn
    have hp2 : Real.sin (vecNorm3 a / 2) * Real.sin (vecNorm3 b / 2) ≤ (vecNorm3 a / 2) * Real.sin (a_max / 2) :=
      mul_le_mul hsa_le2 hsb_le1 hsb_nn (by linarith [vecNorm3_nonneg_fv a])
    calc vecNorm3 ((2 : ℝ) • vecCross3 (su2ImVec (su2Exp a)) (su2ImVec (su2Exp b)))
        = 2 * vecNorm3 (vecCross3 (su2ImVec (su2Exp a)) (su2ImVec (su2Exp b))) := by
          rw [vecNorm3_smul_fv]; norm_num
      _ ≤ 2 * (vecNorm3 (su2ImVec (su2Exp a)) * vecNorm3 (su2ImVec (su2Exp b))) :=
          mul_le_mul_of_nonneg_left (vecNorm3_cross_le_fv _ _) (by norm_num)
      _ = 2 * (Real.sin (vecNorm3 a / 2) * Real.sin (vecNorm3 b / 2)) := by rw [hva, hvb]
      _ ≤ (Real.sin (a_max / 2) / 2) * (vecNorm3 a + vecNorm3 b) := by linarith

  have hR_norm : vecNorm3 R ≤ ((Real.sin (a_max / 2) + (1 - c_min)) / 2) *
      (vecNorm3 a₀ + vecNorm3 a₁ + vecNorm3 a₂ + vecNorm3 a₃) := by
    rw [hR_eq]
    have ht1 := vecNorm3_add_le_fv
      (((cf a₁ * sf a₀ - c_mid) • a₀ + (cf a₀ * sf a₁ - c_mid) • a₁) -
        ((cf a₃ * sf a₂ - c_mid) • a₂ + (cf a₂ * sf a₃ - c_mid) • a₃))
      ((2 : ℝ) • vecCross3 (su2ImVec q₀) (su2ImVec q₁) - (2 : ℝ) • vecCross3 (su2ImVec q₃) (su2ImVec q₂))
    have ht2 := vecNorm3_sub_le_fv
      ((cf a₁ * sf a₀ - c_mid) • a₀ + (cf a₀ * sf a₁ - c_mid) • a₁)
      ((cf a₃ * sf a₂ - c_mid) • a₂ + (cf a₂ * sf a₃ - c_mid) • a₃)
    have ht3 := vecNorm3_add_le_fv ((cf a₁ * sf a₀ - c_mid) • a₀) ((cf a₀ * sf a₁ - c_mid) • a₁)
    have ht4 := vecNorm3_add_le_fv ((cf a₃ * sf a₂ - c_mid) • a₂) ((cf a₂ * sf a₃ - c_mid) • a₃)
    have ht5 := vecNorm3_sub_le_fv ((2 : ℝ) • vecCross3 (su2ImVec q₀) (su2ImVec q₁))
      ((2 : ℝ) • vecCross3 (su2ImVec q₃) (su2ImVec q₂))
    rw [vecNorm3_smul_fv, vecNorm3_smul_fv] at ht3
    rw [vecNorm3_smul_fv, vecNorm3_smul_fv] at ht4
    have ha0 := mul_le_mul_of_nonneg_right (hα_bounds a₀ a₁ h0 h1) (vecNorm3_nonneg_fv a₀)
    have ha1 := mul_le_mul_of_nonneg_right (hα_bounds a₁ a₀ h1 h0) (vecNorm3_nonneg_fv a₁)
    have ha2 := mul_le_mul_of_nonneg_right (hα_bounds a₂ a₃ h2 h3) (vecNorm3_nonneg_fv a₂)
    have ha3 := mul_le_mul_of_nonneg_right (hα_bounds a₃ a₂ h3 h2) (vecNorm3_nonneg_fv a₃)
    have hc01 := hcross_bd a₀ a₁ h0 h1
    have hc32 := hcross_bd a₃ a₂ h3 h2
    linarith
  have hR_sq : vecNorm3 R ^ 2 ≤ gam * (vecNorm3 a₀ ^ 2 + vecNorm3 a₁ ^ 2 + vecNorm3 a₂ ^ 2 + vecNorm3 a₃ ^ 2) := by
    have hcs4 : (vecNorm3 a₀ + vecNorm3 a₁ + vecNorm3 a₂ + vecNorm3 a₃) ^ 2 ≤
        4 * (vecNorm3 a₀ ^ 2 + vecNorm3 a₁ ^ 2 + vecNorm3 a₂ ^ 2 + vecNorm3 a₃ ^ 2) := by
      nlinarith [sq_nonneg (vecNorm3 a₀ - vecNorm3 a₁), sq_nonneg (vecNorm3 a₀ - vecNorm3 a₂),
        sq_nonneg (vecNorm3 a₀ - vecNorm3 a₃), sq_nonneg (vecNorm3 a₁ - vecNorm3 a₂),
        sq_nonneg (vecNorm3 a₁ - vecNorm3 a₃), sq_nonneg (vecNorm3 a₂ - vecNorm3 a₃)]
    have hsq := pow_le_pow_left₀ (vecNorm3_nonneg_fv R) hR_norm 2
    have hgam_nn : 0 ≤ gam := sq_nonneg _
    calc vecNorm3 R ^ 2
        ≤ (((Real.sin (a_max / 2) + (1 - c_min)) / 2) *
            (vecNorm3 a₀ + vecNorm3 a₁ + vecNorm3 a₂ + vecNorm3 a₃)) ^ 2 := hsq
      _ = (gam / 4) * (vecNorm3 a₀ + vecNorm3 a₁ + vecNorm3 a₂ + vecNorm3 a₃) ^ 2 := by
            dsimp only [gam]; ring
      _ ≤ (gam / 4) * (4 * (vecNorm3 a₀ ^ 2 + vecNorm3 a₁ ^ 2 + vecNorm3 a₂ ^ 2 + vecNorm3 a₃ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs4 (by positivity)
      _ = gam * (vecNorm3 a₀ ^ 2 + vecNorm3 a₁ ^ 2 + vecNorm3 a₂ ^ 2 + vecNorm3 a₃ ^ 2) := by ring

  have hyoung : (1 - ε) * c_mid ^ 2 * vecNorm3 da ^ 2 - ((1 - ε) / ε) * vecNorm3 R ^ 2 ≤ vecNorm3 V ^ 2 := by
    rw [hV_eq, vecNorm3_sq_fv, vecNorm3_sq_fv, vecNorm3_sq_fv]
    have hquad : ∀ x r : ℝ, (1 - ε) * (c_mid * x) ^ 2 - ((1 - ε) / ε) * r ^ 2 ≤ (c_mid * x + r) ^ 2 := fun x r => by
      have hsq : 0 ≤ ε * (c_mid * x + r / ε) ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
      have hid : (c_mid * x + r) ^ 2 - ((1 - ε) * (c_mid * x) ^ 2 - ((1 - ε) / ε) * r ^ 2) =
          ε * (c_mid * x + r / ε) ^ 2 := by field_simp [hε0.ne']; ring
      linarith
    have h0' := hquad (da 0) (R 0)
    have h1' := hquad (da 1) (R 1)
    have h2' := hquad (da 2) (R 2)
    unfold vecDot3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hmult : ((1 - ε) / ε) * vecNorm3 R ^ 2 ≤
      ((1 - ε) / ε) * (gam * (vecNorm3 a₀ ^ 2 + vecNorm3 a₁ ^ 2 + vecNorm3 a₂ ^ 2 + vecNorm3 a₃ ^ 2)) :=
    mul_le_mul_of_nonneg_left hR_sq (div_nonneg (by linarith) hε0.le)
  linarith

private lemma abs_sin_nat_mul_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    |Real.sin ((n : ℝ) * x)| ≤ (n : ℝ) * Real.sin x := by
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  induction n with
  | zero => simp
  | succ k ih =>
    have hrew : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
    rw [hrew, Real.sin_add]
    calc |Real.sin ((k : ℝ) * x) * Real.cos x + Real.cos ((k : ℝ) * x) * Real.sin x|
        ≤ |Real.sin ((k : ℝ) * x) * Real.cos x| + |Real.cos ((k : ℝ) * x) * Real.sin x| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * x)| * |Real.cos x| + |Real.cos ((k : ℝ) * x)| * |Real.sin x| := by
            rw [abs_mul, abs_mul]
      _ ≤ ((k : ℝ) * Real.sin x) * 1 + 1 * Real.sin x := by
            rw [abs_of_nonneg hsin_nn]
            have h1 := mul_le_mul ih (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((k : ℝ) * x)) hsin_nn
            linarith
      _ = ((k + 1 : ℕ) : ℝ) * Real.sin x := by push_cast; ring

end QuaternionCoercivityAndBianchi

section MultistepUVRGInduction

def su2B0Step : ℝ := (11 / (3 * Real.pi ^ 2)) * Real.log 2

def su2B1Step : ℝ := (17 / (3 * Real.pi ^ 4)) * Real.log 2

theorem su2_2loop_step_constants :
    (su2B1Step / Real.log 2) / (su2B0Step / Real.log 2) ^ 2 = 51 / 121 ∧
    (257 / 1000 : ℝ) < su2B0Step ∧ su2B0Step < 258 / 1000 ∧
    (40 / 1000 : ℝ) < su2B1Step ∧ su2B1Step < 41 / 1000 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hlog_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log 2 < 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpi2_lo : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
  have hpi4_lo : (31415 / 10000 : ℝ) ^ 4 < Real.pi ^ 4 := by
    have : (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 := by ring
    have : ((31415 / 10000 : ℝ) ^ 2) ^ 2 = (31415 / 10000 : ℝ) ^ 4 := by ring
    nlinarith
  have hpi4_hi : Real.pi ^ 4 < (31416 / 10000 : ℝ) ^ 4 := by
    have : (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 := by ring
    have : ((31416 / 10000 : ℝ) ^ 2) ^ 2 = (31416 / 10000 : ℝ) ^ 4 := by ring
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold su2B0Step su2B1Step
    field_simp [hpi_ne, hlog_ne]; ring
  · unfold su2B0Step
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  · unfold su2B0Step
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · unfold su2B1Step
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  · unfold su2B1Step
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

private lemma sum_inv_sq_linear_le {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (K : ℕ) :
    ∑ j ∈ Finset.range K, 1 / (A + δ * (j : ℝ)) ^ 2 ≤ 1 / A ^ 2 + 1 / (δ * A) := by
  cases K with
  | zero => simp; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have htele : ∀ j : ℕ, 1 / (A + δ * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
        (1 / δ) * (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) := fun j => by
      have ha : 0 < A + δ * (j : ℝ) := by positivity
      have hb : 0 < A + δ * ((j + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (A + δ * ((j + 1 : ℕ) : ℝ)) - (A + δ * (j : ℝ)) = δ := by push_cast; ring
      have hrhs : (1 / δ) * (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) =
          1 / ((A + δ * (j : ℝ)) * (A + δ * ((j + 1 : ℕ) : ℝ))) := by
        field_simp [hδ.ne', ha.ne', hb.ne']; linarith
      rw [hrhs]
      exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
    have hsum : ∑ j ∈ Finset.range m, 1 / (A + δ * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (δ * A) := by
      calc ∑ j ∈ Finset.range m, 1 / (A + δ * ((j + 1 : ℕ) : ℝ)) ^ 2
          ≤ ∑ j ∈ Finset.range m,
              (1 / δ) * (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun j _ => htele j
        _ = (1 / δ) * ∑ j ∈ Finset.range m,
              (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) := (Finset.mul_sum ..).symm
        _ = (1 / δ) * (1 / (A + δ * (0 : ℝ)) - 1 / (A + δ * (m : ℝ))) := by
            congr 1
            have h := Finset.sum_range_sub' (fun j => 1 / (A + δ * (j : ℝ))) m
            simpa using h
        _ ≤ (1 / δ) * (1 / A) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp only [mul_zero, add_zero, sub_le_self_iff]
            positivity
        _ = 1 / (δ * A) := by ring
    linarith

private lemma neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  have hlo : Real.log (1 - x) ≤ -x := by
    have h := Real.log_le_sub_one_of_pos h1mx
    linarith
  have hhi : -(x + 2 * x ^ 2) ≤ Real.log (1 - x) := by
    rw [Real.le_log_iff_exp_le h1mx]

    have hexp_lo : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
    have hprod : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith
    have hinv : Real.exp (-(x + 2 * x ^ 2)) * (1 + x + 2 * x ^ 2) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hexp_lo (Real.exp_pos (-(x + 2 * x ^ 2))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    nlinarith [Real.exp_pos (-(x + 2 * x ^ 2))]
  exact ⟨by linarith, by linarith⟩

end MultistepUVRGInduction

section Item5Master

end Item5Master

end YMMassGap.FrontierVerified
