module

public import Gromov.Quantum.Faces
public import Gromov.Quantum.Commutant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Boundary
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Matrix Complex Commutant.Qubit

def population (ρ : Q) : ℝ := (ρ 1 1).re
def transverse (ρ : Q) : ℝ := (X * ρ).trace.re
def width (δ : ℝ) : ℝ := 2 * Real.sqrt (δ * (1 - δ))

theorem population_eq (ρ : Q) : population ρ = ((1 - P) * ρ).trace.re := by
  simp [population, P, trace, Fin.sum_univ_two, Matrix.mul_apply]

theorem transverse_eq {ρ : Q} (h : State ρ) : transverse ρ = 2 * (ρ 0 1).re := by
  have he := h.1.posSemidef.isHermitian.apply 1 0
  simp only [transverse, trace, Fin.sum_univ_two, diag_apply, Matrix.mul_apply]
  simp [X, ← he, two_mul]

theorem pinned {ρ : Q} (h : State ρ) (hz : population ρ = 0) : ρ = P := by
  have hs : IsSelfAdjoint (1 - P) := by
    change star (1 - P) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, P]
  have hi : (1 - P) * (1 - P) = 1 - P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, P]
  rw [population_eq] at hz
  have he := zero_weight hs hi h.1 hz
  have hb (j : Fin 2) : ρ 1 j = 0 := by
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun he 1) j
  have ht := h.2
  simp [trace, Fin.sum_univ_two, hb] at ht
  have hc := h.1.posSemidef.isHermitian.apply 0 1
  rw [hb, star_zero] at hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, ht, hb, ← hc]

theorem modulus {ρ : Q} (h : State ρ) {δ : ℝ} (hd : δ ≤ 1 / 2)
    (hp : population ρ ≤ δ) : |transverse ρ| ≤ width δ := by
  have hs := h.1.posSemidef
  have h₀ := Complex.nonneg_iff.mp (hs.diag_nonneg (i := 1))
  have h₁ := Complex.nonneg_iff.mp hs.det_nonneg
  have he := hs.isHermitian.apply 1 0
  have ht := congrArg Complex.re h.2
  simp [trace, Fin.sum_univ_two] at ht
  rw [det_fin_two, ← he, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    ← h₀.2] at h₁
  simp only [star_def, conj_re, conj_im] at h₁
  change (ρ 1 1).re ≤ δ at hp
  have hb : (ρ 0 1).re ^ 2 ≤ δ * (1 - δ) := by
    nlinarith [h₁.1, sq_nonneg (ρ 0 1).im,
      mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 - δ - (ρ 1 1).re by linarith)]
  rw [transverse_eq h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans hb)).mpr (by rwa [sq_abs])

def pure (a b : ℝ) : Q := vecMulVec ![(a : ℂ), (b : ℂ)] (star ![(a : ℂ), (b : ℂ)])

theorem pure_state {a b : ℝ} (h : a^2 + b^2 = 1) : State (pure a b) := by
  refine ⟨(posSemidef_vecMulVec_self_star _).nonneg, ?_⟩
  simp only [pure, trace, Fin.sum_univ_two, diag_apply, vecMulVec_apply]
  simp [← sq]
  exact_mod_cast h

theorem extremes {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ ρ σ : Q, State ρ ∧ State σ ∧ population ρ = δ ∧ population σ = δ ∧
      transverse ρ = width δ ∧ transverse σ = -width δ := by
  have ha := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hb := Real.sq_sqrt hd
  have hp := pure_state (a := Real.sqrt (1 - δ)) (b := Real.sqrt δ) (by linarith)
  have hm := pure_state (a := Real.sqrt (1 - δ)) (b := -Real.sqrt δ) (by nlinarith)
  refine ⟨_, _, hp, hm, ?_, ?_, ?_, ?_⟩
  · simp [population, pure, ← sq, ← ofReal_pow, hb]
  · simp [population, pure, ← sq, ← ofReal_pow, hb]
  · rw [transverse_eq hp, width, Real.sqrt_mul hd]
    simp [pure, mul_comm]
  · rw [transverse_eq hm, width, Real.sqrt_mul hd]
    simp [pure, mul_comm]

theorem sharp {δ M : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1 / 2) :
    (∃ d : ℝ → ℝ, ∀ ρ : Q, State ρ → population ρ ≤ δ →
      |transverse ρ - d (population ρ)| ≤ M) ↔ width δ ≤ M := by
  constructor
  · rintro ⟨d, hg⟩
    obtain ⟨ρ, σ, hp, hm, h₁, h₂, e₁, e₂⟩ := extremes hd (by linarith)
    have h := hg ρ hp h₁.le
    have h' := hg σ hm h₂.le
    rw [h₁, e₁, abs_le] at h
    rw [h₂, e₂, abs_le] at h'
    linarith
  · exact fun h => ⟨fun _ => 0, fun ρ hp hx => by
      rw [sub_zero]; exact (modulus hp hu hx).trans h⟩

end Gromov.Quantum.Boundary
