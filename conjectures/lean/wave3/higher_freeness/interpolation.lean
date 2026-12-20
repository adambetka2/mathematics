module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Matrix
variable {s : ℕ}

/-- Monomials indexed by α, evaluated on the ordered integer frequencies w. -/
def evaluation (α w : Fin s → ℕ × ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => ((w i).1 : ℝ) ^ (α j).1 * ((w i).2 : ℝ) ^ (α j).2

def frequencies (B : ℕ) (i : Fin s) : ℕ × ℕ := (2^i.val, 2^(B*i.val))

theorem nonsingular {α : Fin s → ℕ × ℕ} (hα : Function.Injective α)
    {B : ℕ} (hB : ∀ i, (α i).1 < B) :
    (evaluation α (frequencies B)).det ≠ 0 := by
  let v := fun j => (2 : ℝ)^((α j).1 + B * (α j).2)
  have he : evaluation α (frequencies B) = (vandermonde v)ᵀ := by
    ext i j
    simp only [evaluation,frequencies,of_apply,transpose_apply,vandermonde_apply,v]
    push_cast
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    congr 1
    ring
  rw [he,det_transpose,det_vandermonde_ne_zero_iff]
  intro i j h
  have ha := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective h
  change (α i).1 + B * (α i).2 = (α j).1 + B * (α j).2 at ha
  have hi := hB i
  have hj := hB j
  have hy : (α i).2 = (α j).2 := by
    rcases lt_trichotomy (α i).2 (α j).2 with hl|hl|hl
    · have h' := Nat.mul_le_mul_left B hl
      rw [Nat.mul_succ] at h'
      omega
    · exact hl
    · have h' := Nat.mul_le_mul_left B hl
      rw [Nat.mul_succ] at h'
      omega
  rw [hy] at ha
  exact hα (Prod.ext (Nat.add_right_cancel ha) hy)

/-- One common integer frequency list works simultaneously for the two parity blocks. -/
theorem simultaneous (α β : Fin s → ℕ × ℕ) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    ∃ w : Fin s → ℕ × ℕ, (evaluation α w).det ≠ 0 ∧ (evaluation β w).det ≠ 0 := by
  let B := Finset.univ.sup fun i => max (α i).1 (β i).1
  have h (i) : max (α i).1 (β i).1 ≤ B := Finset.le_sup (f := fun j =>
    max (α j).1 (β j).1) (Finset.mem_univ i)
  exact ⟨frequencies (B+1),nonsingular hα fun i =>
    Nat.lt_succ_of_le ((le_max_left _ _).trans (h i)),nonsingular hβ fun i =>
    Nat.lt_succ_of_le ((le_max_right _ _).trans (h i))⟩
end Wave3.HigherFreeness
