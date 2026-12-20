module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.FieldSimp

/-!
# Restricting the packed response to selected momenta

See ym/notes/wightman/stress-packing.md, Which GTG probe to try.
The transform is unitary for counting measure. The signed complex
response is summed before taking its squared modulus.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped ComplexConjugate
namespace YMMassGap.PackingFourier
variable {G : Type*} [AddCommGroup G] [Fintype G]

def raw (r : G → ℂ) (ψ : AddChar G ℂ) := ∑ x, conj (ψ x) * r x

def transform (r : G → ℂ) (ψ : AddChar G ℂ) :=
  raw r ψ / (√(Fintype.card G : ℝ) : ℂ)

private theorem orthogonal (r : G → ℂ) (x : G) :
    ∑ ψ : AddChar G ℂ, ψ x * raw r ψ = (Fintype.card G : ℂ) * r x := by
  classical
  unfold raw
  simp_rw [mul_sum, ← mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, AddChar.sum_apply_eq_ite]
  simp [← sub_eq_add_neg, sub_eq_zero]

theorem parseval (r : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖transform r ψ‖^2 = ∑ x, ‖r x‖^2 := by
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have eq : ∑ ψ : AddChar G ℂ, ‖raw r ψ‖^2 = (Fintype.card G : ℝ) * ∑ x, ‖r x‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    have e (ψ : AddChar G ℂ) : conj (raw r ψ) = ∑ x, ψ x * conj (r x) := by
      simp [raw]
    simp_rw [e, sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro x _
    simp_rw [show ∀ ψ : AddChar G ℂ, ψ x * conj (r x) * raw r ψ =
      conj (r x) * (ψ x * raw r ψ) from fun ψ => by ring]
    rw [← mul_sum, orthogonal]
    ring
  simp only [transform, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (sqrt_nonneg _), div_pow, sq_sqrt hn.le, ← sum_div, eq]
  field_simp

theorem restrict (r : G → ℂ) (S : Finset (AddChar G ℂ)) :
    ∑ ψ ∈ S, ‖transform r ψ‖^2 ≤ ∑ x, ‖r x‖^2 := by
  rw [← parseval]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem lower_bound (r : G → ℂ) (S : Finset (AddChar G ℂ)) (P : Finset G)
    {B d : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) :
    ((P.card : ℝ) / Fintype.card G * ∑ ψ ∈ S, ‖transform r ψ‖^2) / (B*d) ≤
      ((P.card : ℝ) / Fintype.card G * ∑ x, ‖r x‖^2) / (B*d) :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (restrict r S) (by positivity)) (mul_nonneg hb hd)

end YMMassGap.PackingFourier
