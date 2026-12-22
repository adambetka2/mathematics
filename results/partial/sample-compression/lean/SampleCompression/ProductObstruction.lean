module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace SampleCompression

open scoped BigOperators

abbrev ProdDomain := Fin 3 × Fin 2

abbrev ProdConcept := Option (Fin 2 × Fin 2 × Fin 2)

def prodEval : ProdConcept → ProdDomain → Bool
  | none, _ => false
  | some (a, _, _), (0, j) => decide (a = j)
  | some (_, b, _), (1, j) => decide (b = j)
  | some (_, _, c), (2, j) => decide (c = j)

theorem prodEval_at_most_one_per_block (c : ProdConcept) (b : Fin 3) {j₁ j₂ : Fin 2}
    (h₁ : prodEval c (b, j₁) = true) (h₂ : prodEval c (b, j₂) = true) : j₁ = j₂ := by
  cases c with
  | none => simp [prodEval] at h₁
  | some t =>
    rcases t with ⟨a0, a1, a2⟩
    fin_cases b
    · simp [prodEval] at h₁ h₂; exact h₁.symm.trans h₂
    · simp [prodEval] at h₁ h₂; exact h₁.symm.trans h₂
    · simp [prodEval] at h₁ h₂; exact h₁.symm.trans h₂

def ProdShattered (S : Finset ProdDomain) : Prop :=
  ∀ f : ProdDomain → Bool, ∃ c : ProdConcept, ∀ x ∈ S, prodEval c x = f x

theorem product_vc_dim_le_three (S : Finset ProdDomain) (hS : 4 ≤ S.card) :
    ¬ ProdShattered S := by
  intro hshat
  have hlt : (Finset.univ : Finset (Fin 3)).card < S.card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hxy, hblk⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun p _ => Finset.mem_univ p.1)
  obtain ⟨c, hc⟩ := hshat (fun _ => true)
  rcases x with ⟨bx, jx⟩
  rcases y with ⟨by_, jy⟩
  dsimp at hblk
  subst hblk
  have h1 : prodEval c (bx, jx) = true := hc (bx, jx) hx
  have h2 : prodEval c (bx, jy) = true := hc (bx, jy) hy
  have hj : jx = jy := prodEval_at_most_one_per_block c bx h1 h2
  subst hj
  exact hxy rfl

noncomputable def prodDist (δ : ℝ) : ProdConcept → ℝ
  | none => 1 - 2 * δ
  | some _ => δ / 4

theorem prodDist_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (c : ProdConcept) :
    0 ≤ prodDist δ c := by
  cases c <;> simp [prodDist] <;> linarith

theorem prodDist_sum_one (δ : ℝ) : ∑ c : ProdConcept, prodDist δ c = 1 := by
  simp [Fintype.sum_option, prodDist]
  ring

theorem product_global_error_eq_delta (δ : ℝ) (x : ProdDomain) :
    (∑ c : ProdConcept, if prodEval c x ≠ prodEval none x then prodDist δ c else 0) = δ := by
  rcases x with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;>
    (simp [Fintype.sum_option, Fintype.sum_prod_type, prodEval, prodDist, Fin.sum_univ_two]; ring)

theorem product_cell_mass (δ : ℝ) (w : ProdDomain) :
    (∑ c : ProdConcept, if prodEval c w = true then prodDist δ c else 0) = δ := by
  have h := product_global_error_eq_delta δ w
  refine (Finset.sum_congr rfl ?_).trans h
  intro c _
  have hnone : prodEval none w = false := rfl
  rw [hnone]
  cases prodEval c w <;> simp

theorem product_cell_conditional_error_jump {δ : ℝ} (hδ : δ ≠ 0)
    (w x : ProdDomain) (hblk : w.1 ≠ x.1) :
    (∑ c : ProdConcept,
        if prodEval c w = true ∧ prodEval c x = true then prodDist δ c else 0) /
      (∑ c : ProdConcept, if prodEval c w = true then prodDist δ c else 0) =
    (1 / 2 : ℝ) := by
  rw [product_cell_mass]
  have hnum :
      (∑ c : ProdConcept,
          if prodEval c w = true ∧ prodEval c x = true then prodDist δ c else 0) = δ / 2 := by
    rcases w with ⟨bw, jw⟩
    rcases x with ⟨bx, jx⟩
    dsimp at hblk
    fin_cases bw <;> fin_cases bx <;> (try contradiction) <;>
      fin_cases jw <;> fin_cases jx <;>
      (simp [Fintype.sum_option, Fintype.sum_prod_type, prodEval, prodDist, Fin.sum_univ_two]; ring)
  rw [hnum]
  field_simp [hδ]

end SampleCompression
