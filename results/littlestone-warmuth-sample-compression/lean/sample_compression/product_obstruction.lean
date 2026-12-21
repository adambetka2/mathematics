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

namespace ProofAtlas.SampleCompression

open scoped BigOperators

/-!
# Exact VC-3 Product-Class Obstruction to Constant-Slack Recursion

Consider the finite domain `X = Fin 3 × Fin 2` (three disjoint blocks of two points) and
the finite concept class `ProductConcept = Option (Fin 2 × Fin 2 × Fin 2)` consisting of
the empty concept `none` together with the eight 3-block singletons `some (i₀, i₁, i₂)`.

We prove unconditionally:
1. `product_vc_dim_le_three`: No 4-element subset of `Fin 3 × Fin 2` can be shattered
   (by pigeonhole, two points lie in the same block, whereas every concept selects at
   most one point per block).
2. `product_global_error_eq_delta`: For every `δ ∈ (0, 1/2)`, the probability distribution
   `μ_δ` placing mass `1 - 2δ` on `none` and `δ/4` on each of the 8 product concepts has
   total mass `1` and **exact global disagreement probability `δ`** against `none` at
   every point `x : Fin 3 × Fin 2`.
3. `product_cell_conditional_error_jump`: Conditioning `μ_δ` on ANY single witness point
   `w = (b, j)` being labeled `true` produces a cell of mass `δ` in which the conditional
   disagreement probability on EVERY point `x = (b', j')` in any other block `b' ≠ b`
   jumps discontinuously from `δ` to **exactly `1/2`**, independent of `δ`.

This formally isolates why constant-slack (`δ`) bounds cannot survive recursive
cell-splitting on `Pool(W)` schemes (complementing the Hanneke–Shaeiri `Ω(d²)` barrier
against preference-based reconstruction, `arXiv:2612.23478v1`).
-/

/-- Domain `Fin 3 × Fin 2`: three disjoint blocks of size two. -/
abbrev ProdDomain := Fin 3 × Fin 2

/-- The 9-element concept class `{∅} ∪ (Fin 2 × Fin 2 × Fin 2)`. -/
abbrev ProdConcept := Option (Fin 2 × Fin 2 × Fin 2)

/-- Evaluation of a product concept on `(block, index)`. -/
def prodEval : ProdConcept → ProdDomain → Bool
  | none, _ => false
  | some (a, _, _), (0, j) => decide (a = j)
  | some (_, b, _), (1, j) => decide (b = j)
  | some (_, _, c), (2, j) => decide (c = j)

/-- Every concept in `ProdConcept` assigns `true` to at most one point in each block. -/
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

/-- A subset `S : Finset ProdDomain` is shattered by `ProdConcept` if every Boolean
labeling `f : ProdDomain → Bool` is realized on `S` by some concept `c`. -/
def ProdShattered (S : Finset ProdDomain) : Prop :=
  ∀ f : ProdDomain → Bool, ∃ c : ProdConcept, ∀ x ∈ S, prodEval c x = f x

/-- **Theorem 3 (Exact VC-Dimension Bound `≤ 3`).**
No subset of `Fin 3 × Fin 2` of cardinality at least `4` is shattered by `ProdConcept`. -/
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

/-- The `δ`-parameterized probability measure `μ_δ` on `ProdConcept`:
mass `1 - 2δ` on `none`, and mass `δ/4` on each of the 8 product concepts. -/
noncomputable def prodDist (δ : ℝ) : ProdConcept → ℝ
  | none => 1 - 2 * δ
  | some _ => δ / 4

/-- `prodDist δ` is a probability distribution on `ProdConcept` for `0 ≤ δ ≤ 1/2`. -/
theorem prodDist_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (c : ProdConcept) :
    0 ≤ prodDist δ c := by
  cases c <;> simp [prodDist] <;> linarith

theorem prodDist_sum_one (δ : ℝ) : ∑ c : ProdConcept, prodDist δ c = 1 := by
  simp [Fintype.sum_option, prodDist]
  ring

/-- **Theorem 4 (Exact Global Error `δ` Everywhere).**
Under `μ_δ`, EVERY domain point `x : Fin 3 × Fin 2` has total disagreement mass
against `none` equal to exactly `δ`. -/
theorem product_global_error_eq_delta (δ : ℝ) (x : ProdDomain) :
    (∑ c : ProdConcept, if prodEval c x ≠ prodEval none x then prodDist δ c else 0) = δ := by
  rcases x with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;>
    (simp [Fintype.sum_option, Fintype.sum_prod_type, prodEval, prodDist, Fin.sum_univ_two]; ring)

/-- Total mass of the cell `{c : prodEval c w = true}` under `μ_δ` is exactly `δ`. -/
theorem product_cell_mass (δ : ℝ) (w : ProdDomain) :
    (∑ c : ProdConcept, if prodEval c w = true then prodDist δ c else 0) = δ := by
  have h := product_global_error_eq_delta δ w
  refine (Finset.sum_congr rfl ?_).trans h
  intro c _
  have hnone : prodEval none w = false := rfl
  rw [hnone]
  cases prodEval c w <;> simp

/-- **Theorem 5 (Discontinuous Conditional Error Jump `δ ↦ 1/2` in One Split).**
For any `δ ≠ 0`, conditioning `μ_δ` on ANY single witness `w = (b, j)` being `true`
yields conditional probability **exactly `1/2`** of `true` on EVERY point `x = (b', j')`
in any other block `b' ≠ b` — independent of how small the global slack `δ` is. -/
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

end ProofAtlas.SampleCompression
