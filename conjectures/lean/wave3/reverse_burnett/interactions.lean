module
public import Mathlib.Algebra.Module.Pi
public import wave3.reverse_burnett.proof
public import Mathlib.LinearAlgebra.BilinearMap
@[expose] public section
noncomputable section
namespace Wave3.Burnett
open Function
variable {I J E : Type} [DecidableEq I] [AddCommGroup E] [Module ℝ E]

def axis (i : I) : Weights I := Pi.single i 1

lemma perturb (A : Weights I →ₗ[ℝ] E) (x : Weights I) (i : I) (t : ℝ) :
    A (update x i t) = A x + (t-x i) • A (axis i) := by
  rw [← map_smul,← map_add]
  congr 1
  funext k
  by_cases e : k = i
  · simp [axis,e]
  · simp [axis,e]

/-- At each test, A adds the signed weighted covectors. L selects a
spatial component, or contracts against an individual fixed covector.
B is the inverse metric on covectors for the characteristic test. -/
inductive Interaction (δ : ℝ) (f : Weights I → ℝ) : Prop
  | linear (A : Weights I →ₗ[ℝ] E) (L : E →ₗ[ℝ] ℝ) (i : I)
      (large : δ ≤ |L (A (axis i))|) (eq : ∀ x, f x = L (A x))
  | square (A : Weights I →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (i j : I)
      (null : B (A (axis i)) (A (axis i)) = 0)
      (cross : δ ≤ |B (A (axis i)) (A (axis j)) + B (A (axis j)) (A (axis i))|)
      (eq : ∀ x, f x = B (A x) (A x))

lemma Interaction.sep {δ : ℝ} {f : Weights I → ℝ} (h : Interaction (E := E) δ f) :
    Separated δ f := by
  cases h with
  | linear A L i large eq =>
    refine ⟨i,fun _ => L (A (axis i)),?_,.inl (fun _ => large)⟩
    intro x t
    rw [eq,eq,perturb,map_add,map_smul,smul_eq_mul]
    ring
  | square A B i j null cross eq =>
    let g (x : Weights I) := B (A (axis i)) (A x) + B (A x) (A (axis i))
    refine ⟨i,g,?_,.inr ⟨j,fun _ => g (axis j),?_,fun _ => cross⟩⟩
    · intro x t
      rw [eq,eq,perturb]
      simp only [g,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,null]
      ring
    · intro x t
      unfold g
      rw [perturb]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      ring

theorem finite_interactions [Fintype I] [Fintype J] {δ d : ℝ}
    (hδ : 0 < δ) (hd : 1 ≤ d) (gap : 4 < d * δ)
    (F : J → Weights I → ℝ) (hf : ∀ j, Interaction (E := E) δ (F j)) :
    ∃ x : Weights I, (∀ i, d ≤ x i ∧ x i ≤ d * (2 * Fintype.card J + 1)) ∧
      ∀ j, 1 < |F j x| :=
  selection I J δ d hδ hd gap F fun j => (hf j).sep
end Wave3.Burnett
