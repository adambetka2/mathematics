module

public import MixedDecomposition.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

abbrev Settings (n d : ℕ) := ℝ × Jet n (Fin d) ℝ
abbrev Rows (n a d k : ℕ) := (Vars a d × Box n k) → ℝ

def free (n k : ℕ) : Scalar n ℝ →ₗ[ℝ] Density n k →ₗ[ℝ] (Box n k → ℝ) :=
  LinearMap.flip {
    toFun := reverse
    map_add' := by
      intro e f
      ext w α
      simp only [reverse,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.flip_apply,map_add,LinearMap.add_apply,
        Pi.add_apply,Finset.sum_add_distrib]
    map_smul' := by
      intro c e
      ext w α
      simp only [reverse,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.flip_apply,map_smul,LinearMap.smul_apply,
        Pi.smul_apply,RingHom.id_apply,← Finset.smul_sum] }

def column (U : Fin a → Direction n) (b k : ℕ) (r : Fin (a+b)) :
    Scalar n ℝ →ₗ[ℝ] Density n k →ₗ[ℝ] (Box n k → ℝ) :=
  Fin.addCases (fun i => flow (U i) k) (fun _ => free n k) r

def pencil (U : Fin a → Direction n) (b k : ℕ) :
    Settings n (a+b) →ₗ[ℝ] Density n k →ₗ[ℝ] Rows n a (a+b) k := by
  refine LinearMap.mk₂ ℝ
    (fun X e t => Sum.elim
      (fun i => X.1 * (quad (U i) ⬝ᵥ cut t.2 e))
      (fun r => column U b k r (X.2 r) e t.2) t.1) ?_ ?_ ?_ ?_
  · intro X Y e
    funext ⟨i,α⟩
    cases i <;> simp [add_mul]
  · intro c X e
    funext ⟨i,α⟩
    cases i <;> simp [mul_assoc]
  · intro X e f
    funext ⟨i,α⟩
    cases i <;> simp [dotProduct_add,mul_add]
  · intro c X e
    funext ⟨i,α⟩
    cases i <;> simp [dotProduct_smul,mul_left_comm]

variable (U : Fin a → Direction n)

lemma algebraic (X : Settings n (a+b)) (e : Density n k) (i : Fin a) (α : Box n k) :
    pencil U b k X e (.inl i,α) = X.1 * pair (cut α e) (quad (U i)) := rfl

lemma transport (X : Settings n (a+b)) (e : Density n k) (i : Fin a) (α : Box n k) :
    pencil U b k X e (.inr (Fin.castAdd b i),α) =
      flow (U i) k (X.2 (Fin.castAdd b i)) e α := by
  change column U b k (Fin.castAdd b i) _ _ _ = _
  rw [column,Fin.addCases_left]

lemma ordinary (X : Settings n (a+b)) (e : Density n k) (i : Fin b) (α : Box n k) :
    pencil U b k X e (.inr (Fin.natAdd a i),α) =
      reverse e (X.2 (Fin.natAdd a i)) α := by
  change column U b k (Fin.natAdd a i) _ _ _ = _
  rw [column,Fin.addCases_right]
  rfl

theorem dimension (h : slots n < 2*a+b) :
    finrank ℝ (Density n (side n)) < finrank ℝ (Rows n a (a+b) (side n)) := by
  simp only [Density, Rows, Vars, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    symSlot_card, Box, Fintype.card_sum,Fintype.card_fun, Fintype.card_fin]
  have gap := Gromov.box_gap (slots n) 1 n (side n) (by unfold side; omega)
  exact lt_of_lt_of_le gap (Nat.mul_le_mul_right _ (by omega))

end Wave3.Mixed.Adjoint
end
