module

public import MixedDecomposition.Directions

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

structure Position (l : Fin n) (U : Fin a → Direction n) : Prop where
  full : ∀ J : Finset (Fin a), J.card = n →
    LinearIndependent ℝ (fun j : J => U j.val)
  mixed : ∀ J : Finset (Fin a), J.card < n → a+J.card ≤ slots n →
    LinearIndependent ℝ (family l U J)

open MvPolynomial
abbrev Params (n a : ℕ) := Fin a × Fin n

lemma full_test (J : Finset (Fin a)) (h : J.card = n) :
    ∃ D : MvPolynomial (Params n a) ℝ, D ≠ 0 ∧
      ∀ y, eval y D ≠ 0 → LinearIndependent ℝ (fun j : J => fun i => y (j.val,i)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥J) (β := Fin n) (by simp [h])
  let U : Fin a → Direction n := Function.extend (Subtype.val : ↥J → Fin a)
    (fun r => (Pi.single (e r) 1 : Direction n)) 0
  have hu (r : J) : U r.val = Pi.single (e r) (1 : ℝ) :=
    Subtype.val_injective.extend_apply _ _ r
  let v : ↥J → Fin n → MvPolynomial (Params n a) ℝ := fun j i => X (j.val,i)
  have he (y : Params n a → ℝ) : (fun j i => eval y (v j i)) =
      (fun j : J => fun i => y (j.val,i)) := by simp [v]
  have hi : LinearIndependent ℝ (fun j i => eval (Function.uncurry U) (v j i)) := by
    rw [he]
    change LinearIndependent ℝ fun j : J => U j.val
    simp_rw [hu]
    exact (Pi.linearIndependent_single_one _ ℝ).comp e e.injective
  simpa only [he] using certificate v _ hi

lemma mixed_test (l : Fin n) (J : Finset (Fin a)) (hn : J.card < n)
    (ha : a+J.card ≤ slots n) :
    ∃ D : MvPolynomial (Params n a) ℝ, D ≠ 0 ∧
      ∀ y, eval y D ≠ 0 → LinearIndependent ℝ (family l (Function.curry y) J) := by
  obtain ⟨U,hU⟩ := one_family l J hn ha
  let v := family l (fun i j => (X (i,j) : MvPolynomial (Params n a) ℝ)) J
  have he (y : Params n a → ℝ) : (fun j i => eval y (v j i)) =
      family l (Function.curry y) J := by
    funext j t
    cases j <;> simp [v,family,quad,link,Function.curry, apply_ite (eval y)]
  have hi : LinearIndependent ℝ (fun j i => eval (Function.uncurry U) (v j i)) := by
    rw [he]
    exact hU
  simpa only [he] using certificate v _ hi

theorem general_position (l : Fin n) (a : ℕ) :
    ∃ U : Fin a → Direction n, Position l U := by
  classical
  have hp (J : Finset (Fin a)) :
      ∃ D : MvPolynomial (Params n a) ℝ, D ≠ 0 ∧
        ∀ y, eval y D ≠ 0 →
          (J.card = n → LinearIndependent ℝ (fun j : J => fun i => y (j.val,i))) ∧
          (J.card < n → a+J.card ≤ slots n →
            LinearIndependent ℝ (family l (Function.curry y) J)) := by
    by_cases h : J.card = n
    · obtain ⟨D,hD,he⟩ := full_test J h
      exact ⟨D,hD,fun y hy => ⟨fun _ => he y hy,fun h' => (h'.ne h).elim⟩⟩
    by_cases h' : J.card < n ∧ a+J.card ≤ slots n
    · obtain ⟨D,hD,he⟩ := mixed_test l J h'.1 h'.2
      exact ⟨D,hD,fun y hy => ⟨fun h₀ => (h h₀).elim,fun _ _ => he y hy⟩⟩
    exact ⟨1,one_ne_zero,fun _ _ => ⟨fun h₀ => (h h₀).elim,fun h₁ h₂ => (h' ⟨h₁,h₂⟩).elim⟩⟩
  choose D hD he using hp
  obtain ⟨y,hy⟩ := simultaneous D hD
  exact ⟨Function.curry y,fun J => (he J y (hy J)).1,fun J => (he J y (hy J)).2⟩

end Wave3.Mixed.Adjoint
end
