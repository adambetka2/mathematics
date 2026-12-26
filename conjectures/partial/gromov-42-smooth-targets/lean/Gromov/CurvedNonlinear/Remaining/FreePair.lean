module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open scoped Matrix.Module

variable {R B : Type} [Ring R] [Ring B]

structure FreePair (f : R →+* B) (w : B) : Prop where
  onto : ∀ x : B, ∃ a b : R, f a + w * f b = x
  unique : ∀ a b c d : R, f a + w * f b = f c + w * f d → a = c ∧ b = d

namespace FreePair

variable {f : R →+* B} {w : B} (h : FreePair f w)

def coords (x : B) : Fin 2 → R :=
  ![(h.onto x).choose, (h.onto x).choose_spec.choose]

lemma repr (x : B) : f (h.coords x 0) + w * f (h.coords x 1) = x :=
  (h.onto x).choose_spec.choose_spec

lemma coords_eq {x : B} {a b : R} (e : f a + w * f b = x) : h.coords x = ![a,b] := by
  obtain ⟨h₀,h₁⟩ := h.unique _ _ _ _ ((h.repr x).trans e.symm)
  funext i
  fin_cases i
  exacts [h₀,h₁]

lemma add (x y : B) : h.coords (x+y) = h.coords x + h.coords y := by
  have he : f (h.coords x 0 + h.coords y 0) + w * f (h.coords x 1 + h.coords y 1) = x+y := by
    rw [map_add, map_add, mul_add, add_add_add_comm, h.repr, h.repr]
  rw [h.coords_eq he]
  funext i
  fin_cases i <;> rfl

lemma scalar (x : B) (r : R) (i : Fin 2) : h.coords (x * f r) i = h.coords x i * r := by
  have he : f (h.coords x 0 * r) + w * f (h.coords x 1 * r) = x * f r := by
    rw [map_mul, map_mul, ← mul_assoc, ← add_mul, h.repr]
  rw [h.coords_eq he]
  fin_cases i <;> rfl

lemma product (x y : B) (i : Fin 2) : h.coords (x*y) i =
    h.coords x i * h.coords y 0 + h.coords (x*w) i * h.coords y 1 := by
  have he := congrArg (fun z => h.coords (x*z) i) (h.repr y)
  rw [mul_add, ← mul_assoc, h.add, Pi.add_apply, h.scalar, h.scalar] at he
  exact he.symm

def matrix : B →+* Matrix (Fin 2) (Fin 2) R where
  toFun x := Matrix.of fun i j => h.coords (x * ![1,w] j) i
  map_zero' := by
    ext i j
    fin_cases i <;> simp [h.coords_eq (show f 0 + w * f 0 = 0 by simp)]
  map_one' := by
    have h₀ := h.coords_eq (show f 1 + w * f 0 = 1 by simp)
    have h₁ := h.coords_eq (show f 0 + w * f 1 = w by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
  map_add' x y := by
    ext i j
    simp [add_mul, h.add]
  map_mul' x y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_assoc]
    exact h.product x _ i

variable (M : Type) [AddCommGroup M] [Module R M]

@[instance_reducible] def module : Module B (Fin 2 → M) := Module.compHom _ h.matrix



variable {M}

lemma apply (x : B) (v : Fin 2 → M) (i : Fin 2) :
    let _ := h.module M
    (x • v) i = h.coords x i • v 0 + h.coords (x*w) i • v 1 := by
  change ∑ j : Fin 2, h.matrix x i j • v j = _
  simp [matrix, Fin.sum_univ_two]

lemma apply_map (r : R) (hc : f r * w = w * f r) (v : Fin 2 → M) :
    let _ := h.module M
    f r • v = fun i => r • v i := by
  have he := h.coords_eq (show f r + w * f 0 = f r by simp)
  have he' := h.coords_eq (show f 0 + w * f r = f r * w by simp [hc])
  funext i
  rw [h.apply, he, he']
  fin_cases i <;> simp

def first (x : M) : Fin 2 → M := ![x,0]

lemma apply_first (r s : R) (x : M) (i : Fin 2) :
    let _ := h.module M
    ((f r + w * f s) • first x) i = ![r,s] i • x := by
  intro _
  rw [h.apply, h.coords_eq (a := r) (b := s) rfl]
  simp [first]

lemma span {x y : M} (hs : ∀ z, ∃ r s : R, z = r • x + s • y) :
    let _ := h.module M
    ∀ z : Fin 2 → M, ∃ r s : B, z = r • first x + s • first y := by
  intro _ z
  obtain ⟨a,b,ha⟩ := hs (z 0)
  obtain ⟨c,d,hc⟩ := hs (z 1)
  refine ⟨f a + w * f c, f b + w * f d, ?_⟩
  funext i
  rw [Pi.add_apply, h.apply_first, h.apply_first]
  fin_cases i
  exacts [ha,hc]


lemma transport {U V : Type} [Ring U] [Ring V] {g : U →+* V} {z : V}
    (j : FreePair g z) (π : R →+* U) (ρ : B →+* V)
    (hf : ∀ a, ρ (f a) = g (π a)) (hw : ρ w = z) (x : B) (i : Fin 2) :
    π (h.coords x i) = j.coords (ρ x) i := by
  have he := congrArg ρ (h.repr x)
  rw [map_add, map_mul, hf, hf, hw] at he
  rw [j.coords_eq he]
  fin_cases i <;> rfl

end FreePair

end Gromov.CurvedNonlinear.Frontier
end
