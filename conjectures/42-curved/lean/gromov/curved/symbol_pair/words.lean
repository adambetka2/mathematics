module

public import gromov.curved.symbol_pair.persistent
public import gromov.curved.pencil.range

@[expose] public section

/-! The two-generator calculation retains the full word of minor actions. The action is homogeneous under independent rescaling of the form and the functional. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic
variable {K : Type} [Field K]

def iter (Ω : Form K) (z : Value K) : List Cut → Value K
  | [] => z
  | i :: w => action Ω i (iter Ω z w)

def Hidden (Ω : Form K) (z : Value K) :=
  ∀ w i, observe (iter Ω z w) i = 0

variable {Ω : Form K} {z : Value K}

lemma iter_scale (Ω : Form K) (z : Value K) (s t : K) (w : List Cut) :
    iter (s • Ω) (t • z) w = (s^w.length*t) • iter Ω z w := by
  induction w with
  | nil => simp [iter]
  | cons i w ih =>
    rw [iter,iter,ih,List.length_cons,pow_succ]
    funext j
    rcases j with ⟨b,_|_⟩ <;> simp [action,term,twist] <;> ring

lemma Hidden.scale (h : Hidden Ω z) (s t : K) : Hidden (s • Ω) (t • z) := by
  intro w i
  rw [iter_scale]
  change (s^w.length*t) * _ + (s^w.length*t) * _ = 0
  rw [← mul_add]
  exact mul_eq_zero_of_right _ (h w i)

def tailValue (Ω : Form K) (z : Value K) (w : List Cut) := iter Ω z w

lemma strip (Ω : Form K) (z : Value K) (a : Cut) (w : List Cut) :
    iter Ω z (a::w) = action Ω a (tailValue Ω z w) := rfl

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ}
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K}

theorem obstruction_all (h : generates D e) (hD : ψ D ≠ 0) (hs : still e)
    (hr : ∀ j, Lead (rowRel f e j)) (hf : ∀ i, ψ (f i) = 0)
    (hj : ∀ g ∈ ann n q, ψ g = 0) (hn : ∃ i j, form (horizontal q) ψ f i j ≠ 0) :
    ∃ z, z ≠ 0 ∧ Hidden (form (horizontal q) ψ f) z := by
  obtain ⟨z,hz,hx⟩ := read_exists h hD hf hj hn
  refine ⟨z,hz,fun w => detect (ψ := ψ) hr ?_⟩
  induction w with
  | nil => exact hx
  | cons a w ih => exact propagate h hD hs hr hf ih a

end Gromov.Curved.Conormal.SymbolPair
end
