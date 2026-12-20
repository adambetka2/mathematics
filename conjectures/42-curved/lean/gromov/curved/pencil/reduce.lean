module

public import gromov.curved.pencil.words

@[expose] public section

/-! Reduce words through a valuation. The integral representatives are needed only one scalar at a time. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K]

open IsLocalRing
variable {V : ValuationSubring K}

def Red (V : ValuationSubring K) (x : K) (u : ResidueField V) :=
  ∃ z : V, (z : K) = x ∧ residue V z = u

omit [CharZero K]
variable {x y : K} {u v : ResidueField V}
lemma Red.add (h : Red V x u) (k : Red V y v) : Red V (x+y) (u+v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a+b,rfl,map_add _ _ _⟩

lemma Red.sub (h : Red V x u) (k : Red V y v) : Red V (x-y) (u-v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a-b,rfl,map_sub _ _ _⟩

lemma Red.mul (h : Red V x u) (k : Red V y v) : Red V (x*y) (u*v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a*b,rfl,map_mul _ _ _⟩

lemma Red.zero (h : Red V x u) (he : x = 0) : u = 0 := by
  obtain ⟨a,rfl,rfl⟩ := h
  rw [show a = 0 from Subtype.ext he,map_zero]

variable {Ω : Form K} {W : Form (ResidueField V)} {z : State K} {w : State (ResidueField V)}

lemma step_red (ho : ∀ i j, Red V (Ω i j) (W i j)) (hz : ∀ j, Red V (z j) (w j))
    (i : Cut) (j : Quadratic.Pair) :
    Red V (step Ω i z j) (step W i w j) := by
  have hh (a : Quadratic.Pair) : Red V (part Ω a z j) (part W a w j) :=
    ((((ho _ _).mul (hz _)).add ((ho _ _).mul (hz _))).add
      ((ho _ _).mul (hz _))).add ((ho _ _).mul (hz _))
  exact (hh (left i)).sub (hh (right i))

lemma Silent.down (h : Silent Ω z) (ho : ∀ i j, Red V (Ω i j) (W i j))
    (hz : ∀ j, Red V (z j) (w j)) : Silent W w := by
  refine ⟨fun i j => sub_eq_zero.mp (((hz (i,j)).sub (hz (j,i))).zero
    (sub_eq_zero.mpr (h.1 i j))),fun a i => ?_⟩
  have hh (l : List Cut) (j) : Red V (run Ω z l j) (run W w l j) := by
    induction l generalizing j with
    | nil => exact hz _
    | cons i l ih => exact step_red ho ih i j
  exact ((hh a (left i)).sub (hh a (right i))).zero (h.2 a i)

end Gromov.Curved.Conormal.Pencil
end
