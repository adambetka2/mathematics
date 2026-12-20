module

public import gromov.curved.symbol_pair.budget

@[expose] public section

/-! The action on the twelve entries obtained by multiplying each of the two remaining generators by the six row coefficients. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic
abbrev Coord := Quadratic.I × Bool
abbrev Value (K : Type) := Coord → K

variable {K : Type} [Field K]

def observe (z : Value K) (j : Cut) := z (fstCol j,false) + z (sndCol j,true)

def term (Ω : Form K) (a : Quadratic.Pair) (z : Value K) (u : Coord) :=
  Ω a.1 u.1 * z (a.2,u.2) + Ω a.2 u.1 * z (a.1,u.2)

def twist (Ω : Form K) (a : Cut) (z : Value K) (u : Coord) :=
  if u.2 then Ω (left a).1 (right a).2 * z (u.1,false) +
    (Ω (left a).1 (left a).2 - Ω (right a).2 (right a).1) * z (u.1,true)
  else Ω (left a).2 (right a).1 * z (u.1,true)

def action (Ω : Form K) (j : Cut) (z : Value K) : Value K :=
  fun i => term Ω (left j) z i - term Ω (right j) z i - twist Ω j z i

def unseen (Ω : Form K) (z : Value K) : Prop :=
  (∀ i, observe z i = 0) ∧ (∀ a i, observe (action Ω a z) i = 0) ∧
  (∀ a b i, observe (action Ω a (action Ω b z)) i = 0) ∧
  (∀ a b c i, observe (action Ω a (action Ω b (action Ω c z))) i = 0)

end Gromov.Curved.Conormal.SymbolPair
end
