module

public import gromov.curved.uniform_adjoint

@[expose] public section

/-! Finite linear expressions in tensor derivatives, with polynomial coefficients and divisions by a single denominator. The product and reciprocal rules keep the expressions in this class. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

inductive Recipe (n q : ℕ)
  | zero
  | plus (x y : Recipe n q)
  | scale (f : Pol n q) (x : Recipe n q)
  | divide (x : Recipe n q)
  | datum (s : SymSlot n) (l : List (Fin n))

namespace Recipe

variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S)
    (g : SymSlot n → S) {b : Pol n q} {c : S}

def derivative (b : Pol n q) (i : Fin n) : Recipe n q → Recipe n q
  | zero => zero
  | plus x y => plus (derivative b i x) (derivative b i y)
  | scale f x => plus (scale (total q i f) x) (scale f (derivative b i x))
  | divide x => divide (plus (derivative b i x) (scale (-(total q i b)) (divide x)))
  | datum s l => datum s (i::l)

def seq : List (Fin n) → S → S
  | [], h => h
  | i::l, h => P.base.D i (seq l h)

def run (c : S) : Recipe n q → S
  | zero => 0
  | plus x y => run c x + run c y
  | scale f x => P.read f * run c x
  | divide x => c * run c x
  | datum s l => seq P l (g s)

lemma d_inv (hc : P.read b * c = 1) (i : Fin n) :
    P.base.D i c = -P.read (total q i b) * c * c := by
  have he := congrArg (P.base.D i) hc
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,P.rule,Derivation.map_one_eq_zero] at he
  linear_combination c * he - (P.base.D i c) * hc

lemma differentiate (hc : P.read b * c = 1) (i : Fin n) (x : Recipe n q) :
    run P g c (derivative b i x) = P.base.D i (run P g c x) := by
  induction x with
  | zero => simp [derivative,run]
  | plus x y hx hy => simp only [derivative,run,map_add,hx,hy]
  | scale f x hx =>
    simp only [derivative,run,hx,Derivation.leibniz,P.rule,smul_eq_mul]
    ring
  | divide x hx =>
    simp only [derivative,run,hx,map_neg,Derivation.leibniz,d_inv P hc,smul_eq_mul]
    ring
  | datum => rfl

def negative (x : Recipe n q) := scale (-1) x

lemma minus (c : S) (x : Recipe n q) : run P g c (negative x) = -run P g c x := by
  simp [negative,run]

def signed (b : Pol n q) : List (Fin n) → Recipe n q → Recipe n q
  | [], x => x
  | i::l, x => negative (derivative b i (signed b l x))

lemma read_signed (hc : P.read b * c = 1) (l : List (Fin n)) (x : Recipe n q) :
    run P g c (signed b l x) = P.base.minus l (run P g c x) := by
  induction l with
  | nil => rfl
  | cons i l hl =>
    rw [signed,minus,differentiate P g hc,hl,Universal.Realization.minus_cons]

end Recipe

end Gromov.Curved.Conormal.Ambient
end
