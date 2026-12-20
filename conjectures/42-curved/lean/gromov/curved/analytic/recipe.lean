module

public import gromov.curved.analytic.model

@[expose] public section

/-! Compile the signed differential words by the product and reciprocal
rules into linear expressions in derivatives of the prescribed tensor. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)

open Ambient (Model instanceModel)
variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S) (χ : Poly n x →+* S)
  (g : SymSlot n → S) {b : Poly n x} {c : S} {G : Coefficients q (Smooth x)}
  (hD : ∀ i f, P.base.D i (χ f) = χ (source G i f))

inductive Expr (n : ℕ) {q : ℕ} (x : R q)
  | zero
  | plus (a b : Expr n x)
  | scale (f : Poly n x) (a : Expr n x)
  | divide (a : Expr n x)
  | datum (s : SymSlot n) (l : List (Fin n))

open Expr

def derive (G : Coefficients q (Smooth x)) (b : Poly n x) (i : Fin n) : Expr n x → Expr n x
  | zero => zero
  | plus a d => plus (derive G b i a) (derive G b i d)
  | scale f a => plus (scale (source G i f) a) (scale f (derive G b i a))
  | divide a => divide (plus (derive G b i a) (scale (-(source G i b)) (divide a)))
  | datum s l => datum s (i::l)

def applyExpr (c : S) : Expr n x → S
  | zero => 0
  | plus a d => applyExpr c a + applyExpr c d
  | scale f a => χ f * applyExpr c a
  | divide a => c * applyExpr c a
  | datum s l => Ambient.Recipe.seq P l (g s)

include hD in
lemma d_inv (hc : χ b * c = 1) (i : Fin n) :
    P.base.D i c = -χ (source G i b) * c * c := by
  have he := congrArg (P.base.D i) hc
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hD,Derivation.map_one_eq_zero] at he
  linear_combination c * he - (P.base.D i c) * hc

include hD in
lemma deriveExpr (hc : χ b * c = 1) (i : Fin n) (a : Expr n x) :
    applyExpr P χ g c (derive G b i a) = P.base.D i (applyExpr P χ g c a) := by
  induction a with
  | zero => simp [derive,applyExpr]
  | plus a d ha hd => simp only [derive,applyExpr,map_add,ha,hd]
  | scale f a ha =>
    simp only [derive,applyExpr,ha,Derivation.leibniz,hD,smul_eq_mul]
    ring
  | divide a ha =>
    simp only [derive,applyExpr,ha,map_neg,Derivation.leibniz,d_inv P χ hD hc,smul_eq_mul]
    ring
  | datum => rfl

def negative (a : Expr n x) := scale (-1) a

lemma minusExpr (c : S) (a : Expr n x) : applyExpr P χ g c (negative a) = -applyExpr P χ g c a := by
  simp [negative,applyExpr]

def signed (G : Coefficients q (Smooth x)) (b : Poly n x) : List (Fin n) → Expr n x → Expr n x
  | [], a => a
  | i::l, a => negative (derive G b i (signed G b l a))

include hD in
lemma read_signed (hc : χ b * c = 1) (l : List (Fin n)) (a : Expr n x) :
    applyExpr P χ g c (signed G b l a) = P.base.minus l (applyExpr P χ g c a) := by
  induction l with
  | nil => rfl
  | cons i l hl =>
    rw [signed,minusExpr,deriveExpr P χ g hD hc,hl,Universal.Realization.minus_cons]

def Expr.cost : Expr n x → ℕ
  | .zero => 0
  | .plus a d => max a.cost d.cost
  | .scale f a => max (depth f) a.cost
  | .divide a => a.cost
  | .datum _ l => l.length

end Gromov.Curved.Conormal.Analytic
