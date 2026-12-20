module

public import gromov.curved.symbol_pair.chart

@[expose] public section

/-! Cancel two principal layers. The skew part of the next coefficient is the Poisson action on the two generators. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K} {z : Value K}

def still (e : Bool → Vec n q) := ∀ g : Symb n q, ∀ k, cross g (e k) = 0

def mixed (a b : Symb n q) := ∑ i, pderiv i a * dx (horizontal q i) b

lemma comm (a b : Symb n q) :
    poisson (horizontal q) a b = mixed a b - mixed b a := by rw [poisson,Finset.sum_sub_distrib]; rfl

lemma cross_add (g : Symb n q) (u v : Vec n q) :
    cross g (u+v) = cross g u + cross g v := by
  funext s
  simp only [cross,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Graded.rate,Pi.add_apply,dx_add,
    mul_add,Finset.sum_add_distrib]

lemma expand (h : still e) (g i j : Symb n q) :
    cross g (i • e false + j • e true) = mixed g i • e false + mixed g j • e true := by
  rw [cross_add,cross_smul,cross_smul,h,h,smul_zero,smul_zero,add_zero,add_zero]
  rfl

def correction (e : Bool → Vec n q) (f : Quadratic.I → Symb n q) (a : Cut) (m : Bool) :=
  if m then poisson (horizontal q) (f (left a).1) (f (right a).2) • e false +
    (poisson (horizontal q) (f (left a).1) (f (left a).2) -
     poisson (horizontal q) (f (right a).2) (f (right a).1)) • e true
  else poisson (horizontal q) (f (left a).2) (f (right a).1) • e true

def diag (f : Quadratic.I → Symb n q) (a : Cut) :=
  mixed (f (left a).2) (f (left a).1) - mixed (f (right a).1) (f (right a).2)

def lower (f : Quadratic.I → Symb n q) (a : Cut) (u v : Vec n q) (m : Bool) :=
  if m then f (left a).1 • v - f (right a).2 • u
  else f (left a).2 • u - f (right a).1 • v

lemma layers_of (a : Cut) (h : still e) (hr : ∀ i, Lead (rowRel f e i)) :
    ∃ u v, ∀ m : Bool, Graded.Pair (Quadratic.minor f a • e m)
      (diag f a • e m + (correction e f a m + lower f a u v m)) := by
  have hh : ∃ b c, (left a).1 = fstCol b ∧ (right a).1 = sndCol b ∧
      (right a).2 = fstCol c ∧ (left a).2 = sndCol c := by
    revert a; decide
  obtain ⟨b,c,hi,hj,hk,hl⟩ := hh
  obtain ⟨u,hu⟩ := hr b
  obtain ⟨v,hv⟩ := hr c
  rw [rowRel,← hi,← hj] at hu
  rw [rowRel,← hk,← hl] at hv
  refine ⟨u,v,fun m => ?_⟩
  cases m
  · have hh := (hu.apply (f (left a).2)).sub (hv.apply (f (right a).1))
    rw [expand h,expand h] at hh
    convert hh using 1 <;> funext s <;>
      simp only [Quadratic.minor,Quadratic.product,diag,correction,lower,Bool.false_eq_true,
        ite_false,comm,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have hh := (hv.apply (f (left a).1)).sub (hu.apply (f (right a).2))
  rw [expand h,expand h] at hh
  convert hh using 1 <;> funext s <;>
    simp only [Quadratic.minor,Quadratic.product,diag,correction,lower,ite_true,comm,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end Gromov.Curved.Conormal.SymbolPair
end
