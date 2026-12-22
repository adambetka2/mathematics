module

public import Gromov.Universal
public import Gromov.Selection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Row (n : ℕ) (S K : Type) [Field K] := (S × MI n) →₀ K
abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K
def power (a : MI n) := Finsupp.equivFunOnFinite.symm a
def mon (K : Type) [Field K] (a : MI n) : Poly n K := monomial (power a) 1

@[simp] lemma power_val (a : MI n) (i : Fin n) : power a i = a i := by simp [power]
@[simp] lemma power_zero : power (0 : MI n) = 0 := by ext; simp
@[simp] lemma power_add (a b : MI n) : power (a+b) = power a + power b := by ext; simp
@[simp] lemma power_unit (i : Fin n) : power (unitMI i) = Finsupp.single i 1 := by
  ext j
  simp [unitMI,Finsupp.single_apply,eq_comm]

lemma power_inj : Function.Injective (power (n := n)) := Finsupp.equivFunOnFinite.symm.injective
@[simp] lemma mon_zero (K : Type) [Field K] : mon K (0 : MI n) = 1 := by simp [mon]
@[simp] lemma mon_step (a : MI n) (i : Fin n) : mon K (a+unitMI i) = X i * mon K a := by
  rw [mon,mon,X,power_add,power_unit,monomial_mul_monomial,add_comm,one_mul]

variable [CharZero K]
structure System (n : ℕ) (S K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] where
  D : Fin n → Derivation ℚ K K
  T : Fin n → V →+ V
  rule : ∀ i c v, T i (c • v) = D i c • v + c • T i v
  u : S → MI n → V
  shift : ∀ i s a, T i (u s a) = u s (a+unitMI i)
  weight : S → ℕ

namespace System
variable (A : System n S K V)

def read : Row n S K →ₗ[K] V := Finsupp.linearCombination K (fun t => A.u t.1 t.2)
def inc (i : Fin n) (t : S × MI n) := (t.1,t.2+unitMI i)
def step (i : Fin n) : Row n S K →+ Row n S K :=
  Finsupp.mapRange.addMonoidHom (A.D i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (inc i)

lemma on_atom (i : Fin n) (c : K) (s : S) (a : MI n) :
    A.step i (Finsupp.single (s,a) c) =
    Finsupp.single (s,a) (A.D i c) + Finsupp.single (s,a+unitMI i) c := by
  change Finsupp.mapRange (A.D i) (map_zero _) _ + Finsupp.mapDomain _ _ = _
  rw [Finsupp.mapRange_single,Finsupp.mapDomain_single]
  rfl

lemma differentiate (i : Fin n) (w : Row n S K) :
    A.read (A.step i w) = A.T i (A.read w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,hv,hw,map_add,map_add]
  | single t c =>
    rcases t with ⟨s,a⟩
    rw [on_atom,map_add,read,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,A.rule,A.shift]

lemma at_step (i : Fin n) (w : Row n S K) (s : S) (a : MI n) :
    A.step i w (s,a+unitMI i) = A.D i (w (s,a+unitMI i)) + w (s,a) := by
  have hi : Function.Injective (inc (S := S) i) := by rintro ⟨s,a⟩ ⟨t,b⟩; simp [inc]
  exact congrArg (A.D i (w (s,a+unitMI i)) + ·) (Finsupp.mapDomain_apply_of_injective hi w (s,a))

lemma at_zero (i : Fin n) (w : Row n S K) (s : S) (a : MI n) (ha : a i = 0) :
    A.step i w (s,a) = A.D i (w (s,a)) := by
  have hn : (s,a) ∉ Set.range (inc i) := by
    rintro ⟨⟨t,b⟩,hh⟩
    have := congrFun (congrArg Prod.snd hh) i
    simp [inc,unitMI,ha] at this
  change A.D i (w (s,a)) + Finsupp.mapDomain (inc i) w (s,a) = _
  rw [Finsupp.mapDomain_of_notMem_range _ _ hn,add_zero]

end System

end Gromov.Theory
end
