module

public import gromov.curved.conormal_codimension
public import gromov.curved.minor_identity

@[expose] public section

/-! Transpose the curved rows before evaluating any particular metric. The signed partial derivatives reuse the Euclidean realization. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

structure Model (n q : ℕ) (S : Type) [CommRing S] [Algebra ℝ S] where
  base : Universal.Realization n q S
  read : Pol n q →ₐ[ℝ] S
  rule : ∀ i f, base.D i (read f) = read (total q i f)

namespace Model
variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S)
def adj (s : SymSlot n) (h : S) : Row n q →+ S :=
  Finsupp.liftAddHom fun t =>
    if t.1 = s then
      (P.base.signed t.2).comp ((AddMonoidHom.mulRight h).comp P.read.toRingHom.toAddMonoidHom)
    else 0

lemma adj_single (s : SymSlot n) (h : S) (t : Universal.Slot n) (f : Pol n q) :
    P.adj s h (Finsupp.single t f) =
      if t.1 = s then P.base.signed t.2 (P.read f * h) else 0 := by
  rw [adj,Finsupp.liftAddHom_apply_single]
  split <;> rfl

lemma adj_scale (s : SymSlot n) (h : S) (w : Row n q) (f : Pol n q) :
    P.adj s h (f • w) = P.adj s (P.read f * h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add,map_add,map_add,hu,hv]
  | single t x =>
    rw [Finsupp.smul_single,adj_single,adj_single,smul_eq_mul,map_mul P.read f x]
    rw [mul_comm (P.read f),mul_assoc]

theorem adj_next (s : SymSlot n) (h : S) (w : Row n q) (i : Fin n) :
    P.adj s h (next q i w) = P.adj s (-P.base.D i h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | single t f =>
    rw [next_single,map_add,adj_single,adj_single,adj_single]
    simp only [Universal.inc]
    by_cases he : t.1 = s
    · simp only [he, ↓reduceIte, Universal.Realization.signed_next,Derivation.leibniz,smul_eq_mul,
        P.rule, map_add, mul_neg,map_neg]
      rw [mul_comm h]
      abel
    · simp [he]

lemma adj_word (s : SymSlot n) (h : S) (w : Row n q) (l : List (Fin n)) :
    P.adj s h (wordD q l w) = P.adj s (P.base.minus l h) w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change P.adj s h (wordD q l (next q i w)) = _
    rw [ih,adj_next,Universal.Realization.minus_cons]


lemma adj_value (s t : SymSlot n) (h : S) (f : Pol n q) :
    P.adj s h (f • valueRow q t) = if t = s then P.read f * h else 0 := by
  simp [valueRow,adj_single]

def op (i j : Fin n) : (Fin q → S) →+ S where
  toFun := fun Y => ∑ r,
    (P.base.D i (P.read (U r j) * Y r) + P.base.D j (P.read (U r i) * Y r) -
      (P.read (H r i j) + P.read (H r j i)) * Y r)
  map_zero' := by simp
  map_add' := by
    intro x y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Pi.add_apply,mul_add,map_add]
    ring

def factor (s : SymSlot n) : ℝ := if s.IsDiag then 2 else 1

lemma double (a b : Fin n) (F : Fin n → Fin n → S) :
    algebraMap ℝ S (factor (Sym2.mk a b)) *
        (∑ i, ∑ j, if Sym2.mk i j = Sym2.mk a b then F i j else 0) =
      F a b + F b a := by
  by_cases hab : a = b
  · subst b
    simp [factor,ite_and,map_ofNat,two_mul]
  have hh (i j : Fin n) :
      (if Sym2.mk i j = Sym2.mk a b then F i j else 0) =
        (if i = a ∧ j = b then F i j else 0) + (if i = b ∧ j = a then F i j else 0) := by
    simp only [Sym2.eq_iff]
    split_ifs <;> grind
  simp_rw [hh]
  simp [factor,hab,ite_and,Finset.sum_add_distrib]

lemma basic (a b : Fin n) (r : Fin q) (h : S) :
    P.op a b (Pi.single r (-h)) =
      algebraMap ℝ S (factor (Sym2.mk a b)) * P.adj (Sym2.mk a b) h (row r) := by
  let F := fun i j => P.read (H r i j) * h - P.base.D i (P.read (U r j) * h)
  have he : P.adj (Sym2.mk a b) h (row r) =
      ∑ i, ∑ j, if Sym2.mk i j = Sym2.mk a b then F i j else 0 := by
    rw [row,map_add,Stack.zeroth,map_sum,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [adj_scale,adj_next,valueRow,adj_single,Universal.Realization.signed_zero,
      map_one,one_mul]
    split <;> simp [F,sub_eq_add_neg]
  rw [he,double]
  simp only [op,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · simp [F]
    ring
  intro u _ hu
  simp [hu]

end Model

end Gromov.Curved.Conormal.Ambient
end
