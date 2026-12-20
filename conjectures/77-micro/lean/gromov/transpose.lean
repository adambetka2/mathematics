module

public import gromov.denominator

@[expose] public section

/-! Formal transposition by evaluating a free row on an arbitrary scalar
input, moving every partial derivative to the coefficient times the input.
This is an algebraic identity. There are no boundary or integrability
hypotheses and no appeal to a distributional adjoint theorem. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial

namespace Gromov.Universal

structure Realization (n q : ℕ) (S : Type*) [CommRing S] [Algebra ℝ S] where
  ev : RingX n q →ₐ[ℝ] S
  D : Fin n → Derivation ℝ S S
  commute : ∀ i j x, D i (D j x) = D j (D i x)
  chain : ∀ i f, D i (ev f) = ev (total q i f)

namespace Realization

variable {S : Type*} [CommRing S] [Algebra ℝ S] {n q : ℕ}
    (P : Realization n q S)

def minus : List (Fin n) → S →+ S
  | [] => AddMonoidHom.id _
  | i::l => (- (P.D i).toLinearMap.toAddMonoidHom).comp (minus l)

@[simp] lemma minus_nil (h : S) : P.minus [] h = h := rfl

@[simp] lemma minus_cons (i : Fin n) (l : List (Fin n)) (h : S) :
    P.minus (i::l) h = -P.D i (P.minus l h) := rfl

lemma minus_perm {l m : List (Fin n)} (hp : l.Perm m) (h : S) :
    P.minus l h = P.minus m h := by
  induction hp with
  | nil => rfl
  | cons i _ ih => rw [minus_cons, minus_cons,ih]
  | swap i j l => simp only [minus_cons,map_neg,neg_neg]; exact P.commute j i _
  | trans _ _ ih ih' => exact ih.trans ih'

lemma minus_deriv (i : Fin n) (l : List (Fin n)) (h : S) :
    P.minus l (P.D i h) = P.D i (P.minus l h) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [minus_cons, minus_cons,ih,map_neg,P.commute j i]

def signed (a : MI n) : S →+ S := P.minus (word_exists a).choose

@[simp] lemma signed_zero (h : S) : P.signed 0 h = h := by
  apply P.minus_perm (m := [])
  exact List.perm_iff_count.mpr fun i => by simp [(word_exists (0 : MI n)).choose_spec]

lemma signed_next (a : MI n) (i : Fin n) (h : S) :
    P.signed (a+unitMI i) h = -P.signed a (P.D i h) := by
  have hp : (word_exists (a+unitMI i)).choose.Perm (i::(word_exists a).choose) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [(word_exists _).choose_spec]
    by_cases e : j = i
    · subst j; simp [unitMI,(word_exists a).choose_spec]
    · simp [unitMI,(word_exists a).choose_spec,e,Ne.symm e]
  rw [signed, P.minus_perm hp, minus_cons, ← minus_deriv]
  rfl

def adj (s : SymSlot n) (h : S) : Row n q →+ S :=
  Finsupp.liftAddHom fun t =>
    if t.1 = s then
      (P.signed t.2).comp ((AddMonoidHom.mulRight h).comp P.ev.toRingHom.toAddMonoidHom)
    else 0

lemma adj_single (s : SymSlot n) (h : S) (t : Slot n) (f : RingX n q) :
    P.adj s h (Finsupp.single t f) =
      if t.1 = s then P.signed t.2 (P.ev f * h) else 0 := by
  rw [adj,Finsupp.liftAddHom_apply_single]
  split <;> rfl

lemma adj_scale (s : SymSlot n) (h : S) (w : Row n q) (f : RingX n q) :
    P.adj s h (f • w) = P.adj s (P.ev f * h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add,map_add,map_add,hu,hv]
  | single t x =>
    rw [Finsupp.smul_single,adj_single,adj_single,smul_eq_mul,map_mul P.ev f x]
    rw [mul_comm (P.ev f),mul_assoc]

theorem adj_next (s : SymSlot n) (h : S) (w : Row n q) (i : Fin n) :
    P.adj s h (next q i w) = P.adj s (-P.D i h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | single t f =>
    rw [next_single,map_add,adj_single,adj_single,adj_single]
    simp only [inc]
    by_cases he : t.1 = s
    · simp only [he, ↓reduceIte, signed_next,Derivation.leibniz,smul_eq_mul,
        P.chain, map_add, mul_neg,map_neg]
      rw [mul_comm h]
      abel
    · simp [he]

lemma adj_word (s : SymSlot n) (h : S) (w : Row n q) (l : List (Fin n)) :
    P.adj s h (wordD q l w) = P.adj s (P.minus l h) w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change P.adj s h (wordD q l (next q i w)) = _
    rw [ih,adj_next,minus_cons]

def metric (s : SymSlot n) : (Fin q → S) →+ S where
  toFun := fun Y => ∑ r, (P.ev (U r s.out.1) * P.D s.out.2 (Y r) +
                           P.ev (U r s.out.2) * P.D s.out.1 (Y r))
  map_zero' := by simp
  map_add' := by
    intros
    simp [mul_add,Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

lemma metric_single (s : SymSlot n) (r : Fin q) (h : S) :
    P.metric s (Pi.single r h) =
      P.ev (U r s.out.1) * P.D s.out.2 h + P.ev (U r s.out.2) * P.D s.out.1 h := by
  change (∑ t, (P.ev (U t s.out.1) * P.D s.out.2 ((Pi.single r h : Fin q → S) t) +
    P.ev (U t s.out.2) * P.D s.out.1 ((Pi.single r h : Fin q → S) t))) = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

lemma adj_F (s : SymSlot n) (h : S) (r : Fin q) :
    P.adj s h (F n q r) = P.metric s (Pi.single r (-h)) := by
  rw [F,map_sum,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp only [summand, map_add, adj_next,adj_single,↓reduceIte,signed_zero,
      metric_single,map_neg,U]
    rw [add_comm]
  · intro t _ ht
    simp [summand,adj_next,adj_single,ht]

lemma adj_value (s t : SymSlot n) (h : S) (f : RingX n q) :
    P.adj s h (f • valueRow q t) = if t = s then P.ev f * h else 0 := by
  simp [valueRow,adj_single]

end Realization
end Gromov.Universal
end
