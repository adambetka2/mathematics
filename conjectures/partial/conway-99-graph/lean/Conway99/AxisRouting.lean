module

public import Conway99.DiagramSound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

open Finset

structure Routing {V : Type*} (S : Finset V) (g : Matrix7) where
  tail : V → Node
  head : V → Node
  mate : V → V
  shift : V → V
  arc : ∀ y ∈ S, g (tail y) (head y) = 1
  mass : ∀ a b, (∑ y ∈ S, if tail y = a ∧ head y = b then 1 else 0) = 4 * g a b
  paired : ∀ y ∈ S, mate y ∈ S ∧ mate (mate y) = y ∧
    head (mate y) = head y ∧ tail (mate y) ≠ tail y
  shifted : ∀ y ∈ S, shift y ∈ S ∧ shift (shift y) = y ∧
    tail (shift y) = tail y ∧ head (shift y) ≠ head y

variable {V : Type*} {S : Finset V} {g : Matrix7} (r : Routing S g)

lemma permute_sum {f : V → V} (h : ∀ x ∈ S, f x ∈ S ∧ f (f x) = x)
    (w : V → ℕ) : ∑ y ∈ S, w (f y) = ∑ y ∈ S, w y := by
  refine sum_nbij' f f (fun x hx => (h x hx).1) (fun x hx => (h x hx).1) ?_ ?_ (fun _ _ => rfl)
  · exact fun x hx => (h x hx).2
  · exact fun x hx => (h x hx).2

lemma Routing.mate_sum (w : V → ℕ) : ∑ y ∈ S, w (r.mate y) = ∑ y ∈ S, w y :=
  permute_sum (fun y hy => ⟨(r.paired y hy).1,(r.paired y hy).2.1⟩) w

lemma Routing.shift_sum (w : V → ℕ) : ∑ y ∈ S, w (r.shift y) = ∑ y ∈ S, w y :=
  permute_sum (fun y hy => ⟨(r.shifted y hy).1,(r.shifted y hy).2.1⟩) w

lemma code_unique {a b i j : Node} {s t : ℕ} (u : s < 16) (v : t < 16) :
    code a b s = code i j t ↔ s = t ∧ i = a ∧ j = b := by
  simp only [code, ← Fin.val_inj]
  omega

lemma Routing.total {c : List ℕ}
    (loc : ∀ p ∈ c, ∃ a b : Node, g a b = 1 ∧ p = code a b (p % 16))
    {t : ℕ} (ht : t < 16) :
    (∑ y ∈ S, credit c (r.tail y) (r.head y) t) = 4 * amount c t := by
  induction c with
  | nil => simp [credit,amount]
  | cons p c ih =>
    obtain ⟨a,b,ab,hp⟩ := loc p List.mem_cons_self
    have old := ih fun q hq => loc q (List.mem_cons_of_mem _ hq)
    have flag (y : V) :
        (p == code (r.tail y) (r.head y) t) = true ↔
          p % 16 = t ∧ r.tail y = a ∧ r.head y = b := by
      rw [beq_iff_eq]
      exact (congrArg (· = code (r.tail y) (r.head y) t) hp).to_iff.trans
        (code_unique (by omega) ht)
    simp only [credit,List.count_cons,flag,sum_add_distrib] at old ⊢
    rw [old]
    by_cases v : p % 16 = t
    · simp [amount, v, r.mass a b, ab]
      omega
    · simp [amount, Nat.beq_eq, v]

def Routing.price (y : V) :=
  charge g (r.head y) (r.tail (r.mate y)) (r.head (r.shift y))

lemma Routing.transport (c : List ℕ) :
    (∑ y ∈ S, credit c (r.tail y) (r.head y) (2+(r.tail (r.mate y)).val)) =
      (∑ y ∈ S, credit c (r.tail (r.mate y)) (r.head y) (2+(r.tail y).val)) ∧
    (∑ y ∈ S, credit c (r.tail y) (r.head y) (9+(r.head (r.shift y)).val)) =
      (∑ y ∈ S, credit c (r.tail y) (r.head (r.shift y)) (9+(r.head y).val)) := by
  constructor
  · rw [← r.mate_sum fun y => credit c (r.tail y) (r.head y) (2+(r.tail (r.mate y)).val)]
    exact sum_congr rfl fun y hy => by rw [(r.paired y hy).2.1, (r.paired y hy).2.2.1]
  · rw [← r.shift_sum fun y => credit c (r.tail y) (r.head y) (9+(r.head (r.shift y)).val)]
    exact sum_congr rfl fun y hy => by rw [(r.shifted y hy).2.1, (r.shifted y hy).2.2.1]

lemma Routing.valid_bound {c : List ℕ} (p : Valid g c) :
    4 * order g ≤ 56 + 3 * ∑ y ∈ S, r.price y := by
  have K (y : V) (hy : y ∈ S) :
      balance c (r.tail y) (r.head y) (r.tail (r.mate y)) (r.head (r.shift y)) ≤
        r.price y + reverse c (r.tail y) (r.head y) (r.tail (r.mate y)) (r.head (r.shift y)) := by
    obtain ⟨hu,_,ahu,nu⟩ := r.paired y hy
    obtain ⟨hv,_,thv,nv⟩ := r.shifted y hy
    exact p.turns _ _ _ _ (by rw [← ahu]; exact r.arc _ hu) nu
      (by rw [← thv]; exact r.arc _ hv) nv
  have H := sum_le_sum K
  simp only [balance,reverse,sum_add_distrib] at H
  rw [r.total p.located (show 0 < 16 by decide),r.total p.located (show 1 < 16 by decide),
    (r.transport c).1,(r.transport c).2] at H
  have := p.bound
  omega

lemma Routing.in_count (d : Node) :
    (∑ y ∈ S, if r.head y = d then 1 else 0) = 4 * incoming g d := by
  rw [incoming,mul_sum]
  simp_rw [← r.mass]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases e : r.head y = d <;> simp [e]

lemma Routing.small_head {d : Node} (two : incoming g d = 2) :
    8 ≤ ∑ y ∈ S, r.price y := by
  have L (y : V) (_ : y ∈ S) : (if r.head (r.shift y) = d then 1 else 0) ≤ r.price y := by
    split
    · rename_i e
      unfold price charge
      rw [e,two]
      split <;> omega
    · exact Nat.zero_le _
  have K := sum_le_sum L
  rw [r.shift_sum (fun y => if r.head y = d then 1 else 0),r.in_count,two] at K
  exact K

lemma Legal.order_le (h : Legal g) : order g ≤ 21 := by
  have K (a : Node) : (∑ b, (g a b + g b a)) ≤ 6 := by
    refine (sum_le_sum (g := fun b => if b = a then 0 else 1) (fun b _ => ?_)).trans ?_
    · split
      · subst b
        simp [h.diag]
      · exact h.orient a b
    rw [sum_ite]
    simp [filter_ne',Node]
  have L := sum_le_sum (s := univ) fun a _ => K a
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, Node, Fintype.card_fin] at L
  rw [sum_comm (f := g)] at L
  change order g + order g ≤ 7 * 6 at L
  omega

lemma Routing.equal_mass (a b : Node) (p : g a b = 1) :
    ∃ y ∈ S, r.tail y = a ∧ r.head y = b := by
  have h := r.mass a b
  rw [sum_boole, p, Nat.cast_id] at h
  have q : (S.filter fun y => r.tail y = a ∧ r.head y = b).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := q
  exact ⟨y,mem_filter.mp hy⟩

lemma one_index {f : Node → ℕ} (e : ∑ i, f i = 1) :
    ∃ i, f i = 1 ∧ ∀ j, f j = 1 → j = i := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by omega)
  have bound : f i ≤ 1 := by rw [← e]; exact single_le_sum (f := f) (by simp) (mem_univ i)
  refine ⟨i,by omega,?_⟩
  intro j hj
  by_contra ne
  have a := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ ({j,i} : Finset Node)) (by simp)
  rw [sum_pair ne,e] at a
  omega

include r in
lemma Routing.legal (o : ∀ i j, g i j + g j i ≤ 1) : Legal g := by
  refine ⟨o,?_,?_⟩
  · intro j h
    obtain ⟨i,hi,e⟩ := one_index h
    obtain ⟨y,hy,te,he⟩ := r.equal_mass i j hi
    have m := r.paired y hy
    exact m.2.2.2 ((e _ (by rw [← he, ← m.2.2.1]; exact r.arc _ m.1)).trans te.symm)
  · intro i h
    obtain ⟨j,hj,e⟩ := one_index h
    obtain ⟨y,hy,te,he⟩ := r.equal_mass i j hj
    have m := r.shifted y hy
    exact m.2.2.2 ((e _ (by rw [← te, ← m.2.2.1]; exact r.arc _ m.1)).trans he.symm)

end Conway99.Axis
