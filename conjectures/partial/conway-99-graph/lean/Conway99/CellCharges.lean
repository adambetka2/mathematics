module

public import Conway99.SingleCells

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable {full : Bool} (r : Root G x full)

noncomputable def faultCharge (a : V) :=
  if 2 ≤ (r.outgoing a).card then 2 * (r.outgoing a).card else 0

noncomputable def port (i : Node) (s : Bool) :=
  if 2 ≤ (r.incoming i).card then (r.incoming i).card else
    if (r.incoming i).card = 1 ∧ 0 < (r.outgoing (r.pt i s)).card ∧
        (r.outgoing (r.pt i (!s))).card = 0 then 2 else 0

noncomputable def cornerCharge (a : V) :=
  ∑ p : Node × Bool, if r.pt p.1 p.2 = a then r.port p.1 p.2 else 0

lemma fault_le : ∑ a, r.faultCharge a ≤ 2 * r.singles.card := by
  rw [← r.outgoing_sum,mul_sum]
  exact sum_le_sum fun a _ => by unfold faultCharge; split <;> omega

lemma corner_eq (i : Node) (s : Bool) : r.cornerCharge (r.pt i s) = r.port i s := by
  unfold cornerCharge
  rw [sum_eq_single (i,s)]
  · simp
  · intro p _ h
    exact ite_eq_right (fun k => h (Prod.ext (r.inj k).1 (r.inj k).2))
  · simp

lemma port_le (i : Node) : (∑ s, r.port i s) ≤ 2 * (r.incoming i).card := by
  simp only [Fintype.sum_bool,port,Bool.not_false,Bool.not_true]
  split_ifs <;> omega

lemma corner_le : ∑ a, r.cornerCharge a ≤ 2 * r.singles.card := by
  unfold cornerCharge
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,Fintype.sum_prod_type]
  rw [← r.incoming_sum,mul_sum]
  exact sum_le_sum fun i _ => r.port_le i

lemma fault_zero (h : r.singles.card ≤ 1) : ∑ a, r.faultCharge a = 0 := by
  apply sum_eq_zero
  intro a _
  have := r.outgoing_le a
  exact ite_eq_right (by omega)

lemma incoming_one (j : Node) (p : ∀ i k s t, r.single i j s → r.single k j t → i = k) :
    (r.incoming j).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨i,u,s⟩ h ⟨k,v,t⟩ m
  obtain ⟨d,rfl⟩ := r.in_incoming.mp h
  obtain ⟨b,e⟩ := r.in_incoming.mp m
  subst v
  obtain rfl := p _ _ _ _ d b
  rw [r.single_unique d b]

lemma no_ports (h : ∀ i j k l s t, r.single i j s → r.single k l t → i = k) :
    ∑ a, r.cornerCharge a = 0 := by
  have K (i : Node) (s : Bool) : r.port i s = 0 := by
    have := r.incoming_one i (fun _ _ _ _ d b => h _ _ _ _ _ _ d b)
    unfold port
    rw [ite_eq_right (by omega)]
    apply ite_eq_right
    rintro ⟨m,n,_⟩
    obtain ⟨⟨j,l,e⟩,hp⟩ := card_pos.mp (show 0 < (r.incoming i).card by omega)
    obtain ⟨d,rfl⟩ := r.in_incoming.mp hp
    obtain ⟨⟨k,u,t⟩,hq⟩ := card_pos.mp n
    obtain ⟨b,q⟩ := r.in_outgoing.mp hq
    exact d.1 ((h _ _ _ _ _ _ d b).trans (r.inj q).1)
  simp [cornerCharge,K]

lemma corner_zero (h : r.singles.card ≤ 1) : ∑ a, r.cornerCharge a = 0 := by
  apply r.no_ports
  intro i j k l s t d b
  exact congrArg Prod.fst (card_le_one.mp h _ (r.in_singles.mpr d) _ (r.in_singles.mpr b))

lemma charges_exclusive (h : r.singles.card ≤ 2) :
    ∑ a, r.faultCharge a = 0 ∨ ∑ a, r.cornerCharge a = 0 := by
  by_cases q : ∀ a, (r.outgoing a).card < 2
  · exact Or.inl (sum_eq_zero fun a _ => ite_eq_right (not_le.mpr (q a)))
  push Not at q
  obtain ⟨a,p⟩ := q
  have e : r.singles = r.outgoing a :=
    (eq_of_subset_of_card_le (filter_subset _ _) (h.trans p)).symm
  have u (i j : Node) (s : Bool) (d : r.single i j s) : r.pt i s = a := by
    have m := r.in_singles.mpr d
    rw [e] at m
    exact (r.in_outgoing.mp m).2
  exact Or.inr (r.no_ports fun i j k l s t d b =>
    (r.inj ((u _ _ _ d).trans (u _ _ _ b).symm)).1)

lemma port_pair (p : r.single i j s) (q : r.single k j t) (u : i ≠ k) (v : Bool) :
    2 ≤ r.cornerCharge (r.pt j v) := by
  have K := r.incoming_two p q u
  rw [r.corner_eq,port,ite_eq_left K]
  exact K

lemma port_path (p : r.single i j s) (q : r.single j k t)
    (n : ∀ l, ¬r.single j l (!t)) :
    2 ≤ r.cornerCharge (r.pt j t) := by
  rw [r.corner_eq,port]
  split
  · assumption
  · rename_i h
    have m := card_pos.mpr (show (r.incoming j).Nonempty from
      ⟨_,r.in_incoming.mpr ⟨p,rfl⟩⟩)
    have z : (r.outgoing (r.pt j (!t))).card = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      rintro ⟨a,b,c⟩ v
      obtain ⟨d,e⟩ := r.in_outgoing.mp v
      obtain ⟨rfl,w⟩ := r.inj e
      rw [w] at d
      exact n b d
    exact le_of_eq (ite_eq_left ⟨by omega,card_pos.mpr ⟨_,r.in_outgoing.mpr ⟨q,rfl⟩⟩,z⟩).symm

end Root

def relief (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  if (exceptional G x).card = 1 ∧ (excess G x).card = 1 then 4
  else if (exceptional G x).card = 2 ∧ (excess G x).card = 0 then 2 else 0

def injury (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  if (exceptional G x).card = 0 then 0 else 84

namespace Root

variable {full : Bool} (r : Root G x full)

lemma charge_bound :
    injury G x + 10 * ∑ a, r.faultCharge a + 9 * ∑ a, r.cornerCharge a ≤
      33 * (loose G x).card + 48 * (excess G x).card + 9 * relief G x := by
  have := loose_size r.h x
  have := r.loose_not_one
  have := r.singles_size
  have := r.fault_le
  have := r.corner_le
  have := r.charges_exclusive
  have := r.fault_zero
  have := r.corner_zero
  unfold injury relief
  split_ifs <;> omega

end Root

end Conway99.Cells
