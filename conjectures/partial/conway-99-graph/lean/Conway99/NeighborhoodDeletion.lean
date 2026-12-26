module

public import Conway99.AdjacencyRigidity
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
set_option autoImplicit false

namespace Conway99.Independent

open Finset Rigidity

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y z a b c : V}

def remnant (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  S.filter fun y => y ≠ x ∧ ¬G.Adj x y

def fan (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  mass G (S.filter (G.Adj x)) (S.filter (G.Adj x))

def triples (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∑ x ∈ S, fan G S x

def loop3 (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  edge G x y * edge G x z * edge G y z

@[simp] lemma mem_remnant : y ∈ remnant G S x ↔ y ∈ S ∧ y ≠ x ∧ ¬G.Adj x y :=
  mem_filter

lemma remnant_subset : remnant G S x ⊆ S := filter_subset _ _

omit [DecidableEq V] in
lemma card_adj (S : Finset V) (x : V) :
    ((S.filter (G.Adj x)).card : ℤ) = hit G S x := by
  simp [hit, edge]

lemma card_remnant (hx : x ∈ S) :
    ((remnant G S x).card : ℤ) + 1 + hit G S x = S.card := by
  rw [← card_adj, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ← Nat.cast_add]
  have e : insert x (remnant G S x) = S.filter (fun y => ¬G.Adj x y) := by
    ext y
    by_cases h : y = x <;> simp [h, hx]
  have k : x ∉ remnant G S x := by simp
  rw [← card_insert_of_notMem k, e, Nat.add_comm, card_filter_add_card_filter_not]

omit [DecidableEq V] in
lemma fan_eq (S : Finset V) (x : V) :
    fan G S x = ∑ y ∈ S, ∑ z ∈ S, loop3 G x y z := by
  unfold fan mass hit
  simp only [sum_filter, loop3]
  apply sum_congr rfl
  intro y _
  by_cases a : G.Adj x y <;> simp [edge, a, ← ite_and, and_comm]

omit [DecidableEq V] in
lemma triples_eq (S : Finset V) :
    triples G S = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, loop3 G x y z := by
  simp only [triples, fan_eq]

omit [DecidableEq V] in
lemma loop_swap (x y z : V) : loop3 G x y z = loop3 G y x z := by
  unfold loop3
  rw [symm (G := G) x y]
  ring

omit [DecidableEq V] in
lemma loop_cycle (x y z : V) : loop3 G x y z = loop3 G z x y := by
  unfold loop3
  rw [symm (G := G) x z, symm (G := G) y z]
  ring

omit [DecidableEq V] in
lemma swap_sum (S : Finset V) (x : V) :
    (∑ y ∈ S, ∑ z ∈ S, loop3 G y x z) = fan G S x := by
  rw [fan_eq]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => loop_swap _ _ _

omit [DecidableEq V] in
lemma cycle_sum (S : Finset V) (x : V) :
    (∑ y ∈ S, ∑ z ∈ S, loop3 G y z x) = fan G S x := by
  rw [fan_eq]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => loop_cycle _ _ _

lemma triples_insert (hx : x ∉ S) :
    triples G (insert x S) = triples G S + 3 * fan G S x := by
  rw [triples_eq, triples_eq]
  simp only [sum_insert hx, sum_add_distrib, show ∀ y, loop3 G x x y = 0 by simp [loop3, edge],
    show ∀ y, loop3 G x y x = 0 by simp [loop3, edge],
    show ∀ y, loop3 G y x x = 0 by simp [loop3, edge], sum_const_zero, zero_add]
  rw [swap_sum, cycle_sum, ← fan_eq]
  ring

lemma triples_dvd (S : Finset V) : 6 ∣ triples G S := by
  induction S using Finset.induction_on with
  | empty => simp [triples]
  | @insert x S hx ih =>
    rw [triples_insert hx]
    obtain ⟨k, hk⟩ : Even (fan G S x) := mass_even _ _
    exact dvd_add ih ⟨k, by rw [hk]; ring⟩

lemma mass_remnant (S : Finset V) (x : V) :
    mass G (remnant G S x) (remnant G S x) =
      mass G S S - 2 * ∑ y ∈ S, edge G x y * hit G S y + fan G S x := by
  have E (y z : V) :
      (if y ≠ x ∧ ¬G.Adj x y then
        if z ≠ x ∧ ¬G.Adj x z then edge G y z else 0 else 0) =
      edge G y z - edge G x y * edge G y z - edge G x z * edge G z y + loop3 G x y z := by
    unfold loop3
    rw [symm (G := G) z y]
    by_cases h : y = x
    · subst y
      by_cases a : G.Adj x z <;> simp [edge, a]
    by_cases k : z = x
    · subst z
      rw [symm (G := G) y x]
      by_cases a : G.Adj x y <;> simp [edge, a]
    by_cases a : G.Adj x y <;> by_cases b : G.Adj x z <;> simp [edge, a, b, h, k]
  unfold remnant mass hit
  simp only [sum_filter, ite_sum_zero, E, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun y z => edge G x z * edge G z y)]
  simp only [← mul_sum, ← fan_eq]
  ring

lemma loop_remnant (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (x a b c : V) :
    (if a ≠ x ∧ ¬G.Adj x a then
      if b ≠ x ∧ ¬G.Adj x b then
        if c ≠ x ∧ ¬G.Adj x c then loop3 G a b c else 0 else 0 else 0) =
    loop3 G a b c - edge G x a * loop3 G a b c - edge G x b * loop3 G a b c -
      edge G x c * loop3 G a b c + (if a = x then loop3 G a b c else 0) +
      (if b = x then loop3 G a b c else 0) + (if c = x then loop3 G a b c else 0) := by
  by_cases hab : G.Adj a b
  · by_cases hac : G.Adj a c
    · by_cases hbc : G.Adj b c
      · by_cases ha : a = x
        · subst x
          simp [edge, hab, hac, hab.ne', hac.ne']
        by_cases hb : b = x
        · subst x
          simp [edge, hab.symm, hbc, ha, hbc.ne']
        by_cases he : c = x
        · subst x
          simp [edge, hac.symm, hbc.symm, ha, hb]
        by_cases xa : G.Adj x a
        · have xb : ¬G.Adj x b := fun h =>
            he (hc hab ⟨hac, hbc⟩ ⟨xa.symm, h.symm⟩)
          have xc : ¬G.Adj x c := fun h =>
            hb (hc hac ⟨hab, hbc.symm⟩ ⟨xa.symm, h.symm⟩)
          simp [edge, xa, xb, xc, ha, hb, he]
        by_cases xb : G.Adj x b
        · have xc : ¬G.Adj x c := fun h =>
            ha (hc hbc ⟨hab.symm, hac.symm⟩ ⟨xb.symm, h.symm⟩)
          simp [edge, xa, xb, xc, ha, hb, he]
        by_cases xc : G.Adj x c <;> simp [edge, xa, xb, xc, ha, hb, he]
      · simp [loop3, edge, hbc]
    · simp [loop3, edge, hac]
  · simp [loop3, edge, hab]

lemma triples_remnant (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (hx : x ∈ S) :
    triples G (remnant G S x) =
      triples G S - 3 * ∑ y ∈ S, edge G x y * fan G S y + 3 * fan G S x := by
  rw [triples_eq]
  unfold remnant
  simp only [sum_filter, ite_sum_zero, loop_remnant hc, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun a b => ∑ c ∈ S, edge G x b * loop3 G a b c)]
  have cyc : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, edge G x c * loop3 G a b c) =
      ∑ c ∈ S, edge G x c * fan G S c := by
    simp_rw [sum_comm (s := S) (t := S) (f := fun b c => edge G x c * loop3 G _ b c)]
    rw [sum_comm]
    simp only [← mul_sum, cycle_sum]
  rw [cyc]
  simp only [sum_ite_eq', hx, ↓reduceIte, ← ite_sum_zero, ← mul_sum, swap_sum, cycle_sum,
    ← fan_eq]
  unfold triples
  ring

omit [DecidableEq V] in
lemma sum_remnant (f : V → ℤ) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S, edge G x y * f y) = ∑ y ∈ S, hit G S y * f y := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul]
  exact congrArg (· * f y) (sum_congr rfl fun x _ => symm x y)

lemma mass_delete (S : Finset V) :
    (∑ x ∈ S, mass G (remnant G S x) (remnant G S x)) =
      ∑ x ∈ S, (((S.card : ℤ) - 2 * hit G S x) * hit G S x + fan G S x) := by
  simp only [mass_remnant, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_remnant,
    sum_const, nsmul_eq_mul, sub_mul, mul_assoc]
  rfl

lemma triples_delete (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (S : Finset V) :
    (∑ x ∈ S, triples G (remnant G S x)) =
      ∑ x ∈ S, ((S.card : ℤ) + 3 - 3 * hit G S x) * fan G S x := by
  rw [sum_congr rfl fun x hx => triples_remnant hc hx]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_remnant,
    sum_const, nsmul_eq_mul, sub_mul, mul_assoc]
  unfold triples
  ring

omit [DecidableEq V] in
lemma hit_mono (h : S ⊆ T) (x : V) : hit G S x ≤ hit G T x := by
  rw [← card_adj, ← card_adj]
  exact_mod_cast card_le_card (filter_subset_filter _ h)

omit [DecidableEq V] in
lemma mass_mono (h : S ⊆ T) : mass G S S ≤ mass G T T := by
  apply le_trans (sum_le_sum (s := S) fun x _ => hit_mono (G := G) h x)
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hit_nonneg _ _

omit [DecidableEq V] in
lemma fan_mono (h : S ⊆ T) (x : V) : fan G S x ≤ fan G T x :=
  mass_mono (filter_subset_filter _ h)

omit [DecidableEq V] in
lemma link_le (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (a : G.Adj x y) (S : Finset V) : hit G (S.filter (G.Adj x)) y ≤ 1 := by
  rw [← card_adj]
  have h : ((S.filter (G.Adj x)).filter (G.Adj y)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro z hz w hw
    exact hc a ⟨(mem_filter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩
      ⟨(mem_filter.mp (mem_filter.mp hw).1).2, (mem_filter.mp hw).2⟩
  exact_mod_cast h

omit [DecidableEq V] in
lemma fan_le (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (S : Finset V) (x : V) : fan G S x ≤ hit G S x := by
  unfold fan mass
  refine le_trans (sum_le_sum fun _ hy => link_le hc (mem_filter.mp hy).2 S) ?_
  simp [card_adj]

lemma fan_loss (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (h : S ⊆ T) (x : V) :
    fan G T x ≤ fan G S x + 2 * (hit G T x - hit G S x) := by
  let A := S.filter (G.Adj x)
  let B := T.filter (G.Adj x)
  have ab : A ⊆ B := filter_subset_filter _ h
  have split (U : Finset V) : mass G B U = mass G (B \ A) U + mass G A U :=
    (sum_sdiff ab).symm
  have fee (U : Finset V) (hU : U ⊆ B) : mass G (B \ A) U ≤ hit G T x - hit G S x := by
    apply le_trans (sum_le_sum (s := B \ A) fun y hy =>
      (hit_mono (G := G) hU y).trans (link_le hc (mem_filter.mp (mem_sdiff.mp hy).1).2 T))
    simp [card_sdiff_of_subset ab, Nat.cast_sub (card_le_card ab), A, B, card_adj]
  change mass G B B ≤ mass G A A + _
  rw [split, mass_symm (G := G) A B, split]
  linarith [fee A ab, fee B (Subset.refl B)]
end Conway99.Independent
