module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

def edge (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ := if G.Adj x y then 1 else 0

def hit (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℤ :=
  ∑ y ∈ S, edge G x y

def mark (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0

def mass (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℤ :=
  ∑ x ∈ S, hit G T x

omit [Fintype V] [DecidableEq V] in
lemma symm (x y : V) : edge G x y = edge G y x := by
  simp only [edge, G.adj_comm (u := x) (v := y)]

omit [Fintype V] [DecidableEq V] in
lemma hit_nonneg (S : Finset V) (x : V) : 0 ≤ hit G S x := by
  unfold hit
  apply sum_nonneg
  intro i _
  simp only [edge]
  split <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma mass_nonneg (S T : Finset V) : 0 ≤ mass G S T :=
  sum_nonneg fun x _ => hit_nonneg _ x

omit [Fintype V] [DecidableEq V] in
lemma mass_symm (S T : Finset V) : mass G S T = mass G T S := by
  unfold mass hit
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => symm _ _

omit [DecidableEq V] in
lemma degree (h : G.IsSRGWith 99 14 1 2) (x : V) : ∑ y, edge G x y = 14 := by
  simp only [edge, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp,
    SimpleGraph.card_neighborFinset_eq_degree, h.regular x]
  norm_num

lemma pair (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∑ z, edge G z x * edge G z y =
      (if x = y then 12 else 0) + 2 - edge G x y := by
  rw [sum_congr rfl fun z _ => by rw [symm (G := G) z x, symm (G := G) z y]]
  by_cases e : x = y
  · subst y
    have d := degree h x
    simp [edge, filter_filter, ← sum_filter] at d ⊢
    exact d
  have hc : ∑ z, edge G x z * edge G y z =
      (Fintype.card (G.commonNeighbors x y) : ℤ) := by
    rw [← Set.toFinset_card]
    simp only [edge, ite_mul, one_mul, zero_mul,
      ← ite_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z
    simp [SimpleGraph.mem_commonNeighbors]
  rw [hc, ite_eq_right e, edge]
  by_cases a : G.Adj x y
  · rw [h.of_adj _ _ a, ite_eq_left a]; norm_num
  · rw [h.of_not_adj e a, ite_eq_right a]; norm_num

omit [DecidableEq V] in
lemma total (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    ∑ x, hit G S x = 14 * S.card := by
  unfold hit
  rw [sum_comm]
  simp_rw [show ∀ y, ∑ x, edge G x y = 14 from fun y =>
    (sum_congr rfl fun x _ => symm x y).trans (degree h y)]
  simp [mul_comm]

lemma moment (h : G.IsSRGWith 99 14 1 2) (S T : Finset V) :
    ∑ x, hit G S x * hit G T x =
      12 * ((S ∩ T).card : ℤ) + 2 * S.card * T.card - mass G S T := by
  unfold mass hit
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ y, (∑ x, ∑ z ∈ T, edge G x y * edge G x z) =
    ∑ z ∈ T, ((if y = z then (12 : ℤ) else 0) + 2 - edge G y z) from
    fun y => sum_comm.trans (sum_congr rfl fun z _ => pair h y z)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
  rw [← sum_filter, show S.filter (· ∈ T) = S ∩ T by ext; simp]
  simp only [sum_const, nsmul_eq_mul]
  ring


omit [Fintype V] in
lemma mark_zero (S : Finset V) {x : V} (hx : x ∉ S) : mark S x = 0 := by
  simp [mark, hx]

lemma mark_sum (S : Finset V) : ∑ x, mark S x = S.card := by
  simp [mark]

def score (a b : ℤ) := 3 * a + 3 * b - a * a - b * b - 4 * (a * b)

lemma score_le (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) : score a b ≤ 2 := by
  unfold score
  rcases le_or_gt (a+b) 1 with h | h <;> nlinarith [mul_nonneg ha hb]

lemma score_equal (a : ℤ) : score a a ≤ 0 := by
  unfold score
  rcases le_or_gt a 0 with h | h <;> nlinarith

lemma score_total (h : G.IsSRGWith 99 14 1 2) {P N : Finset V}
    (hd : Disjoint P N) (hn : N.card = P.card) :
    ∑ x, score (hit G P x) (hit G N x) =
      60 * (P.card : ℤ) - 12 * (P.card : ℤ)^2 +
      mass G P P + mass G N N + 4 * mass G P N := by
  unfold score
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, total h, moment h, inter_self,
    disjoint_iff_inter_eq_empty.mp hd, card_empty, Nat.cast_zero, hn]
  ring

lemma swap_cost (h : G.IsSRGWith 99 14 1 2) {P N S : Finset V} {v : V}
    (hd : Disjoint P N) (hn : N.card = P.card)
    (hv : v ∈ S) (hpv : hit G P v = P.card) (hnv : hit G N v = 0)
    (hout : ∀ x ∉ S, hit G P x = hit G N x) :
    60 * (P.card : ℤ) - 12 * (P.card : ℤ)^2 +
      ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) +
      mass G P P + mass G N N + 4 * mass G P N ≤ 2 * S.card := by
  have H (x : V) : score (hit G P x) (hit G N x) +
      (if x = v then ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) else 0) ≤ 2 * mark S x := by
    by_cases he : x = v
    · subst x
      simp only [hpv, hnv, mark, hv, ↓reduceIte, score]
      exact le_of_eq (by ring)
    rw [ite_eq_right he, add_zero]
    by_cases hx : x ∈ S
    · simpa [mark, hx] using score_le _ _ (hit_nonneg (G := G) P x) (hit_nonneg (G := G) N x)
    · rw [hout x hx, mark_zero S hx, mul_zero]
      exact score_equal _
  have K := sum_le_sum (s := univ) (fun x _ => H x)
  rw [sum_add_distrib, score_total h hd hn, sum_ite_eq', ite_eq_left (mem_univ v), ← mul_sum,
    mark_sum] at K
  linarith
theorem row_separation (h : G.IsSRGWith 99 14 1 2) {P N S : Finset V} {v : V}
    (hd : Disjoint P N) (hn : N.card = P.card)
    (hp : P ⊆ S) (hm : N ⊆ S) (hv : v ∈ S) (he : v ∉ P) (hf : v ∉ N)
    (hpv : hit G P v = P.card) (hnv : hit G N v = 0)
    (hout : ∀ x ∉ S, hit G P x = hit G N x) (hs : S.card ≤ 25) :
    P.card = 0 ∨ 5 ≤ P.card := by
  have K := swap_cost h hd hn hv hpv hnv hout
  have kp := mass_nonneg (G := G) P P
  have kn := mass_nonneg (G := G) N N
  have kc := mass_nonneg (G := G) P N
  by_contra! hbad
  have h1 : P.card = 1 := by
    have hh : P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 := by omega
    rcases hh with hh | hh | hh | hh
    · exact hh
    all_goals rw [hh] at K; norm_num at K; omega
  have hz : mass G P N = 0 := by
    rw [h1] at K
    norm_num at K
    omega
  obtain ⟨p, rfl⟩ := card_eq_one.mp h1
  obtain ⟨q, rfl⟩ := card_eq_one.mp (hn.trans (card_singleton p))
  have hq : ¬ G.Adj p q := by
    simpa [mass, hit, edge] using hz
  have heq : p ≠ q := by simpa using hd
  have ep : p ∈ S := hp (mem_singleton_self _)
  have eq : q ∈ S := hm (mem_singleton_self _)
  let T := (S.erase p).erase q
  have ht : v ∈ T := mem_erase.mpr ⟨by simpa using hf, mem_erase.mpr ⟨by simpa using he, hv⟩⟩
  have ht' : T.card ≤ 23 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨heq.symm, eq⟩), card_erase_of_mem ep]
    omega
  have htout : ∀ x ∉ T, hit G {p} x = hit G {q} x := by
    intro x hx
    by_cases xp : x = p
    · subst x; simp only [hit, sum_singleton]; simp [edge, hq]
    by_cases xq : x = q
    · subst x; simp only [hit, sum_singleton]; simp [edge, G.adj_comm (u := q) (v := p), hq]
    exact hout _ fun hx' => hx (mem_erase.mpr ⟨xq, mem_erase.mpr ⟨xp, hx'⟩⟩)
  have L := swap_cost h hd hn ht hpv hnv htout
  norm_num at L
  omega

lemma hit_nbr (h : G.IsSRGWith 99 14 1 2) (v x : V) :
    hit G (G.neighborFinset v) x = (if x = v then 12 else 0) + 2 - edge G x v := by
  have eq : hit G (G.neighborFinset v) x = ∑ z, edge G z x * edge G z v := by
    unfold hit
    rw [show G.neighborFinset v = univ.filter (G.Adj v) by ext; simp, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    rw [symm (G := G) z v, symm (G := G) z x]
    simp [edge]
  rw [eq, pair h x v]

def removed (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :=
  G.neighborFinset v \ H.neighborFinset v

omit [Fintype V] [DecidableEq V] in
lemma hit_ext {x : V} (he : ∀ y, G.Adj x y ↔ H.Adj x y) (T : Finset V) :
    hit G T x = hit H T x := by
  simp only [hit, edge, he]

lemma removed_split (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    removed G H v ∪ (G.neighborFinset v ∩ H.neighborFinset v) = G.neighborFinset v := by
  ext
  simp [removed]

lemma removed_disjoint (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    Disjoint (removed G H v) (G.neighborFinset v ∩ H.neighborFinset v) := by
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2

lemma removed_card (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2) (v : V) :
    (removed H G v).card = (removed G H v).card := by
  have K (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
      (ha : A.IsSRGWith 99 14 1 2) :
      (removed A B v).card + (A.neighborFinset v ∩ B.neighborFinset v).card = 14 := by
    rw [← card_union_of_disjoint (removed_disjoint A B v), removed_split,
      SimpleGraph.card_neighborFinset_eq_degree, ha.regular v]
  have K' := K H G k
  rw [inter_comm] at K'
  exact Nat.add_right_cancel (K'.trans (K G H h).symm)

lemma outside (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2) {x : V}
    (he : ∀ y, G.Adj x y ↔ H.Adj x y) (v : V) :
    hit G (removed G H v) x = hit G (removed H G v) x := by
  have K (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] :
      hit G (removed A B v) x + hit G (A.neighborFinset v ∩ B.neighborFinset v) x =
      hit G (A.neighborFinset v) x := by
    unfold hit
    rw [← sum_union (removed_disjoint A B v), removed_split]
  have K' := K H G
  rw [inter_comm, hit_ext he (H.neighborFinset v), hit_nbr k, edge] at K'
  simp only [← he v] at K'
  have K'' := K G H
  rw [hit_nbr h, edge] at K''
  omega

def agrees (G H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∉ S, ∀ y, G.Adj x y ↔ H.Adj x y

lemma removed_sub {S : Finset V} (a : agrees G H S) (v : V) : removed G H v ⊆ S := by
  intro x hx
  simp only [removed, mem_sdiff, SimpleGraph.mem_neighborFinset] at hx
  by_contra hn
  exact hx.2 ((a x hn v).mp hx.1.symm).symm

lemma row_change (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2)
    {S : Finset V} (a : agrees G H S) (hs : S.card ≤ 25) (v : V) (hv : v ∈ S) :
    (∀ y, G.Adj v y ↔ H.Adj v y) ∨ 5 ≤ (removed G H v).card := by
  have hpv : hit G (removed G H v) v = (removed G H v).card := by
    unfold hit removed
    rw [sum_congr rfl fun y hy => show edge G v y = 1 from
      ite_eq_left ((G.mem_neighborFinset v y).mp (mem_sdiff.mp (show y ∈ G.neighborFinset v \ H.neighborFinset v from hy)).1)]
    simp
  have hnv : hit G (removed H G v) v = 0 := by
    exact sum_eq_zero fun y hy => ite_eq_right
      (fun e => (mem_sdiff.mp hy).2 ((G.mem_neighborFinset v y).mpr e))
  have hd : Disjoint (removed G H v) (removed H G v) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have b : agrees H G S := fun x hx y => (a x hx y).symm
  have he : v ∉ removed G H v := by simp [removed]
  have hf : v ∉ removed H G v := by simp [removed]
  have hn := removed_card h k v
  rcases row_separation h hd hn (removed_sub a v) (removed_sub b v) hv he hf hpv hnv
    (fun x hx => outside h k (a x hx) v) hs with h0 | h5
  · left
    have e₁ := Finset.sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
    have e₂ := Finset.sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (hn.trans h0))
    intro y
    simpa using (show y ∈ G.neighborFinset v ↔ y ∈ H.neighborFinset v by rw [Subset.antisymm e₁ e₂])
  · exact Or.inr h5

lemma degree_floor (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hs : S.card ≤ 25) (hs' : 11 ≤ S.card) : ∃ v ∈ S, hit G S v ≤ 5 := by
  by_contra! hbad
  have K : 6 * (S.card : ℤ) ≤ mass G S S := by
    simpa [mul_comm, mass] using (sum_le_sum (s := S) fun x hx => show (6 : ℤ) ≤ hit G S x by
      have := hbad x hx
      omega)
  have L (x : V) : 4 * hit G S x + 16 * mark S x ≤ hit G S x * hit G S x + 4 := by
    by_cases hx : x ∈ S
    · have := hbad x hx
      simp only [mark, hx, ↓reduceIte]
      nlinarith
    · rw [mark_zero S hx]
      nlinarith [sq_nonneg (hit G S x - 2)]
  have M := sum_le_sum (s := univ) fun x _ => L x
  simp only [sum_add_distrib, ← mul_sum, total h, moment h, inter_self, mark_sum, sum_const,
    card_univ, h.card, nsmul_eq_mul] at M
  have a : (11 : ℤ) ≤ S.card := by omega
  have b : (S.card : ℤ) ≤ 25 := by omega
  norm_num at M
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma hit_bound (z : ℤ) : 5 * z - 6 ≤ z * z := by
  rcases le_or_gt z 2 with l | l <;> nlinarith

lemma row_size {S : Finset V} (a : agrees G H S) (v : V) :
    ((removed G H v).card : ℤ) ≤ hit G S v := by
  have sub : removed G H v ⊆ S.filter (G.Adj v) := fun x hx =>
    mem_filter.mpr ⟨removed_sub a v hx, (G.mem_neighborFinset v x).mp (mem_sdiff.mp hx).1⟩
  simp only [hit, edge, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card sub

lemma full_row {S : Finset V} (a : agrees G H S) (v : V)
    (e : ((removed G H v).card : ℤ) = hit G S v) :
    S.filter (G.Adj v) = removed G H v := by
  have sub : removed G H v ⊆ S.filter (G.Adj v) := fun x hx =>
    mem_filter.mpr ⟨removed_sub a v hx, (G.mem_neighborFinset v x).mp (mem_sdiff.mp hx).1⟩
  simp only [hit, edge, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at e
  exact (eq_of_subset_of_card_le sub (le_of_eq (Int.ofNat_inj.mp e).symm)).symm

omit [Fintype V] in
lemma mass_even (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (mass G S S) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert a S ha ih =>
    have e : mass G (insert a S) (insert a S) = mass G S S + (hit G S a + hit G S a) := by
      unfold mass hit
      simp only [sum_insert ha, sum_add_distrib, show edge G a a = 0 by simp [edge]]
      rw [sum_congr (s₁ := S) (f := fun x => edge G x a) rfl fun x _ => symm x a]
      ring
    rw [e]
    exact ih.add (Even.add_self _)

end Conway99.Rigidity
