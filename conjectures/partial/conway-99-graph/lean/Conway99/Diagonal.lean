module

public import Conway99.RowMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def across (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  univ.filter (fun y => x ≠ y ∧ ¬ G.Adj x y)

def common (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset y

def tips (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (G.neighborFinset x).filter (fun u => ∃ a ∈ common G x y, G.Adj u a)

def far (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (across G x ∩ across G y).filter (fun z => ∀ a ∈ common G x y, ¬ G.Adj z a)

def free (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  G.neighborFinset x \ (common G x y ∪ tips G x y)

def directions (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ :=
  mass G (tips G x y) (tips G y x)

def turn (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  hit G (tips G x y) z

def middle (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  mass G (tips G x y ∩ G.neighborFinset z) (tips G y x ∩ G.neighborFinset z)

def closed (a b c : ℤ) : ℤ := if a = 2 ∧ b = 2 ∧ c = 2 then 1 else 0

def double (a : ℤ) : ℤ := if a = 2 then 1 else 0

def penalty (a b c u v w : ℤ) : ℤ :=
  1 - a - b - c + a*b + b*c + c*a + double a + double b + double c - u - v - w

def prisms (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  ∑ x, ∑ y ∈ across G x, directions G x y

def squares (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  ∑ x, ∑ y ∈ across G x, if directions G x y = 0 then 1 else 0

def triples (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  ∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, closed (turn G x y z) (turn G y x z) (turn G z x y)

variable {x y z a b u v : V}

@[simp] lemma mem_across : y ∈ across G x ↔ x ≠ y ∧ ¬ G.Adj x y := by
  simp [across]

lemma reverse (xy : y ∈ across G x) : x ∈ across G y := by
  rw [mem_across] at xy ⊢
  exact ⟨xy.1.symm, fun h => xy.2 h.symm⟩

@[simp] lemma mem_common : a ∈ common G x y ↔ G.Adj x a ∧ G.Adj y a := by
  simp [common]

lemma common_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    common G x y = common G y x := inter_comm _ _

@[simp] lemma mem_tips : u ∈ tips G x y ↔ G.Adj x u ∧ ∃ a ∈ common G x y, G.Adj u a := by
  simp [tips]

@[simp] lemma mem_far :
    z ∈ far G x y ↔ z ∈ across G x ∧ z ∈ across G y ∧ ∀ a ∈ common G x y, ¬ G.Adj z a := by
  simp only [far, mem_filter, mem_inter, and_assoc]

lemma far_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : far G x y = far G y x := by
  unfold far
  rw [common_symm G x y, inter_comm]

lemma far_rotate (xy : y ∈ across G x) (fz : z ∈ far G x y) : y ∈ far G x z := by
  obtain ⟨_, yz, k⟩ := mem_far.mp fz
  refine mem_far.mpr ⟨xy, reverse yz, fun a ha hya => ?_⟩
  have ea := mem_common.mp ha
  exact k a (mem_common.mpr ⟨ea.1, hya⟩) ea.2

lemma count_across (h : G.IsSRGWith 99 14 1 2) (x : V) : (across G x).card = 84 := by
  have f : across G x = (univ \ G.neighborFinset x).erase x := by
    ext y
    simp [ne_comm]
  rw [f, card_erase_of_mem (by simp), card_sdiff_of_subset (subset_univ _), card_univ,
    SimpleGraph.card_neighborFinset_eq_degree, h.card, h.regular x]

lemma card_common (x y : V) : (common G x y).card = Fintype.card (G.commonNeighbors x y) := by
  rw [← Set.toFinset_card]
  congr 1
  ext u
  simp [SimpleGraph.mem_commonNeighbors]

lemma two (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) : (common G x y).card = 2 :=
  (card_common _ _).trans (h.of_not_adj (mem_across.mp xy).1 (mem_across.mp xy).2)

lemma one (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) : (common G x y).card = 1 :=
  (card_common _ _).trans (h.of_adj _ _ e)

lemma unique (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a = b :=
  card_le_one.mp (one h e).le _ (mem_common.mpr ⟨xa,ya⟩) _ (mem_common.mpr ⟨xb,yb⟩)

lemma triangle (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) : ∃ u, G.Adj x u ∧ G.Adj y u := by
  obtain ⟨u, hu⟩ := card_pos.mp ((one h e).symm ▸ Nat.zero_lt_one : 0 < (common G x y).card)
  exact ⟨u, mem_common.mp hu⟩

lemma independent (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y) : ¬ G.Adj a b := by
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  obtain ⟨xb,yb⟩ := mem_common.mp hb
  exact fun e => (mem_across.mp xy).1 (unique h e xa.symm xb.symm ya.symm yb.symm)

lemma tip_private (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G x y) : ¬ G.Adj y u := by
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  exact fun yu => independent h xy (mem_common.mpr ⟨xu,yu⟩) ha ua

lemma tips_card (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) : (tips G x y).card = 2 := by
  obtain ⟨p,q,pq,c⟩ := card_eq_two.mp (two h xy)
  have xp := (mem_common.mp (show p ∈ common G x y by simp only [c, mem_insert, true_or])).1
  have xq := (mem_common.mp (show q ∈ common G x y by rw [c]; simp)).1
  obtain ⟨s,xs,ps⟩ := triangle h xp
  obtain ⟨t,xt,qt⟩ := triangle h xq
  have st : s ≠ t := by
    rintro rfl
    exact pq (unique h xs xp ps.symm xq qt.symm)
  have txy : tips G x y = {s,t} := by
    ext u
    rw [mem_tips, c]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨xu,a, rfl|rfl,ua⟩
      · exact Or.inl (unique h xp xu ua.symm xs ps)
      · exact Or.inr (unique h xq xu ua.symm xt qt)
    · rintro (rfl | rfl)
      · exact ⟨xs,p,Or.inl rfl,ps.symm⟩
      · exact ⟨xt,q,Or.inr rfl,qt.symm⟩
  rw [txy, card_pair st]

end Conway99.Diagonal
