module

public import Conway99.Unmarked

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma middle_le_turn (h : G.IsSRGWith 99 14 1 2) (x y z : V) :
    middle G x y z ≤ turn G x y z := by
  rw [turn, hit_eq]
  exact mass_le inter_subset_right inter_subset_right h

lemma middle_le_last (h : G.IsSRGWith 99 14 1 2) (x y z : V) :
    middle G x y z ≤ turn G z x y := by
  rw [turn_symm h, turn_mass h, common_symm G z x, common_symm G z y]
  exact mass_mono G (inter_subset_inter (tips_sub G x y) Subset.rfl)
    (inter_subset_inter (tips_sub G y x) Subset.rfl)

lemma middle_bounds (h : G.IsSRGWith 99 14 1 2) (x y z : V) :
    0 ≤ middle G x y z ∧ middle G x y z ≤ turn G x y z ∧
    middle G x y z ≤ turn G y x z ∧ middle G x y z ≤ turn G z x y :=
  ⟨mass_nonneg _ _, middle_le_turn h _ _ _, by rw [middle_symm]; exact middle_le_turn h _ _ _,
    middle_le_last h _ _ _⟩

lemma one_turn (e : turn G x y z = 1) (hu : u ∈ tips G x y) (zu : G.Adj z u)
    (hv : v ∈ tips G x y) (zv : G.Adj z v) : u = v := by
  rw [turn, hit_eq] at e
  have b : (tips G x y ∩ G.neighborFinset z).card ≤ 1 := by omega
  exact card_le_one.mp b _ (mem_inter.mpr ⟨hu, (G.mem_neighborFinset _ _).mpr zu⟩) _
    (mem_inter.mpr ⟨hv,(G.mem_neighborFinset _ _).mpr zv⟩)

lemma incompatible (h : G.IsSRGWith 99 14 1 2) (xz : z ∈ across G x)
    (ex : turn G x z y = 1) (ez : turn G z x y = 1)
    (mx : 0 < middle G x y z) (my : 0 < middle G x z y) : False := by
  obtain ⟨p,hp,q,hq,pq⟩ := mass_pos.mp mx
  obtain ⟨s,hs,t,ht,st⟩ := mass_pos.mp my
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hp hq hs ht
  obtain ⟨xp,a,ha,pa⟩ := mem_tips.mp hp.1
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  have atip : a ∈ tips G x z :=
    mem_tips.mpr ⟨xa,p,mem_common.mpr ⟨xp,hp.2⟩,pa.symm⟩
  have qtip : q ∈ tips G z x :=
    mem_tips.mpr ⟨hq.2,p,mem_common.mpr ⟨hp.2,xp⟩,pq.symm⟩
  have as' := one_turn ex atip ya hs.1 hs.2
  have qt := one_turn ez qtip (mem_tips.mp hq.1).1 ht.1 ht.2
  subst s t
  exact (mem_across.mp xz).2 (unique h pq pa st.symm hp.2.symm hq.2.symm ▸ xa)

lemma one_middle (h : G.IsSRGWith 99 14 1 2) (fz : z ∈ far G x y)
    (a : turn G x y z = 1) (b : turn G y x z = 1) (c : turn G z x y = 1) :
    middle G y z x + middle G x z y + middle G x y z ≤ 1 := by
  obtain ⟨xz,yz,_⟩ := mem_far.mp fz
  have H := middle_bounds h x y z
  have I := middle_bounds h x z y
  have J := middle_bounds h y z x
  have a' := (turn_symm h x z y).trans a
  have b' := (turn_symm h y z x).trans b
  have c' := (turn_symm h z y x).trans c
  have n₁ := incompatible h xz a' c
  have n₂ := incompatible h yz b' c'
  rw [middle_symm G y x] at n₂
  have n₄ := incompatible h (reverse xz) c a'
  rw [middle_symm G z y, middle_symm G z x] at n₄
  have e₁ : middle G x y z ≤ 0 ∨ middle G x z y ≤ 0 := by
    by_contra! p
    exact n₁ p.1 p.2
  have e₂ : middle G x y z ≤ 0 ∨ middle G y z x ≤ 0 := by
    by_contra! p
    exact n₂ p.1 p.2
  have e₃ : middle G y z x ≤ 0 ∨ middle G x z y ≤ 0 := by
    by_contra! p
    exact n₄ p.1 p.2
  omega

lemma penalty_bound (a b c u v w : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) (hc : 0 ≤ c ∧ c ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ b ∧ u ≤ c ∧ u ≤ a)
    (hv : 0 ≤ v ∧ v ≤ a ∧ v ≤ c ∧ v ≤ b)
    (hw : 0 ≤ w ∧ w ≤ a ∧ w ≤ b ∧ w ≤ c)
    (h₁ : a = 1 → b = 1 → c = 1 → u + v + w ≤ 1) :
    4 * closed a b c ≤ penalty a b c u v w ∧
    (w = 0 → 1 - a - b + a*b + double a + double b -
      (if a = 0 ∧ b = 0 then c else 0) ≤ penalty a b c u v w) := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  obtain ⟨_,_⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [penalty, double, closed] at h₁ ⊢ <;> omega

def cost (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  penalty (turn G x y z) (turn G y x z) (turn G z x y)
    (middle G y z x) (middle G x z y) (middle G x y z)

lemma cost_bound (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (fz : z ∈ far G x y) :
    4 * closed (turn G x y z) (turn G y x z) (turn G z x y) ≤ cost G x y z ∧
    (middle G x y z = 0 →
      1 - turn G x y z - turn G y x z + turn G x y z * turn G y x z +
        double (turn G x y z) + double (turn G y x z) - unmarked G x y z ≤ cost G x y z) := by
  have hu := middle_bounds h y z x
  have hv := middle_bounds h x z y
  rw [turn_symm h y z x, turn_symm h z y x] at hu
  rw [turn_symm h x z y] at hv
  exact penalty_bound _ _ _ _ _ _ (turn_bounds h xy z) (turn_bounds h (reverse xy) z)
    (turn_bounds h (reverse (mem_far.mp fz).1) y) hu hv (middle_bounds h x y z)
    (one_middle h fz)

lemma full_turn (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) : turn G x y z = 2 ↔ common G x z = tips G x y := by
  rw [turn, hit_eq]
  have sub : tips G x y ∩ G.neighborFinset z ⊆ common G x z :=
    inter_subset_inter (tips_sub G x y) Subset.rfl
  constructor
  · intro l
    have e₁ := eq_of_subset_of_card_le sub (by rw [two h xz]; omega)
    have e₂ := eq_of_subset_of_card_le (show tips G x y ∩ G.neighborFinset z ⊆ tips G x y
      from inter_subset_left) (by rw [tips_card h xy]; omega)
    exact e₁.symm.trans e₂
  · intro e
    have a : tips G x y ⊆ G.neighborFinset z := e ▸ inter_subset_right
    rw [inter_eq_left.mpr a, tips_card h xy]
    rfl

lemma last_turn (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (fz : z ∈ far G x y)
    (lx : turn G x y z = 2) (ly : turn G y x z = 2) : turn G z x y = directions G x y := by
  have e := (full_turn h xy (mem_far.mp fz).1).mp lx
  have f := (full_turn h (reverse xy) (mem_far.mp fz).2.1).mp ly
  rw [turn_mass h, common_symm G z x, common_symm G z y, e, f, mass_symm]
  rfl

end Conway99.Diagonal
