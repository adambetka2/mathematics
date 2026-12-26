module

public import Conway99.Diagonal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma hit_eq (S : Finset V) (x : V) : hit G S x = ((S ∩ G.neighborFinset x).card : ℤ) := by
  simp only [hit, edge, sum_boole]
  congr 2
  ext
  simp

lemma hit_le (S : Finset V) (x : V) : hit G S x ≤ S.card := by
  rw [hit_eq]
  exact_mod_cast card_le_card inter_subset_left

omit [Fintype V] [DecidableEq V] in
lemma hit_zero (e : ∀ a ∈ S, ¬ G.Adj x a) : hit G S x = 0 := by
  apply sum_eq_zero
  intro i hi
  simp [edge, e i hi]

lemma hit_pos : 0 < hit G S x ↔ ∃ a ∈ S, G.Adj x a := by
  rw [hit_eq]
  simp [card_pos, Finset.Nonempty]

lemma mass_pos : 0 < mass G S T ↔ ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
  simp_rw [← hit_pos]
  constructor
  · intro l
    by_contra! h
    have := sum_nonpos h
    exact (not_lt.mpr this) l
  · exact sum_pos' (fun a _ => hit_nonneg _ _)

lemma mass_le (s : S ⊆ G.neighborFinset x) (t : T ⊆ G.neighborFinset x)
    (h : G.IsSRGWith 99 14 1 2) : mass G S T ≤ S.card := by
  have K : ∀ a ∈ S, hit G T a ≤ 1 := by
    intro a ha
    rw [hit_eq]
    have sub : T ∩ G.neighborFinset a ⊆ common G x a := inter_subset_inter t Subset.rfl
    have := (card_le_card sub).trans (one h ((G.mem_neighborFinset x a).mp (s ha))).le
    omega
  simpa only [mass, sum_const, nsmul_eq_mul, mul_one] using sum_le_sum K

lemma mass_mono (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V}
    (a : S ⊆ P) (b : T ⊆ Q) : mass G S T ≤ mass G P Q := by
  refine le_trans (sum_le_sum (g := fun x => hit G Q x) ?_)
    (sum_le_sum_of_subset_of_nonneg a fun i _ _ => hit_nonneg _ _)
  intro x _
  rw [hit_eq, hit_eq]
  exact_mod_cast card_le_card (inter_subset_inter b Subset.rfl)

lemma hits_matching (h : G.IsSRGWith 99 14 1 2) (s : S ⊆ G.neighborFinset x) (e : G.Adj x a) :
    hit G S a ≤ 1 := by
  rw [hit_eq]
  have sub : S ∩ G.neighborFinset a ⊆ common G x a := inter_subset_inter s Subset.rfl
  have := (card_le_card sub).trans (one h e).le
  omega

lemma tips_sub (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    tips G x y ⊆ G.neighborFinset x := filter_subset _ _

lemma common_sub (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    common G x y ⊆ G.neighborFinset x := inter_subset_left

lemma common_tips (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    Disjoint (common G x y) (tips G x y) :=
  disjoint_left.mpr fun _ hc ht => tip_private h xy ht (mem_common.mp hc).2

lemma tips_disjoint (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    Disjoint (tips G x y) (tips G y x) :=
  disjoint_left.mpr fun _ ht hu => tip_private h xy ht (mem_tips.mp hu).1

lemma far_disjoint (fz : z ∈ far G x y) : Disjoint (common G x y) (common G x z) :=
  disjoint_left.mpr fun u hu hv => (mem_far.mp fz).2.2 u hu (mem_common.mp hv).2

lemma tip_hit (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x a) :
    hit G (common G x y) a = mark (tips G x y) a := by
  have q : 0 < hit G (common G x y) a ↔ a ∈ tips G x y := by
    simp only [hit_pos, mem_tips, e, true_and]
  have l := hits_matching h (common_sub G x y) e
  have n := hit_nonneg (G := G) (common G x y) a
  unfold mark
  split <;> simp_all only [← q] <;> omega

lemma tips_at_common (h : G.IsSRGWith 99 14 1 2) (ha : a ∈ common G x y) :
    hit G (tips G x y) a = 1 := by
  obtain ⟨p,xp,ap⟩ := triangle h (mem_common.mp ha).1
  have l := hits_matching h (tips_sub G x y) (mem_common.mp ha).1
  have k := (hit_pos (G := G) (S := tips G x y)).mpr ⟨p, mem_tips.mpr ⟨xp,a,ha,ap.symm⟩, ap⟩
  omega

lemma cross_mass (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    mass G (common G x y) (tips G x y) = 2 := by
  unfold mass
  rw [sum_congr rfl fun a ha => tips_at_common h ha, sum_const, two h xy]
  simp

lemma tip_mass (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    mass G (tips G x y) (tips G x y) = 0 := by
  refine sum_eq_zero fun u hu => hit_zero fun v hv uv => ?_
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  have va := unique h xu (mem_tips.mp hv).1 uv (mem_common.mp ha).1 ua
  exact tip_private h xy hv (va.symm ▸ (mem_common.mp ha).2)

lemma adjacent_mass (h : G.IsSRGWith 99 14 1 2) (s : S ⊆ G.neighborFinset x) :
    mass G S (G.neighborFinset x) = S.card := by
  have k (a : V) (ha : a ∈ S) : hit G (G.neighborFinset x) a = 1 := by
    have e := (G.mem_neighborFinset x a).mp (s ha)
    rw [hit_nbr h, ite_eq_right e.ne.symm]
    simp [edge, e.symm]
  simp only [mass, sum_congr rfl k, sum_const, nsmul_eq_mul, mul_one]

lemma tips_other (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    mass G (tips G x y) (G.neighborFinset y) = 4 := by
  have k (a : V) (ha : a ∈ tips G x y) : hit G (G.neighborFinset y) a = 2 := by
    have ne : a ≠ y := fun e => (mem_across.mp xy).2 (e ▸ (mem_tips.mp ha).1)
    have na : ¬ G.Adj a y := fun e => tip_private h xy ha e.symm
    rw [hit_nbr h, ite_eq_right ne]
    simp [edge, na]
  simp only [mass, sum_congr rfl k, sum_const, nsmul_eq_mul, tips_card h xy]
  norm_num

lemma turn_mass (h : G.IsSRGWith 99 14 1 2) (x y z : V) :
    turn G x y z = mass G (common G x z) (common G x y) := by
  unfold mass turn
  rw [sum_congr rfl fun u hu => tip_hit h (y := y) (mem_common.mp hu).1]
  rw [hit_eq]
  simp only [mark, sum_boole]
  congr 2
  ext u
  simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset, mem_common, mem_tips]
  tauto

lemma turn_symm (h : G.IsSRGWith 99 14 1 2) (x y z : V) :
    turn G x y z = turn G x z y := by
  rw [turn_mass h, turn_mass h, mass_symm]

lemma middle_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    middle G x y z = middle G y x z := mass_symm _ _

lemma direction_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    directions G x y = directions G y x := mass_symm _ _

lemma turn_bounds (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (z : V) :
    0 ≤ turn G x y z ∧ turn G x y z ≤ 2 := by
  exact ⟨hit_nonneg _ _, by unfold turn; simpa [tips_card h xy] using hit_le (G := G) (tips G x y) z⟩

end Conway99.Diagonal
