module

public import Conway99.ExceptionalSquares
public import Conway99.AxisBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

def Good (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ∀ y ∈ across G x, 0 < directions G x y

def Covered (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ x, ∀ y ∈ across G x, 0 < directions G x y

structure Root (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (full : Bool := true) where
  h : G.IsSRGWith 99 14 1 2
  cover : full = true → Good G x
  pt : Node → Bool → V
  touch : ∀ i s, G.Adj x (pt i s)
  flip : ∀ i s, G.Adj (pt i s) (pt i (!s))
  inj : ∀ {i j s t}, pt i s = pt j t → i = j ∧ s = t
  onto : ∀ a, G.Adj x a → ∃ i s, pt i s = a

def axisAt (G : SimpleGraph V) [DecidableRel G.Adj] (x a : V) :=
  insert a (common G x a)

def pencil (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x).image (axisAt G x)

lemma axis_eq (h : G.IsSRGWith 99 14 1 2) (xa : G.Adj x a) (xb : G.Adj x b)
    (ab : G.Adj a b) : axisAt G x a = {a,b} := by
  have E : common G x a = {b} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_common.mpr ⟨xb,ab⟩))
      (by rw [one h xa]; simp)).symm
  rw [axisAt,E]

lemma axis_mem (h : G.IsSRGWith 99 14 1 2) {L : Finset V} (l : L ∈ pencil G x) :
    ∃ a b, L = {a,b} ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp l
  have xa := (G.mem_neighborFinset x a).mp ha
  obtain ⟨b,xb,ab⟩ := triangle h xa
  exact ⟨a,b,axis_eq h xa xb ab,xa,xb,ab⟩

lemma through (h : G.IsSRGWith 99 14 1 2) {L : Finset V} (l : L ∈ pencil G x)
    (ha : a ∈ L) : G.Adj x a ∧ L = axisAt G x a := by
  obtain ⟨u,v,rfl,xu,xv,uv⟩ := axis_mem h l
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨xu,(axis_eq h xu xv uv).symm⟩
  · exact ⟨xv,by rw [axis_eq h xv xu uv.symm,pair_comm]⟩

lemma pencil_size (h : G.IsSRGWith 99 14 1 2) (x : V) : (pencil G x).card = 7 := by
  have E : (pencil G x).biUnion id = G.neighborFinset x := by
    ext a
    rw [mem_biUnion, SimpleGraph.mem_neighborFinset]
    exact ⟨by rintro ⟨L,hl,ha⟩; exact (through h hl ha).1,fun xa =>
      ⟨axisAt G x a,mem_image.mpr ⟨a, (G.mem_neighborFinset _ _).mpr xa,rfl⟩,mem_insert_self _ _⟩⟩
  have D : Set.PairwiseDisjoint (pencil G x : Set (Finset V)) id := by
    intro L hL M hM ne
    exact disjoint_left.mpr fun _ l m => ne ((through h hL l).2.trans (through h hM m).2.symm)
  have size (L) (hl : L ∈ pencil G x) : (id L).card = 2 := by
    obtain ⟨a,b,rfl,_,_,ab⟩ := axis_mem h hl
    exact card_pair ab.ne
  have m := card_biUnion D
  rw [E, SimpleGraph.card_neighborFinset_eq_degree,h.regular x,sum_congr rfl size,
    sum_const, smul_eq_mul] at m
  omega

theorem chart_exists (h : G.IsSRGWith 99 14 1 2) (x : V) {full : Bool}
    (cv : full = true → Good G x) : Nonempty (Root G x full) := by
  let L : Node ≃ ↥(pencil G x) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,pencil_size h])).symm
  have K (i : Node) : ∃ f : Bool → V, (∀ s, G.Adj x (f s)) ∧
      (∀ s, G.Adj (f s) (f (!s))) ∧ (∀ a, a ∈ (L i).val ↔ ∃ s, f s = a) := by
    obtain ⟨u,v,d,xu,xv,uv⟩ := axis_mem h (L i).property
    refine ⟨fun s => if s then v else u, by rintro (_|_) <;> assumption,
      by rintro (_|_); exact uv; exact uv.symm, ?_⟩
    intro a
    simp [d,eq_comm]
  choose f F using K
  refine ⟨⟨h,cv,f,fun i => (F i).1,fun i => (F i).2.1,?_,?_⟩⟩
  · intro i j s t e
    have u := through h (L i).property (((F i).2.2 _).mpr ⟨s,rfl⟩)
    have v := through h (L j).property (((F j).2.2 _).mpr ⟨t,rfl⟩)
    have ij := L.injective (Subtype.ext (u.2.trans (by rw [e,v.2])))
    subst j
    refine ⟨rfl,?_⟩
    by_contra ne
    have ts : t = !s := by cases s <;> cases t <;> simp_all only [not_true_eq_false, Bool.not_false, Bool.not_true]
    exact ((F i).2.1 s).ne (ts ▸ e)
  · intro a xa
    let l : ↥(pencil G x) :=
      ⟨axisAt G x a,mem_image.mpr ⟨a,(G.mem_neighborFinset _ _).mpr xa,rfl⟩⟩
    exact ⟨L.symm l, ((F _).2.2 a).mp (by rw [L.apply_symm_apply]; exact mem_insert_self _ _)⟩

lemma root_exists (h : G.IsSRGWith 99 14 1 2) (cv : Covered G) (x : V) :
    Nonempty (Root G x) := chart_exists h x (fun _ => cv x)

lemma any_chart (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Nonempty (Root G x false) := chart_exists h x (by simp)

end Conway99.Cells
