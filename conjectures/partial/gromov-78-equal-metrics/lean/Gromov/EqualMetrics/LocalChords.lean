module

public import Gromov.EqualMetrics.LocalPieces

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


namespace Fine

variable {B : Set (Set (A T))}

def Good (B : Set (Set (A T))) (y u v : A T) :=
  Compatible B y u ∧ Compatible B y v ∧ dist u y < 1 / 4

omit [DecidableEq T] in
lemma good_open (hB : Sparse B) (hc : ∀ U ∈ B, IsClosed U) (u v : A T) :
    IsOpen {y | Good B y u v} :=
  (hB.near_open hc u).inter ((hB.near_open hc v).inter
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const))

lemma box_chords (hB : Sparse B) (C : Cube T) :
    ∃ D : Set (A T × A T), D.Finite ∧ (∀ p ∈ D, p.1 ∈ C.carrier) ∧
      ∀ y ∈ C.carrier, ∃ E ⊆ D, (∀ p ∈ E, Good B y p.1 p.2) ∧
        ∃ p ∈ E, y - p.1 ∈ Submodule.span ℝ (chord '' E) := by
  let V := {U ∈ B | (U ∩ C.carrier).Nonempty}
  have hv : V.Finite := hB _ C.compact
  let U := fun z : A T => Metric.ball z (1/8)
  obtain ⟨s,hs⟩ := C.compact.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    fun y _ => mem_iUnion.mpr ⟨y,Metric.mem_ball_self (by norm_num)⟩
  choose D hd hl hr using fun (z : A T) (L : Set (Set (A T))) =>
    finite_chords (C.carrier ∩ (U z ∩ ⋂₀ L))
  refine ⟨⋃ z ∈ (s : Set (A T)), ⋃ L ∈ 𝒫 V, D z L,
    s.finite_toSet.biUnion fun z _ => hv.powerset.biUnion fun L _ => hd z L,?_,?_⟩
  · intro p hp
    obtain ⟨z,_,L,hL,hp⟩ := by simpa only [mem_iUnion,exists_prop] using hp
    exact (hl z L hp).1.1
  · intro y hy
    obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hs hy)
    let L := {U ∈ B | y ∈ U}
    have hL : L ∈ 𝒫 V := fun U h => ⟨h.1,y,h.2,hy⟩
    refine ⟨D z L,fun p hp => mem_biUnion (show z ∈ (s : Set (A T)) from hz)
      (mem_biUnion hL hp),?_,hr z L y ⟨hy,hy',mem_sInter.mpr fun _ h => h.2⟩⟩
    intro p hp
    have hu := hl z L hp
    refine ⟨fun U hU h => mem_sInter.mp hu.1.2.2 U ⟨hU,h⟩,
      fun U hU h => mem_sInter.mp hu.2.2.2 U ⟨hU,h⟩,?_⟩
    have h₁ : dist p.1 z < 1 / 8 := hu.1.2.1
    have h₂ : dist y z < 1 / 8 := hy'
    linarith [dist_triangle_right p.1 y z]

structure Samples (T J : Type) [Fintype T] (B : Set (Set (A T))) where
  u : J → A T
  v : J → A T
  sparse : ∀ K : Set (A T), IsCompact K → {i | u i ∈ K}.Finite
  covers : ∀ y, ∃ i, Good B y (u i) (v i)
  full : ∀ y (S : Finset J), (∀ i, Good B y (u i) (v i) → i ∈ S) →
    Reaches (fun i : S => u i) (fun i : S => v i) (fun i => Good B y (u i) (v i)) y


omit [DecidableEq T] in
lemma samples_exist (hB : Sparse B) : ∃ J : Type, Countable J ∧ Nonempty (Samples T J B) := by
  classical
  have : Countable (Cube T) := (show Function.Injective
    (fun C : Cube T => (C.low,C.axes)) by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h).countable
  choose D hd hc hr using box_chords hB
  let P := ⋃ C, D C
  have hp : P.Countable := countable_iUnion fun C => (hd C).countable
  have aux (y : A T) : ∃ E ⊆ P, (∀ p ∈ E, Good B y p.1 p.2) ∧
      ∃ p ∈ E, y - p.1 ∈ Submodule.span ℝ (chord '' E) := by
    obtain ⟨E,hE,h⟩ := hr _ y (on_face y)
    exact ⟨E,hE.trans (subset_iUnion D _),h⟩
  refine ⟨P,hp.to_subtype,⟨⟨fun p => p.val.1,fun p => p.val.2,?_,?_,?_⟩⟩⟩
  · intro K hK
    let V := {C : Cube T | (C.carrier ∩ K).Nonempty}
    have hf : (⋃ C ∈ V, D C).Finite := (boxes_local hK).biUnion fun C _ => hd C
    refine (hf.preimage (f := fun i : P => i.val) (fun _ _ _ _ => Subtype.ext)).subset ?_
    intro p hp
    obtain ⟨C,hC⟩ := mem_iUnion.mp p.property
    exact mem_biUnion (show C ∈ V from ⟨_,hc C _ hC,hp⟩) hC
  · intro y
    obtain ⟨E,hE,he,p,hp,_⟩ := aux y
    exact ⟨⟨p,hE hp⟩,he p hp⟩
  · intro y S hS
    obtain ⟨E,hE,he,p,hp,h⟩ := aux y
    have mem (p) (hp : p ∈ E) : (⟨p,hE hp⟩ : P) ∈ S := hS _ (he p hp)
    let I := {i : S | i.val.val ∈ E}
    refine ⟨⟨⟨p,hE hp⟩,mem p hp⟩,I,fun i hi => he _ hi,Submodule.span_mono ?_ h⟩
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨⟨p,hE hp⟩,mem p hp⟩,hp,rfl⟩

end Fine

end Gromov.EqualMetrics.Folding
end
