module

public import Gromov.EqualMetrics.OffsetData
public import Gromov.EqualMetrics.CenterWeights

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

def Sparse (B : Set (Set (A T))) :=
  ∀ K : Set (A T), IsCompact K → {U ∈ B | (U ∩ K).Nonempty}.Finite

def Separated (P : Set (A T)) :=
  ∀ K : Set (A T), IsCompact K → (P ∩ K).Finite

lemma boxes_local {K : Set (A T)} (hk : IsCompact K) :
    {C : Cube T | (C.carrier ∩ K).Nonempty}.Finite := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := fun x => x.ofLp)
    (PiLp.continuous_ofLp _ _).continuousOn
  let V := {u : Node T | ∀ i, u i ∈ Icc ⌊-B-1⌋ ⌊B⌋}
  have hv : V.Finite := Set.Finite.pi' fun _ => finite_Icc _ _
  refine ((hv.prod (finite_univ : (univ : Set (Finset T)).Finite)).image
      (fun p => Cube.mk p.1 p.2)).subset ?_
  rintro C ⟨x,hx,hx'⟩
  refine ⟨(C.low,C.axes),⟨?_,mem_univ _⟩,rfl⟩
  intro i
  have ha := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
    ((norm_le_pi_norm x.ofLp i).trans (hB x hx')))
  exact ⟨(Int.floor_mono (show -B-1 ≤ (C.low i:ℝ) by linarith [(hx i).2,C.size i])).trans_eq
    (Int.floor_intCast _),Int.le_floor.mpr ((hx i).1.trans ha.2)⟩

omit [DecidableEq T] in
lemma Sparse.near_open {B : Set (Set (A T))} (hB : Sparse B) (hc : ∀ U ∈ B, IsClosed U)
    (z : A T) : IsOpen {y | Compatible B y z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let V := {U ∈ B | (U ∩ Metric.closedBall x 1).Nonempty}
  have hf : V.Finite := hB _ (isCompact_closedBall _ _)
  have he : x ∈ {y | Compatible V y z} := fun U hU => hx U hU.1
  have ho := compatible_open hf (fun U h => hc U h.1) z
  filter_upwards [ho.mem_nhds he,Metric.closedBall_mem_nhds x zero_lt_one] with y hy hy'
  exact fun U hU h => hy U ⟨hU,y,h,hy'⟩ h

def Matches (B : Set (Set (A T))) (q : ℕ) (f : A T → A (Fin q)) : Prop :=
  ∀ {C : Cube T}, Usable q C → ∀ {y : A T}, y ∈ C.carrier →
    ∀ z z', Compatible B y z → Compatible B y z' →
      z ∈ C.carrier ∧ dist (f (warp z)) (f (warp z')) = dist (warp z) (warp z')

lemma sparse_pieces {f : Fin k → A T → A (Fin q)}
    (h : ∀ a C, Usable q C → Tiled (f a) (box C)) :
    ∃ B, Sparse B ∧ (∀ U ∈ B, IsClosed U) ∧ ∀ a, Matches B q (f a) := by
  classical
  have hu (C : Cube T) : ∃ V : Set (Set (A T)), V.Finite ∧
      (∀ U ∈ V, IsClosed U ∧ U ⊆ C.carrier) ∧
      (Usable q C → ∀ a, ∀ y ∈ C.carrier, ∃ U ∈ V, y ∈ U ∧
        ∀ x ∈ U, ∀ z ∈ U, dist (f a (warp x)) (f a (warp z)) = dist (warp x) (warp z)) := by
    by_cases hC : Usable q C
    swap
    · exact ⟨∅,finite_empty,by simp,fun he => (hC he).elim⟩
    choose L hs hp he using (fun a => h a C hC)
    let cut (B : Set (A T)) := C.carrier ∩ warp ⁻¹' B
    refine ⟨⋃ a, cut '' L a,finite_iUnion (fun _ => (hs _).image _),?_,?_⟩
    · intro U hU
      obtain ⟨a,V,hV,rfl⟩ := mem_iUnion.mp hU
      exact ⟨C.compact.isClosed.inter ((hp a _ hV).2.1.isClosed.preimage continuous_warp),
        inter_subset_left⟩
    · intro _ a y hy
      obtain ⟨V,hV,hv⟩ := he a _ (show warp y ∈ box C from mem_image_of_mem _ hy)
      exact ⟨cut V,mem_iUnion.mpr ⟨a,mem_image_of_mem _ hV⟩,⟨hy,hv⟩,
        fun _ h _ h' => (hp a V hV).2.2 _ h.2 _ h'.2⟩
  choose L hs hp he using hu
  refine ⟨⋃ C, L C,?_,?_,?_⟩
  · intro K hK
    refine ((boxes_local hK).biUnion fun C _ => hs C).subset ?_
    rintro U ⟨hU,y,hy,hy'⟩
    obtain ⟨C,hC⟩ := mem_iUnion.mp hU
    exact mem_biUnion (show C ∈ {C : Cube T | (C.carrier ∩ K).Nonempty} from
      ⟨y,(hp C U hC).2 hy,hy'⟩) hC
  · intro U hU
    obtain ⟨C,hC⟩ := mem_iUnion.mp hU
    exact (hp C U hC).1
  · intro a C hC y hy z z' hz hz'
    obtain ⟨U,hU,hy',hi⟩ := he C hC a y hy
    have hu := hz U (mem_iUnion.mpr ⟨C,hU⟩) hy'
    exact ⟨(hp C U hU).2 hu,hi _ hu _ (hz' U (mem_iUnion.mpr ⟨C,hU⟩) hy')⟩

end Fine

end Gromov.EqualMetrics.Folding
end
