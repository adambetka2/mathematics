module

public import Gromov.EqualMetrics.GridBoxes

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

def dent (x : A T) : A T :=
  WithLp.toLp 2 fun i => tent (x i) * width ⌊x i⌋

def localDent (C : Cube T) (x : A T) : A T :=
  WithLp.toLp 2 fun i => sliceValue C x i * width (C.low i)

omit [Fintype T] in
lemma localDent_eq (hx : x ∈ C.carrier) : localDent C x = dent x := by
  ext i
  change sliceValue C x i * _ = tent (x i) * _
  rw [slice_tent hx]
  rcases ((hx i).2.trans (C.size i)).eq_or_lt with h|h
  · have he : x i = ((C.low i + 1 : ℤ) : ℝ) := by simpa using h
    rw [he,tent_cast,zero_mul,zero_mul]
  · rw [Int.floor_eq_iff.mpr ⟨(hx i).1,h⟩]

omit [Fintype T] [DecidableEq T] in
lemma continuous_dent (C : Cube T) : Continuous (localDent C) := by
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi fun i => (continuous_slice C i).mul continuous_const

def unitFace (C : Cube T) : Cube T := ⟨0,C.axes⟩

omit [Fintype T] in
lemma dent_mem (hC : upright C) (hx : x ∈ C.carrier) : dent x ∈ (unitFace C).carrier := by
  rw [← localDent_eq hx]
  intro i
  have ha := width_pos (zero_le_one.trans (hC i))
  have hb := width_le (zero_le_one.trans (hC i))
  simp only [localDent,WithLp.ofLp_toLp,slice_tent hx,unitFace,Cube.high,Pi.zero_apply,
    Int.cast_zero,zero_add]
  refine ⟨mul_nonneg (tent_nonneg _) ha.le,?_⟩
  change tent (x i) * width (C.low i) ≤ ((if i ∈ C.axes then 1 else 0 : ℤ) : ℝ)
  by_cases hi : i ∈ C.axes
  · simp only [ite_eq_left hi,Int.cast_one]
    exact (mul_le_of_le_one_left ha.le (show tent (x i) ≤ 1 from
      (min_le_left _ _).trans (Int.fract_lt_one _).le)).trans hb
  · rw [Cube.fixed hx hi,tent_cast,zero_mul,ite_eq_right hi,Int.cast_zero]

lemma dent_dist {p : Orderings T × (T → Bool)} (hx : x ∈ tile C p) (hy : y ∈ tile C p) :
    dist (dent x) (dent y) = dist (warp x) (warp y) := by
  rw [← localDent_eq hx.1,← localDent_eq hy.1]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := tile_dist hx hy i
  simp only [Real.dist_eq] at h
  simp only [Real.dist_eq,localDent,WithLp.ofLp_toLp,← sub_mul,slice_tent hx.1,slice_tent hy.1,
    warp_gap hx.1 hy.1,abs_mul,h]

def initial (hq : q ≤ Fintype.card T) : A T → A (Fin q) := seed hq ∘ dent ∘ read

lemma initial_node (hq : q ≤ Fintype.card T) (hC : upright C) (ha : point a ∈ C.carrier) :
    initial hq (node a) = 0 := by
  have he : dent (point a) = point (0 : Node T) := by
    ext i
    simp [dent,tent_cast]
  rw [initial,Function.comp_apply,Function.comp_apply,node,read_warp hC ha,he,seed_vertex]

lemma initial_tiles (hq : q ≤ Fintype.card T) (hC : upright C) (hc : C.axes.card ≤ q) :
    Tiled (initial hq) (box C) := by
  obtain ⟨S,hS,hp,he⟩ := seed_tiled hq (C := unitFace C) hc
  let L (p : Orderings T × (T → Bool)) (s : Set (A T)) :=
    warp '' (tile C p ∩ localDent C ⁻¹' s)
  refine ⟨⋃ p, L p '' S,finite_iUnion (fun _ => hS.image _),?_,?_⟩
  · intro s hs
    obtain ⟨p,V,hV,rfl⟩ := mem_iUnion.mp hs
    refine ⟨image_mono (fun _ h => h.1.1),
      ((tile_compact C p).inter_right ((hp V hV).2.1.isClosed.preimage
        (continuous_dent C))).image continuous_warp,?_⟩
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ _ ⟨y,⟨hy,hy'⟩,rfl⟩
    simp only [mem_preimage,localDent_eq hx.1,localDent_eq hy.1] at hx' hy'
    rw [initial,Function.comp_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      read_warp hC hx.1,read_warp hC hy.1,(hp V hV).2.2 _ hx' _ hy',dent_dist hx hy]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hV,hx'⟩ := he _ (dent_mem hC hx)
    obtain ⟨p,hp'⟩ := tile_cover hx
    refine ⟨_,mem_iUnion.mpr ⟨p,mem_image_of_mem _ hV⟩,x,⟨hp',?_⟩,rfl⟩
    rw [mem_preimage,localDent_eq hx]
    exact hx'

end Fine

end Gromov.EqualMetrics.Folding
end
