module

public import Gromov.EqualMetrics.SquareGrid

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

structure RegularBox (C : Cube T) (l : ℝ) : Prop where
  up : upright C
  pos : 0 < l
  small : l ≤ 1
  lower : ∀ i, l ≤ 10 * width (C.low i)
  upper : ∀ i, width (C.low i) ≤ l

variable {l : ℝ}

lemma warp_line (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) {t : ℝ}
    (ht : lineMap x y t ∈ C.carrier) :
    warp (lineMap x y t) = lineMap (warp x) (warp y) t := by
  ext i
  rw [warp_coord ht]
  simp only [lineMap_apply,vsub_eq_sub,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul,warp_coord hx,warp_coord hy]
  ring

omit [Fintype T] in
lemma warp_gap (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) (i : T) :
    warp x i - warp y i = (x i - y i) * width (C.low i) := by
  rw [warp_coord hx,warp_coord hy]
  ring

omit [DecidableEq T] in
lemma dist_scale (hl : 0 < l) (hv : ∀ i, |x i - y i| ≤ l) :
    dist x y ≤ l * diameter T := by
  have he : dist (l⁻¹ • x) (l⁻¹ • y) ≤ diameter T := by
    refine dist_bound (fun i => ?_)
    rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hl)]
    exact (mul_le_mul_of_nonneg_left (hv i) (inv_pos.mpr hl).le).trans_eq (inv_mul_cancel₀ hl.ne')
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl] at he
  exact he

omit [Fintype T] in
lemma box_delta (hC : RegularBox C l) (hx : x ∈ box C) (hy : y ∈ box C) (i : T) :
    |x i - y i| ≤ l := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rw [warp_gap hx hy, abs_mul, abs_of_pos (width_pos (zero_le_one.trans (hC.up i)))]
  exact (mul_le_of_le_one_left (width_pos (zero_le_one.trans (hC.up i))).le
    (Cube.delta hx hy i)).trans (hC.upper i)

lemma box_bound (hC : RegularBox C l) (hx : x ∈ box C) (hy : y ∈ box C) :
    dist x y ≤ l * diameter T :=
  dist_scale hC.pos (box_delta hC hx hy)

lemma box_exit (hC : upright C) (ha : point a ∈ C.carrier) :
    Exit (box C) (node a) (openStar a) := by
  rintro _ ⟨x,hx,rfl⟩ hn
  obtain ⟨t,ht,hu,hv⟩ := Cube.exit ha x hx (fun he => hn (congrArg warp he))
  refine ⟨t,ht,⟨_,hu,warp_line ha hx hu⟩,?_⟩
  rw [node,← warp_line ha hx hu, openStar,mem_preimage,read_warp hC hu]
  exact hv

lemma box_neighbor (hC : RegularBox C l) (ha : point a ∈ C.carrier)
    (hx : x ∈ box C) (hout : x ∉ openStar a) :
    ∃ c : Node T, point c ∈ C.carrier ∧
      l ^ 2 ≤ 100 * (dist (node a) x ^ 2 - dist (node c) x ^ 2) := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [openStar,mem_preimage,read_warp hC.up hu] at hout
  change ¬∀ i, |u i - (a i : ℝ)| < 1 at hout
  obtain ⟨i,hi⟩ := not_forall.mp hout
  have he : |u i - (a i : ℝ)| = 1 := le_antisymm (Cube.delta hu ha i) (not_lt.mp hi)
  obtain ⟨w,hw⟩ := opposite he
  let c := Function.update a i w
  have hc : point c ∈ C.carrier := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [point_coord,show c i = w from Function.update_self _ _ _,← hw]
      exact hu i
    · rw [point_coord,show c j = a j from Function.update_of_ne hj _ _]
      exact ha j
  refine ⟨c,hc,?_⟩
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · have hh := width_pos (zero_le_one.trans (hC.up i))
    rw [dist_comm,dist_comm (node c i),Real.dist_eq,Real.dist_eq,node,node,
      warp_gap hu ha,warp_gap hu hc,point_coord,point_coord,
      show c i = w from Function.update_self _ _ _,← hw,sub_self,zero_mul,abs_zero,
      abs_mul,abs_of_pos hh,he]
    nlinarith [hC.pos,hC.lower i]
  · intro j _ hj
    rw [node_coord,node_coord,show c j = a j from Function.update_of_ne hj _ _,sub_self]
  · simp

end Fine

end Gromov.EqualMetrics.Folding
end
