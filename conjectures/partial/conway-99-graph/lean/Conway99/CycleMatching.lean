module

public import Conway99.CycleNorm

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

variable (c : r.matrix = Axis.cycleMatrix)

lemma no_mate_of_vec (d : r.arc i j) (hy : y ∈ r.fan j) (n : y ∉ r.cell i j)
    (e : r.vec i j y = 0) : r.mate y ∉ r.cell i j := by
  intro m
  rw [r.head_vec d hy n,ite_eq_left m] at e
  contradiction

lemma mate_differs (d : r.arc i j) (hy : y ∈ r.cell i j) : r.mate y ∉ r.cell i j := by
  intro m
  exact (r.mate_data (r.single_mem d hy)).2.2.2 ((r.labels d m).1.trans (r.labels d hy).1.symm)

lemma mate_inj {S : Finset V} (s : S ⊆ active G x) : Set.InjOn r.mate S := by
  intro y m z n e
  exact (r.mate_data (s m)).2.1.symm.trans ((congrArg r.mate e).trans (r.mate_data (s n)).2.1)

lemma fan_sub (i : Node) : r.fan i ⊆ active G x := filter_subset _ _

lemma outer_sub : r.outer ⊆ active G x :=
  (sdiff_subset).trans (r.fan_sub 0)

include c

lemma center_outer (hy : y ∈ r.center) : r.mate y ∈ r.outer := by
  have t := r.center_sub c hy
  obtain ⟨i,j,k,u,m⟩ := r.strand hy
  have a := r.to_zero c u.nz
  have b := r.to_zero c u.rot.nz
  have d := r.to_zero c u.rot.rot.nz
  refine mem_sdiff.mpr ⟨r.mate_fan t,?_⟩
  rw [r.center_eq u,mem_union,mem_union]
  have nj := disjoint_left.mp (r.disjoint_cells a b u.ne) m
  have nk := disjoint_left.mp (r.disjoint_cells a d u.rot.rot.ne.symm) m
  exact not_or.mpr ⟨not_or.mpr ⟨r.mate_differs a m,r.no_mate_of_vec b t nj (r.trip_next c u m)⟩,
    r.no_mate_of_vec d t nk (r.trip_prev c u.rot.rot m)⟩

lemma outer_center (hy : y ∈ r.outer) : r.mate y ∈ r.center := by
  have sub := (r.center_sub c).trans (r.fan_sub 0)
  have E : r.center.image r.mate = r.outer := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun _ m => r.center_outer c m) ?_
    rw [card_image_iff.mpr (r.mate_inj sub),r.center_size c,r.outer_size c]
  rw [← E] at hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rwa [(r.mate_data (sub hz)).2.1]

lemma outer_amp (hy : y ∈ r.outer) : r.amplitude y = 1 := by
  obtain ⟨i,j,k,u,m⟩ := r.strand (r.outer_center c hy)
  have a := r.to_zero c u.nz
  have b := r.to_zero c u.rot.nz
  have d := r.to_zero c u.rot.rot.nz
  obtain ⟨t,n⟩ := mem_sdiff.mp hy
  rw [r.center_eq u,mem_union,mem_union,not_or,not_or] at n
  rw [r.amp_eq u,r.head_vec a t n.1.1,r.head_vec b t n.1.2,r.head_vec d t n.2,
    ite_eq_left m,ite_eq_right (disjoint_left.mp (r.disjoint_cells a b u.ne) m),
    ite_eq_right (disjoint_left.mp (r.disjoint_cells a d u.rot.rot.ne.symm) m)]
  norm_num

omit c in
lemma outer_ne (u : Trip i j k) (hy : y ∈ r.outer) : r.tail y ≠ i := by
  obtain ⟨t,n⟩ := mem_sdiff.mp hy
  obtain ⟨m,e⟩ := r.in_fan.mp t
  intro hi
  have p := (r.label_spec m).2
  rw [hi,e] at p
  rw [r.center_eq u] at n
  exact n (mem_union_left _ (mem_union_left _ p))

lemma zero_hit (a : r.arc i j) (ni : i ≠ 0) (nj : j ≠ 0) (hy : y ∈ r.cell i j) :
    hit G (r.fan 0) y = 4 := by
  rw [r.outside_fan a.1 hy ni nj,r.zero_input c,r.matrix_one.mpr (r.to_zero c ni),
    r.matrix_one.mpr (r.to_zero c nj)]
  norm_num

lemma center_hit (u : Trip i j k) (hy : y ∈ r.fan j) :
    hit G r.center y = r.amplitude y + 2 - r.indicator i y - r.indicator k y := by
  obtain ⟨m,e⟩ := r.in_fan.mp hy
  have nz : r.tail y ≠ 0 := by
    intro q
    have d := (r.label_spec m).1
    rw [q,e] at d
    have b := r.matrix_oriented j 0
    rw [r.matrix_one.mpr d,r.matrix_one.mpr (r.to_zero c u.rot.nz)] at b
    omega
  have w (l : Node) (nl : l ≠ 0) :
      r.vec l 0 y = r.indicator l y + hit G (r.cell l 0) y - 1 := by
    have t : ¬r.uses 0 y := fun v =>
      (r.active_uses m).mp v |>.elim (Ne.symm nz) (fun w => u.rot.nz (e.symm.trans w.symm))
    have n : y ∉ r.cell l 0 := fun p => t ((r.cell_uses nl p).mpr (Or.inr rfl))
    rw [r.vec_eq nl (active_xy m),mark_zero _ n,show r.indicator 0 y = 0 from ite_eq_right t]
    ring
  have eq : hit G r.center y =
      hit G (r.cell i 0) y + hit G (r.cell j 0) y + hit G (r.cell k 0) y :=
    r.center_sum c u (edge G y)
  rw [eq,r.amp_eq u,w i u.nz,w j u.rot.nz,w k u.rot.rot.nz,
    show r.indicator j y = 1 from ite_eq_left (r.fan_uses hy)]
  ring

lemma strand_hits (u : Trip i j k) (hy : y ∈ r.cell i j) :
    hit G r.center y = 2 ∧ hit G r.outer y = 2 := by
  have d := r.trip_edge c u
  have H := r.center_hit c u (r.fan_of d hy)
  simp [indicator,r.cell_uses d.1 hy,u.rot.rot.ne,u.rot.ne.symm,r.trip_amp c u hy] at H
  have E : hit G r.outer y + hit G r.center y = hit G (r.fan 0) y :=
    sum_sdiff (r.center_sub c)
  rw [r.zero_hit c d u.nz u.rot.nz hy] at E
  constructor <;> omega

end Root

end Conway99.Cells
