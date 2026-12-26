module

public import Conway99.CycleContacts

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

noncomputable def center := r.cell 1 0 ∪ r.cell 3 0 ∪ r.cell 2 0

noncomputable def outer := r.fan 0 \ r.center

noncomputable def amplitude (y : V) := r.vec 1 0 y + r.vec 3 0 y + r.vec 2 0 y

lemma center_eq (u : Trip i j k) : r.center = r.cell i 0 ∪ r.cell j 0 ∪ r.cell k 0 := by
  ext
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [center,mem_union] <;> tauto

lemma amp_eq (u : Trip i j k) (y : V) :
    r.amplitude y = r.vec i 0 y + r.vec j 0 y + r.vec k 0 y := by
  unfold amplitude
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring

lemma order123 : Trip 1 3 2 := Or.inl ⟨rfl,rfl,rfl⟩

lemma strand (hy : y ∈ r.center) : ∃ i j k, Trip i j k ∧ y ∈ r.cell i 0 := by
  rw [center,mem_union,mem_union] at hy
  rcases hy with (h|h)|h
  · exact ⟨1,3,2,order123,h⟩
  · exact ⟨3,2,1,order123.rot,h⟩
  · exact ⟨2,1,3,order123.rot.rot,h⟩

lemma disjoint_cells (a : r.arc i 0) (b : r.arc j 0) (n : i ≠ j) :
    Disjoint (r.cell i 0) (r.cell j 0) := by
  refine disjoint_left.mpr fun y u v => n ?_
  exact (r.labels a u).1.symm.trans (r.labels b v).1

include c

lemma center_sum (u : Trip i j k) (f : V → ℤ) :
    ∑ y ∈ r.center, f y = (∑ y ∈ r.cell i 0, f y) + (∑ y ∈ r.cell j 0, f y) +
      (∑ y ∈ r.cell k 0, f y) := by
  have a := r.to_zero c u.nz
  have b := r.to_zero c u.rot.nz
  have d := r.to_zero c u.rot.rot.nz
  rw [r.center_eq u,sum_union (disjoint_union_left.mpr
    ⟨r.disjoint_cells a d u.rot.rot.ne.symm,r.disjoint_cells b d u.rot.ne⟩),
    sum_union (r.disjoint_cells a b u.ne)]

lemma center_size : r.center.card = 12 := by
  have H := r.center_sum c order123 (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,r.cell_size order123.nz,r.cell_size order123.rot.nz,
    r.cell_size order123.rot.rot.nz] at H
  omega

lemma center_sub : r.center ⊆ r.fan 0 := by
  intro y hy
  obtain ⟨_,_,_,u,m⟩ := r.strand hy
  exact r.fan_of (r.to_zero c u.nz) m

lemma zero_input : Axis.incoming r.matrix 0 = 6 := by
  rw [c]
  simp only [Axis.incoming,Node,Fin.sum_univ_succ]
  decide +kernel

lemma zero_size : (r.fan 0).card = 24 := by
  rw [r.fan_card,r.zero_input c]

lemma outer_size : r.outer.card = 12 := by
  rw [outer,card_sdiff_of_subset (r.center_sub c),r.zero_size c,r.center_size c]

lemma center_inner (hy : y ∈ r.center) : r.inner y ∈ r.center := by
  obtain ⟨i,j,k,u,m⟩ := r.strand hy
  rw [r.center_eq u]
  exact mem_union_left _ (mem_union_left _ (r.flip_cell (r.to_zero c u.nz) m))

lemma outer_inner (hy : y ∈ r.outer) : r.inner y ∈ r.outer := by
  obtain ⟨p,n⟩ := mem_sdiff.mp hy
  obtain ⟨m,e⟩ := r.in_fan.mp p
  refine mem_sdiff.mpr ⟨r.in_fan.mpr ⟨(r.inner_data m).1,(r.inner_data m).2.2.trans e⟩,?_⟩
  intro q
  exact n (by simpa only [r.inner_inner m] using r.center_inner c q)

lemma center_amp (hy : y ∈ r.center) : r.amplitude y = -1 := by
  obtain ⟨i,j,k,u,m⟩ := r.strand hy
  rw [r.amp_eq u,r.vec_self (r.to_zero c u.nz) m,r.trip_next c u m,r.trip_prev c u.rot.rot m]
  ring

lemma trip_amp (u : Trip i j k) (hy : y ∈ r.cell i j) : r.amplitude y = 1 := by
  have d := r.trip_edge c u
  rw [r.amp_eq u,r.trip_vec c u,r.vec_self d hy,
    r.cross_forbid (r.to_zero c u.rot.nz) (r.fan_of d hy),r.trip_other c u hy]
  ring

lemma amp_norm : (∑ y, r.amplitude y * r.amplitude y) = 84 := by
  have a := order123
  have E (y : V) : r.amplitude y * r.amplitude y =
      r.vec 1 0 y * r.vec 1 0 y + r.vec 3 0 y * r.vec 3 0 y + r.vec 2 0 y * r.vec 2 0 y +
      2 * (r.vec 3 0 y * r.vec 1 0 y + r.vec 2 0 y * r.vec 3 0 y + r.vec 1 0 y * r.vec 2 0 y) := by
    unfold amplitude
    ring
  simp only [E,sum_add_distrib,← mul_sum,r.vec_norm (r.to_zero c a.nz),
    r.vec_norm (r.to_zero c a.rot.nz),r.vec_norm (r.to_zero c a.rot.rot.nz),
    r.trip_orthogonal c a,r.trip_orthogonal c a.rot,r.trip_orthogonal c a.rot.rot]
  norm_num

end Root

end Conway99.Cells
