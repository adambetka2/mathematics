module

public import Conway99.SectorCount

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

def Trip (i j k : Node) :=
  i = 1 ∧ j = 3 ∧ k = 2 ∨ i = 3 ∧ j = 2 ∧ k = 1 ∨ i = 2 ∧ j = 1 ∧ k = 3

lemma Trip.rot (u : Trip i j k) : Trip j k i := by
  unfold Trip at *
  tauto

lemma Trip.ne (u : Trip i j k) : i ≠ j := by
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

lemma Trip.nz (u : Trip i j k) : i ≠ 0 := by
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

lemma flip_cell (d : r.arc i j) (hy : y ∈ r.cell i j) : r.inner y ∈ r.cell i j := by
  obtain ⟨m,e,f⟩ := r.inner_data (r.single_mem d hy)
  have p := (r.label_spec m).2
  rwa [e,f,(r.labels d hy).1,(r.labels d hy).2] at p

lemma head_hit (d : r.arc i j) (hy : y ∈ r.fan j) (n : y ∉ r.cell i j) :
    hit G (r.cell i j) y = if r.mate y ∈ r.cell i j then 1 else 0 := by
  have m := (r.in_fan.mp hy).1
  have n' : r.inner y ∉ r.cell i j := by
    intro p
    have := r.flip_cell d p
    exact n (by rwa [r.inner_inner m] at this)
  have E : r.cell i j ∩ G.neighborFinset y = r.cell i j ∩ {r.inner y,r.mate y} := by
    rw [← r.fan_neighbors hy,← inter_assoc,inter_eq_left.mpr (fun z hz => r.fan_of d hz)]
  rw [hit_eq,E]
  simp [inter_insert_of_notMem n',inter_singleton]
  split <;> simp

lemma head_vec (d : r.arc i j) (hy : y ∈ r.fan j) (n : y ∉ r.cell i j) :
    r.vec i j y = if r.mate y ∈ r.cell i j then 1 else 0 := by
  rw [r.vec_touch d.1 (active_xy (r.in_fan.mp hy).1) (Or.inr (r.fan_uses hy)) n,
    r.head_hit d hy n]

lemma cross_forbid (d : r.arc i j) (hy : y ∈ r.fan i) : r.vec i j y = 0 := by
  obtain ⟨m,e⟩ := r.in_fan.mp hy
  have n : y ∉ r.cell i j := fun p => d.1 (e.symm.trans (r.labels d p).2)
  rw [r.vec_touch d.1 (active_xy m) (Or.inl (r.fan_uses hy)) n]
  exact hit_zero fun z hz k => (r.forbid m (r.single_mem d hz) k).1
    (e.trans (r.labels d hz).1.symm)

lemma cross_rev (d : r.arc i j) (a : r.arc k i) (hy : y ∈ r.cell i j) :
    r.vec k i y = 0 := by
  have m := r.single_mem d hy
  have n : y ∉ r.cell k i := fun p =>
    d.1 ((r.labels a p).2.symm.trans (r.labels d hy).2)
  rw [r.vec_touch a.1 (active_xy m) (Or.inr ((r.cell_uses d.1 hy).mpr (Or.inl rfl))) n]
  exact hit_zero fun z hz e => (r.forbid m (r.single_mem a hz) e).2
    ((r.labels d hy).1.trans (r.labels a hz).2.symm)

variable (c : r.matrix = Axis.cycleMatrix)
include c

lemma to_zero (u : i ≠ 0) : r.arc i 0 := by
  rw [← r.matrix_one,c]
  exact (by decide +kernel : ∀ a : Node, a ≠ 0 → Axis.cycleMatrix a 0 = 1) i u

lemma trip_edge (u : Trip i j k) : r.arc i j := by
  rw [← r.matrix_one,c]
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

lemma trip_out (u : Trip i j k) (p : r.arc i l) : l = j ∨ l = 0 := by
  rw [← r.matrix_one,c] at p
  rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    revert p <;> revert l <;> decide +kernel

lemma trip_shift (u : Trip i j k) (hy : y ∈ r.cell i 0) :
    r.shift y ∈ r.cell i j := by
  have d := r.to_zero c u.nz
  obtain ⟨m,_,e,f⟩ := r.shift_data (r.single_mem d hy)
  rw [(r.labels d hy).1] at e
  rw [(r.labels d hy).2] at f
  obtain ⟨a,p⟩ := r.label_spec m
  rw [e] at a p
  rwa [(r.trip_out c u a).resolve_right f] at p

lemma trip_hit (u : Trip i j k) (hy : y ∈ r.cell i 0) :
    r.vec i j y = 1 := by
  have d := r.to_zero c u.nz
  have a := r.trip_edge c u
  have m := r.single_mem d hy
  have n (z : V) (q : z ∈ r.cell i 0) : z ∉ r.cell i j :=
    fun p => u.rot.nz ((r.labels a p).2.symm.trans (r.labels d q).2)
  have E : r.cell i j ∩ G.neighborFinset y = {r.shift y} := by
    ext z
    rw [mem_inter,SimpleGraph.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨hz,yz⟩
      have T := r.same_tail m (r.cell_across a.1 hz) yz
        ((r.cell_uses a.1 hz).mpr (Or.inl (r.labels d hy).1))
      exact T.resolve_left fun h => n _ (r.flip_cell d hy) (h ▸ hz)
    · rintro rfl
      exact ⟨r.trip_shift c u hy,r.shift_adj m⟩
  rw [r.vec_touch a.1 (active_xy m) (Or.inl ((r.cell_uses d.1 hy).mpr (Or.inl rfl))) (n y hy),
    hit_eq,E,card_singleton]
  rfl

lemma trip_vec (u : Trip i j k) (y : V) : r.vec i 0 y = -r.vec i j y := by
  have d := r.to_zero c u.nz
  have a := r.trip_edge c u
  have H := r.gram d.1 a.1
  rw [sum_congr rfl fun _ hy => r.trip_hit c u hy,sum_const,r.cell_size d.1] at H
  have e : ∑ z, (r.vec i 0 z + r.vec i j z) * (r.vec i 0 z + r.vec i j z) = 0 := by
    calc
      _ = (∑ z, r.vec i 0 z * r.vec i 0 z) + (∑ z, r.vec i j z * r.vec i j z) +
          2 * ∑ z, r.vec i 0 z * r.vec i j z := by
        rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [H,r.vec_norm d,r.vec_norm a]; norm_num
  exact eq_neg_of_add_eq_zero_left (mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp e y (mem_univ _)))

lemma trip_prev (u : Trip i j k) (hy : y ∈ r.cell j 0) : r.vec i 0 y = 0 := by
  rw [r.trip_vec c u,r.cross_rev (r.to_zero c u.rot.nz) (r.trip_edge c u) hy,neg_zero]

lemma trip_orthogonal (u : Trip i j k) :
    (∑ y, r.vec j 0 y * r.vec i 0 y) = 0 := by
  rw [r.gram u.rot.nz u.nz, sum_eq_zero (fun _ m => r.trip_prev c u m),mul_zero]

lemma trip_next (u : Trip i j k) (hy : y ∈ r.cell i 0) : r.vec j 0 y = 0 := by
  have d := r.to_zero c u.nz
  have a := r.to_zero c u.rot.nz
  have h := r.trip_orthogonal c u
  simp_rw [mul_comm (r.vec j 0 _) (r.vec i 0 _)] at h
  rw [r.gram u.nz u.rot.nz] at h
  have H : ∑ z ∈ r.cell i 0, r.vec j 0 z = 0 := by omega
  refine (sum_eq_zero_iff_of_nonneg (fun z hz => ?_)).mp H y hy
  rw [r.head_vec a (r.fan_of d hz) fun p =>
    u.ne ((r.labels d hz).1.symm.trans (r.labels a p).1)]
  split <;> norm_num

lemma trip_other (u : Trip i j k) (hy : y ∈ r.cell i j) : r.vec k 0 y = 0 := by
  rw [r.trip_vec c u.rot.rot,r.cross_rev (r.trip_edge c u) (r.trip_edge c u.rot.rot) hy,neg_zero]

end Root

end Conway99.Cells
