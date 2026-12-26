module

public import Conway99.CycleMatching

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

noncomputable def crossing (y : V) :=
  if y ∈ r.outer then 0 else ∑ z ∈ r.outer, share G x y z

lemma crossing_nonneg (y : V) : 0 ≤ r.crossing y := by
  unfold crossing
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ => share_nonneg _ _ _ _

lemma share_symm (h : G.IsSRGWith 99 14 1 2) (m : y ∈ active G x) (n : z ∈ active G x) :
    share G x y z = share G x z y := by
  have E : z ∈ far G x y ↔ y ∈ far G x z :=
    ⟨far_rotate (active_xy m),far_rotate (active_xy n)⟩
  simp only [share,E,bareWeight,bare,turn_symm h x y z,and_comm]

lemma crossing_bound :
    2 * (∑ y ∈ active G x, r.crossing y) ≤ ∑ y ∈ active G x, tally G x y := by
  let S := active G x \ r.outer
  have split : (∑ y ∈ active G x, r.crossing y) = ∑ y ∈ S, ∑ z ∈ r.outer, share G x y z := by
    rw [← sum_sdiff (f := r.crossing) r.outer_sub,
      sum_eq_zero (s := r.outer) (f := r.crossing) (fun _ m => ite_eq_left m),add_zero]
    exact sum_congr rfl fun _ m => ite_eq_right (mem_sdiff.mp m).2
  have sub (T : Finset V) (y : V) : ∑ z ∈ T, share G x y z ≤ tally G x y := by
    rw [← share_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => share_nonneg _ _ _ _
  rw [split,two_mul,← sum_sdiff (f := tally G x) r.outer_sub]
  refine add_le_add (sum_le_sum fun y _ => sub _ y) ?_
  rw [sum_comm]
  refine sum_le_sum fun y m => ?_
  rw [sum_congr rfl (fun z hz => share_symm r.h (mem_sdiff.mp hz).1 (r.outer_sub m))]
  exact sub _ _

noncomputable def weight (y : V) := 4 * r.crossing (r.mate y) + r.amplitude y * r.amplitude y

lemma weight_nonneg (y : V) : 0 ≤ r.weight y :=
  add_nonneg (mul_nonneg (by decide) (r.crossing_nonneg _)) (mul_self_nonneg _)

lemma int_square (t : ℤ) : t ≤ t * t := by
  rcases le_or_gt t 0 with l|l <;> nlinarith

lemma reverse_impossible (d : r.arc i j) (hy : y ∈ r.fan i) : r.tail y ≠ j := by
  intro e
  have a := (r.label_spec (r.fan_sub i hy)).1
  rw [e,(r.in_fan.mp hy).2] at a
  have q := r.matrix_oriented i j
  rw [r.matrix_one.mpr a,r.matrix_one.mpr d] at q
  omega

lemma trip_apart (u : Trip i j k) (d : r.arc i j) (hy : y ∈ r.cell i j)
    (hz : z ∈ r.outer) : r.apart y z := by
  have T := (r.in_fan.mp (mem_sdiff.mp hz).1).2
  apply r.apart_of (r.single_mem d hy) (r.outer_sub hz)
  · rw [(r.labels d hy).1]
    exact r.outer_ne u hz
  · rw [(r.labels d hy).2]
    exact r.outer_ne u.rot hz
  · rw [(r.labels d hy).1,T]
    exact u.nz.symm
  · rw [(r.labels d hy).2,T]
    exact u.rot.nz.symm

include c

lemma trip_out_hit (u : Trip i j k) (hy : y ∈ r.fan j) (n : y ∉ r.cell i j) :
    hit G r.outer y = 2 - r.amplitude y := by
  have m := r.fan_sub j hy
  have nn := r.reverse_impossible (r.to_zero c u.rot.nz) hy
  have nk := r.reverse_impossible (r.trip_edge c u.rot) hy
  have e := (r.in_fan.mp hy).2
  have ni : r.tail y ≠ i := fun t => n (by rw [← t,← e]; exact (r.label_spec m).2)
  have E := r.center_hit c u hy
  simp [indicator,r.active_uses m,e,ni.symm,u.ne,nk.symm,u.rot.ne.symm] at E
  have H := r.fan_hit m nn (e ▸ u.rot.nz)
  rw [e,r.zero_input c,r.matrix_one.mpr (r.to_zero c u.rot.nz),
    r.matrix_one.mpr (r.to_zero c nn)] at H
  have W : hit G r.outer y + hit G r.center y = hit G (r.fan 0) y :=
    sum_sdiff (r.center_sub c)
  omega

lemma tally_trip (u : Trip i j k) (hy : y ∈ r.fan j) (p : r.mate y ∈ r.cell i j) :
    2 + r.amplitude y ≤ r.crossing (r.mate y) := by
  have d := r.trip_edge c u
  have n : y ∉ r.cell i j := fun m => r.mate_differs d m p
  have o : r.mate y ∉ r.outer := fun m => r.outer_ne u m (r.labels d p).1
  rw [crossing,ite_eq_right o]
  have W := r.cover_part (r.single_mem d p) r.outer_sub (fun _ hz => r.trip_apart u d p hz)
    (fun _ hz => r.outer_inner c hz) (fun _ hz => r.outer_center c hz)
  rw [r.outer_size c,(r.strand_hits c u p).1,(r.strand_hits c u p).2,
    (r.strand_hits c u (r.flip_cell d p)).2,(r.mate_data (r.fan_sub j hy)).2.1,
    r.trip_out_hit c u hy n] at W
  omega

lemma trip_weight (u : Trip i j k) (hy : y ∈ r.fan j) :
    5 * mark (r.cell i j) (r.mate y) + mark (r.cell i j) y + r.vec k 0 y ≤ r.weight y := by
  have h := r.crossing_nonneg (r.mate y)
  have d := r.trip_edge c u
  unfold weight
  by_cases n : y ∈ r.cell i j
  · rw [r.trip_amp c u n,r.trip_other c u n]
    simp [mark,n,r.mate_differs d n]
    omega
  have A := r.amp_eq u y
  rw [r.trip_vec c u,r.head_vec d hy n,r.cross_forbid (r.to_zero c u.rot.nz) hy] at A
  by_cases p : r.mate y ∈ r.cell i j
  · simp only [mark,n,p,↓reduceIte] at A ⊢
    have := r.tally_trip c u hy p
    have b := int_square (-r.vec k 0 y)
    rw [A] at *
    nlinarith
  · simp only [mark,n,p,↓reduceIte] at A ⊢
    rw [A]
    nlinarith [int_square (r.vec k 0 y)]

lemma zero_weight (hy : y ∈ r.fan 0) : 1 ≤ r.weight y := by
  have h := r.crossing_nonneg (r.mate y)
  unfold weight
  by_cases n : y ∈ r.center
  · rw [r.center_amp c n]
    omega
  · rw [r.outer_amp c (mem_sdiff.mpr ⟨hy,n⟩)]
    omega

end Root

end Conway99.Cells
