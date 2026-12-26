module

public import Conway99.ExteriorNorm

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def wing (y : V) : ℤ :=
  if (r.tail y).val ≤ 3 ∧ r.head y ≠ 0 then 1 else 0

noncomputable def energy (y : V) : ℤ :=
  r.exteriorCost y + 2 * r.errors y + 2 * r.internalFlow y + 2 * r.outerFlow (r.mate y)

lemma wing_bounds (y : V) : 0 ≤ r.wing y ∧ r.wing y ≤ 1 := by
  unfold wing
  split <;> omega

variable (c : r.matrix = Axis.cycleMatrix)
include c

lemma forward_bounds (m : y ∈ active G x) : 0 ≤ r.forward y ∧ r.forward y ≤ 1 := by
  have E := r.forward_pair c m
  unfold forward at *
  omega

lemma trip_of_wing (m : y ∈ active G x) (q : r.wing y ≠ 0) :
    ∃ k, Trip (r.tail y) (r.head y) k := by
  have E := r.matrix_one.mpr (r.label_spec m).1
  rw [c] at E
  have P : (r.tail y).val ≤ 3 ∧ r.head y ≠ 0 := by
    by_contra n
    exact q (ite_eq_right n)
  have H : ∀ a b : Node, Axis.cycleMatrix a b = 1 → a.val ≤ 3 ∧ b ≠ 0 →
      Trip a b 1 ∨ Trip a b 2 ∨ Trip a b 3 := by
    unfold Trip
    decide +kernel
  rcases H _ _ E P with h|h|h
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

lemma wing_hit (m : y ∈ active G x) (q : r.wing (r.mate y) ≠ 0) :
    2 + r.amplitude y ≤ r.outerFlow (r.mate y) := by
  have n := r.mate_data m
  obtain ⟨k,u⟩ := r.trip_of_wing c n.1 q
  rw [outerFlow,ite_eq_right u.rot.nz]
  exact r.tally_trip c u (r.in_fan.mpr ⟨m,n.2.2.1.symm⟩) (r.label_spec n.1).2

lemma zero_forward (n : r.head y = 0) :
    r.forward y = 0 := by
  unfold forward
  rw [c,n,show Axis.cycleMatrix 0 (r.head (r.shift y)) = 0 from
    (by decide +kernel : ∀ z, Axis.cycleMatrix 0 z = 0) _]
  rfl

lemma high_price (m : y ∈ active G x) (n : r.head y ≠ 0)
    (q : r.wing (r.mate y) = 0) (p : r.forward y = 1) (w : r.head (r.shift y) ≠ 0) :
    1 ≤ (r.routing.price y : ℤ) := by
  have d := r.mate_data m
  have E := r.matrix_one.mpr (r.label_spec d.1).1
  rw [d.2.2.1,c] at E
  have K : 3 < (r.tail (r.mate y)).val := by
    unfold wing at q
    rw [d.2.2.1] at q
    by_contra! h
    simp [h,n] at q
  have b : Axis.cycleMatrix (r.head y) (r.head (r.shift y)) = 1 := by
    unfold forward at p
    rw [c] at p
    omega
  have H : ∀ a d b : Node, Axis.cycleMatrix a b = 1 → 3 < a.val →
      b ≠ 0 → Axis.cycleMatrix b d = 1 → d ≠ 0 → 1 ≤ Axis.charge Axis.cycleMatrix b a d := by
    simp only [Axis.charge,Axis.incoming,Node,Fin.sum_univ_succ]
    decide +kernel
  change 1 ≤ (Axis.charge r.matrix (r.head y) (r.tail (r.mate y)) (r.head (r.shift y)) : ℤ)
  rw [c]
  exact_mod_cast H _ _ _ E K n b w

lemma energy_bound (m : y ∈ active G x) :
    2 * mark r.center y + 2 * r.forward y + 2 * r.wing (r.mate y) ≤
      r.energy y + 2 * r.wing y := by
  have E := r.exteriorCost_bounds c y
  have H := r.forward_bounds c m
  have W := r.wing_bounds y
  have U := r.wing_bounds (r.mate y)
  have := r.errors_nonneg y
  have := r.outerFlow_nonneg (r.mate y)
  have := r.internalFlow_nonneg y
  unfold energy
  by_cases n : r.head y = 0
  · have q : r.wing (r.mate y) = 0 := by simp [wing,(r.mate_data m).2.2.1,n]
    rw [r.zero_forward c n,q,mark]
    split
    · rename_i v
      rw [r.center_amp c v] at E
      omega
    · omega
  rw [mark_zero _ (show y ∉ r.center from fun p =>
    n (r.in_fan.mp (r.center_sub c p)).2)]
  by_cases q : r.wing (r.mate y) = 0
  swap
  · have := r.wing_hit c m q
    omega
  by_cases t : r.wing y = 0
  swap
  · omega
  by_cases p : r.forward y = 1
  swap
  · omega
  by_cases w : r.head (r.shift y) = 0
  · have T : (r.tail y).val > 3 := by
      by_contra! h
      simp [wing,h,n] at t
    have := r.exteriorCost_shift c m ((by decide : ∀ a : Node, a.val > 3 →
      a = 4 ∨ a = 5 ∨ a = 6) _ T) w
    omega
  · have := (r.high_price c m n q p w).trans (r.internalFlow_price m p w)
    omega

lemma energy_total : 96 ≤ ∑ y ∈ active G x, r.energy y := by
  have E := sum_le_sum fun y m => r.energy_bound c (y := y) m
  have s : r.center ⊆ active G x := (r.center_sub c).trans (r.fan_sub 0)
  have H : ∑ y ∈ active G x, mark r.center y = 12 := by
    simp [mark,inter_eq_right.mpr s,r.center_size c]
  simp only [sum_add_distrib,← mul_sum,
    r.sum_mate (Subset.refl _) (fun _ m => (r.mate_data m).1) r.wing,H,r.forward_sum c] at E
  omega

theorem cycle_energy :
    12 ≤ 2 * r.loss + ∑ y ∈ active G x, tally G x y := by
  have L := r.energy_total c
  simp only [energy,sum_add_distrib,← mul_sum,
    r.sum_mate (Subset.refl _) (fun _ m => (r.mate_data m).1) r.outerFlow] at L
  have E := sum_le_sum_of_subset_of_nonneg (f := r.exteriorCost) (subset_univ (active G x))
    fun _ _ _ => (r.exteriorCost_bounds c _).1
  rw [r.exteriorCost_total c] at E
  have H := sum_le_sum (s := active G x) fun y _ => r.flow_split c y
  rw [sum_add_distrib] at H
  have := r.flow_bound
  unfold loss
  omega

end Root

end Conway99.Cells
