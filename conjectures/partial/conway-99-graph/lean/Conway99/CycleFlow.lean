module

public import Conway99.SquareDefects

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def forward (y : V) : ℤ :=
  r.matrix (r.head y) (r.head (r.shift y))

noncomputable def flow (y : V) : ℤ :=
  ∑ z ∈ active G x, (r.matrix (r.head y) (r.head z) : ℤ) * share G x y z

noncomputable def internalFlow (y : V) : ℤ :=
  ∑ z ∈ active G x, if r.head z = 0 then 0 else
    (r.matrix (r.head y) (r.head z) : ℤ) * share G x y z

lemma flow_pair (m : y ∈ active G x) (n : z ∈ active G x) :
    (r.matrix (r.head y) (r.head z) : ℤ) * share G x y z +
      r.matrix (r.head z) (r.head y) * share G x z y ≤ share G x y z := by
  rw [share_symm r.h n m,← add_mul,← Nat.cast_add]
  simpa only [Nat.cast_one,one_mul] using mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (r.matrix_oriented (r.head y) (r.head z))) (share_nonneg G x y z)

lemma flow_bound :
    2 * (∑ y ∈ active G x, r.flow y) ≤ ∑ y ∈ active G x, tally G x y := by
  have P (y : V) (m : y ∈ active G x) :=
    (sum_le_sum fun z n => r.flow_pair (z := z) m n).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ (active G x)) fun _ _ _ =>
        share_nonneg G x y _)
  have L := sum_le_sum P
  simp only [sum_add_distrib, share_sum] at L
  unfold flow
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  exact L

lemma internalFlow_nonneg (y : V) : 0 ≤ r.internalFlow y := by
  refine sum_nonneg fun z _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (Int.natCast_nonneg _) (share_nonneg _ _ _ _)

lemma internalFlow_price (m : y ∈ active G x) (p : r.forward y = 1)
    (n : r.head (r.shift y) ≠ 0) : (r.routing.price y : ℤ) ≤ r.errors y + r.internalFlow y := by
  refine (r.sector_bound m).trans (add_le_add le_rfl ?_)
  let S := r.sector (r.tail y) (r.head y) (r.head (r.shift y))
  let f (z : V) := if r.head z = 0 then 0 else
    (r.matrix (r.head y) (r.head z) : ℤ) * share G x y z
  have E (z : V) (hz : z ∈ S) : share G x y z = f z := by
    unfold f
    rw [(r.in_fan.mp (r.sector_mem.mp hz).1).2,ite_eq_right n,← forward,p,one_mul]
  rw [sum_congr rfl E]
  refine sum_le_sum_of_subset_of_nonneg
    (show S ⊆ active G x from fun _ hz => r.fan_sub _ (r.sector_mem.mp hz).1) ?_
  intro z _ _
  split
  · exact le_rfl
  · exact mul_nonneg (Int.natCast_nonneg _) (share_nonneg _ _ _ _)

variable (c : r.matrix = Axis.cycleMatrix)
include c

lemma forward_pair (m : y ∈ active G x) : r.forward y + r.forward (r.shift y) = 1 := by
  have a : Axis.cycleMatrix (r.tail y) (r.head y) = 1 := c ▸ r.matrix_one.mpr (r.label_spec m).1
  obtain ⟨n,e,_,u⟩ := r.shift_data m
  have b : Axis.cycleMatrix (r.tail (r.shift y)) (r.head (r.shift y)) = 1 :=
    c ▸ r.matrix_one.mpr (r.label_spec n).1
  have E : ∀ i j : Node, i.val ≤ 3 → j.val ≤ 3 → j ≠ i →
      Axis.cycleMatrix i j + Axis.cycleMatrix j i = 1 := by decide +kernel
  have H : ∀ i j : Node, Axis.cycleMatrix i j = 1 → j.val ≤ 3 := by decide +kernel
  unfold forward
  rw [e,c,← Nat.cast_add,E _ _ (H _ _ a) (H _ _ b) u]
  rfl

lemma forward_sum : (∑ y ∈ active G x, r.forward y) = 36 := by
  have H := sum_congr (s₁ := active G x) rfl fun y m => r.forward_pair c (y := y) m
  have P : ∑ y ∈ active G x, r.forward (r.shift y) = ∑ y ∈ active G x, r.forward y :=
    sum_nbij' r.shift r.shift (fun _ m => (r.shift_data m).1) (fun _ m => (r.shift_data m).1)
      (fun _ m => (r.shift_data m).2.1) (fun _ m => (r.shift_data m).2.1) (fun _ _ => rfl)
  rw [sum_add_distrib,P,sum_const,nsmul_eq_mul,r.active_size,c,Axis.cycle_order] at H
  omega

noncomputable def outerFlow (y : V) : ℤ := if r.head y = 0 then 0 else r.crossing y

omit c in
lemma outerFlow_nonneg (y : V) : 0 ≤ r.outerFlow y := by
  unfold outerFlow
  split
  · exact le_rfl
  · exact r.crossing_nonneg _

lemma flow_split (y : V) : r.internalFlow y + r.outerFlow y ≤ r.flow y := by
  let f (z : V) : ℤ := r.matrix (r.head y) (r.head z) * share G x y z
  have K : r.outerFlow y ≤ ∑ z ∈ active G x, if r.head z = 0 then f z else 0 := by
    have H (z : V) : 0 ≤ if r.head z = 0 then f z else 0 := by
      split
      · exact mul_nonneg (Int.natCast_nonneg _) (share_nonneg _ _ _ _)
      · exact le_rfl
    unfold outerFlow crossing
    split_ifs with n p
    · exact sum_nonneg fun _ _ => H _
    · exact sum_nonneg fun _ _ => H _
    refine le_trans (b := ∑ z ∈ r.outer, if r.head z = 0 then f z else 0) ?_
      (sum_le_sum_of_subset_of_nonneg r.outer_sub fun _ _ _ => H _)
    refine le_of_eq (sum_congr rfl fun z m => ?_)
    unfold f
    rw [(r.in_fan.mp (mem_sdiff.mp m).1).2,ite_eq_left rfl,r.matrix_one.mpr (r.to_zero c n)]
    simp
  refine (add_le_add (le_refl (r.internalFlow y)) K).trans (le_of_eq ?_)
  rw [internalFlow,← sum_add_distrib,flow]
  refine sum_congr rfl fun z _ => ?_
  unfold f
  split <;> simp

end Root

end Conway99.Cells
