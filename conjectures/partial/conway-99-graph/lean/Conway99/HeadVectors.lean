module

public import Conway99.CellMatches

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def inputs (j : Node) := univ.filter (fun i => r.arc i j)

noncomputable def fan (j : Node) := (active G x).filter (fun y => r.head y = j)

noncomputable def aggregate (j : Node) (y : V) := ∑ i ∈ r.inputs j, r.vec i j y

lemma input_iff : i ∈ r.inputs j ↔ r.arc i j := by simp [inputs]

lemma in_fan : y ∈ r.fan j ↔ y ∈ active G x ∧ r.head y = j := mem_filter

lemma fan_card (j : Node) : (r.fan j).card = 4 * Axis.incoming r.matrix j := by
  have K := r.routing.in_count j
  rw [sum_boole, Nat.cast_id] at K
  exact K

lemma inputs_card (j : Node) : (r.inputs j).card = Axis.incoming r.matrix j := by
  simp [Axis.incoming, inputs,matrix]

lemma fan_of (d : r.arc i j) (hy : y ∈ r.cell i j) : y ∈ r.fan j :=
  r.in_fan.mpr ⟨r.single_mem d hy,(r.labels d hy).2⟩

lemma fan_uses (m : y ∈ r.fan j) : r.uses j y := by
  obtain ⟨hy,e⟩ := r.in_fan.mp m
  exact (r.active_uses hy).mpr (Or.inr e.symm)

lemma fan_sum (j : Node) (f : V → ℤ) :
    ∑ y ∈ r.fan j, f y = ∑ i ∈ r.inputs j, ∑ y ∈ r.cell i j, f y := by
  have part (i : Node) (hi : i ∈ r.inputs j) :
      r.cell i j = (r.fan j).filter (fun y => r.tail y = i) := by
    rw [← r.filter_labels (r.input_iff.mp hi)]
    ext y
    simp only [mem_filter,in_fan,and_assoc,and_comm]
  have E (i : Node) (hi : i ∈ r.inputs j) : (∑ y ∈ r.cell i j, f y) =
      ∑ y ∈ r.fan j, if r.tail y = i then f y else 0 := by rw [part i hi,sum_filter]
  rw [sum_congr rfl E, sum_comm]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨m,e⟩ := r.in_fan.mp hy
  have l : r.tail y ∈ r.inputs j := r.input_iff.mpr (by rw [← e]; exact (r.label_spec m).1)
  simp [l]

lemma mate_fan (m : y ∈ r.fan j) : r.mate y ∈ r.fan j := by
  obtain ⟨hy,e⟩ := r.in_fan.mp m
  exact r.in_fan.mpr ⟨(r.mate_data hy).1,(r.mate_data hy).2.2.1.trans e⟩

lemma fan_neighbors (hy : y ∈ r.fan j) :
    r.fan j ∩ G.neighborFinset y = {r.inner y,r.mate y} := by
  obtain ⟨m,e⟩ := r.in_fan.mp hy
  ext z
  rw [mem_inter,SimpleGraph.mem_neighborFinset,mem_insert,mem_singleton]
  constructor
  · rintro ⟨n,yz⟩
    exact r.same_head m (active_xy (r.in_fan.mp n).1) yz (e.symm ▸ r.fan_uses n)
  · rintro (rfl|rfl)
    · exact ⟨r.in_fan.mpr ⟨(r.inner_data m).1,(r.inner_data m).2.2.trans e⟩,r.inner_adj m⟩
    · exact ⟨r.mate_fan hy,r.mate_adj m⟩

lemma fan_inside (hy : y ∈ r.fan j) : r.aggregate j y = 0 := by
  obtain ⟨m,e⟩ := r.in_fan.mp hy
  have L (i : Node) (hi : i ∈ r.inputs j) :
      r.vec i j y = hit G (r.cell i j) y - if r.tail y = i then 2 else 0 := by
    have d := r.input_iff.mp hi
    by_cases q : y ∈ r.cell i j
    · rw [r.vec_inside d.1 q,ite_eq_left (r.labels d q).1]
    · have l : r.tail y ≠ i := by
        intro a
        exact q (by rw [← a,← e]; exact (r.label_spec m).2)
      rw [r.vec_touch d.1 (active_xy m) (Or.inr (r.fan_uses hy)) q,ite_eq_right l,sub_zero]
  have k : r.tail y ∈ r.inputs j := r.input_iff.mpr (by rw [← e]; exact (r.label_spec m).1)
  rw [aggregate,sum_congr rfl L,sum_sub_distrib,sum_ite_eq,ite_eq_left k]
  have f : ∑ i ∈ r.inputs j, hit G (r.cell i j) y = hit G (r.fan j) y :=
    (r.fan_sum j (edge G y)).symm
  rw [f,hit_eq,r.fan_neighbors hy,card_pair (r.inner_ne_mate m)]
  norm_num

lemma fan_gram (j : Node) :
    ∑ y, r.aggregate j y * r.aggregate j y = -7 * ∑ y ∈ r.fan j, r.aggregate j y := by
  rw [r.fan_sum]
  unfold aggregate
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have J := r.gram (r.input_iff.mp hi).1 (r.input_iff.mp hk).1
  rw [mul_sum] at J
  conv_lhs => arg 2; ext; rw [mul_comm]
  exact J

lemma aggregate_zero (j : Node) (y : V) : r.aggregate j y = 0 := by
  have a := r.fan_gram j
  rw [sum_eq_zero (s := r.fan j) (fun _ m => r.fan_inside m),mul_zero] at a
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp
    a y (mem_univ _))

lemma outside_fan (kl : k ≠ l) (hy : y ∈ r.cell k l) (kd : k ≠ j) (ld : l ≠ j) :
    hit G (r.fan j) y = Axis.incoming r.matrix j - (r.matrix k j : ℤ) - r.matrix l j := by
  have K : ¬ r.uses j y := by simpa [r.cell_uses kl hy] using And.intro kd.symm ld.symm
  have L (i : Node) (hi : i ∈ r.inputs j) :
      r.vec i j y = (if k = i then 1 else 0) + (if l = i then 1 else 0) +
        hit G (r.cell i j) y - 1 := by
    have d := r.input_iff.mp hi
    have m : y ∉ r.cell i j := fun t => K ((r.cell_uses d.1 t).mpr (Or.inr rfl))
    rw [r.vec_eq d.1 (r.cell_across kl hy), mark_zero _ m,indicator,indicator,
      ite_eq_right K]
    simp only [r.cell_uses kl hy]
    by_cases q : k = i
    · subst k
      simp [kl.symm]
    by_cases t : l = i
    · subst l
      simp [q]
    simp [q,t,Ne.symm q,Ne.symm t]
  have F : ∑ i ∈ r.inputs j, hit G (r.cell i j) y = hit G (r.fan j) y :=
    (r.fan_sum j (edge G y)).symm
  have a := r.aggregate_zero j y
  rw [aggregate,sum_congr rfl L,sum_sub_distrib,sum_add_distrib,sum_add_distrib,F,
    sum_const,nsmul_eq_mul,mul_one,r.inputs_card,sum_ite_eq,sum_ite_eq] at a
  simpa only [matrix,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,← r.input_iff] using
    (show hit G (r.fan j) y = (Axis.incoming r.matrix j : ℤ) -
      (if k ∈ r.inputs j then 1 else 0) - (if l ∈ r.inputs j then 1 else 0) by omega)

end Root

end Conway99.Cells
