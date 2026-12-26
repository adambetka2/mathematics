module

public import Conway99.ParallelFlips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def label (y : V) : Node × Node := by
  classical
  exact if h : y ∈ active G x then
    ((r.active_iff.mp h).choose,(r.active_iff.mp h).choose_spec.choose) else (0,0)

noncomputable def tail (y : V) : Node := (r.label y).1
noncomputable def head (y : V) : Node := (r.label y).2

lemma label_spec (hy : y ∈ active G x) :
    r.arc (r.tail y) (r.head y) ∧ y ∈ r.cell (r.tail y) (r.head y) := by
  rw [tail,head,label,dite_eq_left hy]
  exact (r.active_iff.mp hy).choose_spec.choose_spec

lemma labels (d : r.arc i j) (hy : y ∈ r.cell i j) : r.tail y = i ∧ r.head y = j := by
  have p := r.label_spec (r.single_mem d hy)
  exact r.arc_unique p.1 d p.2 hy

lemma filter_labels (d : r.arc i j) :
    (active G x).filter (fun y => r.tail y = i ∧ r.head y = j) = r.cell i j := by
  ext y
  rw [mem_filter]
  constructor
  · rintro ⟨hy,e,f⟩
    simpa only [e,f] using (r.label_spec hy).2
  · exact fun hy => ⟨r.single_mem d hy,r.labels d hy⟩

lemma label_mass (i j : Node) : (∑ y ∈ active G x,
    if r.tail y = i ∧ r.head y = j then 1 else 0) = 4 * r.matrix i j := by
  rw [sum_boole, Nat.cast_id]
  by_cases d : r.arc i j
  · rw [r.filter_labels d,r.cell_size d.1,r.matrix_one.mpr d,mul_one]
  · have Z : (active G x).filter (fun y => r.tail y = i ∧ r.head y = j) = ∅ := by
      refine eq_empty_of_forall_notMem fun y m => ?_
      obtain ⟨hy,hi,hj⟩ := mem_filter.mp m
      exact d (by simpa only [hi,hj] using (r.label_spec hy).1)
    rw [Z,card_empty,matrix,ite_eq_right d,mul_zero]

noncomputable def mate (y : V) := r.alongAxis (r.head y) false y
noncomputable def shift (y : V) := r.alongAxis (r.tail y) true y
noncomputable def inner (y : V) := r.alongAxis (r.tail y) false y

lemma mate_data (hy : y ∈ active G x) :
    r.mate y ∈ active G x ∧ r.mate (r.mate y) = y ∧
    r.head (r.mate y) = r.head y ∧ r.tail (r.mate y) ≠ r.tail y := by
  obtain ⟨d,m⟩ := r.label_spec hy
  obtain ⟨k,c,n,v⟩ := r.same_cell d m
  have p : r.tail (r.mate y) = k ∧ r.head (r.mate y) = r.head y := r.labels c v
  refine ⟨r.single_mem c v,?_,p.2, p.1 ▸ n⟩
  rw [mate,p.2]
  exact r.returns (r.cell_across d.1 m) ((r.cell_uses d.1 m).mpr (Or.inr rfl)) false

lemma shift_data (hy : y ∈ active G x) :
    r.shift y ∈ active G x ∧ r.shift (r.shift y) = y ∧
    r.tail (r.shift y) = r.tail y ∧ r.head (r.shift y) ≠ r.head y := by
  obtain ⟨d,m⟩ := r.label_spec hy
  obtain ⟨l,c,n,v⟩ := r.change_cell d m
  have p : r.tail (r.shift y) = r.tail y ∧ r.head (r.shift y) = l := r.labels c v
  refine ⟨r.single_mem c v,?_,p.1, p.2 ▸ n⟩
  rw [shift,p.1]
  exact r.returns (r.cell_across d.1 m) ((r.cell_uses d.1 m).mpr (Or.inl rfl)) true

lemma inner_data (hy : y ∈ active G x) :
    r.inner y ∈ active G x ∧ r.tail (r.inner y) = r.tail y ∧ r.head (r.inner y) = r.head y := by
  obtain ⟨d,m⟩ := r.label_spec hy
  have z := (r.fold_cell d m).1
  exact ⟨r.single_mem d z,r.labels d z⟩

def Fault (y : V) := r.shift (r.inner y) ≠ r.inner (r.shift y)

noncomputable instance (y : V) : Decidable (r.Fault y) := by unfold Fault; infer_instance

lemma fault_not_adjacent (hy : y ∈ active G x) (q : r.Fault y) :
    ¬ G.Adj (r.shift y) (r.shift (r.inner y)) := by
  intro adj
  apply q
  obtain ⟨d,m⟩ := r.label_spec hy
  rw [shift,shift,(r.inner_data hy).2.1] at adj
  rw [shift,(r.inner_data hy).2.1,show r.inner (r.shift y) =
    r.alongAxis (r.tail (r.shift y)) false (r.shift y) from rfl,(r.shift_data hy).2.2.1]
  exact r.fold_shift d m adj

lemma shift_inner (hy : y ∈ active G x) (n : ¬ r.Fault y) :
    r.head (r.shift (r.inner y)) = r.head (r.shift y) := by
  rw [not_not.mp n,(r.inner_data (r.shift_data hy).1).2.2]

noncomputable def routing : Axis.Routing (active G x) r.matrix where
  tail := r.tail
  head := r.head
  mate := r.mate
  shift := r.shift
  arc _ hy := r.matrix_one.mpr (r.label_spec hy).1
  mass := r.label_mass
  paired _ := r.mate_data
  shifted _ := r.shift_data

lemma active_size : (active G x).card = 4 * Axis.order r.matrix := by
  have E := sum_congr (s₁ := univ) rfl fun d _ => r.routing.in_count d
  rw [sum_comm,← mul_sum] at E
  simpa only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, smul_eq_mul, mul_one, Axis.order] using E

end Root

end Conway99.Cells
