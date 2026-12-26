module

public import Conway99.BareCenters

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def sector (i j l : Node) :=
  (r.fan l).filter (fun z => r.tail z ≠ i ∧ r.tail z ≠ j)

lemma sector_mem : z ∈ r.sector i j l ↔ z ∈ r.fan l ∧ r.tail z ≠ i ∧ r.tail z ≠ j := mem_filter

lemma sector_card (ij : i ≠ j) (l : Node) :
    ((r.sector i j l).card : ℤ) = 4 *
      ((Axis.incoming r.matrix l : ℤ) - r.matrix i l - r.matrix j l) := by
  have K (a : Node) :
      ∑ z ∈ r.fan l, (if r.tail z = a then 1 else (0 : ℤ)) = 4 * (r.matrix a l : ℤ) := by
    have e := r.label_mass a l
    rw [sum_boole,Nat.cast_id] at e
    rw [sum_boole, show (r.fan l).filter (fun y => r.tail y = a) =
      (active G x).filter (fun y => r.tail y = a ∧ r.head y = l) by
        ext; simp only [mem_filter,in_fan,and_assoc,and_comm]]
    exact_mod_cast e
  have p (z : V) :
      (if r.tail z ≠ i ∧ r.tail z ≠ j then 1 else (0 : ℤ)) =
        1 - (if r.tail z = i then 1 else 0) - (if r.tail z = j then 1 else 0) := by
    split_ifs <;> first | omega | grind
  have e := sum_congr (s₁ := r.fan l) rfl (fun z _ => p z)
  rw [sum_sub_distrib,sum_sub_distrib,K,K,sum_const,r.fan_card,sum_boole] at e
  rw [sector,e]
  ring

omit [Fintype V] [DecidableEq V] in
lemma hit_sub {S T : Finset V} (s : S ⊆ T) : hit G S y ≤ hit G T y :=
  sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by unfold edge; split <;> simp

lemma sector_hit (m : y ∈ active G x) :
    1 + hit G (r.sector (r.tail y) (r.head y) (r.head (r.shift y))) y ≤
      hit G (r.fan (r.head (r.shift y))) y := by
  let S := r.sector (r.tail y) (r.head y) (r.head (r.shift y))
  have p := r.shift_data m
  have l : r.shift y ∉ S := fun q => (r.sector_mem.mp q).2.1 p.2.2.1
  have u : insert (r.shift y) S ⊆ r.fan (r.head (r.shift y)) :=
    insert_subset (r.in_fan.mpr ⟨p.1,rfl⟩) (filter_subset _ _)
  have w := hit_sub (G := G) (y := y) u
  rw [hit,sum_insert l,show edge G y (r.shift y) = 1 by simp [edge,r.shift_adj m]] at w
  exact w

lemma fan_hit (m : y ∈ active G x) (t : r.tail y ≠ l) (h : r.head y ≠ l) :
    hit G (r.fan l) y = Axis.incoming r.matrix l -
       (r.matrix (r.tail y) l : ℤ) - r.matrix (r.head y) l :=
  r.outside_fan (r.tail_ne m) (r.label_spec m).2 t h

lemma hit_mate (m : y ∈ active G x) (d : r.head y ≠ l) :
    hit G (r.fan l) (r.mate y) =
      if r.tail (r.mate y) = l then 0 else
        Axis.incoming r.matrix l - (r.matrix (r.tail (r.mate y)) l : ℤ) - r.matrix (r.head y) l := by
  have n := r.mate_data m
  split
  · rename_i e
    exact hit_zero fun z hz k => (r.forbid n.1 (r.in_fan.mp hz).1 k).2
      (e.trans (r.in_fan.mp hz).2.symm)
  · rename_i e
    rw [r.fan_hit n.1 e (by rw [n.2.2.1]; exact d),n.2.2.1]

noncomputable def errors (y : V) : ℤ := if r.Fault y then 1 else 0

lemma errors_nonneg (y : V) : 0 ≤ r.errors y := by unfold errors; split <;> decide

lemma sector_bound (m : y ∈ active G x) :
    (r.routing.price y : ℤ) ≤ r.errors y +
      ∑ z ∈ r.sector (r.tail y) (r.head y) (r.head (r.shift y)), share G x y z := by
  let a := r.tail y
  let b := r.head y
  let k := r.tail (r.mate y)
  let d := r.head (r.shift y)
  let S := r.sector a b d
  have q := r.shift_data m
  have u := r.inner_data m
  have ad : a ≠ d := by
    unfold a d
    rw [← q.2.2.1]
    exact r.tail_ne q.1
  have bd : b ≠ d := q.2.2.2.symm
  have arc : r.matrix a d = 1 := by
    unfold a d
    rw [← q.2.2.1]
    exact r.matrix_one.mpr (r.label_spec q.1).1
  have sub : S ⊆ r.fan d := filter_subset _ _
  have M (z : V) (hz : z ∈ S) : z ∈ active G x := (r.in_fan.mp (sub hz)).1
  have A (z : V) (hz : z ∈ S) : r.apart y z := by
    obtain ⟨p,v,w⟩ := r.sector_mem.mp hz
    have t := (r.in_fan.mp p).2
    exact r.apart_of m (M z hz) v w (t ▸ ad.symm) (t ▸ bd.symm)
  have B (z : V) (hz : z ∈ S) : r.inner z ∈ S := by
    obtain ⟨p,v,w⟩ := r.sector_mem.mp hz
    have t := r.inner_data (M z hz)
    exact r.sector_mem.mpr ⟨r.in_fan.mpr ⟨t.1,t.2.2.trans (r.in_fan.mp p).2⟩,
      by rwa [t.2.1],by rwa [t.2.1]⟩
  have H := r.cover_part m (S := S) (T := r.fan d) (fun _ hz => M _ hz) A B
    (fun z hz => r.mate_fan (sub hz))
  have P : 1 + hit G S (r.inner y) ≤ hit G (r.fan d) (r.inner y) + r.errors y := by
    by_cases q : r.Fault y
    · rw [errors,ite_eq_left q,add_comm]
      exact add_le_add_left (hit_sub sub) _
    · have h := r.sector_hit u.1
      rw [u.2.1,u.2.2,r.shift_inner m q] at h
      rw [errors,ite_eq_right q,add_zero]
      exact h
  have Q : hit G (r.fan d) (r.inner y) = hit G (r.fan d) y := by
    rw [r.fan_hit m ad bd,r.fan_hit u.1 (by rwa [u.2.1]) (by rwa [u.2.2]),u.2.1,u.2.2]
  have R := hit_sub (G := G) (y := r.mate y) sub
  rw [r.hit_mate m bd] at R
  rw [Q] at P
  have W : 1 + hit G S y ≤ hit G (r.fan d) y := r.sector_hit m
  have E := r.sector_card (r.tail_ne m) d
  have F := r.fan_hit m ad bd
  have N := add_nonneg (r.errors_nonneg y) (sum_nonneg (s := S) fun z _ => share_nonneg G x y z)
  change (Axis.charge r.matrix b k d : ℤ) ≤ _
  unfold Axis.charge
  unfold S a b k d at *
  split_ifs at R ⊢ <;> omega

end Root

end Conway99.Cells
