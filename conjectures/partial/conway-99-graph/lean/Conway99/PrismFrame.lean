module

public import Conway99.Opposite
public import Conway99.NineMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def frame (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  insert x (insert y (insert z (common G x y ∪ (tips G x y ∪ tips G y x))))

lemma mem_frame : u ∈ frame G x y z ↔
    u = x ∨ u = y ∨ u = z ∨ u ∈ common G x y ∨ u ∈ tips G x y ∨ u ∈ tips G y x := by
  simp only [frame, mem_insert, mem_union]

lemma frame_sum (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) (f : V → ℤ) :
    ∑ i ∈ frame G x y z, f i = f x + (f y + (f z + ((∑ i ∈ common G x y, f i) +
      ((∑ i ∈ tips G x y, f i) + ∑ i ∈ tips G y x, f i)))) := by
  obtain ⟨xz,yz,_⟩ := mem_far.mp fz
  have hd : Disjoint (common G x y) (tips G x y ∪ tips G y x) :=
    disjoint_union_right.mpr ⟨common_tips h xy,by rw [common_symm]; exact common_tips h (reverse xy)⟩
  have nx := mem_across.mp xy
  have ny := mem_across.mp (reverse xy)
  have ex := mem_across.mp xz
  have ey := mem_across.mp yz
  unfold frame
  rw [sum_insert (by simp [nx.1, ex.1, ny.2]), sum_insert (by simp [ey.1,nx.2]),
    sum_insert (by simp [ex.2,ey.2]), sum_union hd, sum_union (tips_disjoint h xy)]

lemma frame_size (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) : (frame G x y z).card = 9 := by
  have e := frame_sum h xy fz (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, two h xy, tips_card h xy, tips_card h (reverse xy)] at e
  omega

lemma frame_hit (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) (u : V) :
    hit G (frame G x y z) u = edge G x u + (edge G y u + (edge G z u +
      (hit G (common G x y) u + (hit G (tips G x y) u + hit G (tips G y x) u)))) := by
  unfold hit
  rw [frame_sum h xy fz, Rigidity.symm u x, Rigidity.symm u y, Rigidity.symm u z]

lemma frame_corner (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) : hit G (frame G x y z) x = 4 := by
  have e : hit G (tips G y x) x = 0 := hit_zero fun _ hv => tip_private h (reverse xy) hv
  rw [frame_hit h xy fz, e, hit_all (tips_sub G x y), hit_all (common_sub G x y), tips_card h xy,
    two h xy]
  simp [edge,(mem_across.mp (reverse xy)).2,(mem_across.mp (reverse (mem_far.mp fz).1)).2]

lemma frame_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    frame G x y z = frame G y x z := by
  unfold frame
  rw [insert_comm, common_symm, union_comm (tips G x y)]

lemma frame_common (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) (ha : a ∈ common G x y) : hit G (frame G x y z) a = 4 := by
  have ht := tips_at_common h (show a ∈ common G y x by rwa [common_symm])
  rw [frame_hit h xy fz, ht, tips_at_common h ha, hit_zero (fun b hb => independent h xy ha hb)]
  simp [edge, (mem_common.mp ha).1, (mem_common.mp ha).2, (mem_far.mp fz).2.2 a ha]

lemma frame_tip (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) (p : directions G x y = 2) (hu : u ∈ tips G x y) :
    hit G (frame G x y z) u = 3 + edge G z u := by
  rw [frame_hit h xy fz, all_linked h xy p hu,
    hit_zero (fun v hv => tips_independent h xy hu hv), tip_hit h (mem_tips.mp hu).1]
  rw [show edge G x u = 1 by simp [edge,(mem_tips.mp hu).1],
    show edge G y u = 0 by simp [edge,tip_private h xy hu], show mark (tips G x y) u = 1 by simp [mark,hu]]
  ring

lemma frame_opposite (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) (q : common G x z = tips G x y) :
    hit G (frame G x y z) z = 2 + turn G y x z := by
  rw [frame_hit h xy fz, hit_zero (mem_far.mp fz).2.2]
  have L := (full_turn h xy (mem_far.mp fz).1).mpr q
  unfold turn at *
  simp [edge, L, (mem_across.mp (mem_far.mp fz).1).2, (mem_across.mp (mem_far.mp fz).2.1).2]

lemma frame_mass (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (fz : z ∈ far G x y) (p : directions G x y = 2) (q : common G x z = tips G x y) :
    mass G (frame G x y z) (frame G x y z) = 32 + 2 * turn G y x z := by
  have f' : z ∈ far G y x := by rwa [far_symm]
  have d : directions G y x = 2 := by rwa [direction_symm]
  have y4 : hit G (frame G x y z) y = 4 := by rw [frame_symm]; exact frame_corner h (reverse xy) f'
  have k (v : V) (hv : v ∈ tips G y x) : hit G (frame G x y z) v = 3 + edge G z v := by
    rw [frame_symm]
    exact frame_tip h (reverse xy) f' d hv
  rw [mass, frame_sum h xy fz, frame_corner h xy fz, y4, frame_opposite h xy fz q,
    sum_congr rfl fun _ ha => frame_common h xy fz ha,
    sum_congr rfl fun _ hu => frame_tip h xy fz p hu, sum_congr rfl k,
    sum_add_distrib, sum_add_distrib]
  have l := (full_turn h xy (mem_far.mp fz).1).mpr q
  simp only [sum_const, two h xy, tips_card h xy, tips_card h (reverse xy), nsmul_eq_mul]
  unfold turn hit at *
  rw [l]
  ring

end Conway99.Diagonal
