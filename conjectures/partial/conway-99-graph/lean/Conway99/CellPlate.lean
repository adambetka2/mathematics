module

public import Conway99.CellRouting

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

def side (i : Node) := ({r.pt i true, r.pt i false} : Finset V)

def frame (i j : Node) := r.side i ∪ r.side j

noncomputable def plate (i j : Node) := insert x (r.frame i j ∪ r.cell i j)

noncomputable def vec (i j : Node) := deviation G (r.plate i j)

lemma side_mem : y ∈ r.side i ↔ ∃ s, r.pt i s = y := by
  simp [side,eq_comm,or_comm]

lemma sign_mem : r.pt i s ∈ r.side j ↔ i = j := by
  rw [r.side_mem]
  constructor
  · rintro ⟨u,h⟩
    exact (r.inj h).1.symm
  · rintro rfl
    exact ⟨s,rfl⟩

lemma side_ne (i : Node) : r.pt i true ≠ r.pt i false :=
  fun p => (by decide : true ≠ false) (r.inj p).2

lemma frame_sub (i j : Node) : r.frame i j ⊆ G.neighborFinset x := by
  intro y m
  rw [SimpleGraph.mem_neighborFinset]
  rcases mem_union.mp m with q | q <;> obtain ⟨s,rfl⟩ := r.side_mem.mp q <;> exact r.touch _ _

lemma frame_size (ij : i ≠ j) : (r.frame i j).card = 4 := by
  have E : Disjoint (r.side i) (r.side j) := by
    refine disjoint_left.mpr fun y a b => ?_
    obtain ⟨s,rfl⟩ := r.side_mem.mp a
    exact ij (r.sign_mem.mp b)
  rw [frame, card_union_of_disjoint E,side,side,card_pair (r.side_ne i),card_pair (r.side_ne j)]

lemma plate_split (ij : i ≠ j) (f : V → ℤ) :
    ∑ y ∈ r.plate i j, f y = f x + ((∑ y ∈ r.frame i j, f y) + ∑ y ∈ r.cell i j, f y) := by
  have q : x ∉ r.frame i j ∪ r.cell i j := by
    rw [mem_union]
    rintro (a|a)
    · exact ((G.mem_neighborFinset _ _).mp (r.frame_sub i j a)).ne rfl
    · exact (mem_across.mp (r.cell_across ij a)).1 rfl
  have d : Disjoint (r.frame i j) (r.cell i j) :=
    disjoint_left.mpr fun _ a b => (mem_across.mp (r.cell_across ij b)).2
      ((G.mem_neighborFinset _ _).mp (r.frame_sub _ _ a))
  rw [plate,sum_insert q,sum_union d]

lemma plate_size (ij : i ≠ j) : (r.plate i j).card = 9 := by
  have n := r.plate_split ij (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, r.frame_size ij,r.cell_size ij] at n
  omega

lemma vec_root (ij : i ≠ j) : r.vec i j x = 0 := by
  have k : hit G (r.cell i j) x = 0 := hit_zero fun _ hy => (mem_across.mp (r.cell_across ij hy)).2
  have f : hit G (r.frame i j) x = 4 := by rw [hit_all (r.frame_sub i j), r.frame_size ij]; rfl
  unfold vec deviation hit
  rw [r.plate_split ij]
  unfold hit at k f
  rw [k,f]
  simp [mark,plate,edge]

lemma frame_contact (i j k : Node) (s : Bool) :
    hit G (r.frame i j) (r.pt k s) = mark (r.frame i j) (r.pt k s) := by
  have e : r.frame i j ∩ G.neighborFinset (r.pt k s) =
      (r.frame i j).filter (· = r.pt k (!s)) := by
    ext y
    simp only [mem_inter,SimpleGraph.mem_neighborFinset,mem_filter]
    refine and_congr_right fun hy => ⟨fun p => ?_,fun d => d.symm ▸ r.flip _ _⟩
    exact unique r.h (r.touch k s) ((G.mem_neighborFinset _ _).mp (r.frame_sub _ _ hy)) p
      (r.touch _ _) (r.flip _ _)
  rw [hit_eq,e]
  by_cases a : k = i ∨ k = j
  · have u : r.pt k (!s) ∈ r.frame i j := by simpa only [frame,mem_union,sign_mem] using a
    have v : r.pt k s ∈ r.frame i j := by simpa only [frame,mem_union,sign_mem] using a
    simp [filter_eq',u,mark,v]
  · have u : r.pt k (!s) ∉ r.frame i j := by simpa only [frame,mem_union,sign_mem] using a
    have v : r.pt k s ∉ r.frame i j := by simpa only [frame,mem_union,sign_mem] using a
    simp [filter_eq',u,mark,v]

lemma cell_sum (ij : i ≠ j) (f : V → ℤ) :
    ∑ y ∈ r.cell i j, f y = ∑ s : Bool, ∑ t : Bool, f (r.point i j s t) := by
  have p : Function.Injective (fun t : Bool × Bool => r.point i j t.1 t.2) := by
    rintro ⟨s,t⟩ ⟨e,f⟩ a
    exact Prod.ext (r.point_inj ij a).1 (r.point_inj ij a).2
  rw [cell,sum_image p.injOn,Fintype.sum_prod_type]

lemma cell_contact (ij : i ≠ j) (k : Node) (s : Bool) :
    hit G (r.cell i j) (r.pt k s) = 2 * mark (r.frame i j) (r.pt k s) := by
  rw [hit,r.cell_sum ij]
  simp_rw [Rigidity.symm (G := G) (r.pt k s)]
  simp only [Fintype.sum_bool,edge,r.point_adj ij,mark,frame,mem_union,r.sign_mem]
  by_cases ki : k = i
  · subst k
    cases s <;> simp [ij]
  by_cases kj : k = j
  · subst k
    cases s <;> simp [ki]
  simp [ki,kj]

lemma vec_first (ij : i ≠ j) (xa : G.Adj x a) : r.vec i j a = 0 := by
  obtain ⟨k,s,rfl⟩ := r.onto _ xa
  have q : r.pt k s ∉ r.cell i j :=
    fun m => (mem_across.mp (r.cell_across ij m)).2 xa
  have a : mark (r.plate i j) (r.pt k s) = mark (r.frame i j) (r.pt k s) := by
    simp [mark,plate,xa.ne.symm,q]
  have b := r.frame_contact i j k s
  have c := r.cell_contact ij k s
  unfold vec deviation
  rw [a,hit,r.plate_split ij,show edge G (r.pt k s) x = 1 by simp [edge,xa.symm]]
  unfold hit at b c
  omega

lemma vec_off (ij : i ≠ j) (xy : y ∉ across G x) : r.vec i j y = 0 := by
  by_cases e : x = y
  · subst y
    exact r.vec_root ij
  exact r.vec_first ij (by by_contra n; exact xy (mem_across.mpr ⟨e,n⟩))

end Root

end Conway99.Cells
