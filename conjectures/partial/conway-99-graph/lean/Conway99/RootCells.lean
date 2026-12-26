module

public import Conway99.CellFlips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

section

variable {full : Bool} (r : Root G x full)

noncomputable def cell (i j : Node) : Finset V :=
  univ.image fun p : Bool × Bool => r.point i j p.1 p.2

def uses (i : Node) (y : V) := ∃ s, G.Adj y (r.pt i s)

lemma mem_cell : y ∈ r.cell i j ↔ ∃ s t, r.point i j s t = y := by
  simp [cell]

lemma belongs (i j : Node) (s t : Bool) : r.point i j s t ∈ r.cell i j :=
  r.mem_cell.mpr ⟨s,t,rfl⟩

lemma swap_cell (i j : Node) : r.cell i j = r.cell j i := by
  ext y
  simp only [mem_cell]
  constructor <;> rintro ⟨s,t,rfl⟩ <;> exact ⟨t,s,r.point_swap _ _ _ _⟩

lemma cell_size (ij : i ≠ j) : (r.cell i j).card = 4 := by
  have p : Function.Injective (fun t : Bool × Bool => r.point i j t.1 t.2) := by
    rintro ⟨s,t⟩ ⟨e,f⟩ a
    exact Prod.ext (r.point_inj ij a).1 (r.point_inj ij a).2
  rw [cell,card_image_of_injective _ p]
  decide

lemma cell_across (ij : i ≠ j) (hy : y ∈ r.cell i j) : y ∈ across G x := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  exact (r.coords ij s t).1

lemma cell_uses (ij : i ≠ j) (hy : y ∈ r.cell i j) :
    r.uses k y ↔ k = i ∨ k = j := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  simp [uses,r.point_adj ij,exists_or]

lemma cell_of_uses (xy : y ∈ across G x) (ij : i ≠ j) (a : r.uses i y)
    (b : r.uses j y) : y ∈ r.cell i j := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  exact r.mem_cell.mpr ⟨s,t,r.point_eq ij (mem_across.mp xy).1.symm u v⟩

lemma uses_cell (xy : y ∈ across G x) (a : r.uses i y) :
    ∃ j, i ≠ j ∧ y ∈ r.cell i j := by
  obtain ⟨j,k,s,t,d,rfl⟩ := r.represent xy
  have m := r.belongs j k s t
  rcases (r.cell_uses d m).mp a with rfl | rfl
  · exact ⟨_,d,m⟩
  · exact ⟨_,d.symm, by rwa [r.swap_cell]⟩

lemma cell_eq_or (ij : i ≠ j) (kl : k ≠ l) (y₁ : y ∈ r.cell i j) (y₂ : y ∈ r.cell k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have p := (r.cell_uses kl y₂ (k := i)).mp ((r.cell_uses ij y₁).mpr (Or.inl rfl))
  have q := (r.cell_uses kl y₂ (k := j)).mp ((r.cell_uses ij y₁).mpr (Or.inr rfl))
  rcases p with rfl | rfl <;> rcases q with rfl | rfl <;> simp_all

end

variable (r : Root G x)

lemma arc_unique (a : r.arc i j) (b : r.arc k l) (y₁ : y ∈ r.cell i j)
    (y₂ : y ∈ r.cell k l) : i = k ∧ j = l := by
  rcases r.cell_eq_or a.1 b.1 y₁ y₂ with u | ⟨rfl,rfl⟩
  · exact u
  · exact (r.oriented a b).elim

lemma single_mem (a : r.arc i j) (hy : y ∈ r.cell i j) :
    y ∈ (across G x).filter (fun y => directions G x y = 1) := by
  refine mem_filter.mpr ⟨r.cell_across a.1 hy,?_⟩
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  exact r.one_direction a s t

noncomputable def active (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  (across G x).filter (fun y => directions G x y = 1)

lemma active_iff : y ∈ active G x ↔ ∃ i j, r.arc i j ∧ y ∈ r.cell i j := by
  constructor
  · intro l
    obtain ⟨xy,dir⟩ := mem_filter.mp l
    obtain ⟨i,j,s,t,d,rfl⟩ := r.represent xy
    rcases (r.single_iff d s t).mp dir with a | b
    · exact ⟨i,j,a,r.belongs _ _ _ _⟩
    · exact ⟨j,i,b,by rw [r.swap_cell]; exact r.belongs _ _ _ _⟩
  · rintro ⟨i,j,a,m⟩
    exact r.single_mem a m

noncomputable def matrix : Axis.Matrix7 := fun i j => if r.arc i j then 1 else 0

lemma matrix_one : r.matrix i j = 1 ↔ r.arc i j := by simp [matrix]

lemma matrix_oriented (i j : Node) : r.matrix i j + r.matrix j i ≤ 1 := by
  by_cases a : r.arc i j
  · simp [matrix,a,r.oriented a]
  · simp [matrix,a]
    split <;> decide

def permute (p : Equiv.Perm Node) : Root G x where
  h := r.h
  cover := r.cover
  pt i := r.pt (p i)
  touch _ := r.touch _
  flip _ := r.flip _
  inj h := ⟨p.injective (r.inj h).1,(r.inj h).2⟩
  onto a ha := by
    obtain ⟨i,s,e⟩ := r.onto _ ha
    exact ⟨p.symm i,s,by rwa [p.apply_symm_apply]⟩

lemma permute_matrix (p : Equiv.Perm Node) :
    (r.permute p).matrix = Axis.relabel r.matrix p := by
  have eq (i j : Node) (s t : Bool) :
      (r.permute p).point i j s t = r.point (p i) (p j) s t := by
    by_cases ij : i = j
    · simp [point,ij]
    obtain ⟨n,u,v⟩ := (r.permute p).sides ij s t
    exact (r.point_eq (p.injective.ne ij) n u v).symm
  funext i j
  simp only [matrix,Axis.relabel,arc,bond,eq,p.injective.ne_iff]

include r in
lemma sorted_root : ∃ q : Root G x, Axis.Sorted q.matrix := by
  obtain ⟨p,hp⟩ := Axis.sorted_labelling r.matrix (by simp [Node])
  exact ⟨r.permute p, by rwa [r.permute_matrix]⟩

end Root

end Conway99.Cells
