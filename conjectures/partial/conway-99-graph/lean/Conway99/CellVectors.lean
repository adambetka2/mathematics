module

public import Conway99.CellPlate

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

instance usesDec (i : Node) (y : V) : Decidable (r.uses i y) := by
  unfold uses
  infer_instance

def indicator (i : Node) (y : V) : ℤ := if r.uses i y then 1 else 0

lemma side_hit (xy : y ∈ across G x) (i : Node) :
    hit G (r.side i) y = r.indicator i y := by
  rw [hit,side,sum_pair (r.side_ne i)]
  have n : ¬ (G.Adj y (r.pt i true) ∧ G.Adj y (r.pt i false)) :=
    fun p => (by decide : true ≠ false) (r.sign_unique xy p.1 p.2)
  simp only [edge, indicator, uses,Bool.exists_bool]
  split_ifs <;> first | omega | tauto

lemma frame_hit (ij : i ≠ j) (xy : y ∈ across G x) :
    hit G (r.frame i j) y = r.indicator i y + r.indicator j y := by
  have E : Disjoint (r.side i) (r.side j) := by
    refine disjoint_left.mpr fun y a b => ?_
    obtain ⟨s,rfl⟩ := r.side_mem.mp a
    exact ij (r.sign_mem.mp b)
  rw [← r.side_hit xy,← r.side_hit xy,hit,frame,sum_union E]
  rfl

lemma vec_eq (ij : i ≠ j) (xy : y ∈ across G x) :
    r.vec i j y = r.indicator i y + r.indicator j y + hit G (r.cell i j) y -
      3 * mark (r.cell i j) y - 1 := by
  have n : y ∉ r.frame i j :=
    fun a => (mem_across.mp xy).2 ((G.mem_neighborFinset _ _).mp (r.frame_sub i j a))
  have a : mark (r.plate i j) y = mark (r.cell i j) y := by
    simp [mark,plate,n,(mem_across.mp xy).1.symm]
  unfold vec deviation
  rw [a,hit,r.plate_split ij,show edge G y x = 0 by simp [edge,(mem_across.mp (reverse xy)).2],
    zero_add, ← r.frame_hit ij xy]
  rfl

lemma vec_disjoint (ij : i ≠ j) (xy : y ∈ across G x)
    (a : ¬ r.uses i y) (b : ¬ r.uses j y) :
    r.vec i j y = hit G (r.cell i j) y - 1 := by
  have n : y ∉ r.cell i j := fun m => a ((r.cell_uses ij m).mpr (Or.inl rfl))
  rw [r.vec_eq ij xy]
  simp [indicator,a,b,mark,n]

lemma vec_touch (ij : i ≠ j) (xy : y ∈ across G x)
    (a : r.uses i y ∨ r.uses j y) (n : y ∉ r.cell i j) :
    r.vec i j y = hit G (r.cell i j) y := by
  have b : ¬ (r.uses i y ∧ r.uses j y) := fun c => n (r.cell_of_uses xy ij c.1 c.2)
  rw [r.vec_eq ij xy, mark_zero _ n]
  rcases a with t|t
  · have u : ¬ r.uses j y := fun q => b ⟨t,q⟩
    simp [indicator,t,u]
  · have u : ¬ r.uses i y := fun q => b ⟨q,t⟩
    simp [indicator,t,u]

lemma vec_inside (ij : i ≠ j) (hy : y ∈ r.cell i j) :
    r.vec i j y = hit G (r.cell i j) y - 2 := by
  rw [r.vec_eq ij (r.cell_across ij hy)]
  simp [indicator,r.cell_uses ij hy,mark,hy]
  ring

lemma deviation_pair {S T : Finset V} (h : G.IsSRGWith 99 14 1 2) (sz : T.card = 9) :
    ∑ y, deviation G S y * deviation G T y = -7 * ∑ y ∈ S, deviation G T y := by
  have e : (∑ y, hit G S y * deviation G T y) = -4 * ∑ y ∈ S, deviation G T y := by
    simp only [hit,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp_rw [Rigidity.symm (G := G) _ s]
    simp only [edge,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [show univ.filter (G.Adj s) = G.neighborFinset s by ext; simp]
    exact deviation_equation h sz s
  have m : (∑ y, mark S y * deviation G T y) = ∑ y ∈ S, deviation G T y := by
    simp only [mark,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  calc
    _ = (∑ y, hit G S y * deviation G T y) - 3 * (∑ y, mark S y * deviation G T y) -
        ∑ y, deviation G T y := by
      rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold deviation;ring
    _ = _ := by rw [e,m,sum_deviation h sz];ring

lemma gram (ij : i ≠ j) (kl : k ≠ l) :
    (∑ y, r.vec i j y * r.vec k l y) = -7 * ∑ y ∈ r.cell i j, r.vec k l y := by
  rw [vec,vec,deviation_pair r.h (r.plate_size kl),r.plate_split ij]
  have e : ∑ y ∈ r.frame i j, r.vec k l y = 0 :=
    sum_eq_zero fun y m => r.vec_first kl ((G.mem_neighborFinset _ _).mp (r.frame_sub _ _ m))
  unfold vec at e
  rw [e, zero_add,show deviation G (r.plate k l) x = 0 from r.vec_root kl,zero_add]

end Root

end Conway99.Cells
