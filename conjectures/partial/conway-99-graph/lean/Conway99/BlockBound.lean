module

public import Conway99.MateColors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node}

namespace Root

variable (r : Root G x)

open Spots

variable {p q : Spot}

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

lemma fixed_target (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) (n : z ∈ r.fan 2) (t : r.tail z = r.tail y) :
    r.tail (r.mate z) = k := by
  have K : Remaining (r.tail z) i j k := by rwa [t]
  have C := f.colors m d a
  have E := (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ C.1 C.2
  rcases K.cases _ (f.others n) with h|h|h
  · have L := (f.colors n K.cycle h).2
    rw [f.color_symm d.ik.symm] at L
    exact (L E.symm).elim
  · have L := (f.colors n K.exchange h).2
    rw [f.color_symm d.jk.symm] at L
    exact (L E).elim
  · exact h

lemma aligned_unique (e : Ends i j) (m : y ∈ r.fan 2) (n : z ∈ r.fan 2)
    (p : r.Remote i j y) (q : r.Remote i j z) (u : r.projectedIndex i j y = r.location y)
    (v : r.projectedIndex i j z = r.location z) (w : r.location y = r.location z) : y = z := by
  have Y := f.shaded e p
  have Z := f.shaded e q
  have M := f.located (f.away m)
  rw [u,w] at Y
  rw [w] at M
  rw [v] at Z
  exact unique r.h (f.image_spec e _).2 M.symm Y.symm (f.located (f.away n)).symm Z.symm

lemma impossible : False := by
  have A : r.arc 3 2 := (f.arrows 3).mpr (by decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (r.cell 3 2).card by rw [r.cell_size A.1]; decide)
  have m := r.fan_of A hy
  obtain ⟨i,j,d⟩ := remain_of_ne (f.others m)
  let S := r.cell (r.tail y) 2
  have H (z : V) (hz : z ∈ S) :
      z ∈ r.fan 2 ∧ r.Remote i j z ∧ r.projectedIndex i j z = r.location z := by
    have B := (r.fan_info m).1
    have n := r.fan_of B hz
    have t := (r.labels B hz).1
    have D : Remaining (r.tail z) i j (r.tail (r.mate y)) := by rwa [t]
    exact ⟨n,f.away_pair n D.ij D.li.ne D.lj.ne,
      f.aligned n D (f.fixed_target m d rfl n t)⟩
  have J : Set.InjOn r.location S := by
    intro u hu v hv e
    obtain ⟨M,p,l⟩ := H u hu
    obtain ⟨N,q,w⟩ := H v hv
    exact f.aligned_unique d.ij M N p q l w e
  have L : S.image r.location = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_iff.mpr J,r.cell_size (r.fan_info m).1.1];decide)
  have T : r.location (r.mate y) ∈ S.image r.location := by rw [L];exact mem_univ _
  obtain ⟨z,hz,w⟩ := mem_image.mp T
  have n := r.mate_fan m
  have D := d.swap
  obtain ⟨M,p,b⟩ := H z hz
  have Z := f.aligned_unique d.ij M n p (f.away_pair n D.ij D.li.ne D.lj.ne) b
    (f.aligned n D (congrArg r.tail (r.mate_data (r.in_fan.mp m).1).2.1)) w
  exact d.lk.ne (((r.labels (r.fan_info m).1 hz).1.symm).trans (congrArg r.tail Z))

end FourAxes

theorem block_bound (h : r.matrix = Axis.blockMatrix) : 2 ≤ total G x := by
  obtain ⟨a,t⟩ := total_twice r.h x
  have := total_nonneg G x
  by_contra! p
  exact (r.four_axes (silent_zero (by omega)) h).impossible

end Root

end Conway99.Cells
