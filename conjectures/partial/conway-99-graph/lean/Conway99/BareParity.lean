module

public import Conway99.CleanCell

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

open Spots

variable {p q : Spot}

def total (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ∑ y ∈ across G x, tally G x y

def Silent (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ∀ y ∈ across G x, ∀ z, share G x y z = 0

lemma total_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : 0 ≤ total G x :=
  sum_nonneg fun _ _ => tally_nonneg _ _ _

lemma silent_zero (h : total G x = 0) : Silent G x := by
  intro y m z
  have K := single_le_sum (f := tally G x) (fun _ _ => tally_nonneg _ _ _) m
  have L := single_le_sum (f := share G x y) (fun _ _ => share_nonneg _ _ _ _) (mem_univ z)
  rw [share_sum] at L
  unfold total at h
  have := share_nonneg G x y z
  omega

lemma share_reverse (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (n : z ∈ across G x) : share G x y z = share G x z y := by
  have E : z ∈ far G x y ↔ y ∈ far G x z := ⟨far_rotate m,far_rotate n⟩
  simp only [share,E,bareWeight,bare,turn_symm h x y z,and_comm]

lemma total_twice (h : G.IsSRGWith 99 14 1 2) (x : V) : ∃ t : ℤ, total G x = 2 * t := by
  let f := Fintype.equivFin V
  let w (y z : V) := if f y < f z then share G x y z else 0
  have K (y : V) (m : y ∈ across G x) (z : V) (n : z ∈ across G x) :
      share G x y z = w y z + w z y := by
    unfold w
    rcases lt_trichotomy (f y) (f z) with l | l | l
    · simp [l,not_lt.mpr l.le]
    · obtain rfl := f.injective l
      have N : y ∉ far G x y := fun p => (mem_across.mp (mem_far.mp p).2.1).1 rfl
      simp [share,N]
    · simp [l,not_lt.mpr l.le,share_reverse h m n]
  have E (y : V) (m : y ∈ across G x) :
      tally G x y = ∑ z ∈ across G x, (w y z + w z y) := by
    rw [← sum_congr rfl (K y m),← share_sum]
    symm
    exact sum_subset (subset_univ _) fun z _ nz => ite_eq_right (fun k => nz (mem_far.mp k).1)
  refine ⟨∑ y ∈ across G x, ∑ z ∈ across G x, w y z,?_⟩
  rw [total,sum_congr rfl E,two_mul]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun y z => w z y)]

lemma silent_hit (s : Silent G x) (xy : y ∈ across G x) (xz : z ∈ across G x)
    (d : r.apart y z) (n : ¬G.Adj y z) (p : turn G z x y = 0) : 0 < turn G y x z := by
  obtain ⟨i,j,b,c,a,rfl⟩ := r.represent xy
  have m := r.belongs i j b c
  have I := d i ((r.cell_uses a m).mpr (Or.inl rfl))
  have J := d j ((r.cell_uses a m).mpr (Or.inr rfl))
  have E (u : Bool) : ¬G.Adj z (r.pt i u) := fun h => I ⟨u,h⟩
  have F (u : Bool) : ¬G.Adj z (r.pt j u) := fun h => J ⟨u,h⟩
  have w : z ∈ far G x (r.point i j b c) := by
    refine mem_far.mpr ⟨xz,mem_across.mpr ⟨fun h => E b (h ▸ (r.sides a b c).2.1),n⟩,?_⟩
    intro k hk
    rw [(r.coords a b c).2,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact E _
    · exact F _
  have u : turn G x (r.point i j b c) z = 0 := by
    refine hit_zero fun k hk => ?_
    rw [r.point_tips a,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact E _
    · exact F _
  have t := s _ xy z
  have := (turn_bounds r.h (reverse xy) z).1
  by_contra! h
  have y0 : turn G (r.point i j b c) x z = 0 := by omega
  simp [share,w,bareWeight,bare,p,u,y0] at t

end Root

end Conway99.Cells
