module

public import Conway99.PrismBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def fork (a b c : ℤ) := if a = 2 then min b c else 0

def bare (a b c : ℤ) : ℤ := if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0

def forkWeight (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  fork (turn G x y z) (turn G y x z) (turn G z x y)

def bareWeight (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  bare (turn G x y z) (turn G y x z) (turn G z x y)

def bareTriples (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, bareWeight G x y z

def forks (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, forkWeight G x y z

lemma mutual_tip (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    z ∈ tips G y x ↔ y ∈ tips G z x := by
  constructor
  · intro l
    obtain ⟨yz,a,ha,za⟩ := mem_tips.mp l
    obtain ⟨ya,xa⟩ := mem_common.mp ha
    exact mem_tips.mpr ⟨yz.symm,a,mem_common.mpr ⟨za,xa⟩,ya⟩
  · intro l
    obtain ⟨zy,a,ha,ya⟩ := mem_tips.mp l
    obtain ⟨za,xa⟩ := mem_common.mp ha
    exact mem_tips.mpr ⟨zy.symm,a,mem_common.mpr ⟨ya,xa⟩,za⟩

lemma fork_bound (a b c u v w : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) (hc : 0 ≤ c ∧ c ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ b ∧ u ≤ c ∧ u ≤ a)
    (hv : 0 ≤ v ∧ v ≤ a ∧ v ≤ c ∧ v ≤ b)
    (hw : 0 ≤ w ∧ w ≤ a ∧ w ≤ b ∧ w ≤ c)
    (h₁ : a = 1 → b = 1 → c = 1 → u + v + w ≤ 1)
    (h₂ : b = 1 → c = 1 → w ≤ 0 ∨ u ≤ 0)
    (h₃ : c = 1 → a = 1 → u ≤ 0 ∨ v ≤ 0)
    (h₄ : a = 1 → b = 1 → v ≤ 0 ∨ w ≤ 0) :
    fork a b c + fork b c a + fork c a b + bare a b c ≤
      penalty a b c u v w + 2 * closed a b c := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  obtain ⟨_,_⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [penalty, double, closed, fork, bare] at h₁ h₂ h₃ h₄ ⊢ <;> omega

lemma incompatible_sum (h : G.IsSRGWith 99 14 1 2) (xz : z ∈ across G x)
    (ex : turn G x y z = 1) (ez : turn G z x y = 1) :
    middle G x y z ≤ 0 ∨ middle G x z y ≤ 0 := by
  by_contra! p
  exact incompatible h xz ((turn_symm h _ _ _).trans ex) ez p.1 p.2

lemma triple_fork (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (fz : z ∈ far G x y) :
    forkWeight G x y z + forkWeight G y z x + forkWeight G z x y + bareWeight G x y z ≤
      cost G x y z + 2 * closed (turn G x y z) (turn G y x z) (turn G z x y) := by
  obtain ⟨xz,yz,_⟩ := mem_far.mp fz
  have hu := middle_bounds h y z x
  have hv := middle_bounds h x z y
  rw [turn_symm h y z x,turn_symm h z y x] at hu
  rw [turn_symm h x z y] at hv
  unfold cost forkWeight bareWeight
  rw [turn_symm h y z x,turn_symm h z y x,turn_symm h x z y]
  refine fork_bound _ _ _ _ _ _ (turn_bounds h xy z) (turn_bounds h (reverse xy) z)
    (turn_bounds h (reverse xz) y) hu hv (middle_bounds h x y z) (one_middle h fz) ?_ ?_ ?_
  · intro b c
    rw [middle_symm G x y]
    exact incompatible_sum h yz b ((turn_symm h _ _ _).trans c)
  · intro c a
    rw [middle_symm G y z,middle_symm G x z]
    exact incompatible_sum h (reverse xz) ((turn_symm h _ _ _).trans c) ((turn_symm h _ _ _).trans a)
  · intro a b
    exact incompatible_sum h xy ((turn_symm h _ _ _).trans a) b

lemma cost_limit (h : G.IsSRGWith 99 14 1 2) :
    (∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, cost G x y z) + 9 * prisms G ≤ 99792 := by
  have k (x y : V) (xy : y ∈ across G x) :
      ∑ z ∈ far G x y, cost G x y z ≤
      (∑ z ∈ far G x y, deficit G x y z) - (∑ z ∈ far G x y, weight G x y z)
        + (12 - 9 * directions G x y) := by
    have e := sum_double h (reverse xy)
    rw [far_symm] at e
    unfold deficit
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib]
    linarith [sum_double h xy,product_sum h xy,weight_bound h xy]
  have K := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun _ hy => k _ _ hy
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    card_univ,h.card,count_across h,triple_sum h] at K
  unfold prisms
  omega

theorem fork_limit (h : G.IsSRGWith 99 14 1 2) :
    3 * forks G + bareTriples G + 9 * prisms G ≤ 99792 + 2 * triples G := by
  have K := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun y hy =>
    sum_le_sum (s := far G x y) fun _ hz => triple_fork h hy hz
  simp only [sum_add_distrib,← mul_sum] at K
  rw [← rotate_sum G (fun x y z => forkWeight G y z x), ← rotate_sum G (forkWeight G)] at K
  unfold forks bareTriples triples
  linarith [cost_limit h]

end Conway99.Diagonal
