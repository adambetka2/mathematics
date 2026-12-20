module

public import gromov.curved.pencil.raw
public import gromov.curved.pencil.board
public import gromov.curved.pencil.separate

@[expose] public section

/-! The span of the pure cubic responses contains every skew form before imposing the last restriction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

theorem steer (h : Almost A.mat ξ b c t budget) (hn : 7 ≤ n)
    {G : Form K} (hs : skew G) : G ∈ space B := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let w (a : Quadratic.I) : Vec n K := ∑ j, weights L a j • B.v j
  have hh (i : Cut) : w (fstCol i) = 0 ∧ w (sndCol i) = 0 := by
    apply (change_basis B h).no_relation hn
    intro u
    have hu : L (B.target i u.val) ∈ (space B).map L := ⟨_,realize_target B hn i u,rfl⟩
    rw [hz,Submodule.mem_bot,Board.target,map_add,map_smul,map_smul,read_pulse,read_pulse] at hu
    exact hu
  apply hL
  apply weights_zero (skew_zero B.v (rank B.F (change_basis B h) hn) (weights_skew L) ?_) hs
  intro i
  obtain ⟨a,rfl|rfl⟩ := columns i
  · exact (hh a).1
  exact (hh a).2

omit [CharZero K] in
lemma skew_plane (a b : K) : skew (plane a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [plane]

omit [CharZero K] in
lemma linear_plane (a b : K) :
    a • plane (1 : K) 0 + b • plane 0 1 = plane a b := by
  funext i j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,plane]
  split_ifs <;> simp

end Gromov.Curved.Conormal.Pencil
end
