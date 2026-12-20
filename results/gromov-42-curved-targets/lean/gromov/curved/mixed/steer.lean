module

public import gromov.curved.mixed.board
public import gromov.curved.mixed.rank

@[expose] public section

/-! Every skew form occurs as an unrestricted cubic response. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (space realize_target)

theorem steer (h : Gap A.mat ξ b c t) (hn : 8 ≤ n)
    {G : Form K} (hs : skew G) : G ∈ space B := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let w (a : Quadratic.I) : Vec n K := ∑ j, weights L a j • B.v j
  have hh (i : Cut) : w (fstCol i) = 0 ∧ w (sndCol i) = 0 := by
    apply (change_basis B h).no_relation hn
    intro u
    have hu : L (B.target i u.val) ∈ (space B).map L := ⟨_,realize_target B (by omega) i u,rfl⟩
    rw [hz,Submodule.mem_bot,Board.target,map_add,map_smul,map_smul,read_pulse,read_pulse] at hu
    exact hu
  apply hL
  apply weights_zero (skew_zero B.v (rank B.F (change_basis B h) hn) (weights_skew L) ?_) hs
  intro i
  obtain ⟨a,rfl|rfl⟩ := columns i
  · exact (hh a).1
  exact (hh a).2


end Gromov.Curved.Conormal.Mixed
end
