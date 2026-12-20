module

public import gromov.curved.many.rank
public import gromov.curved.many.board
public import gromov.curved.mixed.assemble

@[expose] public section

/-! With three losses five independent gradients suffice to prescribe the cubic response. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room Source)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

theorem five (F : Frame M ξ) (h : Room M ξ b c t 3) (hn : 9 ≤ n) :
    5 ≤ finrank K (F.space b c) := by
  let L := Fintype.linearCombination K (F.gradients b c)
  by_cases hi : Function.Injective L
  · change 5 ≤ finrank K (range L)
    rw [finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]
    decide
  have hh := Many.rank_if F h (by omega) hi
  omega

open Gromov.Curved.Conormal.Pencil (space realize_target)

theorem steer (h : Room A.mat ξ b c t 3) (hn : 9 ≤ n)
    {G : Form K} (hs : skew G) : G ∈ space B := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let w (a : Quadratic.I) : Vec n K := ∑ j, weights L a j • B.v j
  have hh (i : Cut) : w (fstCol i) = 0 ∧ w (sndCol i) = 0 := by
    apply (Many.change_basis B h).no_relation (by omega) (by omega)
    intro u
    have hu : L (B.target i u.val) ∈ (space B).map L := ⟨_,realize_target B (by omega) i u,rfl⟩
    rw [hz,Submodule.mem_bot,Board.target,map_add,map_smul,map_smul,read_pulse,read_pulse] at hu
    exact hu
  apply hL
  apply weights_zero (skew_zero B.v (five B.F (Many.change_basis B h) hn) (weights_skew L) ?_) hs
  intro i
  obtain ⟨a,rfl|rfl⟩ := columns i
  · exact (hh a).1
  exact (hh a).2

theorem raw_data (k : Bool) (hn : 9 ≤ n) (h : Room A.mat ξ b c t 3) (U : Data K) :
    ∃ v ∈ raw A, readData B k v = U := by
  obtain ⟨v,hv,he⟩ := steer B h hn (pack_skew k U)
  exact ⟨v,hv,(congrArg (extract k) he).trans (extract_pack k U)⟩


end Gromov.Curved.Conormal.Coupled
end
