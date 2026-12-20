module

public import gromov.curved.reorder.move

@[expose] public section

/-! Apply the strengthened obstruction count to both cases of the conormal construction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Reorder

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)
open Gromov.Curved.Conormal.Many (localRow acts atom_mem split_plane produce reselect room Room)

open Ambient.Graded SymbolPair in
theorem no_persistent (hn : 10 ≤ n) (hq : slots n + 3 ≤ q)
    (h3 : n ≤ 4 * (q - slots n) + 3) (h4 : n < 3 * (q - slots n + 3)) : ¬ Coisotropic.Persistent n q := by
  rintro ⟨E,hE,_,r,z,μ,hμ,N,_,hm,_,_,hz,hf,_,_,_,hl,hv,_⟩
  have hj : ∀ F ∈ ann n q, eval₂Hom r z F = 0 := fun _ h => hl h
  obtain ⟨u,v,t,h⟩ := N.pairs_of (by omega) hz (slow hm hj) (fun s => hl (hv s))
  have hg : Slice.Freedom r z := Many.expand (budget := n-1) hf (by omega)
  have hc := h.either.resolve_right (fun he =>
    h.fixed_simple hz he (hg.fixed N) ((show slots n < q by omega).trans_le N.count))
  have ha := room (loss := n - 2 * (q - slots n + 2)) (by omega) (by omega) (by omega) h hc hz (hg.fixed N)
  obtain ⟨d,B,hd⟩ := can_move ha (by omega) (by omega) (by omega) hg
  have hz : ∃ i j, B.omegaForm i j ≠ 0 := by
    obtain ⟨δ,a,c,hn',hδ⟩ := hd
    by_contra! hh
    have hu := hδ 0 4
    have hv := hδ 1 5
    simp [hh,plane] at hu hv
    exact hn'.elim (fun h => h hu.symm) (fun h => h hv.symm)
  obtain ⟨z,hz',ht⟩ := obstruction_all (SymbolPair.span B) B.determinant (frozen_gen B)
    (relations B) B.zero_six hj hz
  exact hz' (plane_test hd ht)


theorem no_moving (hn : 10 ≤ n) (hq : slots n + 3 ≤ q)
    (h3 : n ≤ 4 * (q - slots n) + 3) (h4 : n < 3 * (q - slots n + 3)) (hd : Slice.Defect n q) : False := by
  obtain ⟨L,hL,_,r,z,μ,hμ,N,u,v,k,hf,hz,huv,hv,Q,hQ,hl⟩ := hd
  have ha := room (loss := n - 2 * (q - slots n + 2)) (by omega) (by omega) (by omega) huv hv hz (hf.fixed N)
  obtain ⟨d,C,hc⟩ := can_move ha (by omega) (by omega) (by omega) hf
  have hp := Slice.prime (horizontal q) hQ.1.1
  have hm := C.minors hp hl (fun F hF => hF.vanishes system commute hQ)
  exact Pencil.eliminate hp hl (fun _ hF _ hG =>
    Vanishes.bracket hF hG hQ.1.1 commute) hm C.zero_six hc



end Gromov.Curved.Conormal.Reorder
end
