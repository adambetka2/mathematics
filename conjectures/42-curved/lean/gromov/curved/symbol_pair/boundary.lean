module

public import gromov.curved.symbol_pair.line
public import gromov.curved.coisotropic.alternative

@[expose] public section

/-! Every obstruction on the first remaining even boundary would have to move. The stable alternative is impossible for all dimensions through this boundary. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
open Gromov.Curved.Conormal.Pencil (Almost CanMove plane can_move)
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
variable {ν : Type} [Fintype ν] {d : ℕ}
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)

include B in
theorem impossible_almost {budget : ℕ} (hn : 7 ≤ n) (hq : 0 < q)
    {b c : Adapter.Sym n K} {t : SymSlot n}
    (h : Almost A.mat ξ b c t budget) (hf : Slice.Freedom p ξ budget)
    (hj : ∀ F ∈ ann n q, eval₂Hom p ξ F = 0) : False := by
  have hd := can_move B hn hq h hf
  have hz : ∃ i j, B.omegaForm i j ≠ 0 := by
    obtain ⟨δ,a,c,hn',hδ⟩ := hd
    by_contra! hh
    have hu := hδ 0 4
    have hv := hδ 1 5
    simp [hh,plane] at hu hv
    exact hn'.elim (fun h => h hu.symm) (fun h => h hv.symm)
  obtain ⟨z,hz',ht⟩ := obstruction_all (span B) B.determinant (frozen_gen B)
    (relations B) B.zero_six hj hz
  exact hz' (plane_test hd ht)

theorem no_persistent (hn : 8 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 2) : ¬ Coisotropic.Persistent n q := by
  rintro ⟨E,hE,_,r,z,μ,hμ,N,hs,hm,hI,⟨j,hj⟩,hz,hf,_,_,_,hl,hv,_⟩
  have hJ : ∀ F ∈ ann n q, eval₂Hom r z F = 0 := fun _ h => hl h
  by_cases hu : n + 2 * slots n ≤ 2 * (q+2) + 1
  · obtain ⟨b,c,t,ht⟩ := tight (by omega) hq hu hm hj hJ N
    obtain ⟨_,⟨C⟩⟩ := ht.board (by omega)
    exact impossible C (by omega) ht hf hJ
  obtain ⟨u,v,t,h⟩ := N.pairs_of hq hz (slow hm hJ) (fun s => hl (hv s))
  have hg := hf.fixed N
  have hc := h.either.resolve_right (fun he =>
    h.fixed_simple hz he (Coisotropic.relax (by omega) hg) (hq.trans_le N.count))
  have ha : Almost N.mat z u v t (n-1) := by
    refine ⟨h,hc,hz,?_,hg⟩
    have := N.count
    have := h.fixed_double hz hc hg
    omega
  obtain ⟨_,⟨C⟩⟩ := ha.board (by omega)
  exact impossible_almost C (by omega) (by omega) ha hf hJ

theorem only_moving (hn : 0 < n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 2) (h : ¬Case42 n q) :
    n + 2 * slots n = 2 * (q+2) + 2 ∧ Coisotropic.Moving n q := by
  obtain ⟨h8,hr,ha⟩ := Coisotropic.alternative hn hq h
  exact ⟨by omega,ha.resolve_left (no_persistent h8 hq h2)⟩

theorem eight_moving (h : ¬Case42 8 37) : Coisotropic.Moving 8 37 :=
  (only_moving (by decide) (by decide) (by decide) h).2

end Gromov.Curved.Conormal.SymbolPair
end
