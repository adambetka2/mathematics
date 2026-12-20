module

public import gromov.curved.pencil.lift
public import gromov.curved.symbol_pair.persistent

@[expose] public section

/-! Exclude the moving defect with one restriction left over and join it to the persistent case. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

theorem can_move (hn : 7 ≤ n) (hq : 0 < q)
    (h : Almost A.mat ξ b c t budget) (hf : Slice.Freedom p ξ budget) : CanMove B.omegaForm := by
  obtain ⟨u,hu,heu⟩ := Pencil.steer B h hn (skew_plane 1 0)
  obtain ⟨v,hv,hev⟩ := Pencil.steer B h hn (skew_plane 0 1)
  let S := samples (brackets B)
  obtain ⟨x,y,δ,hxy,hi,hδ⟩ := lift_pair hq h hf hu hv (fun j : ↥S => j.val)
  refine ⟨δ,x,y,hxy,fun i j => ?_⟩
  have he : reads B (x • u + y • v) = plane x y := by
    rw [map_add,map_smul,map_smul,heu,hev,linear_plane]
  exact (atSymbol_field (F := brackets B) (v := x • u + y • v) δ hi
    (fun f hm => hδ ⟨f,hm⟩) i j).trans (congrFun (congrFun he i) j)

theorem exclude (hn : 7 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 1) (hd : Slice.Defect n q) : False := by
  by_cases hh : n + 2 * slots n ≤ 2 * (q+2)
  · exact Quadratic.exclude (by omega) hh hd
  obtain ⟨L,hL,_,r,z,μ,hμ,N,u,v,k,hf,hz,huv,hv,Q,hQ,hl⟩ := hd
  have ht : Almost N.mat z u v k := by
    refine ⟨huv,hv,hz,?_,hf.fixed N⟩
    have := N.count
    have := huv.fixed_double hz hv (hf.fixed N)
    omega
  obtain ⟨e,⟨C⟩⟩ := ht.board hn
  have hp := Slice.prime (horizontal q) hQ.1.1
  have hm := C.minors hp hl (fun F hF => hF.vanishes system commute hQ)
  exact Pencil.eliminate hp hl (fun _ hF _ hG =>
    Vanishes.bracket hF hG hQ.1.1 commute) hm C.zero_six (can_move C hn (Nat.zero_le _ |>.trans_lt hq) ht hf)

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 1) : Case42 n q := by
  by_cases hs : n ≤ 6
  · exact Quadratic.range42 hn hq (by omega)
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra hh; exact ht (Conditions.tests (many hh _))
  exact Pencil.exclude (by omega) hq h2 (Slice.displaced (by omega) hq hu hp hI ht
    (SymbolPair.no_persistence (by omega) hq h2 hp hb))

theorem seven_twenty_nine : Case42 7 29 := range42 (by decide) (by decide) (by decide)
theorem nine_forty_seven : Case42 9 47 := range42 (by decide) (by decide) (by decide)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 8 ≤ n → slots n < q → 2*(q+2)+1 < 2*slots n+n → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h2 : n + 2*slots n ≤ 2*(q+2)+1
  · exact range42 hn hq h2
  exact h n q (by omega) hq (by omega)

end Gromov.Curved.Conormal.Pencil
end
