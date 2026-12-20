module

public import gromov.curved.many.move
public import gromov.curved.mixed.range

@[expose] public section

/-! The same selected triple works for either algebraic alternative. Only the test that reads its brackets changes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)

lemma expand (h : Slice.Freedom p ξ budget) (hl : budget ≤ n) : Slice.Freedom p ξ := by
  intro ι E _ _ _ f t ht w
  obtain ⟨O,hO⟩ := h f t ht w
  let e : (Fin budget → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x j => if h : j.val < budget then x ⟨j.val,h⟩ else 0
      map_add' := by intros; ext j; by_cases h : j.val < budget <;> simp [h]
      map_smul' := by intros; ext j; by_cases h : j.val < budget <;> simp [h] }
  refine ⟨e.comp O,fun x hx => hO x (funext fun i => ?_)⟩
  have hh := congrFun hx (Fin.castLE hl i)
  simpa [e] using hh

open Ambient.Graded SymbolPair in
theorem no_persistent (hn : q - slots n + 8 ≤ n) (hq : slots n < q)
    (h3 : n ≤ 3 * (q - slots n) + 4) : ¬ Coisotropic.Persistent n q := by
  rintro ⟨E,hE,_,r,z,μ,hμ,N,_,hm,_,_,hz,hf,_,_,_,hl,hv,_⟩
  have hj : ∀ F ∈ ann n q, eval₂Hom r z F = 0 := fun _ h => hl h
  obtain ⟨u,v,t,h⟩ := N.pairs_of hq hz (slow hm hj) (fun s => hl (hv s))
  have hg : Slice.Freedom r z := Many.expand (budget := n-1) hf (by omega)
  have hc := h.either.resolve_right (fun he =>
    h.fixed_simple hz he (hg.fixed N) (hq.trans_le N.count))
  have ha := room (loss := q - slots n) hq (by omega) (by omega) h hc hz (hg.fixed N)
  obtain ⟨d,B,hd⟩ := Many.can_move ha hn hq le_rfl hg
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


theorem no_moving (hn : q - slots n + 8 ≤ n) (hq : slots n < q)
    (h3 : n ≤ 3 * (q - slots n) + 4) (hd : Slice.Defect n q) : False := by
  obtain ⟨L,hL,_,r,z,μ,hμ,N,u,v,k,hf,hz,huv,hv,Q,hQ,hl⟩ := hd
  have ha := room (loss := q - slots n) hq (by omega) (by omega) huv hv hz (hf.fixed N)
  obtain ⟨d,C,hc⟩ := can_move ha hn hq le_rfl hf
  have hp := Slice.prime (horizontal q) hQ.1.1
  have hm := C.minors hp hl (fun F hF => hF.vanishes system commute hQ)
  exact Pencil.eliminate hp hl (fun _ hF _ hG =>
    Vanishes.bracket hF hG hQ.1.1 commute) hm C.zero_six hc

end Gromov.Curved.Conormal.Many
end
