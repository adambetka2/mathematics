module

public import gromov.curved.reorder.range

@[expose] public section

/-! Add differential identities of the background to the equation module before taking multipliers. Both the weighted adjoint and the symbol use this same module. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

def ideal (J : Ideal (Pol n q)) := multipliers (residue J) (valueRow q)

lemma base_le (J : Ideal (Pol n q)) : J ≤ ideal J :=
  fun _ hx _ => Submodule.mem_sup_right (Submodule.smul_mem_smul hx Submodule.mem_top)

lemma rows (hs : Stable (horizontal q) J) :
    Stack.Equations (horizontal q) (next q) (residue J) U H Sym2.mk (valueRow q) :=
  ⟨residue_system hs, fun r => Submodule.mem_sup_left (system.row r)⟩

lemma relative (hs : Stable (horizontal q) J) :
    Adjoint.AdjointData (horizontal q) (next q) (residue J) coord (units q) (layer n q) := by
  let A := data n q
  refine ⟨residue_system hs,A.mono,A.orderD,A.shiftX,A.shiftZ,A.coeff,fun r => ?_⟩
  obtain ⟨v,hv,he⟩ := A.equation r
  exact ⟨v,hv,Submodule.mem_sup_left he⟩

lemma multipliers_eq (J : Ideal (Pol n q)) :
    multipliers (residue J) (Adjoint.atZero (units (n := n) q)) = ideal J := by
  apply le_antisymm
  · intro a ha s
    change a • cell q s 0 ∈ residue J
    rw [unit_eq,smul_comm]
    exact Submodule.smul_mem _ _ (ha s)
  intro a ha s
  have hh : a • cell q s 0 ∈ residue J := ha s
  change a • units q s 0 ∈ _
  unfold units
  split
  · exact hh
  rw [smul_add]
  exact Submodule.add_mem _ hh hh

theorem stable_unbounded (hn : 0 < n) (hq : slots n < q)
    (hd : Stable (horizontal q) J)
    (hQ : Q ∈ (ideal J).minimalPrimes) (hs : Stable (horizontal q) Q) : ¬Bounded Q := by
  intro hb
  obtain ⟨K,hK,p,rfl,hp⟩ := fraction_at Q hQ.1.1
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  apply Adjoint.no_free_invariant_component hq (relative hd) p hp hs
    (Graded.freedom p (Degeneration.mobile_of_stable hn hb hs))
  rwa [multipliers_eq]


open Degeneration Coisotropic in
theorem moving_unbounded (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hd : Stable (horizontal q) J) (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hQ : Q ∈ (ideal J).minimalPrimes)
    (hl : Q ≤ P) (hs : ¬Stable (horizontal q) Q) : ¬Bounded Q := by
  let T := Slice.cone (horizontal q) Q
  have hi : Involutive T := fun _ h _ g => Vanishes.bracket h g hQ.1.1 commute
  have hm : Contains T := fun _ _ h => minor_vanishes (rows hd) hQ _ _ h
  have hz : nonzero T := by
    unfold Stable at hs
    push Not at hs
    obtain ⟨i,f,hf,hi⟩ := hs
    refine ⟨i,fun h => hi ?_⟩
    have hh : Vanishes (horizontal q) Q (MvPolynomial.X i) := h
    simpa [grad] using hh f hf
  have he : baseIdeal T = Q := projection_cone Q
  rw [← he]
  exact unbounded hq hu (Slice.prime _ hQ.1.1) hi hm hz
    (restricts_of hn hq hu hp ht hm (he.le.trans hl))

theorem unbounded (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hd : Stable (horizontal q) J) (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (hQ : Q ∈ (ideal J).minimalPrimes) (hl : Q ≤ P) : ¬Bounded Q := by
  by_cases hs : Stable (horizontal q) Q
  · exact stable_unbounded hn hq hd hQ hs
  exact moving_unbounded hn hq hu hd hp ht hQ hl hs

end Gromov.Curved.Conormal.Background
end
