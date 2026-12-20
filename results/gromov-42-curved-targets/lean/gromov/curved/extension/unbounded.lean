module

public import gromov.curved.extension.saturation

@[expose] public section

/-! A bad component in a new differential coefficient ring has to impose
conditions of unbounded order on the original map derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

open Descent Graded

variable {W : Submodule (Pol n q) (Row n q)} {P J : Ideal (Pol n q)}

theorem expanded_units (W : Submodule (Pol n q) (Row n q)) :
    multipliers W (Adjoint.atZero (units q)) = multipliers W (valueRow q) := by
  apply le_antisymm
  · intro a ha s
    change a • cell q s 0 ∈ W
    rw [unit_eq,smul_comm]
    exact W.smul_mem _ (ha s)
  intro a ha s
  have hh : a • cell q s 0 ∈ W := ha s
  change a • units q s 0 ∈ W
  unfold units
  split
  · exact hh
  rw [smul_add]
  exact W.add_mem hh hh

theorem bad_component (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hd : System (horizontal q) (next q) W) (hW : equations row ≤ W)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (hj : J ∈ (multipliers W (valueRow q)).minimalPrimes)
    (hl : J ≤ P) : ¬Bounded J := by
  by_cases hs : Stable (horizontal q) J
  · intro hb
    have H : Adjoint.AdjointData (horizontal q) (next q) W Ambient.coord (units q)
        (layer n q) := by
      let A := data n q
      refine ⟨hd,A.mono,A.orderD,A.shiftX,A.shiftZ,A.coeff,fun r => ?_⟩
      obtain ⟨v,hv,he⟩ := A.equation r
      exact ⟨v,hv,hW he⟩
    obtain ⟨K,hK,p,rfl,hp'⟩ := fraction_at J hj.1.1
    have : CharZero K := (RingHom.charZero_iff
      (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
    apply Adjoint.no_free_invariant_component hq H p hp' hs
      (Graded.freedom p (Degeneration.mobile_of_stable hn hb hs))
    rwa [expanded_units]
  · have H : Stack.Equations (horizontal q) (next q) W U Ambient.H Sym2.mk (valueRow q) :=
      ⟨hd,fun r => hW (Ambient.system.row r)⟩
    let T := Slice.cone (horizontal q) J
    have hi : Coisotropic.Involutive T := fun _ h _ g => Vanishes.bracket h g hj.1.1 commute
    have hm : Degeneration.Contains T := fun _ _ h => minor_vanishes H hj _ _ h
    have hz : Degeneration.nonzero T := by
      unfold Stable at hs
      push Not at hs
      obtain ⟨i,f,hf,hi⟩ := hs
      refine ⟨i,fun h => hi ?_⟩
      have hh : Vanishes (horizontal q) J (MvPolynomial.X i) := h
      simpa [grad] using hh f hf
    have he : Degeneration.baseIdeal T = J := Degeneration.projection_cone J
    rw [← he]
    exact Degeneration.unbounded hq hu (Slice.prime _ hj.1.1) hi hm hz
      (Degeneration.restricts_of hn hq hu hp ht hm (he.le.trans hl))

theorem contracted_unbounded [Algebra ℚ S] {ρ : Pol n q →+* S} {Q Y : Ideal S}
    (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q) (L : Horizontal ρ)
    (hy : Y.IsPrime) (ht : ¬Ambient.Tests (Ideal.comap ρ Y))
    (hQ : Q ∈ (ideal ρ).minimalPrimes) (hl : Q ≤ Y) : ¬Bounded (Ideal.comap ρ Q) :=
  bad_component hn hq hu (pull_system L hQ.1.1) (included ρ hQ.1.1)
    (Ideal.comap_isPrime _ _) ht (contracted_minimal ρ hQ) (fun _ h => hl h)

end Gromov.Curved.Conormal.Extension
