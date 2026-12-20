module

public import gromov.curved.degeneration.full

@[expose] public section

/-! A bounded stable prime is mobile. If it is also minimal over the actual multiplier ideal, weighted differential descent gives a contradiction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

lemma multipliers_eq (n q : ℕ) :
    multipliers (equations row) (Adjoint.atZero (units (n := n) q)) = I n q := by
  apply le_antisymm
  · intro a ha s
    change a • cell q s 0 ∈ equations row
    rw [unit_eq,smul_comm]
    exact Submodule.smul_mem _ _ (ha s)
  intro a ha s
  have hh : a • cell q s 0 ∈ equations row := ha s
  change a • units q s 0 ∈ _
  unfold units
  split
  · exact hh
  rw [smul_add]
  exact Submodule.add_mem _ hh hh

theorem mobile_of_stable (hn : 0 < n) (hb : Bounded Q) (hs : Stable (horizontal q) Q) :
    mobile Q := by
  intro l a ha f hf
  have he := core_le (core_hit hn hb l a (into_core le_rfl hs hf))
  rwa [hit,side_pos l ha,Derivation.restrictScalars_apply] at he

theorem stable_unbounded (hn : 0 < n) (hq : slots n < q)
    (hQ : Q ∈ (I n q).minimalPrimes) (hs : Stable (horizontal q) Q) : ¬Bounded Q := by
  intro hb
  obtain ⟨K,hK,p,rfl,hp⟩ := fraction_at Q hQ.1.1
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  apply Adjoint.no_free_invariant_component hq (data n q) p hp hs
    (Graded.freedom p (mobile_of_stable hn hb hs))
  rwa [multipliers_eq]

end Gromov.Curved.Conormal.Degeneration
end
