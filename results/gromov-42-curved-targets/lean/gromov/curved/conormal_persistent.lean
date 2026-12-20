module

public import gromov.curved.conormal_fourth

@[expose] public section

/-! In the range q ≥ n+s−1, no minimal component below a prime of bounded vertical defect can be invariant. The conclusion uses actual multipliers formed before freezing the target. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {K : Type} [Field K] (p : Pol n q →+* K)

theorem survives (hn : 2 ≤ n) (hq : n + slots n ≤ q+1) :
    ∃ f ∈ I n q, freeze p f ≠ 0 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨v,hv⟩ := make_ray p a hq
  by_contra! h
  have he (w : Input n q K) : I n q ≤ RingHom.ker (setJet p w) := by
    intro f hf
    rw [RingHom.mem_ker,setJet,RingHom.comp_apply,h f hf,map_zero]
  exact (twist p v a b hv).contradiction hab (he v) (he _)

theorem escapes (hn : 2 ≤ n) (hq : n + slots n ≤ q+1) (hb : Bounded (RingHom.ker p))
    (i : Fin n) : ∃ f ∈ I n q, ¬ Persists i (RingHom.ker p) f := by
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨f,hf,he⟩ := survives p hn hq
  exact ⟨f,hf,fun h => he (h.freeze_eq p hb)⟩

variable {P : Ideal (Pol n q)}

theorem no_invariant (hn : 2 ≤ n) (hq : n + slots n ≤ q+1)
    (hp : P.IsPrime) (hb : Bounded P) : ¬ Invariant P := by
  let _ := hp
  let L := FractionRing (Pol n q ⧸ P)
  let β := (algebraMap (Pol n q ⧸ P) L).comp (Ideal.Quotient.mk P)
  have he : RingHom.ker β = P := by
    ext x
    rw [RingHom.mem_ker,← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (Pol n q ⧸ P) L)
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨f,hf,h⟩ := escapes β hn hq (by rw [he]; exact hb) i
  rw [he] at h
  exact fun hi => h (hi.persists i hf)

theorem stationary_or_conditions (hn : 2 ≤ n) (hq : n + slots n ≤ q+1)
    (hp : P.IsPrime) (h : I n q ≤ P) :
    Conditions P (n+1) ∨ Stationary P := by
  by_cases hb : Bounded P
  · rcases reduction hp h with ht|hi|hs
    · exact .inl ht
    · exact (no_invariant hn hq hp hb hi).elim
    · exact .inr hs
  exact .inl (many hb _)

theorem three_eight {P : Ideal (Pol 3 8)} (hp : P.IsPrime) (h : I 3 8 ≤ P) :
    Conditions P 4 ∨ Stationary P :=
  stationary_or_conditions (by decide) (by decide) hp h

end Ambient

end Gromov.Curved.Conormal
end
