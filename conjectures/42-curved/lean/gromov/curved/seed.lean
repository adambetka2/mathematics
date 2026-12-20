module

public import gromov.curved.polynomial
public import gromov.extension
public import gromov.active

@[expose] public section

/-! Unconditional nonzero multipliers for polynomial changes in the first jet. No invariance under ambient rotations is assumed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.Curved.Symbol

abbrev K (n q : ℕ) := FractionRing (RingX n q)

def incl (n q : ℕ) : RingX n q →+* K n q :=
  algebraMap _ _

lemma inj (n q : ℕ) : Function.Injective (incl n q) :=
  IsFractionRing.injective _ _

lemma fractions (v : K n q) :
    ∃ d a, incl n q d ≠ 0 ∧ incl n q a = incl n q d * v := by
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (RingX n q) v
  have hn : incl n q d ≠ 0 :=
    (map_ne_zero_iff _ (inj n q)).mpr (nonZeroDivisors.ne_zero hd)
  exact ⟨d,a,hn,(mul_div_cancel₀ _ hn).symm⟩

lemma free_of {L : Type} [Field L] [CharZero L] [Algebra ℝ L] [Algebra ℚ L]
    [IsScalarTower ℚ ℝ L] (p : RingX n q →ₐ[ℝ] L) (hp : Function.Injective p) :
    Free p.toRingHom coordX (layer n q) := by
  intro r b _
  let d := pderiv (R := ℝ) (r,b)
  obtain ⟨δ,hδ⟩ := Extension.extend p (p ∘ d) (fun u v => by simp)
    (fun u v => by simp [Derivation.leibniz,smul_eq_mul])
    (fun u => by simp [d,algebraMap_eq])
    (fun u hu => by rw [show u = 0 from (map_eq_zero_iff p hp).mp hu]; simp)
  have he (u) : δ (p.toRingHom u) = p.toRingHom (d u) := hδ u
  refine ⟨δ.restrictScalars ℚ,?_,?_⟩
  · intro j hj v hv
    rw [Derivation.restrictScalars_apply,he]
    change v ∈ Algebra.adjoin ℝ (generating n q j) at hv
    suffices d v = 0 by rw [this,map_zero]
    induction hv using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨t,ht,rfl⟩ := hz
      have hn : t ≠ (r,b) := by intro h; subst t; exact (Nat.not_lt_of_ge ht) hj
      simp [d,pderiv_X,hn]
    | algebraMap a => simp [d,algebraMap_eq]
    | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | mul a b _ _ ha hb => simp [Derivation.leibniz,ha,hb]
  · intro j a _
    rw [Derivation.restrictScalars_apply,he]
    simp [coordX,d,pderiv_X,Pi.single_apply,apply_ite]

/-- Every first-jet polynomial perturbation admits a nonzero polynomial multiplier.
The statement concerns an ideal in the full jet ring. -/
theorem seed (hq : slots n < q) {J : Perturbation n q}
    (hJ : ∀ r i j, J r i j ∈ layer n q 1) :
    ∃ f ∈ I J, f ≠ 0 := by
  by_contra! h
  have hk (f : RingX n q) : f ∈ RingHom.ker (incl n q) ↔ f = 0 :=
    map_eq_zero_iff _ (inj n q)
  let p : RingX n q →ₐ[ℝ] K n q := IsScalarTower.toAlgHom _ _ _
  apply no_free_invariant_component hq (data hJ) (incl n q) fractions
    (fun i f hf => by rw [(hk f).mp hf,map_zero]; exact (hk _).mpr rfl) (free_of p (inj n q))
  exact ⟨⟨RingHom.ker_isPrime _,fun f hf => (hk _).mpr (h f hf)⟩,
    fun Q _ _ f hf => by rw [(hk f).mp hf]; exact Q.zero_mem⟩

end Gromov.Curved.Poly
end
