module

public import gromov.curved.extension.system

@[expose] public section

/-! Saturating the equations at a minimal prime before pulling them back
recovers minimality for the contracted rows. Minimality of a prime by
itself does not generally descend through a change of coefficients. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

open Descent

variable (ρ : Pol n q →+* S) {Q : Ideal S}

/-- Rows which hold after clearing a denominator outside `Q`. -/
def pull (hp : Q.IsPrime) : Submodule (Pol n q) (Row n q) where
  carrier := {w | readRow ρ w ∈ sat (systemRows ρ) hp}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro w v hw hv
    rw [Set.mem_ofPred_eq,map_add]
    exact Submodule.add_mem _ hw hv
  smul_mem' := by
    intro a w hw
    rw [Set.mem_ofPred_eq,read_smul]
    exact Submodule.smul_mem _ _ hw

theorem included (hp : Q.IsPrime) : equations row ≤ pull ρ hp :=
  fun _ hw => le_sat _ hp (read_mem ρ _ hw)

theorem pull_le (hQ : Q ∈ (ideal ρ).minimalPrimes) :
    multipliers (pull ρ hQ.1.1) (valueRow q) ≤ Ideal.comap ρ Q := by
  intro f hf
  change ρ f ∈ Q
  by_contra ht
  apply annihilator_le hQ.1.1 (S := systemRows ρ) (e := readRow ρ ∘ valueRow q) _ hQ.1.2
  intro s
  apply cancel_sat hQ.1.1 ht
  rw [Function.comp_apply,← read_smul]
  exact hf s

/-- After saturation the contraction is a minimal prime of the pulled
multiplier ideal. This direction needs no flatness of the coefficient map. -/
theorem contracted_minimal (hQ : Q ∈ (ideal ρ).minimalPrimes) :
    Ideal.comap ρ Q ∈ (multipliers (pull ρ hQ.1.1) (valueRow q)).minimalPrimes := by
  let : Q.IsPrime := hQ.1.1
  refine ⟨⟨Ideal.comap_isPrime _ _,pull_le ρ hQ⟩,?_⟩
  intro P hP _ f hf
  obtain ⟨b,hb,m,hm⟩ := separate_component hQ (show ρ f ∈ Q from hf)
  apply hP.1.mem_of_pow_mem m
  apply hP.2
  intro j
  change readRow ρ (f^m • valueRow q j) ∈ sat (systemRows ρ) hQ.1.1
  rw [read_smul,map_pow]
  refine ⟨b^m, mt (hQ.1.1.mem_of_pow_mem _) hb, ?_⟩
  rw [← mul_smul,mul_comm,← mul_pow]
  exact hm j

variable [Algebra ℚ S] {ρ}

theorem pull_system (L : Horizontal ρ) (hp : Q.IsPrime) :
    System (horizontal q) (next q) (pull ρ hp) := by
  refine ⟨next_product _,?_⟩
  intro i w hw
  change readRow ρ (next q i w) ∈ sat (systemRows ρ) hp
  rw [← prolong_read L]
  exact ((system L).saturate hp).closed _ _ hw

end Gromov.Curved.Conormal.Extension
