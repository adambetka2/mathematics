module

public import gromov.curved.layer.two

@[expose] public section

/-! The symbol quotient at the evaluation prime. Vanishing after localization implies a common multiplier on the two generators. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block Data nxt prv axial)
variable {R S M K : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K]

abbrev outside (ψ : R →+* K) := @Ideal.primeCompl R _ _ (RingHom.ker_isPrime ψ)

lemma extend (ψ : R →+* K) (S : Type) [CommRing S] [Algebra R S] [IsLocalization (outside ψ) S] :
    ∃ p : S →+* K, p.comp (algebraMap R S) = ψ ∧ ∀ a, p a ≠ 0 → IsUnit a := by
  let P := outside ψ
  have hu (z : P) : IsUnit (ψ z.val) := isUnit_iff_ne_zero.mpr z.property
  let p : S →+* K := IsLocalization.lift hu
  have he (z) : p (algebraMap R S z) = ψ z := IsLocalization.lift_eq hu _
  refine ⟨p,RingHom.ext he,fun a ha => ?_⟩
  obtain ⟨⟨x,y⟩,hh⟩ := IsLocalization.surj P a
  change a * algebraMap R S y.val = algebraMap R S x at hh
  have hx : ψ x ≠ 0 := by
    rw [← he,← hh,map_mul,he]
    exact mul_ne_zero ha (hu y).ne_zero
  have hm : IsUnit (a * algebraMap R S y.val) := by
    rw [hh]
    exact IsLocalization.map_units S (⟨x,hx⟩ : P)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hm
  exact isUnit_iff_exists_inv.mpr ⟨_,(mul_assoc _ _ _).symm.trans hb⟩

section

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
open Mixed (H nxt prv axial)
variable {n q : ℕ}
    {D : Symb n q} {e : Bool → Vec n q} {f g : H → Symb n q}


variable {S L : Type} [CommRing S] [Algebra (Symb n q) S]
    [AddCommGroup L] [Module (Symb n q) L] [Module S L] [IsScalarTower (Symb n q) S L]
    (P : Submonoid (Symb n q)) [IsLocalization P S]
    (u : Residual n q →ₗ[Symb n q] L) [IsLocalizedModule P u]

omit [Module (Symb n q) L] [Module S L] [IsScalarTower (Symb n q) S L]
  [IsLocalization P S] [IsLocalizedModule P u] in
lemma spans_quotient (h : generates D e) (z : Residual n q) :
    ∃ a b : Symb n q, D • z = a • proj (e false) + b • proj (e true) := by
  obtain ⟨v,rfl⟩ := (Graded.leading n q).mkQ_surjective z
  exact h v

include P u in
lemma desc_ann {ψ : Symb n q →+* K} (hp : P = outside ψ) (hD : D ∈ P)
    (h : generates D e) {a : Symb n q} (hz : ∀ i, u (a • proj (e i)) = 0) :
    a ∈ Torsion.localAnn ψ := by
  obtain ⟨b,hb⟩ := (IsLocalizedModule.eq_zero_iff P u).mp (hz false)
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_zero_iff P u).mp (hz true)
  have he : D * (b.val*c.val) ∈ P := P.mul_mem hD (P.mul_mem b.property c.property)
  have hsub : P ≤ outside ψ := le_of_eq hp
  have he' := hsub he
  refine ⟨D * (b.val*c.val),he',?_⟩
  rw [smul_eq_mul,mul_assoc]
  apply SymbolPair.clears h
  intro i
  rw [← proj_zero,map_smul,mul_smul,mul_smul]
  cases i
  · rw [smul_comm b.val c.val,show b.val • (a • proj (e false)) = 0 from hb,smul_zero]
  rw [show c.val • (a • proj (e true)) = 0 from hc,smul_zero]

end

end Gromov.Curved.Conormal.Layer
end
