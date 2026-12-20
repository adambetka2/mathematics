module

public import gromov.curved.conormal_line
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-! Extend a specialization to a valuation and normalize a finite covector before taking residues. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open IsLocalRing

variable {K : Type} [Field K]

omit [Algebra ℚ R] in
lemma dominate (hp : P.IsPrime) (h : Q ≤ P) (p : R →+* K) (hk : RingHom.ker p = Q) :
    ∃ (V : ValuationSubring K) (a : R →+* V),
      V.toSubring.subtype.comp a = p ∧ RingHom.ker ((residue V).comp a) = P := by
  let _ : P.IsPrime := hp
  let S := Localization.AtPrime P
  have inv : ∀ s : P.primeCompl, IsUnit (p s.val) := by
    intro s
    apply isUnit_iff_ne_zero.mpr
    intro hs
    exact s.property (h (show s.val ∈ Q by rw [← hk]; exact hs))
  let j : S →+* K := IsLocalization.lift inv
  obtain ⟨V,hV,hj⟩ := IsLocalRing.exists_factor_valuationRing j
  let b : S →+* V := j.codRestrict V.toSubring hV
  have : IsLocalHom b := hj
  let a := b.comp (algebraMap R S)
  refine ⟨V,a,?_,?_⟩
  · ext x
    exact IsLocalization.lift_eq inv x
  · ext x
    rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff]
    change algebraMap R S x ∈ Ideal.comap b (maximalIdeal V) ↔ x ∈ P
    rw [maximalIdeal_comap b]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff S P x

lemma normalize [Fintype ι] (V : ValuationSubring K) (w : ι → K) (hw : ∃ i, w i ≠ 0) :
    ∃ (z : ι → V) (t : K) (i : ι), z i = 1 ∧ ∀ j, (z j : K) = t * w j := by
  classical
  obtain ⟨i,hi⟩ := hw
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j => V.valuation (w j)) ⟨i,Finset.mem_univ _⟩
  choose z hz using fun j => (V.valuation_le_iff (w j) (w k)).mp (hk j (Finset.mem_univ _))
  have hn : w k ≠ 0 := by
    intro he
    exact hi (by rw [← hz i,he,mul_zero])
  refine ⟨z,(w k)⁻¹,k,?_,?_⟩
  · apply Subtype.ext
    apply mul_right_cancel₀ hn
    simpa using hz k
  · intro j
    rw [← hz j,mul_left_comm,inv_mul_cancel₀ hn,mul_one]


def Direction (D : ι → Derivation ℚ R R) (Q P : Ideal R) : Prop :=
  ∃ (L : Type) (_ : Field L) (p : R →+* L) (ξ : ι → L),
    RingHom.ker p = P ∧ ξ ≠ 0 ∧ (∃ i, ξ i = 1) ∧ ∀ F, Vanishes D Q F → eval₂Hom p ξ F = 0

theorem specialize [Fintype ι] (hp : P.IsPrime) (hq : Q.IsPrime) (h : Q ≤ P)
    {f : R} (hf : f ∈ Q) {i : ι} (hi : D i f ∉ Q) : Direction D Q P := by
  let _ : Q.IsPrime := hq
  let L := FractionRing (R ⧸ Q)
  let p : R →+* L := (algebraMap (R ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  have hk : RingHom.ker p = Q := by
    ext x
    rw [RingHom.mem_ker,← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ Q) L)
  obtain ⟨V,a,ha,hr⟩ := dominate hp h p hk
  have hn : p (D i f) ≠ 0 := fun he => hi (by rw [← hk]; exact he)
  obtain ⟨z,t,j,hj,hz⟩ := normalize V (fun k => p (D k f)) ⟨i,hn⟩
  refine ⟨ResidueField V,inferInstance,(residue V).comp a,fun k => residue V (z k),hr,?_,⟨j,by simp [hj]⟩,?_⟩
  · intro he
    have := congrFun he j
    simp [hj] at this
  intro F hF
  have ht : eval₂Hom a z F = 0 := by
    apply V.toSubring.subtype_injective
    rw [map_eval₂Hom,ha,map_zero]
    change eval₂Hom p (fun k => (z k : L)) F = 0
    simp only [hz]
    exact hF.scaled hq p hk hf t
  rw [← map_eval₂Hom,ht,map_zero]

end Gromov.Curved.Conormal
end
