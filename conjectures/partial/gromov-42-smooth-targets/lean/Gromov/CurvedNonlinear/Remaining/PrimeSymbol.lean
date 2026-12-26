module

public import Gromov.CurvedNonlinear.Remaining.SymbolRows
public import Mathlib.RingTheory.Support

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Gram IsLocalRing

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {J : Ideal A} {K : Type} [Field K]

namespace PrimeSymbol

section Localization

variable [J.IsPrime]

abbrev here (J : Ideal A) [J.IsPrime] := algebraMap A (Localization.AtPrime J)

abbrev image (J : Ideal A) [J.IsPrime] (x : M) := LocalizedModule.mkLinearMap J.primeCompl M x

lemma image_smul (r : A) (x : M) : image J (r • x) = here J r • image J x := by
  change LocalizedModule.mk (r • x) 1 = Localization.mk r 1 • LocalizedModule.mk x 1
  rw [LocalizedModule.mk_smul_mk,mul_one]

lemma image_add (x y : M) : image J (x+y) = image J x + image J y := map_add _ _ _

lemma image_zero : image J (0 : M) = 0 := map_zero _

lemma radical (hj : J ∈ (Module.annihilator A M).minimalPrimes) :
    RingHom.ker (residue (Localization.AtPrime J)) ≤
      (Module.annihilator (Localization.AtPrime J) (LocalizedModule J.primeCompl M)).radical := by
  let B := Localization.AtPrime J
  rw [ker_residue, ← IsLocalization.AtPrime.map_eq_maximalIdeal J B,
    Ideal.radical_eq_sInf, le_sInf_iff]
  rintro I ⟨hl, hp⟩
  rw [Ideal.map_le_iff_le_comap]
  have hi : I.comap (here J) ≤ J :=
    ((IsLocalization.AtPrime.orderIsoOfPrime B J) ⟨I,hp⟩).property.2
  refine hj.2 ⟨hp.comap _, ?_⟩ hi
  intro r hr
  apply hl
  apply Module.mem_annihilator.mpr
  intro x
  induction x using LocalizedModule.induction_on with | h m t =>
  change Localization.mk r 1 • LocalizedModule.mk m t = 0
  rw [LocalizedModule.mk_smul_mk,Module.mem_annihilator.mp hr,LocalizedModule.zero_mk]

lemma residue_here (x : A) : residue (Localization.AtPrime J) (here J x) = 0 ↔ x ∈ J := by
  rw [residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ J x

lemma span {x y : M} {d : A} (hd : d ∉ J)
    (hs : ∀ z, ∃ a b : A, d • z = a • x + b • y) :
    ∀ z : LocalizedModule J.primeCompl M, ∃ a b : Localization.AtPrime J,
      z = a • image J x + b • image J y := by
  have hu : IsUnit (here J d) := IsLocalization.map_units _ (⟨d,hd⟩ : J.primeCompl)
  obtain ⟨e,he⟩ := hu.exists_left_inv
  intro z
  induction z using LocalizedModule.induction_on with | h w s =>
  let t : Localization.AtPrime J := Localization.mk 1 s
  obtain ⟨a,b,hw⟩ := hs w
  have hi := congrArg (image J) hw
  rw [image_add, image_smul, image_smul, image_smul] at hi
  have ht : LocalizedModule.mk w s = t • image J w := by
    change _ = Localization.mk 1 s • LocalizedModule.mk w 1
    rw [LocalizedModule.mk_smul_mk,one_smul,mul_one]
  refine ⟨t*e*here J a,t*e*here J b,?_⟩
  rw [ht, mul_smul, mul_smul (t*e), ← smul_add, ← hi, ← mul_smul, mul_assoc, he, mul_one]

end Localization

variable [Algebra ℚ A] [Module.Finite A M] {n : ℕ} {S : StarData n A}

theorem scalar (D : FirstOrderDeform.{0,0,0} S M)
    (hj : J ∈ (Module.annihilator A M).minimalPrimes) {ψ : A →+* K} (hl : J ≤ RingHom.ker ψ)
    {x y : M} {d : A} (hd : d ∉ J) (hs : ∀ z, ∃ a b : A, d • z = a • x + b • y)
    (u v : Idx → A) (hu : ∀ i, u i ∈ J) (hv : ∀ i, v i ∈ J)
    (he : ∀ i, u i • x + v i • y = 0) :
    ∃ c : K, ((triad S.bracket u v).map ψ).product = c • (1 : Mat K) := by
  have : J.IsPrime := hj.1.1
  let B := Localization.AtPrime J
  let N := LocalizedModule J.primeCompl M
  let L := ResidueField B
  have : CharZero L :=
    (RingHom.charZero_iff ((residue B).comp (algebraMap ℚ B)).injective).mp inferInstance
  have : Nontrivial N := (Module.mem_support_iff_of_finite
    (p := ⟨J,inferInstance⟩) (M := M)).mpr hj.1.2
  let X : LocalModel L := {
    n := n
    A := B
    M := N
    S := S.locStarData J.primeCompl
    D := D.localize J.primeCompl
    p := residue B
    onto := residue_surjective
    units := fun z hz => by
      by_contra hn
      exact hz ((residue_eq_zero_iff _).mpr hn)
    radical := radical hj
    x := image J x
    y := image J y
    span := span hd hs }
  have hr : X.Rows (here J ∘ u) (here J ∘ v) := by
    refine ⟨fun i => (residue_here _).mpr (hu i), fun i => (residue_here _).mpr (hv i), ?_⟩
    intro i
    have hh := congrArg (image J) (he i)
    rw [image_add,image_smul,image_smul,image_zero] at hh
    exact hh
  let p := (residue B).comp (here J)
  have hk : RingHom.ker p ≤ RingHom.ker ψ := fun z hz => hl ((residue_here z).mp hz)
  have hb (a b : A) : X.br (here J a) (here J b) = p (S.bracket a b) := by
    exact congrArg (residue B) (S.locStarData_bracket J.primeCompl a b)
  apply Triad.specialize _ hk
  have ht : triad X.br (here J ∘ u) (here J ∘ v) = (triad S.bracket u v).map p := by
    simp only [triad, Function.comp_apply, hb, Triad.map]
    rfl
  rw [← ht]
  exact hr.scalar

end PrimeSymbol

end Gromov.CurvedNonlinear.Frontier
end
