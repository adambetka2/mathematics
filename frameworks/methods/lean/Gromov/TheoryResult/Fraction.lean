module

public import Gromov.TheoryResult.Omission
public import Gromov.Curved.GradedCore

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open Curved.Conormal Gromov.Universal MvPolynomial
variable {n q : ℕ} {R K : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    [Field K] [CharZero K] {D : Fin n → Derivation ℚ R R} {P I : Ideal R}

omit [Algebra ℝ R] in
lemma descend (p : R →+* K) (hp : ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v)
    (hs : Stable D (RingHom.ker p)) (hc : Commutes D) :
    ∃ F : Frame n K, ∀ i r, F.D i (p r) = p (D i r) := by
  choose T hT using fun i => Curved.Conormal.extend (p := p) (D i) (hs i)
  have he (i j) (x) : ⁅T i,T j⁆ (p x) = 0 := by
    rw [Derivation.commutator_apply,hT,hT,hT,hT,hc,sub_self]
  have h (i j) (v : K) : T i (T j v) = T j (T i v) := by
    obtain ⟨d,a,hd,ha⟩ := hp v
    have hh := he i j a
    rw [ha,Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)
  exact ⟨⟨T,h⟩,hT⟩

omit [Algebra ℚ R] in
lemma point (P : Ideal R) (hp : P.IsPrime) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra ℝ L) (p : R →ₐ[ℝ] L),
      RingHom.ker p.toRingHom = P ∧ ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v := by
  let L := FractionRing (R ⧸ P)
  let p := (IsScalarTower.toAlgHom ℝ (R ⧸ P) L).comp (Ideal.Quotient.mkₐ ℝ P)
  have he : RingHom.ker p.toRingHom = P := by
    ext x
    exact (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) L)
      (x := Ideal.Quotient.mk P x)).trans Ideal.Quotient.eq_zero_iff_mem
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  refine ⟨L,inferInstance,inferInstance,inferInstance,p,he,fun v => ?_⟩
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (R ⧸ P) v
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective d
  have hn : p d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ P) L)).mpr
    (nonZeroDivisors.ne_zero hd)
  exact ⟨d,a,hn,(mul_div_cancel₀ _ hn).symm⟩

theorem component (hc : Commutes D) (hs : Stable D I) (hP : P ∈ I.minimalPrimes) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra ℝ L)
      (p : R →ₐ[ℝ] L) (F : Frame n L),
      RingHom.ker p.toRingHom = P ∧ ∀ i r, F.D i (p r) = p (D i r) := by
  obtain ⟨L,hL,hz,ha,p,he,hp⟩ := point P hP.1.1
  have ht : Stable D (RingHom.ker p.toRingHom) := by
    rw [he]
    exact fun i => minimal_stable hP _ (hs i)
  obtain ⟨F,hF⟩ := descend p.toRingHom hp ht hc
  exact ⟨L,hL,hz,ha,p,F,he,hF⟩

end Gromov.Theory
end
