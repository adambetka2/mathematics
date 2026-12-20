module

public import gromov.curved.slice.line

@[expose] public section

/-! Choose a formal prime above the given jet where at least one source coordinate survives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open MvPolynomial
variable {ι R : Type} [CommRing R] [Algebra ℚ R] {Q : Ideal R} {D : ι → Derivation ℚ R R}
variable {K : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {p : R →+* K} {ξ : ι → K}

open IsLocalRing
variable {P : Ideal R}

def ProperFiber (D : ι → Derivation ℚ R R) (Q P : Ideal R) :=
  ∀ {K : Type} [Field K] [CharZero K] (p : R →+* K), RingHom.ker p = P →
    ∃ (F : MvPolynomial ι R) (v : ι → K), Vanishes D Q F ∧ eval₂Hom p v F ≠ 0

variable {L : Type} [Field L]

def moved (π : Series (Option ι) K →+* L) (ξ : ι → K) (η : ι → ℚ) (i : ι) :=
  π (MvPowerSeries.C (ξ i) + MvPowerSeries.X none * MvPowerSeries.C (algebraMap ℚ K (η i)))

lemma pushed (h : Commutes D) (π : Series (Option ι) K →+* L) (η : ι → ℚ) :
    eval₂Hom (π.comp (base h p ξ η)) (moved π ξ η) = π.comp (T h p ξ η) := by
  ext x
  · simp only [RingHom.comp_apply,eval₂Hom_C]
  · rw [eval₂Hom_X',RingHom.comp_apply,T_X]; rfl

def Reached (h : Commutes D) (Q P : Ideal R) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : R →+* K) (ξ : ι → K) (η : ι → ℚ)
    (L : Type) (_ : Field L) (_ : CharZero L) (π : Series (Option ι) K →+* L),
    RingHom.ker p = P ∧ (∃ i, π (MvPowerSeries.X (some i)) ≠ 0) ∧ moved π ξ η ≠ 0 ∧
    ∀ F, Vanishes D Q F → eval₂Hom (π.comp (base h p ξ η)) (moved π ξ η) F = 0

theorem pierce (h : Commutes D) (hq : Q.IsPrime) (hd : Direction D Q P)
    (hg : ProperFiber D Q P) : Reached h Q P := by
  obtain ⟨L,hL,p,ξ,hp,_,⟨j,hj⟩,ht⟩ := hd
  let ψ := eval₂Hom p ξ
  have hh : cone D Q ≤ RingHom.ker ψ := fun F hF => ht F hF
  obtain ⟨E,hE,w,hw,hf⟩ := fraction_at (cone D Q) (prime D hq)
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (MvPolynomial ι R))).injective).mp inferInstance
  obtain ⟨V,a,ha,hr⟩ := dominate (RingHom.ker_isPrime ψ) hh w hw
  let K := ResidueField V
  let r := (residue V).comp a
  let u := r.comp (MvPolynomial.C : R →+* MvPolynomial ι R)
  have hu : RingHom.ker u = P := by
    ext x
    change MvPolynomial.C x ∈ RingHom.ker r ↔ x ∈ P
    rw [show RingHom.ker r = _ from hr,RingHom.mem_ker,← hp,RingHom.mem_ker]
    simp only [ψ,eval₂Hom_C]
  have : CharZero K := (RingHom.charZero_iff (u.comp (algebraMap ℚ R)).injective).mp inferInstance
  let z := fun i => r (MvPolynomial.X i)
  have hz : z j = 1 := by
    rw [show z j = r (MvPolynomial.X j) from rfl,← sub_eq_zero,← map_one r,
      ← map_sub,← RingHom.mem_ker,show RingHom.ker r = _ from hr,RingHom.mem_ker]
    simp [ψ,hj]
  have er : r = eval₂Hom u z := by
    ext i
    · simp only [RingHom.comp_apply,eval₂Hom_C]; rfl
    · rw [eval₂Hom_X']
  obtain ⟨F,v,hF,hv⟩ := hg u hu
  obtain ⟨η,hη⟩ := through z hv
  obtain ⟨Y,hY,hl,hx⟩ := point (commutes h η) ha (tangent h hq w hf hw η)
  obtain ⟨B,hB,π,hπ,_⟩ := fraction_at Y hY
  have : CharZero B := (RingHom.charZero_iff
    ((π.comp MvPowerSeries.C).comp (algebraMap ℚ K)).injective).mp inferInstance
  have hv' (G) (hG : Vanishes D Q G) : π (T h u z η G) = 0 := by
    rw [← RingHom.mem_ker,hπ,T,← er]
    exact hl (Ideal.mem_map_of_mem _ (by rw [hw]; exact hG))
  refine ⟨K,inferInstance,inferInstance,u,z,η,B,inferInstance,inferInstance,π,hu,
    escape h η ?_ (hv' F hF) hη,?_,fun G hG => ?_⟩
  · obtain ⟨i,hi⟩ := hx
    refine ⟨i,?_⟩
    intro he
    exact hi (by rw [← hπ]; exact he)
  · intro he
    have hm : MvPowerSeries.C (z j) + MvPowerSeries.X none *
        MvPowerSeries.C (algebraMap ℚ K (η j)) ∈ RingHom.ker π := congrFun he j
    have he' := centered (RingHom.ker_isPrime π) hm
    simp [hz] at he'
  · rw [pushed]; exact hv' _ hG

end Gromov.Curved.Conormal.Slice
end
