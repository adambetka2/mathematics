module

public import gromov.curved.degeneration.tangent

@[expose] public section

/-! Displacement from a generic point gives exactly the same prime. The constant term prevents any new polynomial equation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Slice MvPowerSeries MvPolynomial
variable {ι R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] [Fintype ι]
    {D : ι → Derivation ℚ R R} {p : R →+* K} {ξ : ι → K}

theorem same [DecidableEq ι] (hc : Commutes D)
    (hp : Fractions (eval₂Hom p ξ))
    (h : ∀ F ∈ RingHom.ker (eval₂Hom p ξ), ∀ G ∈ RingHom.ker (eval₂Hom p ξ),
      poisson D F G ∈ RingHom.ker (eval₂Hom p ξ))
    {F : MvPolynomial ι R} (hf : eval₂Hom p ξ F = 0)
    {v : ι → K} (hv : eval₂Hom p v F ≠ 0) :
    ∃ (η : ι → ℚ) (L : Type) (_ : Field L) (_ : CharZero L) (π : Series (Option ι) K →+* L),
      (∃ i, π (MvPowerSeries.X (some i)) ≠ 0) ∧
        RingHom.ker (eval₂Hom (π.comp (base hc p ξ η)) (moved π ξ η)) =
          RingHom.ker (eval₂Hom p ξ) := by
  obtain ⟨η,hη⟩ := Slice.through ξ hv
  obtain ⟨Y,hY,hl,hx⟩ := open_point (commutes hc η) (eval₂Hom p ξ) (tangent _ hp h η)
  obtain ⟨L,hL,π,hπ,_⟩ := fraction_at Y hY
  have : CharZero L := (RingHom.charZero_iff
    ((π.comp MvPowerSeries.C).comp (algebraMap ℚ K)).injective).mp inferInstance
  have hu (G : MvPolynomial ι R) :
      π (T hc p ξ η G) = 0 ↔ eval₂Hom p ξ G = 0 := by
    rw [← RingHom.mem_ker,hπ]
    exact ⟨fun hG => (taylor_const (commutes hc η) (eval₂Hom p ξ) G).symm.trans (centered hY hG),
      fun hG => hl (Ideal.mem_map_of_mem _ (show G ∈ RingHom.ker (eval₂Hom p ξ) from hG))⟩
  refine ⟨η,L,hL,inferInstance,π,escape hc η ?_ ((hu _).mpr hf) hη,?_⟩
  · obtain ⟨i,hi⟩ := hx
    exact ⟨i,fun he => hi (by rw [← hπ]; exact he)⟩
  rw [pushed]
  ext G
  exact hu G

end Gromov.Curved.Conormal.Degeneration
end
