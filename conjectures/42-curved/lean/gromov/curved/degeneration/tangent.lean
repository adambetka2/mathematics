module

public import gromov.curved.layer.range

@[expose] public section

/-! Move at a prime itself. Isotropy of the differentiated equations suffices for tangency on a covector line. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Slice MvPowerSeries MvPolynomial
variable {ι R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] [Fintype ι]
    {D : ι → Derivation ℚ R R} {p : R →+* K} {ξ : ι → K}

omit [CharZero K] in
lemma tangent (ψ : MvPolynomial ι R →+* K) (hp : Fractions ψ)
    (h : ∀ F ∈ RingHom.ker ψ, ∀ G ∈ RingHom.ker ψ, poisson D F G ∈ RingHom.ker ψ)
    (η : ι → ℚ) : Tangential (lineD D η) (RingHom.ker ψ) := by
  classical
  apply tangible ψ hp
  intro hs
  have hr (v : Option ι → K) : v ∈ Slice.rows ψ (lineD D η) := by rw [hs]; trivial
  obtain ⟨F,t,hf,ht,he⟩ := Slice.realize ψ hp (hr (Pi.single none 1))
  have hz (i : ι) : ψ (dx (D i) F) = 0 := by
    change ψ (lineD D η (some i) F) = 0
    simpa only [Pi.single_eq_of_ne (by simp : some i ≠ (none : Option ι)),mul_zero]
      using he (some i)
  have hv (i : ι) : ψ (MvPolynomial.pderiv i F) = 0 := by
    obtain ⟨G,u,hg,hu,ha⟩ := Slice.realize ψ hp (hr (Pi.single (some i) 1))
    have hg' (j : ι) : ψ (dx (D j) G) = if j = i then u else 0 := by
      change ψ (lineD D η (some j) G) = _
      simpa only [Pi.single_apply,Option.some.injEq,mul_ite,mul_one,mul_zero] using ha (some j)
    have hh : poisson D F G ∈ RingHom.ker ψ := h F hf G hg
    rw [RingHom.mem_ker] at hh
    simp only [poisson,map_sum,map_sub,map_mul,hg',hz,mul_zero,sub_zero,mul_ite,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
    exact (mul_eq_zero.mp hh).resolve_right hu
  have hh := he none
  rw [along_line,map_sum] at hh
  simp only [map_mul,hv,mul_zero,Finset.sum_const_zero,Pi.single_eq_same,mul_one] at hh
  exact ht hh.symm

lemma open_point [DecidableEq ι] (hc : Commutes D) (p : R →+* K)
    (ht : Tangential D (RingHom.ker p)) :
    ∃ Y : Ideal (Series ι K), Y.IsPrime ∧ (RingHom.ker p).map (taylor hc p) ≤ Y ∧
        ∃ i, MvPowerSeries.X i ∉ Y := by
  apply Slice.positive
  intro L
  obtain ⟨B,hB,hL,hI,F,hF⟩ := Slice.avoid hc p ht L
  obtain ⟨E,c,rfl⟩ := hB.write
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hF (by simp [read_apply,h])
  exact ⟨i.val,fun hm => hi ((read_one c i).symm.trans (hL _ hm)),
    fun hm => hi ((read_one c i).symm.trans (hI _ hm))⟩

end Gromov.Curved.Conormal.Degeneration
end
