module

public import gromov.curved.slice.tangent
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! A rational line meeting the complement of a hypersurface, and the formal motion of its coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open MvPolynomial
variable {ι R : Type} [CommRing R] [Algebra ℚ R] {Q : Ideal R} {D : ι → Derivation ℚ R R}
variable {K : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {p : R →+* K} {ξ : ι → K}

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R] in
lemma through (ξ : ι → K) {F : MvPolynomial ι R} {v : ι → K} (h : eval₂Hom p v F ≠ 0) :
    ∃ η : ι → ℚ, Polynomial.eval 1 (line ξ (algebraMap ℚ K ∘ η) (MvPolynomial.map p F)) ≠ 0 := by
  by_contra! hh
  let s := fun i => Set.range (fun t => ξ i + algebraMap ℚ K t)
  have he : MvPolynomial.map p F = 0 := by
    refine funext_set s (fun i => Set.infinite_range_of_injective
      (fun a b ha => (algebraMap ℚ K).injective (add_left_cancel ha))) ?_
    intro x hx
    choose η hx' using fun i => hx i (Set.mem_univ _)
    have hu : x = fun i => ξ i + 1 * (algebraMap ℚ K ∘ η) i := by
      funext i
      rw [one_mul]; exact (hx' i).symm
    rw [hu,map_zero,← line_value]; exact hh η
  exact h (show eval₂ p v F = 0 by rw [← eval_map,he,map_zero])

abbrev T (h : Commutes D) (p : R →+* K) (ξ : ι → K) (η : ι → ℚ) :=
  taylor (commutes h η) (eval₂Hom p ξ)

abbrev base (h : Commutes D) (p : R →+* K) (ξ : ι → K) (η : ι → ℚ) :=
  (T h p ξ η).comp (MvPolynomial.C : R →+* MvPolynomial ι R)

lemma base_const (h : Commutes D) (η : ι → ℚ) (f : R) :
    constantCoeff (base h p ξ η f) = p f := by
  rw [base,RingHom.comp_apply,T,taylor_const,eval₂Hom_C]

lemma base_none (h : Commutes D) (η : ι → ℚ) (f : R) :
    MvPowerSeries.pderiv none (base h p ξ η f) = 0 := by
  rw [base,RingHom.comp_apply,T,taylor_shift,along_line]
  simp only [MvPolynomial.pderiv_C,mul_zero,Finset.sum_const_zero,map_zero]

lemma base_some (h : Commutes D) (η : ι → ℚ) (f : R) (i : ι) :
    MvPowerSeries.pderiv (some i) (base h p ξ η f) = base h p ξ η (D i f) := by
  rw [base,RingHom.comp_apply,T,taylor_shift]
  exact congrArg (T h p ξ η) (dx_C (D i) f)

lemma T_X (h : Commutes D) (η : ι → ℚ) (i : ι) :
    T h p ξ η (MvPolynomial.X i) = MvPowerSeries.C (ξ i) +
      MvPowerSeries.X none * MvPowerSeries.C (algebraMap ℚ K (η i)) := by
  ext a
  induction a using power_induction with
  | base =>
    rw [coeff_zero_eq_constantCoeff_apply,T,taylor_const,eval₂Hom_X']
    simp
  | step a j _ =>
    apply next_coeff j
    rw [T,taylor_shift,map_add,Derivation.leibniz,
      MvPowerSeries.pderiv_C,MvPowerSeries.pderiv_C,smul_zero,zero_add,zero_add,
      smul_eq_mul,MvPowerSeries.pderiv_X]
    cases j with
    | none =>
      rw [along_line]
      simp only [MvPolynomial.pderiv_X,Pi.single_apply,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      have he := DFunLike.congr_fun (RingHom.ext_rat
        ((T h p ξ η).comp (algebraMap ℚ (MvPolynomial ι R)))
        ((MvPowerSeries.C : K →+* Series (Option ι) K).comp (algebraMap ℚ K))) (η i)
      exact congrArg (MvPowerSeries.coeff a) he
    | some j =>
      have hz : lineD D η (some j) (MvPolynomial.X i) = 0 := dx_X _ _
      rw [hz,map_zero,Pi.single_eq_of_ne (by simp),mul_zero]

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
lemma transcend {Y : Ideal (Series (Option ι) K)} (hp : Y.IsPrime)
    (ht : MvPowerSeries.X none ∉ Y) (F : Polynomial K)
    (hf : Polynomial.eval₂ MvPowerSeries.C (MvPowerSeries.X none) F ∈ Y) : F = 0 := by
  induction F using Polynomial.recOnHorner with
  | M0 => rfl
  | MC F a hz ha _ =>
    have hh := centered hp hf
    rw [Polynomial.eval₂_add,Polynomial.eval₂_C,map_add,MvPowerSeries.constantCoeff_C] at hh
    have hc : constantCoeff (Polynomial.eval₂ (MvPowerSeries.C : K →+* Series (Option ι) K)
        (MvPowerSeries.X none) F) = F.coeff 0 := by
      rw [← Polynomial.coe_eval₂RingHom,← RingHom.comp_apply]
      have he : MvPowerSeries.constantCoeff.comp (Polynomial.eval₂RingHom
          (MvPowerSeries.C : K →+* Series (Option ι) K) (MvPowerSeries.X none)) =
          Polynomial.evalRingHom 0 := by
        ext <;> simp
      rw [he,Polynomial.coe_evalRingHom,Polynomial.coeff_zero_eq_eval_zero]
    rw [hc,hz,zero_add] at hh
    exact (ha hh).elim
  | MX F _ ih =>
    rw [Polynomial.eval₂_mul,Polynomial.eval₂_X] at hf
    rw [ih ((hp.mem_or_mem hf).resolve_right ht),zero_mul]

variable {L : Type} [Field L] {π : Series (Option ι) K →+* L}

lemma central (h : Commutes D) (η : ι → ℚ)
    (hx : ∀ i, π (MvPowerSeries.X (some i)) = 0) (f : R) :
    π (base h p ξ η f) = π (MvPowerSeries.C (p f)) := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker]
  apply coordinates
  intro a ha
  have hn : a ≠ 0 := by
    intro he
    apply ha
    rw [he,coeff_zero_eq_constantCoeff_apply,map_sub,base_const,MvPowerSeries.constantCoeff_C,sub_self]
  obtain ⟨j,hj⟩ := DFunLike.ne_iff.mp hn
  have hh : 1 ≤ a j := Nat.one_le_iff_ne_zero.mpr hj
  cases j with
  | some i => exact ⟨some i,hh,hx i⟩
  | none =>
    have hv : unit none ≤ a := Finsupp.single_le_iff.mpr hh
    apply (ha _).elim
    conv_lhs => rw [← tsub_add_cancel_of_le hv]
    rw [← map_zero (MvPowerSeries.coeff (a - unit none + unit none) :
      Series (Option ι) K →ₗ[K] K)]
    apply next_coeff none
    rw [map_sub,base_none,MvPowerSeries.pderiv_C,sub_zero,map_zero,map_zero,map_zero]

theorem escape (h : Commutes D) (η : ι → ℚ)
    (ht : ∃ i, π (MvPowerSeries.X i) ≠ 0)
    {F : MvPolynomial ι R} (hf : π (T h p ξ η F) = 0)
    (hl : Polynomial.eval 1 (line ξ (algebraMap ℚ K ∘ η) (MvPolynomial.map p F)) ≠ 0) :
    ∃ i, π (MvPowerSeries.X (some i)) ≠ 0 := by
  by_contra! hx
  have h₀ : π (MvPowerSeries.X none) ≠ 0 := by
    obtain ⟨_|i,hi⟩ := ht
    · exact hi
    · exact (hi (hx i)).elim
  let G := line ξ (algebraMap ℚ K ∘ η) (MvPolynomial.map p F)
  let A : Polynomial K →+* Series (Option ι) K :=
    Polynomial.eval₂RingHom MvPowerSeries.C (MvPowerSeries.X none)
  have he : π.comp (T h p ξ η) = (π.comp A).comp
      ((line ξ (algebraMap ℚ K ∘ η)).comp (MvPolynomial.map p)) := by
    ext x
    · simpa only [RingHom.comp_apply,MvPolynomial.map_C,line,eval₂Hom_C,A,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using
        (central (p := p) (ξ := ξ) h η hx x : π (T h p ξ η (MvPolynomial.C x)) = _)
    · simp only [RingHom.comp_apply,T_X,MvPolynomial.map_X,line,eval₂Hom_X',A,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_add,Polynomial.eval₂_mul,
        Polynomial.eval₂_C,Polynomial.eval₂_X,Function.comp_apply]
  have hg : A G ∈ RingHom.ker π := (DFunLike.congr_fun he F).symm.trans hf
  have hz : G = 0 := transcend (RingHom.ker_isPrime π) h₀ G hg
  exact hl (show Polynomial.eval 1 G = 0 by rw [hz,Polynomial.eval_zero])

end Gromov.Curved.Conormal.Slice
end
