module

public import ym_mass_gap.continuum_bridge.os_spectral

/-! Spectral projection laws from scalar finite measures and squared norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set ContinuousLinearMap

namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)

/-- The diagonal is real, so polarization gives self-adjointness. -/
theorem projection_symm
    (diag : ∀ {A : Set ℝ}, MeasurableSet A → ∀ x, ((μ x).real A : ℂ) = inner ℂ x (P A x))
    {A : Set ℝ} (ha : MeasurableSet A) : adjoint (P A) = P A := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun x => ?_)
  change inner ℂ (adjoint (P A) x) x = inner ℂ (P A x) x
  rw [adjoint_inner_left, ← inner_conj_symm (P A x) x, ← diag ha, Complex.conj_ofReal]

/-- Squared norms force idempotence. For nested sets the difference is
itself a projection, so multiplication by the larger projection fixes
the smaller one. Apply this twice to the two descriptions of `A ∖ B`. -/
theorem projection_inter
    (fin : ∀ x, IsFiniteMeasure (μ x))
    (diag : ∀ {A : Set ℝ}, MeasurableSet A → ∀ x, ((μ x).real A : ℂ) = inner ℂ x (P A x))
    (sq : ∀ {A : Set ℝ}, MeasurableSet A → ∀ x, ‖P A x‖^2 = (μ x).real A)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (P A).comp (P B) = P (A ∩ B) := by
  have proj {S : Set ℝ} (hs : MeasurableSet S) : IsStarProjection (P S) := by
    have h := projection_symm P μ diag hs
    refine isStarProjection_iff'.mpr ⟨?_, (star_eq_adjoint _).trans h⟩
    refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun x => ?_)
    change inner ℂ (P S (P S x)) x = inner ℂ (P S x) x
    rw [← h, adjoint_inner_left, h, ← inner_conj_symm (P S x) x, ← diag hs,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, sq hs]
  have diff {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T) :
      P S - P (S ∩ T) = P (S \ T) := by
    refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun x => ?_)
    change inner ℂ (P S x - P (S ∩ T) x) x = inner ℂ (P (S \ T) x) x
    have := fin x
    rw [← inner_conj_symm, ← inner_conj_symm (P (S \ T) x) x, inner_sub_right,
      ← diag hs, ← diag (hs.inter ht), ← diag (hs.diff ht), ← Complex.ofReal_sub,
      sub_eq_of_eq_add (measureReal_sdiff_add_inter (μ := μ x) (s := S) ht).symm]
  have nested {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T) (sub : T ⊆ S) :
      IsStarProjection (P S - P T) := by
    have h := diff hs ht
    rw [inter_eq_self_of_subset_right sub] at h
    rw [h]
    exact proj (hs.diff ht)
  have : HasUniqueDiv (H →L[ℂ] H) := .of_isTorsionFree ℂ _
  have small := ((proj (ha.inter hb)).sub_iff_mul_eq_left (proj hb)).mp
    (nested hb (ha.inter hb) inter_subset_right)
  have large := ((proj hb).sub_iff_mul_eq_right (proj (ha.union hb))).mp
    (nested (ha.union hb) hb subset_union_right)
  have h := diff (ha.union hb) hb
  rw [inter_eq_self_of_subset_right subset_union_right, union_sdiff_right, ← diff ha hb] at h
  have hm := congrArg (· * P B) h.symm
  rw [sub_mul, sub_mul, small, large, (proj hb).isIdempotentElem.eq, sub_self] at hm
  exact sub_eq_zero.mp hm

open Filter Topology in
/-- Strong countable additivity. The squared error of a finite partial sum
is exactly the scalar measure of the part of the union still missing. -/
theorem projection_hasSum (P : PreHamiltonianPVM H) {A : ℕ → Set ℝ}
    (ha : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (x : H) :
    HasSum (fun i => P.proj (A i) x) (P.proj (⋃ i, A i) x) := by
  have := P.finite x
  have hμ : HasSum (fun i => (P.law x).real (A i)) ((P.law x).real (⋃ i, A i)) := by
    rw [measureReal_def, measure_iUnion hd ha, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal (f := fun i => P.law x (A i))
      (by rw [← measure_iUnion hd ha]; exact measure_ne_top _ _)
  have ht := (Tendsto.const_sub ((P.law x).real (⋃ i, A i)) hμ).sqrt
  rw [sub_self, Real.sqrt_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine ht.congr fun s => ?_
  let D := (⋃ i, A i) \ ⋃ i ∈ s, A i
  have hU := MeasurableSet.iUnion ha
  have hs : MeasurableSet (⋃ i ∈ s, A i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ha i
  have hD : MeasurableSet D := hU.diff hs
  have tail (y : H) : (P.law y).real D =
      (P.law y).real (⋃ i, A i) - ∑ i ∈ s, (P.law y).real (A i) := by
    have := P.finite y
    unfold D
    rw [measureReal_sdiff
      (iUnion₂_subset fun i _ => subset_iUnion A i) hs,
      measureReal_biUnion_finset (hd.set_pairwise _) (fun i _ => ha i)]
  have he : (P.proj D).toLinearMap = (P.proj (⋃ i, A i)).toLinearMap -
      ∑ i ∈ s, (P.proj (A i)).toLinearMap := by
    refine (ext_inner_map _ _).mp fun y => ?_
    rw [LinearMap.sub_apply, LinearMap.sum_apply, ← inner_conj_symm, ← inner_conj_symm _ y,
      inner_sub_right, inner_sum]
    simp only [coe_coe, ← P.diag_identity hD, ← P.diag_identity hU,
      ← P.diag_identity (ha _), tail, Complex.ofReal_sub, Complex.ofReal_sum]
  have hx := LinearMap.congr_fun he x
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, coe_coe] at hx
  rw [norm_sub_rev, ← hx, norm_eq_sqrt_re_inner (𝕜 := ℂ), ← adjoint_inner_right,
    P.proj_selfAdjoint hD, ← comp_apply, P.proj_inter hD hD, inter_self, ← P.diag_identity hD,
    RCLike.re_to_complex, Complex.ofReal_re, tail]

end YMMassGap.ContinuumBridge
