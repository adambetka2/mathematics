module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace HigherOrderPDE.Waring

variable {F L D I : Type} [Field F] [Field L] [Algebra F L]

lemma card_le_of_integral [Fintype I] (y : I → L) {T : Type} [Fintype T] {x : T → L}
    (hx : AlgebraicIndependent F x)
    (hi : ∀ t, IsIntegral (Algebra.adjoin F (Set.range y)) (x t)) :
    Fintype.card T ≤ Fintype.card I := by
  let S := Algebra.adjoin F (Set.range y)
  let A := integralClosure S L
  let z : T → A := fun t => ⟨x t, hi t⟩
  have hz : AlgebraicIndependent F z :=
    AlgebraicIndependent.of_comp (A.val.restrictScalars F) hx
  have hS : Algebra.trdeg F S ≤ Cardinal.mk I := by
    have hs : Function.Surjective
        ((MvPolynomial.aeval y : MvPolynomial I F →ₐ[F] L).codRestrict S fun f => by
          change _ ∈ Algebra.adjoin F (Set.range y)
          rw [Algebra.adjoin_range_eq_range_aeval]
          exact ⟨f, rfl⟩) := by
      rintro ⟨u, hu⟩
      have hu' : u ∈ (MvPolynomial.aeval y : MvPolynomial I F →ₐ[F] L).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact hu
      obtain ⟨f, hf⟩ := hu'
      exact ⟨f, Subtype.ext hf⟩
    simpa using trdeg_le_of_surjective _ hs
  have hA : Algebra.trdeg S A = 0 := trdeg_eq_zero
  have hle := hz.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S (A := A), hA, add_zero] at hle
  simpa using hle.trans hS

theorem exists_place [Fintype D] [Fintype I] (x : D → L) (c : I → D → F)
    (T : Finset D) (hT : AlgebraicIndependent F fun t : T => x t)
    (hc : Fintype.card I < T.card) :
    ∃ (O : ValuationSubring L) (d₀ : D), (∀ a : F, algebraMap F L a ∈ O) ∧ x d₀ ≠ 0 ∧
      (∀ d, x d / x d₀ ∈ O) ∧
      ∀ i, O.valuation ((∑ d, algebraMap F L (c i d) * x d) / x d₀) < 1 := by
  classical
  let y : I → L := fun i => ∑ d, algebraMap F L (c i d) * x d
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hx₀ : x t₀ ≠ 0 := hT.ne_zero ⟨t₀, ht₀⟩
  by_contra! h
  have key : ∀ d, IsIntegral (Algebra.adjoin F (Set.range y)) (x d) := by
    intro d
    let s : Set L := Set.range (algebraMap F L) ∪ Set.range y
    have hmem : x d ∈ (⨅ V : {V : ValuationSubring L // s ⊆ V.toSubring}, V.val.toSubring) := by
      rw [Subring.mem_iInf]
      rintro ⟨O, hO⟩
      have hF : ∀ a : F, algebraMap F L a ∈ O := fun a => hO (Or.inl ⟨a, rfl⟩)
      have hy : ∀ i, y i ∈ O := fun i => hO (Or.inr ⟨i, rfl⟩)
      obtain ⟨d₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun d => O.valuation (x d)) ⟨t₀, Finset.mem_univ _⟩
      have hv₀ : 0 < O.valuation (x d₀) :=
        ((Valuation.pos_iff _).mpr hx₀).trans_le (hmax t₀ (Finset.mem_univ _))
      have hd₀ : x d₀ ≠ 0 := (Valuation.pos_iff _).mp hv₀
      have hall : ∀ d, x d / x d₀ ∈ O := fun d => by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
        exact (div_le_one₀ hv₀).mpr (hmax d (Finset.mem_univ _))
      obtain ⟨i, hi⟩ := h O d₀ hF hd₀ hall
      rw [map_div₀, one_le_div₀ hv₀] at hi
      change x d ∈ O
      rw [← ValuationSubring.valuation_le_one_iff]
      exact (hmax d (Finset.mem_univ _)).trans
        (hi.trans ((ValuationSubring.valuation_le_one_iff _ _).mpr (hy i)))
    rw [iInf_valuationSubring_superset] at hmem
    have hint : IsIntegral (Subring.closure s) (x d) := hmem
    have hle : Subring.closure s ≤ (Algebra.adjoin F (Set.range y)).toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | hu)
      · exact Subalgebra.algebraMap_mem _ a
      · exact Algebra.subset_adjoin hu
    obtain ⟨f, hf, hf0⟩ := hint
    refine ⟨f.map (Subring.inclusion hle), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hf0
  have := card_le_of_integral y hT fun t => key t
  rw [Fintype.card_coe] at this
  omega

section Reduction

variable {K k : Type} [Field K] [Algebra K L] [Field k] [Algebra K k]
  {J R ι : Type} [Fintype D] [Fintype J]

def Singular (A : J → MvPolynomial D K) (C : R → J → K) (x : ι → D → L) : Prop :=
  ∃ v : J → L, v ≠ 0 ∧ (∀ r, ∑ j, algebraMap K L (C r j) * v j = 0) ∧
    ∀ a, ∑ j, MvPolynomial.aeval (x a) (A j) * v j = 0

lemma aeval_scale {f : MvPolynomial D K} {m : ℕ} (hf : f.IsHomogeneous m) (s : L) (x : D → L) :
    MvPolynomial.aeval (fun d => s * x d) f = s ^ m * MvPolynomial.aeval x f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ d, e d = m := by
    have h := hf (MvPolynomial.mem_support_iff.mp he)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

lemma exists_pivot (O : ValuationSubring L) {v : J → L} (hv : v ≠ 0) :
    ∃ j₀, v j₀ ≠ 0 ∧ ∀ j, v j / v j₀ ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => O.valuation (v j)) ⟨i, Finset.mem_univ _⟩
  have hp : 0 < O.valuation (v j₀) :=
    ((Valuation.pos_iff _).mpr hi).trans_le (hmax i (Finset.mem_univ _))
  refine ⟨j₀, (Valuation.pos_iff _).mp hp, fun j => ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ hp).mpr (hmax j (Finset.mem_univ _))

theorem singular_place {A : J → MvPolynomial D K} {C : R → J → K} {x : ι → D → L} {m : ℕ}
    (hA : ∀ j, (A j).IsHomogeneous m) (O : ValuationSubring L) (i : K →+* O)
    (hi : ∀ a, (i a : L) = algebraMap K L a) (π : O →+* k)
    (hπ : ∀ a, π (i a) = algebraMap K k a) {s : ι → L} (hs : ∀ a, s a ≠ 0) (z : ι → D → O)
    (hz : ∀ a d, (z a d : L) = x a d / s a) (h : Singular A C x) :
    Singular A C fun a d => π (z a d) := by
  obtain ⟨v, hv, hC, hx⟩ := h
  obtain ⟨j₀, hj₀, hO⟩ := exists_pivot O hv
  let w : J → O := fun j => ⟨v j / v j₀, hO j⟩
  have hw : ∀ j, (w j : L) = v j * (v j₀)⁻¹ := fun j => div_eq_mul_inv _ _
  have hcoe (f : MvPolynomial D K) (y : D → O) :
      ((MvPolynomial.eval₂ i y f : O) : L) = MvPolynomial.aeval (fun d => (y d : L)) f := by
    have e := MvPolynomial.hom_eval₂ f i O.subtype y
    rw [MvPolynomial.aeval_def, show algebraMap K L = O.subtype.comp i from
      RingHom.ext fun a => (hi a).symm]
    exact e
  have hred (f : MvPolynomial D K) (y : D → O) :
      π (MvPolynomial.eval₂ i y f) = MvPolynomial.aeval (fun d => π (y d)) f := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, show algebraMap K k = π.comp i from
      RingHom.ext fun a => (hπ a).symm]
  refine ⟨fun j => π (w j), fun h0 => ?_, fun r => ?_, fun a => ?_⟩
  · have h1 : w j₀ = 1 := Subtype.ext (div_self hj₀)
    have h2 := congrFun h0 j₀
    simp only [h1, map_one, Pi.zero_apply, one_ne_zero] at h2
  · have e : ∑ j, i (C r j) * w j = 0 := by
      apply Subtype.ext
      push_cast
      simp_rw [hi, hw, ← mul_assoc, ← Finset.sum_mul]
      rw [hC r, zero_mul]
    simpa [hπ] using congrArg π e
  · have e : ∑ j, MvPolynomial.eval₂ i (z a) (A j) * w j = 0 := by
      apply Subtype.ext
      push_cast
      have hterm : ∀ j, MvPolynomial.aeval (fun d => (z a d : L)) (A j) =
          (s a)⁻¹ ^ m * MvPolynomial.aeval (x a) (A j) := fun j => by
        rw [← aeval_scale (hA j)]
        congr 1
        congr 1
        funext d
        rw [hz, div_eq_inv_mul]
      simp_rw [hcoe, hterm, hw, mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
      rw [hx a, zero_mul, mul_zero]
    simpa [hred] using congrArg π e

end Reduction

end HigherOrderPDE.Waring
end
