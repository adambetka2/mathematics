module

public import gromov.curved.conormal_persistent

@[expose] public section

/-! If the covector derivative of a determinant vanishes, a kernel vector supplies a zero Cramer numerator. No differentiation of a chosen kernel vector is used. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

open Matrix Module
variable {σ ι ν κ R K : Type} [CommRing R] [Field K] [Fintype σ] [DecidableEq σ]


lemma diff_kernel (M : Matrix σ σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K)
    (b : σ → K) (hb : M.map p *ᵥ b = 0) (i : ι) (hi : p (pderiv i M.det) = 0) :
    (M.map p).adjugate *ᵥ ((M.map fun v => p (pderiv i v)) *ᵥ b) = 0 := by
  let d := fun v : MvPolynomial ι R => p (pderiv i v)
  have he : M.adjugate.map d * M.map p + (M.map p).adjugate * M.map d = 0 := by
    rw [show (M.map p).adjugate = M.adjugate.map p from (p.map_adjugate M).symm]
    ext a c
    have hh := congrArg d (congrArg (fun A : Matrix σ σ (MvPolynomial ι R) => A a c)
      (Matrix.adjugate_mul M))
    simp only [d,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,map_sum,pderiv_mul,
      map_add,map_mul,hi,zero_mul,zero_add,Finset.sum_add_distrib] at hh
    by_cases hac : a = c <;> simpa [d,Matrix.mul_apply,hac] using hh
  have hh := congrArg (fun A : Matrix σ σ K => A *ᵥ b) he
  simpa only [add_mulVec,← mulVec_mulVec,hb,mulVec_zero,zero_add,zero_mulVec] using hh

omit [DecidableEq σ] in
lemma erase_col (M : Matrix κ σ K) (a : σ) (w : κ → K) (z : σ → K) [DecidableEq σ] :
    M.updateCol a w *ᵥ z = M *ᵥ (z - Pi.single a (z a)) + z a • w := by
  rw [mulVec_sub,mulVec_single]
  ext i
  simp only [mulVec,dotProduct,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    updateCol_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),← Finset.add_sum_erase _
    (fun j => M i j * z j) (Finset.mem_univ a),ite_eq_left rfl]
  have he : (∑ j ∈ Finset.univ.erase a, (if j = a then w i else M i j) * z j) =
      ∑ j ∈ Finset.univ.erase a, M i j * z j := by
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [he]
  simp [col]
  ring

lemma augmented (M : Matrix κ σ K) (a : σ) (w : κ → K)
    (h : ∀ z, M *ᵥ z = 0 → z a = 0 → z = 0)
    (hw : ¬∃ z, M *ᵥ z = w) :
    Function.Injective (M.updateCol a w).mulVec := by
  apply (injective_iff_map_eq_zero (M.updateCol a w).mulVecLin).mpr
  intro z hz
  change M.updateCol a w *ᵥ z = 0 at hz
  rw [erase_col] at hz
  by_cases ha : z a = 0
  · rw [ha,zero_smul,add_zero,Pi.single_zero,sub_zero] at hz
    exact h z hz ha
  apply False.elim
  apply hw
  refine ⟨-(z a)⁻¹ • (z - Pi.single a (z a)),?_⟩
  rw [mulVec_smul,eq_neg_of_add_eq_zero_left hz,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ ha]

lemma restricted [Fintype κ] [Fintype ν]
    (M : Matrix (κ ⊕ ν) σ K) (hi : Function.Injective M.mulVec)
    (hs : ∀ y : κ → K, ∃ z, ∀ i, (M *ᵥ z) (.inl i) = y i)
    (hd : Fintype.card σ < Fintype.card κ + Fintype.card ν) :
    ∃ (l : ν) (s : σ → κ ⊕ ν), (∀ i, s i ≠ .inr l) ∧ (M.submatrix s id).det ≠ 0 := by
  classical
  have hx : ∃ l : ν, ¬∃ z, M *ᵥ z = Pi.single (.inr l) 1 := by
    by_contra! h
    choose v hv using h
    have hu : Function.Surjective M.mulVecLin := by
      intro y
      obtain ⟨z,hz⟩ := hs (fun i => y (.inl i))
      let u := fun l => y (.inr l) - (M *ᵥ z) (.inr l)
      refine ⟨z + ∑ l, u l • v l,?_⟩
      rw [map_add,map_sum]
      have hv' (l) : M.mulVecLin (v l) = Pi.single (.inr l) 1 := hv l
      simp only [map_smul,hv']
      ext x
      rcases x with i|l
      · simp [Finset.sum_apply,hz]
      simp [Pi.single_apply,Finset.sum_apply,u,mul_ite]
    have := LinearMap.finrank_le_finrank_of_surjective hu
    rw [finrank_pi,finrank_pi,Fintype.card_sum] at this
    omega
  obtain ⟨l,hl⟩ := hx
  let S := {t : κ ⊕ ν // t ≠ .inr l}
  let N := M.submatrix (Subtype.val : S → _) id
  have hn : Function.Injective N.mulVec := by
    apply (injective_iff_map_eq_zero N.mulVecLin).mpr
    intro z hz
    let c := (M *ᵥ z) (.inr l)
    have he : M *ᵥ z = c • (Pi.single (.inr l) 1 : κ ⊕ ν → K) := by
      funext i
      by_cases h : i = .inr l
      · simp [h,c]
      simp only [Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero]
      exact congrFun hz (⟨i,h⟩ : S)
    by_cases hc : c = 0
    · exact hi (by rw [he,hc,zero_smul,mulVec_zero])
    exact (hl ⟨c⁻¹ • z,by rw [mulVec_smul,he,inv_smul_smul₀ hc]⟩).elim
  obtain ⟨s,hs⟩ := select_rows _ hn
  exact ⟨l,fun i => (s i).val,fun i => (s i).property,hs⟩

end Gromov.Curved.Conormal
end
