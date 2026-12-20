module

public import gromov.curved.conormal_lift

@[expose] public section

/-! Differentiate the adjugate identity twice for an affine pencil, with the lift vectors held constant. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

open Matrix Module
variable {σ ι ν κ R K : Type} [CommRing R] [Field K] [Fintype σ] [DecidableEq σ]


abbrev dm (M : Matrix σ σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K) (i : ι) :=
  M.map fun v => p (pderiv i v)

abbrev ddm (M : Matrix σ σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K) (i j : ι) :=
  M.map fun v => p (pderiv j (pderiv i v))

lemma diff_adjugate (M : Matrix σ σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K)
    (i : ι) (hi : p (pderiv i M.det) = 0) :
    dm M.adjugate p i * M.map p + (M.map p).adjugate * dm M p i = 0 := by
  rw [show (M.map p).adjugate = M.adjugate.map p from (p.map_adjugate M).symm]
  ext a c
  have hh := congrArg (fun v => p (pderiv i v)) (congrArg
    (fun A : Matrix σ σ (MvPolynomial ι R) => A a c) (Matrix.adjugate_mul M))
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,map_sum,pderiv_mul,
    map_add,map_mul,hi,zero_mul,zero_add,Finset.sum_add_distrib] at hh
  by_cases hac : a = c <;> simpa [dm,Matrix.mul_apply,hac] using hh

lemma twice_adjugate (M : Matrix σ σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K)
    (i j : ι) (hi : p (pderiv j (pderiv i M.det)) = 0)
    (hl : ∀ a c, pderiv j (pderiv i (M a c)) = 0) :
    ddm M.adjugate p i j * M.map p + dm M.adjugate p i * dm M p j +
      dm M.adjugate p j * dm M p i = 0 := by
  ext a c
  have hh := congrArg (fun v => p (pderiv j (pderiv i v))) (congrArg
    (fun A : Matrix σ σ (MvPolynomial ι R) => A a c) (Matrix.adjugate_mul M))
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,map_sum,pderiv_mul,
    map_add,map_mul,hl,hi,zero_mul,mul_zero,zero_add,add_zero,Finset.sum_add_distrib] at hh
  by_cases hac : a = c <;> simpa [ddm,dm,Matrix.mul_apply,hac] using hh

lemma twice_kernel (M : Matrix σ σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K)
    (i j : ι) (hi : p (pderiv i M.det) = 0) (hj : p (pderiv j M.det) = 0)
    (hij : p (pderiv j (pderiv i M.det)) = 0)
    (hl : ∀ a c, pderiv j (pderiv i (M a c)) = 0)
    (b u v : σ → K) (hb : M.map p *ᵥ b = 0)
    (hu : M.map p *ᵥ u = dm M p i *ᵥ b) (hv : M.map p *ᵥ v = dm M p j *ᵥ b) :
    (M.map p).adjugate *ᵥ (dm M p i *ᵥ v + dm M p j *ᵥ u) = 0 := by
  have ha := congrArg (fun A : Matrix σ σ K => A *ᵥ v) (diff_adjugate M p i hi)
  have hc := congrArg (fun A : Matrix σ σ K => A *ᵥ u) (diff_adjugate M p j hj)
  have hh := congrArg (fun A : Matrix σ σ K => A *ᵥ b) (twice_adjugate M p i j hij hl)
  simp only [add_mulVec,← mulVec_mulVec,hb,hv,hu,mulVec_zero,zero_add,zero_mulVec] at ha hc hh
  rw [mulVec_add,eq_neg_of_add_eq_zero_right ha,eq_neg_of_add_eq_zero_right hc,← neg_add,hh,neg_zero]

def FlatTwice (M : Matrix (κ ⊕ ν) σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K) :=
  ∀ (l : ν) (s : σ → κ ⊕ ν), (∀ i, s i ≠ .inr l) →
    ∀ a k r, s k = .inr r → ((M.submatrix s id).map p).adjugate a k ≠ 0 →
      ∀ i j, p (pderiv j (pderiv i (M.submatrix s id).det)) = 0

variable [Fintype κ] [Fintype ν]
  {M : Matrix (κ ⊕ ν) σ (MvPolynomial ι R)} {p : MvPolynomial ι R →+* K}

theorem lift_twice (hu : UpperOnto (M.map p)) (hd : Fintype.card σ < Fintype.card κ + Fintype.card ν)
    (ht : SingularTests M p) (hf : FlatTests M p) (hf' : FlatTwice M p)
    {b : σ → K} (hb : M.map p *ᵥ b = 0) {a : σ} (ha : b a ≠ 0)
    (hs : ∀ z, M.map p *ᵥ z = 0 → z a = 0 → z = 0) (i j : ι)
    (hl : ∀ r c, pderiv j (pderiv i (M r c)) = 0)
    (u v : σ → K) (hi : M.map p *ᵥ u = (M.map fun w => p (pderiv i w)) *ᵥ b)
    (hj : M.map p *ᵥ v = (M.map fun w => p (pderiv j w)) *ᵥ b) :
    ∃ z, M.map p *ᵥ z = (M.map fun w => p (pderiv i w)) *ᵥ v +
      (M.map fun w => p (pderiv j w)) *ᵥ u := by
  let w := (M.map fun w => p (pderiv i w)) *ᵥ v + (M.map fun w => p (pderiv j w)) *ᵥ u
  by_contra h
  obtain ⟨l,s,hs',hne⟩ := restricted _ (augmented (M.map p) a w hs h)
    (upper_replace _ hu hb ha w) hd
  have hz : ((M.map p).submatrix s id).det = 0 := by
    have := ht s
    rw [RingHom.map_det] at this
    exact this
  obtain ⟨k,r,hk,ha'⟩ := cofactor_normal _ hu _ _ s hz hne
  have he := twice_kernel (M.submatrix s id) p i j
    (hf l s hs' a k r hk ha' i) (hf l s hs' a k r hk ha' j) (hf' l s hs' a k r hk ha' i j)
    (fun x c => hl (s x) c) b u v (funext fun x => congrFun hb (s x))
    (funext fun x => congrFun hi (s x)) (funext fun x => congrFun hj (s x))
  have heq : ((M.map p).updateCol a w).submatrix s id =
      ((M.submatrix s id).map p).updateCol a (w ∘ s) := by
    ext; simp [updateCol_apply]
  rw [heq,← cramer_apply,cramer_eq_adjugate_mulVec] at hne
  exact hne (congrFun he a)

end Gromov.Curved.Conormal
end
