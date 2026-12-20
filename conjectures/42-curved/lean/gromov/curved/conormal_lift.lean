module

public import gromov.curved.conormal_simple

@[expose] public section

/-! The vanishing derivative of each accessible minor lifts infinitesimal changes of the covector to the kernel equations at any simple characteristic. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

open Matrix Module
variable {σ ι ν κ R K : Type} [CommRing R] [Field K] [Fintype σ] [DecidableEq σ]


def UpperOnto (M : Matrix (κ ⊕ ν) σ K) :=
  ∀ y : κ → K, ∃ z, ∀ i, (M *ᵥ z) (.inl i) = y i

def FlatTests (M : Matrix (κ ⊕ ν) σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K) :=
  ∀ (l : ν) (s : σ → κ ⊕ ν), (∀ i, s i ≠ .inr l) →
    ∀ a k r, s k = .inr r → ((M.submatrix s id).map p).adjugate a k ≠ 0 →
      ∀ i, p (pderiv i (M.submatrix s id).det) = 0

def SingularTests (M : Matrix (κ ⊕ ν) σ (MvPolynomial ι R)) (p : MvPolynomial ι R →+* K) :=
  ∀ (s : σ → κ ⊕ ν), p (M.submatrix s id).det = 0

omit [DecidableEq σ] in
lemma upper_replace (M : Matrix (κ ⊕ ν) σ K) (h : UpperOnto M) {a : σ} [DecidableEq σ]
    {b : σ → K} (hb : M *ᵥ b = 0) (ha : b a ≠ 0) (w : κ ⊕ ν → K) :
    UpperOnto (M.updateCol a w) := by
  intro y
  obtain ⟨z,hz⟩ := h y
  let v := z - (z a / b a) • b
  have he : v a = 0 := by simp [v,div_mul_cancel₀ _ ha]
  refine ⟨v,fun j => ?_⟩
  rw [erase_col,he,zero_smul,add_zero,Pi.single_zero,sub_zero]
  simp [v,mulVec_sub,mulVec_smul,hb,hz]

lemma cofactor_normal (M : Matrix (κ ⊕ ν) σ K) (h : UpperOnto M)
    (a : σ) (w : κ ⊕ ν → K) (s : σ → κ ⊕ ν) (hz : (M.submatrix s id).det = 0)
    (ht : ((M.updateCol a w).submatrix s id).det ≠ 0) :
    ∃ k r, s k = .inr r ∧ (M.submatrix s id).adjugate a k ≠ 0 := by
  let A := M.submatrix s id
  have he : (M.updateCol a w).submatrix s id = A.updateCol a (w ∘ s) := by
    ext; simp [updateCol_apply,A]
  rw [he,← cramer_apply,cramer_eq_adjugate_mulVec] at ht
  obtain ⟨z,hz'⟩ := h (fun i => w (.inl i))
  by_contra! hh
  have hv : (A.adjugate *ᵥ (w ∘ s)) a = (A.adjugate *ᵥ (A *ᵥ z)) a := by
    apply Finset.sum_congr rfl
    intro k _
    have hk : (A *ᵥ z) k = (M *ᵥ z) (s k) := rfl
    change A.adjugate a k * w (s k) = A.adjugate a k * (A *ᵥ z) k
    rw [hk]
    cases hs : s k with
    | inl i => rw [hz']
    | inr r => rw [show A.adjugate a k = 0 from hh k r hs,zero_mul,zero_mul]
  change A.det = 0 at hz
  rw [hv,mulVec_mulVec,adjugate_mul,hz,zero_smul,zero_mulVec] at ht
  exact ht rfl

variable [Fintype κ] [Fintype ν]
  {M : Matrix (κ ⊕ ν) σ (MvPolynomial ι R)} {p : MvPolynomial ι R →+* K}

theorem lift_simple (hu : UpperOnto (M.map p)) (hd : Fintype.card σ < Fintype.card κ + Fintype.card ν)
    (ht : SingularTests M p) (hf : FlatTests M p)
    {b : σ → K} (hb : M.map p *ᵥ b = 0) {a : σ} (ha : b a ≠ 0)
    (hs : ∀ z, M.map p *ᵥ z = 0 → z a = 0 → z = 0) (i : ι) :
    ∃ z, M.map p *ᵥ z = (M.map fun v => p (pderiv i v)) *ᵥ b := by
  let w := (M.map fun v => p (pderiv i v)) *ᵥ b
  by_contra h
  obtain ⟨l,s,hl,hne⟩ := restricted _ (augmented (M.map p) a w hs h)
    (upper_replace _ hu hb ha w) hd
  have hz : ((M.map p).submatrix s id).det = 0 := by
    have := ht s
    rw [RingHom.map_det] at this
    exact this
  obtain ⟨k,r,hk,ha'⟩ := cofactor_normal _ hu _ _ s hz hne
  have hi := hf l s hl a k r hk ha' i
  have hh : (M.submatrix s id).map p *ᵥ b = 0 := funext fun j => congrFun hb (s j)
  have he := diff_kernel _ p b hh i hi
  have heq : ((M.map p).updateCol a w).submatrix s id =
      ((M.submatrix s id).map p).updateCol a (w ∘ s) := by
    ext; simp [updateCol_apply]
  rw [heq,← cramer_apply,cramer_eq_adjugate_mulVec] at hne
  exact hne (congrFun he a)

theorem SingularTests.kernel (ht : SingularTests M p) :
    ∃ b, M.map p *ᵥ b = 0 ∧ b ≠ 0 := by
  by_contra! h
  have hi : Function.Injective (M.map p).mulVec :=
    (injective_iff_map_eq_zero (M.map p).mulVecLin).mpr h
  obtain ⟨r,hr⟩ := select_rows _ hi
  have := ht r
  rw [RingHom.map_det] at this
  exact hr this

end Gromov.Curved.Conormal
end
