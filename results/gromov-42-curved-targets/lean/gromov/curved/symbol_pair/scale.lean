module

public import gromov.curved.graded_stationary

@[expose] public section

/-! Normalize the covector at infinity. Each separate homogeneous slice still annihilates the graded module. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}

open Ambient.Graded
def size (a : Graded.Pow n) := ∑ i, a i

def layer (F : Symb n q) (j : ℕ) :=
  ∑ a ∈ F.support, monomial a (if size a = j then F.coeff a else 0)

lemma layer_coeff (F : Symb n q) (j : ℕ) (a : Graded.Pow n) :
    (layer F j).coeff a = if size a = j then F.coeff a else 0 := by
  rw [layer,coeff_sum,Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [coeff_monomial,hb.symm]
  · intro ha
    rw [notMem_support_iff.mp ha]
    simp

lemma layer_ann {F : Symb n q} (h : F ∈ ann n q) (j : ℕ) : layer F j ∈ ann n q := by
  classical
  apply ann_of
  intro s
  apply First.lead
  intro d
  by_cases hd : d = j
  · obtain ⟨w,hw,he⟩ := (show Lead (F • basic q s) from h _).first d
    refine ⟨w,hw,fun t a ha => ?_⟩
    rw [he _ _ ha]
    by_cases hz : deg a = d
    · have hsize : size (idx a) = j := by simpa [size,deg] using hz.trans hd
      by_cases ht : t = s <;> simp [basic,ht,layer_coeff,hsize]
    simp [hz]
  refine ⟨0,Submodule.zero_mem _,fun t a _ => ?_⟩
  by_cases hz : deg a = d
  · have hsize : size (idx a) ≠ j := by simpa [size,deg] using
        (show deg a ≠ j from hz.symm ▸ hd)
    by_cases ht : t = s <;> simp [basic,ht,layer_coeff,hsize]
  simp [hz]

omit [CharZero K] in
lemma scaled (F : Symb n q) (j : ℕ) (t : K) :
    eval₂Hom p (t • ξ) (layer F j) = t^j * eval₂Hom p ξ (layer F j) := by
  simp only [coe_eval₂Hom,eval₂_eq',Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [layer_coeff,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  by_cases h : size a = j
  · rw [← h]
    unfold size
    ring
  simp [h]

lemma layers (F : Symb n q) : F = ∑ j ∈ F.support.image size, layer F j := by
  ext a
  rw [coeff_sum]
  by_cases ha : a ∈ F.support
  · simp [layer_coeff,Finset.mem_image_of_mem size ha]
  simp [layer_coeff,notMem_support_iff.mp ha]

omit [CharZero K] in
lemma scale_ann (h : ∀ F ∈ ann n q, eval₂Hom p ξ F = 0) (t : K) :
    ∀ F ∈ ann n q, eval₂Hom p (t • ξ) F = 0 := by
  intro F hF
  rw [layers F,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [scaled,h _ (layer_ann hF j),mul_zero]

end Gromov.Curved.Conormal.SymbolPair
end
