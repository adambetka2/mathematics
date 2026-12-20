module

public import gromov.curved.layer.connection

@[expose] public section

/-! Clear one denominator for a relation and its transport simultaneously, then remove the unit. This step keeps possible torsion in the quotient. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

variable {R S M L K : Type} [CommRing R] [CommRing S] [Field K]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module S L]

variable (P : Submonoid R) [Algebra R S] [IsLocalization P S]
    [Module R L] [IsScalarTower R S L] (f : M →ₗ[R] L) [IsLocalizedModule P f]
variable {x y v w : M} {d : Rate R} {E : Rate S} {c : R}

omit [Module R L] [IsScalarTower R S L] [IsLocalizedModule P f] in
lemma scaled_descend {x y v w : L} {a b k : S} (hk : IsUnit k) (h : a • x + b • y = 0)
    (he : onTerm E x v (a*k) + onTerm E y w (b*k) = 0) :
    onTerm E x v a + onTerm E y w b = 0 := by
  apply hk.smul_left_cancel.mp
  rw [smul_zero]
  have hh : E k • (a • x + b • y) = 0 := by rw [h,smul_zero]
  simp only [onTerm,Rate.mul] at he ⊢
  calc
    _ = (a * E k + k * E a) • x + (a*k) • v + ((b * E k + k * E b) • y + (b*k) • w) -
        E k • (a • x + b • y) := by module
    _ = 0 := by rw [he,hh]; simp

include P f in
lemma local_descend (hc : c ∈ P) (hd : ∀ a b : R, a • x + b • y = 0 →
    c • (onTerm d x v a + onTerm d y w b) = 0)
    (he : ∀ r, E (algebraMap R S r) = algebraMap R S (d r)) :
    descends E (f x) (f y) (f v) (f w) := by
  intro a b hab
  obtain ⟨r,s,k,hr,hs⟩ := IsLocalization.surj₂ P S a b
  apply scaled_descend (IsLocalization.map_units S k) hab
  rw [hr,hs]
  have hz : f (r • x + s • y) = 0 := by
    rw [map_add,map_smul,map_smul,← IsScalarTower.algebraMap_smul S r,
      ← IsScalarTower.algebraMap_smul S s,← hr,← hs,mul_comm a,mul_comm b,
      mul_smul,mul_smul,← smul_add,hab,smul_zero]
  obtain ⟨k',hk'⟩ := (IsLocalizedModule.eq_zero_iff P f).mp hz
  have ht : f (r • x + s • y) = 0 := hz
  rw [map_add,map_smul,map_smul,← IsScalarTower.algebraMap_smul S r,
    ← IsScalarTower.algebraMap_smul S s] at ht
  apply scaled_descend (IsLocalization.map_units S k') ht
  rw [← map_mul,← map_mul]
  have hh : (r*k'.val) • x + (s*k'.val) • y = 0 := by
    rw [mul_comm r,mul_comm s,mul_smul,mul_smul,← smul_add]
    exact hk'
  have hu := congrArg f (hd _ _ hh)
  rw [map_smul,map_zero,← IsScalarTower.algebraMap_smul S c] at hu
  have hv := (IsLocalization.map_units S (⟨c,hc⟩ : P)).smul_left_cancel.mp
    (hu.trans (smul_zero _).symm)
  simp only [onTerm,he,IsScalarTower.algebraMap_smul]
  simpa only [onTerm,map_add,map_smul] using hv

include P f in
lemma local_span (hc : c ∈ P)
    (h : ∀ z, ∃ a b : R, c • z = a • x + b • y) :
    spans S (f x) (f y) := by
  intro z
  obtain ⟨⟨w,t⟩,hw⟩ := IsLocalizedModule.surj P f z
  obtain ⟨a,b,he⟩ := h w
  have hu : algebraMap R S (c*t.val) • z = algebraMap R S a • f x + algebraMap R S b • f y := by
    simp only [IsScalarTower.algebraMap_smul,mul_smul]
    change c • (t • z) = _
    rw [hw,← map_smul,he,map_add,map_smul,map_smul]
  let k : P := ⟨c*t.val,P.mul_mem hc t.property⟩
  refine ⟨IsLocalization.mk' S a k,IsLocalization.mk' S b k,?_⟩
  apply (IsLocalization.map_units S k).smul_left_cancel.mp
  rw [smul_add,← mul_smul,← mul_smul,IsLocalization.mk'_spec',IsLocalization.mk'_spec']
  exact hu

end Gromov.Curved.Conormal.Layer
end
