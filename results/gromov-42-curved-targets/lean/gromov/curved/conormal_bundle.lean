module

public import gromov.curved.conormal_adapter

@[expose] public section

/-! All selected minors of the normalized symbol vanish at a stationary direction. A spare normal row certifies each required derivative test. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter

def c : Fin n ⊕ ν → Fin q → Pol n q
  | .inl _ => 0
  | .inr l => A.normal l

def d : Fin n ⊕ ν → Fin q → Pol n q
  | .inl i => A.tangent i
  | .inr _ => 0

def bundle : Matrix (Fin n ⊕ ν) (SymSlot n) (MvPolynomial (Fin n) (Pol n q)) :=
  Matrix.of fun t s => symbolMatrix U H Sym2.mk (fun _ => A.c t) (fun _ => A.d t) s s

lemma sub (s : SymSlot n → Fin n ⊕ ν) :
    A.bundle.submatrix s id = symbolMatrix U H Sym2.mk (A.c ∘ s) (A.d ∘ s) := by
  ext i j
  rfl

lemma fc (s : SymSlot n → Fin n ⊕ ν) : Frozen U (A.c ∘ s) := by
  intro δ h i r
  simp only [Function.comp_apply]
  cases s i with
  | inl j => simp [c]
  | inr l => exact (A.fn l r).1 δ h

lemma fd (s : SymSlot n → Fin n ⊕ ν) : Frozen U (A.d ∘ s) := by
  intro δ h i r
  simp only [Function.comp_apply]
  cases s i with
  | inl j => exact (A.ft j r).1 δ h
  | inr l => simp [d]

lemma normal_c (s : SymSlot n → Fin n ⊕ ν) : Normal (A.c ∘ s) := by
  intro i j
  simp only [Function.comp_apply]
  cases s i with
  | inl j => simp [c]
  | inr l => exact A.annihilate l j

lemma vanish (h : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0) :
    SingularTests A.bundle (eval₂Hom p ξ) := by
  intro s
  rw [sub]
  exact h _ (.start _ _ (A.normal_c s))

lemma miss (l : ν) (t : Fin n ⊕ ν) (ht : t ≠ .inr l) : A.c t (A.index l) = 0 := by
  rcases t with _|k
  · rfl
  · rw [c,A.pivot,ite_eq_right (fun he => ht (congrArg Sum.inr he))]

lemma flat (h : Slow p ξ) : FlatTests A.bundle (eval₂Hom p ξ) := by
  intro l s hl a k r _ ha
  let t := Function.update s k (.inr l)
  have he (i) (hi : i ≠ k) : t i = s i := Function.update_of_ne hi _ _
  have hx : eval₂Hom p ξ ((symbolMatrix U H Sym2.mk (A.c ∘ t) (A.d ∘ t)).adjugate a k) ≠ 0 := by
    rw [← A.sub]
    let φ := eval₂Hom p ξ
    change φ ((A.bundle.submatrix t id).adjugate a k) ≠ 0
    rw [show φ ((A.bundle.submatrix t id).adjugate a k) =
        ((A.bundle.submatrix t id).map φ).adjugate a k from
        congrArg (fun M => M a k) (φ.map_adjugate (A.bundle.submatrix t id)),adjugate_apply]
    rw [adjugate_apply] at ha
    have hu : ((A.bundle.submatrix t id).map φ).updateRow k (Pi.single a 1) =
        ((A.bundle.submatrix s id).map φ).updateRow k (Pi.single a 1) := by
      ext i j
      by_cases hi : i = k <;> simp [updateRow_apply,hi,he]
    rw [hu]
    exact ha
  have hh (i) : (A.c ∘ s) i (A.index l) = 0 := A.miss l _ (hl i)
  have hu (i) (hi : i ≠ k) : (A.c ∘ t) i (A.index l) = 0 := by
    rw [Function.comp_apply,he _ hi]; exact hh i
  have hk : p ((A.c ∘ t) k (A.index l)) ≠ 0 := by
    simp only [Function.comp_apply,t,Function.update_self,c,A.pivot,ite_true]
    exact A.unit
  have H' := h _ _ _ _ _ _ (A.fc s) (A.fd s) (A.fc t) (A.fd t)
    (A.normal_c s) (A.normal_c t) hh hu hk a.out.1 a.out.2
  rw [Sym2.mk_fst_out_snd_out] at H'
  rw [sub]
  exact H' hx

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
