module

public import gromov.curved.layer.lift

@[expose] public section

/-! A centered frame with all degree-two products zero would kill the entire square of the original entry ideal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block Data nxt prv axial)
variable {R S M K : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M] [Field K]

lemma Grid.unshift (G : Grid R S M K) (h : ¬ G.frame.Broken)
    (i j : H) (a b : R) (ha : a = G.f i ∨ a = G.g i) (hb : b = G.f j ∨ b = G.g j)
    (z : M) : G.j a • G.j b • z = 0 := by
  unfold Frame.Broken at h
  push Not at h
  have he (k) : G.j (G.f k) = G.frame.f k + G.w * G.frame.g k :=
    (sub_add_cancel _ _).symm
  have hg (k) : G.j (G.g k) = G.frame.g k := rfl
  have hx : G.frame.g i • G.frame.f j • z = 0 := by rw [smul_comm]; exact (h j i z).2.1
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [he,hg,add_smul,mul_smul,smul_add,smul_comm (G.frame.f i) G.w,
      smul_comm (G.frame.g i) G.w,(h i j z).1,(h i j z).2.1,(h i j z).2.2,hx,smul_zero,add_zero]

section

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
open Mixed (H nxt prv axial)
variable {n q : ℕ}
    {D : Symb n q} {e : Bool → Vec n q} {f g : H → Symb n q}


variable {S L : Type} [CommRing S] [Algebra (Symb n q) S]
    [AddCommGroup L] [Module (Symb n q) L] [Module S L] [IsScalarTower (Symb n q) S L]
    (P : Submonoid (Symb n q)) [IsLocalization P S]
    (u : Residual n q →ₗ[Symb n q] L) [IsLocalizedModule P u]

omit [IsLocalization P S] in
include P u in
theorem breaking {ψ : Symb n q →+* K} (hp : P = outside ψ)
    (G : Grid (Symb n q) S L K) (hj : G.j = algebraMap (Symb n q) S)
    (hD : D ∈ P) (h : generates D e) {v : Quadratic.I → Symb n q}
    (hv : ∀ i, ∃ j, v i = G.f j ∨ v i = G.g j)
    (ht : ¬(Ideal.span (Set.range v))^2 ≤ Torsion.localAnn ψ) : G.frame.Broken := by
  by_contra hb
  apply ht
  rw [pow_two,Ideal.span_mul_span,Ideal.span_le]
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  apply desc_ann P u hp hD h
  intro k
  obtain ⟨i',hi⟩ := hv i
  obtain ⟨j',hj'⟩ := hv j
  have he := G.unshift hb i' j' _ _ hi hj' (u (proj (e k)))
  rw [hj,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul] at he
  rw [map_smul,mul_smul]
  exact he

end

end Gromov.Curved.Conormal.Layer
end
