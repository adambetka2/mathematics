module

public import gromov.curved.layer.local_result

@[expose] public section

/-! Localize the relation transport, construct the additive flow and keep the two lower layers as elements of the same quotient. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer


open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
open Mixed (H nxt prv axial)
variable {n q : ℕ} {K : Type} [Field K]
    {D : Symb n q} {e : Bool → Vec n q} {f g : H → Symb n q}


variable {S L : Type} [CommRing S] [Algebra (Symb n q) S]
    [AddCommGroup L] [Module (Symb n q) L] [Module S L] [IsScalarTower (Symb n q) S L]
    (P : Submonoid (Symb n q)) [IsLocalization P S]
    (u : Residual n q →ₗ[Symb n q] L) [IsLocalizedModule P u]

include P u in
theorem lift_of (G : Grid (Symb n q) S L K)
    (hj : G.j = algebraMap (Symb n q) S) (hp : G.P = poisson (horizontal q))
    (hD : D ∈ P) (h : generates D e) (hf : still e)
    (hr : ∀ i, Lead (G.f i • e false + G.g i • e true))
    (hx : G.x = u (proj (e false))) (hy : G.y = u (proj (e true))) (l) :
    Nonempty (G.Lift l) := by
  obtain ⟨s,a,b,ht⟩ := cyclic l hf hr
  obtain ⟨E,he⟩ := local_rate P S (ham (det G.f G.g l))
  have hd := local_descend P u hD (on_relation h hf ht) he
  rw [← hx,← hy] at hd
  obtain ⟨L,hL,h₀,h₁⟩ := form_flow G.spans hd
  refine ⟨⟨L,u (proj a),u (proj b),?_,?_,?_,?_⟩⟩
  · intro z
    obtain ⟨⟨v,t⟩,hv⟩ := IsLocalization.surj P z
    rw [hj]
    exact ⟨v,t.val,hv,IsLocalization.map_units S t⟩
  · intro z
    rw [hL,hj,he,ham_eq]
    simp only [det,p_sub,p_left,Grid.swing,Grid.pulse,Grid.back,Grid.right,Grid.left,hj,hp,
      map_sub,map_add,map_mul]
    ring
  · rw [h₀,hy]
    simp only [extra,map_neg,map_add,map_sub,map_smul,Grid.C,Grid.U,Grid.right,hp,hj,
      IsScalarTower.algebraMap_smul]
    abel
  rw [h₁,hx,hy]
  simp only [extra,map_neg,map_add,map_sub,map_smul,Grid.A,Grid.U,Grid.D,hp,hj,
    IsScalarTower.algebraMap_smul]
  abel

end Gromov.Curved.Conormal.Layer
end
