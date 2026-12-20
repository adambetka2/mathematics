module

public import gromov.curved.layer.products_local

@[expose] public section

/-! At a symbol evaluation the existence of the prescribed tangent direction forces the square into the localized annihilator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer


open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
open Mixed (H nxt prv axial)
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {D : Symb n q} {e : Bool → Vec n q} {f g : H → Symb n q}


variable (S : Type) {L : Type} [CommRing S] [Algebra (Symb n q) S]
    [AddCommGroup L] [Module (Symb n q) L] [Module S L] [IsScalarTower (Symb n q) S L]
    (P : Submonoid (Symb n q)) [IsLocalization P S]
    (u : Residual n q →ₗ[Symb n q] L) [IsLocalizedModule P u]

include P u S in
theorem square {ψ : Symb n q →+* K} (hp : P = outside ψ)
    (hD : D ∈ P) (h : generates D e) (hf : still e)
    (hr : ∀ i, Lead (f i • e false + g i • e true))
    (h₀ : ∀ i, ψ (f i) = 0) (h₁ : ∀ i, ψ (g i) = 0)
    {v : Quadratic.I → Symb n q} (hv : ∀ i, ∃ j, v i = f j ∨ v i = g j)
    (hr₀ : Orbit.Root (Mixed.encode (poisson (horizontal q)) ψ f g))
    (ht : ∀ r, r * Orbit.den (Mixed.encode (poisson (horizontal q)) ψ f g) =
      Orbit.num (Mixed.encode (poisson (horizontal q)) ψ f g) →
      Driven (Orbit.center (Mixed.encode (poisson (horizontal q)) ψ f g) r).2.1
        (Mixed.encode (poisson (horizontal q)) ψ f g).2.2
        (Mixed.atBlock ψ r (Mixed.triple (poisson (horizontal q)) f g))) :
    (Ideal.span (Set.range v))^2 ≤ Torsion.localAnn ψ := by
  subst P
  obtain ⟨p,he,hu⟩ := extend ψ S
  let j := algebraMap (Symb n q) S
  let U := blocks (poisson (horizontal q)) f g
  have he' (a) : p (j a) = ψ a := DFunLike.congr_fun he a
  have hd : IsUnit (j (Orbit.den U)) := by
    apply hu
    rw [he',← send_den]
    exact hr₀.1
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hd
  let w := j (Orbit.num U) * b
  have hw : w * j (Orbit.den U) = j (Orbit.num U) := by
    unfold w
    rw [mul_assoc,mul_comm b,hb,mul_one]
  have hs := local_span (S := S) (outside ψ) u hD (spans_quotient h)
  let G : Grid (Symb n q) S L K := {
    P := poisson (horizontal q)
    f := f
    g := g
    j := j
    p := p
    w := w
    x := u (proj (e false))
    y := u (proj (e true))
    anti := Mixed.anti
    zero := fun a => by rw [SymbolPair.comm,sub_self]
    live := hu
    spans := hs
    row := fun i => by
      have hh := congrArg u (proj_zero.mpr (hr i))
      simp only [map_add,map_smul,map_zero] at hh
      simp only [j,IsScalarTower.algebraMap_smul]
      exact hh
    vf := fun i => (he' _).trans (h₀ i)
    vg := fun i => (he' _).trans (h₁ i)
    tie := hw
    root := by rw [show p.comp j = ψ from he]; exact hr₀ }
  by_contra hn
  apply G.exclude (breaking (outside ψ) u rfl G rfl hD h hv hn)
    (lift_of (outside ψ) u G rfl rfl hD h hf hr rfl rfl)
  have he'' : G.p.comp G.j = ψ := he
  have hratio := G.ratio
  rw [he''] at hratio ⊢
  exact ht _ hratio

end Gromov.Curved.Conormal.Layer
end
