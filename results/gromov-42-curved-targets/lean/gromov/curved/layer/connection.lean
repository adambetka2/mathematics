module

public import gromov.curved.layer.differential

@[expose] public section

/-! An additive operator satisfying the product rule on a two-generator quotient. Vanishing on the relations makes its prescribed values well-defined. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

variable {R S M L K : Type} [CommRing R] [CommRing S] [Field K]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module S L]

structure Flow (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] where
  rate : Rate R
  map : M →+ M
  prod : ∀ a x, map (a • x) = rate a • x + a • map x

def onTerm (d : Rate R) (x v : M) (a : R) := d a • x + a • v

def descends (d : Rate R) (x y v w : M) :=
  ∀ a b : R, a • x + b • y = 0 → onTerm d x v a + onTerm d y w b = 0

def spans (R : Type) [CommRing R] [Module R M] (x y : M) : Prop :=
  ∀ z : M, ∃ a b : R, z = a • x + b • y

theorem form_flow {d : Rate R} {x y v w : M}
    (hs : spans R x y) (hd : descends d x y v w) :
    ∃ F : Flow R M, F.rate = d ∧ F.map x = v ∧ F.map y = w := by
  choose a b he using hs
  let f (z : M) := onTerm d x v (a z) + onTerm d y w (b z)
  have hc (z : M) (r s : R) (hz : z = r • x + s • y) :
      f z = onTerm d x v r + onTerm d y w s := by
    have hh := hd (a z - r) (b z - s) (by
      rw [sub_smul,sub_smul,show a z • x = z - b z • y from eq_sub_of_add_eq (he z).symm]
      rw [hz]; abel)
    simp only [onTerm,Rate.sub,sub_smul] at hh
    unfold f onTerm
    apply sub_eq_zero.mp
    convert hh using 1
    abel
  have haz : d 0 = 0 := map_zero d.toAddMonoidHom
  let m : M →+ M := {
    toFun := f
    map_zero' := by rw [hc 0 0 0 (by simp)]; simp [onTerm,haz]
    map_add' := by
      intro z u
      rw [hc (z+u) (a z+a u) (b z+b u) (by
        rw [add_smul,add_smul]
        calc z + u = _ := congrArg₂ (· + ·) (he z) (he u)
             _ = _ := by abel)]
      simp only [f,onTerm,Rate.add,add_smul]
      abel }
  have hp (c : R) (z : M) : m (c • z) = d c • z + c • m z := by
    change f (c • z) = d c • z + c • f z
    rw [hc _ (c * a z) (c * b z) (by rw [mul_smul,mul_smul,← smul_add,← he])]
    nth_rw 1 [show d c • z = d c • (a z • x + b z • y) by rw [← he]]
    simp only [f,onTerm,Rate.mul,smul_add,add_smul,← mul_smul]
    module
  refine ⟨⟨d,m,hp⟩,rfl,?_,?_⟩
  · change f x = v
    rw [hc x 1 0 (by simp)]; simp [onTerm,haz,d.one]
  change f y = w
  rw [hc y 0 1 (by simp)]; simp [onTerm,haz,d.one]

end Gromov.Curved.Conormal.Layer
end
