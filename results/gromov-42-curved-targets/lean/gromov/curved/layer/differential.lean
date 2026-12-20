module

public import gromov.curved.orbit.boundary

@[expose] public section

/-! Extend the Hamiltonian derivative through localization by mapping into dual numbers. No smoothness assumption on the coefficient ring is needed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

variable {R S M L K : Type} [CommRing R] [CommRing S] [Field K]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module S L]

structure Rate (R : Type) [CommRing R] extends R →+ R where
  prod : ∀ x y, toAddMonoidHom (x*y) = x*toAddMonoidHom y + y*toAddMonoidHom x

instance : CoeFun (Rate R) (fun _ => R → R) := ⟨fun D => D.toAddMonoidHom⟩

lemma Rate.mul (D : Rate R) (x y : R) : D (x*y) = x*D y + y*D x := D.prod x y

lemma Rate.add (D : Rate R) (x y : R) : D (x+y) = D x + D y := map_add D.toAddMonoidHom _ _
lemma Rate.sub (D : Rate R) (x y : R) : D (x-y) = D x - D y := map_sub D.toAddMonoidHom _ _
lemma Rate.one (D : Rate R) : D 1 = 0 := by
  have hh := D.mul 1 1
  simpa using hh.symm

open TrivSqZeroExt

def dual (D : Rate R) (j : R →+* S) : R →+* TrivSqZeroExt S S where
  toFun x := ⟨j x,j (D x)⟩
  map_zero' := by ext <;> simp [show D 0 = 0 from map_zero D.toAddMonoidHom]
  map_one' := by ext <;> simp [D.one]
  map_add' x y := by
    refine TrivSqZeroExt.ext (map_add j _ _) ?_
    change j (D (x+y)) = j (D x) + j (D y)
    rw [D.add,map_add]
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul j _ _) ?_
    change j (D (x*y)) = j x * j (D y) + j (D x) * j y
    rw [D.mul,map_add,map_mul,map_mul,mul_comm (j y)]

theorem local_rate (P : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization P S] (D : Rate R) :
    ∃ E : Rate S, ∀ x, E (algebraMap R S x) = algebraMap R S (D x) := by
  let j := algebraMap R S
  have h (s : P) : IsUnit (dual D j s.val) :=
    isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units S s)
  let f : S →+* TrivSqZeroExt S S := IsLocalization.lift h
  have he (x : R) : f (j x) = dual D j x := IsLocalization.lift_eq h _
  let g : TrivSqZeroExt S S →+* S := (fstHom S S S).toRingHom
  have hx : g.comp f = RingHom.id S := by
    apply IsLocalization.ringHom_ext P
    exact RingHom.ext fun x => congrArg g (he x)
  have hc (x) : (f x).fst = x := DFunLike.congr_fun hx x
  let d : S →+ S := {
    toFun x := (f x).snd
    map_zero' := by simp
    map_add' x y := by simp }
  refine ⟨⟨d,fun x y => ?_⟩,fun x => congrArg TrivSqZeroExt.snd (he x)⟩
  change (f (x*y)).snd = x*(f y).snd + y*(f x).snd
  rw [map_mul,snd_mul,hc,hc,mul_comm y]
  rfl

end Gromov.Curved.Conormal.Layer
end
