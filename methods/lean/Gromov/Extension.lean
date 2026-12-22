module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open TrivSqZeroExt

namespace Gromov.Extension

theorem smooth_field (F K : Type*) [Field F] [Field K] [CharZero F] [Algebra F K] :
    Algebra.FormallySmooth F K := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
  have ha := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem smooth_over_domain (A K : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra.FormallySmooth A K := by
  let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  have : Algebra.FormallySmooth A (FractionRing A) :=
    .of_isLocalization (nonZeroDivisors A)
  have := smooth_field (FractionRing A) K
  exact Algebra.FormallySmooth.comp A (FractionRing A) K

variable {F A K : Type*} [Field F] [CommRing A] [Algebra F A]
    [Field K] [CharZero K] [Algebra F K]

theorem lift (S : Subalgebra F K) (f : S →ₐ[F] DualNumber K)
    (hf : ∀ x : S, (f x).fst = x.val) :
    ∃ h : K →+* DualNumber K, (∀ x, (h x).fst = x) ∧ ∀ x : S, h x.val = f x := by
  let : Algebra S (DualNumber K) := f.toRingHom.toAlgebra
  have := smooth_over_domain S K
  let g : DualNumber K →ₐ[S] K := {
    toRingHom := (fstHom K K K).toRingHom
    commutes' := fun x => hf x }
  have sur : Function.Surjective g := fun x => ⟨inl x,rfl⟩
  have nil : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2, TrivSqZeroExt.kerIdeal_sq K K⟩
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S K) g sur nil
  refine ⟨h.toRingHom,?_,fun x => h.commutes x⟩
  intro x
  exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S K) g sur nil x

omit [CharZero K] in
theorem extract (h : K →+* DualNumber K) (hh : ∀ x, (h x).fst = x)
    (hc : ∀ x : F, (h (algebraMap F K x)).snd = 0) :
    ∃ δ : Derivation F K K, ∀ x, δ x = (h x).snd := by
  let d : K →ₗ[F] K := {
    toFun := fun x => (h x).snd
    map_add' := by intros; simp only [map_add,snd_add]
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply,Algebra.smul_def,map_mul,DualNumber.snd_mul,hh,hc,
        zero_mul,add_zero] }
  have he (x y : K) : d (x*y) = x • d y + y • d x := by
    change (h (x*y)).snd = _ * (h y).snd + _ * (h x).snd
    rw [map_mul,DualNumber.snd_mul,hh,hh,mul_comm (h x).snd]
  exact ⟨Derivation.mk' d he,fun _ => rfl⟩

omit [CharZero K] in
lemma descend (p : A →ₐ[F] K) (d : A → K)
    (add : ∀ x y, d (x+y) = d x + d y)
    (prod : ∀ x y, d (x*y) = p x * d y + p y * d x)
    (base : ∀ r, d (algebraMap F A r) = 0)
    (zero : ∀ x, p x = 0 → d x = 0) :
    ∃ f : p.range →ₐ[F] DualNumber K, (∀ x, (f x).fst = x.val) ∧
      ∀ a : A, (f (p.rangeRestrict a)).snd = d a := by
  have eq (x y : A) (he : p x = p y) : d x = d y := by
    have hz := zero (x-y) (by rw [map_sub,he,sub_self])
    have hh := add (x-y) y
    rwa [sub_add_cancel,hz,zero_add] at hh
  choose r hr using fun x : p.range => x.property
  change ∀ x : p.range, p (r x) = x.val at hr
  let b (x : p.range) := d (r x)
  have hb (x : A) : b (p.rangeRestrict x) = d x := eq _ _ (hr _)
  let f : p.range →ₐ[F] DualNumber K := {
    toFun := fun x => ⟨x.val,b x⟩
    map_one' := by
      apply TrivSqZeroExt.ext
      · rfl
      · change b 1 = 0
        rw [← map_one p.rangeRestrict,hb]
        simpa using base 1
    map_zero' := by
      apply TrivSqZeroExt.ext
      · rfl
      · change b 0 = 0
        rw [← map_zero p.rangeRestrict,hb]
        exact zero _ (map_zero p)
    map_add' := by
      intro x y
      apply TrivSqZeroExt.ext
      · rfl
      · change d (r (x+y)) = d (r x) + d (r y)
        rw [← add]
        exact eq _ _ (by rw [hr,map_add,hr,hr]; rfl)
    map_mul' := by
      intro x y
      apply TrivSqZeroExt.ext
      · rfl
      · change d (r (x*y)) = x.val * d (r y) + d (r x) * y.val
        rw [eq (r (x*y)) (r x*r y) (by rw [hr,map_mul,hr,hr]; rfl),prod,hr,hr,mul_comm (d (r x))]
    commutes' := by
      intro c
      apply TrivSqZeroExt.ext
      · rfl
      · change b (algebraMap F p.range c) = 0
        rw [← p.rangeRestrict.commutes,hb,base] }
  exact ⟨f,fun _ => rfl,hb⟩

theorem extend (p : A →ₐ[F] K) (d : A → K)
    (add : ∀ x y, d (x+y) = d x + d y)
    (prod : ∀ x y, d (x*y) = p x * d y + p y * d x)
    (base : ∀ r, d (algebraMap F A r) = 0)
    (zero : ∀ x, p x = 0 → d x = 0) :
    ∃ δ : Derivation F K K, ∀ x, δ (p x) = d x := by
  obtain ⟨f,hf,hd⟩ := descend p d add prod base zero
  obtain ⟨h,hh,he⟩ := lift p.range f hf
  have h' (x : A) : (h (p x)).snd = d x :=
    (congrArg TrivSqZeroExt.snd (he (p.rangeRestrict x))).trans (hd x)
  obtain ⟨δ,hδ⟩ := extract h hh (F := F) (fun c => by rw [← p.commutes,h',base])
  exact ⟨δ,fun x => (hδ _).trans (h' x)⟩

end Gromov.Extension
end
