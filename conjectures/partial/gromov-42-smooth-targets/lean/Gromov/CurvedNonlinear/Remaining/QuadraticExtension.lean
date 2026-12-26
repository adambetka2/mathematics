module

public import Gromov.CurvedNonlinear.Remaining.FreeDeformation
public import Gromov.CurvedNonlinear.Remaining.DeterminantForm
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

variable {K L : Type} [Field K] [Field L]

structure LocalModel (K : Type) [Field K] where
  n : ℕ
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℚ A]
  M : Type
  [group : AddCommGroup M]
  [moduleM : Module A M]
  [nonzero : Nontrivial M]
  S : StarData n A
  D : FirstOrderDeform.{0,0,0} S M
  p : A →+* K
  onto : Function.Surjective p
  units : ∀ a, p a ≠ 0 → IsUnit a
  radical : RingHom.ker p ≤ (Module.annihilator A M).radical
  x : M
  y : M
  span : ∀ z, ∃ r s : A, z = r • x + s • y

attribute [instance] LocalModel.ring LocalModel.alg LocalModel.group LocalModel.moduleM LocalModel.nonzero

namespace LocalModel

variable (X : LocalModel K) (Y : LocalModel L)

structure Map (σ : K →+* L) (j : X.A →+* Y.A) : Prop where
  residue : ∀ a, Y.p (j a) = σ (X.p a)
  bracket : ∀ a b, Y.S.bracket (j a) (j b) = j (X.S.bracket a b)
  relation : ∀ a b, a • X.x + b • X.y = 0 → j a • Y.x + j b • Y.y = 0

namespace Root

open QuadraticAlgebra

variable {A : Type} [CommRing A] [Algebra ℚ A] {a b : A} (h : 2*a*b = 1)

abbrev Ext {R : Type} [CommRing R] (a : R) := QuadraticAlgebra R a 0

omit [Algebra ℚ A] in
lemma free (a : A) : FreePair (algebraMap A (Ext a)) omega := by
  constructor
  · intro x
    exact ⟨x.re, x.im, by ext <;> simp⟩
  · intro x y z t he
    exact ⟨by simpa using congrArg re he, by simpa using congrArg im he⟩

def deriv (d : Derivation ℚ A A) (h : 2*a*b = 1) : Derivation ℚ (Ext a) (Ext a) where
  toFun x := ⟨d x.re, d x.im + b * d a * x.im⟩
  map_add' x y := by ext <;> simp [mul_add]; ring
  map_smul' q x := by ext <;> simp
  map_one_eq_zero' := by ext <;> simp
  leibniz' x y := by
    change (⟨d (x*y).re, d (x*y).im + b * d a * (x*y).im⟩ : Ext a) =
      x * ⟨d y.re, d y.im + b * d a * y.im⟩ + y * ⟨d x.re, d x.im + b * d a * x.im⟩
    ext <;> simp [Derivation.leibniz]
    · linear_combination -(d a * x.im * y.im) * h
    · ring

lemma deriv_map (d : Derivation ℚ A A) (x : A) :
    deriv d h (algebraMap A (Ext a) x) = algebraMap A (Ext a) (d x) := by
  change (⟨d x, d 0 + b * d a * 0⟩ : Ext a) = _
  ext <;> simp

def data {n : ℕ} (S : StarData n A) (h : 2*a*b = 1) : StarData n (Ext a) where
  dX i := deriv (S.dX i) h
  dR i := deriv (S.dR i) h

lemma extension {n : ℕ} (S : StarData n A) :
    FreeExtension S (data S h) (algebraMap A (Ext a)) omega := by
  refine ⟨free a, fun x y => ?_⟩
  simp only [StarData.star1, data, deriv_map, map_sum, map_mul]

end Root


open QuadraticAlgebra

def Adjoins (s : K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (σ : K →+* L)
    (Y : LocalModel L) (j : X.A →+* Y.A) (r : L), X.Map Y σ j ∧ r^2 = σ s

lemma adjoin_split [CharZero K] {s r : K} (hr : r^2 = s) : X.Adjoins s :=
  ⟨K, inferInstance, inferInstance, RingHom.id K, X, RingHom.id X.A, r,
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩, hr⟩

lemma adjoin_field [CharZero K] {a b : X.A} (h : 2*a*b = 1)
    (hn : ∀ t : K, t^2 ≠ X.p a) : X.Adjoins (X.p a) := by
  let L' := QuadraticAlgebra K (X.p a) (X.p 0)
  let B := Root.Ext a
  let : Fact (∀ t : K, t^2 ≠ X.p a + X.p 0 * t) := ⟨by simpa using hn⟩
  let σ : K →+* L' := algebraMap K L'
  let j : X.A →+* B := algebraMap X.A B
  let q : B →+* L' := mapRingHom X.p a 0
  let T := Root.data X.S h
  have he : FreeExtension X.S T j omega := Root.extension h X.S
  let _ := he.basis.module X.M
  have qj (x : X.A) : q (j x) = σ (X.p x) := QuadraticAlgebra.ext rfl (map_zero X.p)
  have hu (z : B) (hz : q z ≠ 0) : IsUnit z := by
    rw [isUnit_iff_norm_isUnit]
    apply X.units
    rw [← norm_mapRingHom]
    exact fun hr => hz (norm_eq_zero_iff_eq_zero.mp hr)
  have hk : RingHom.ker q ≤ (Module.annihilator B (Fin 2 → X.M)).radical := by
    intro z hz
    change q z = 0 at hz
    have hr : X.p z.re = 0 := congrArg re hz
    have hi : X.p z.im = 0 := congrArg im hz
    let J := (Module.annihilator B (Fin 2 → X.M)).radical
    have h₁ : j z.re ∈ J := he.radical_map X.M _ (X.radical hr)
    have h₂ : j z.im ∈ J := he.radical_map X.M _ (X.radical hi)
    have hh : j z.re + omega * j z.im = z := by ext <;> simp [j,B,Root.Ext]
    rw [← hh]
    exact J.add_mem h₁ (J.mul_mem_left _ h₂)
  let Y : LocalModel L' := {
    n := X.n
    A := B
    M := Fin 2 → X.M
    S := T
    D := he.extend X.D
    p := q
    onto := mapRingHom_surjective X.p a 0 X.onto
    units := hu
    radical := hk
    x := FreePair.first X.x
    y := FreePair.first X.y
    span := he.basis.span X.span }
  refine ⟨L', inferInstance, inferInstance, σ, Y, j, omega, ⟨qj, he.bracket, ?_⟩, ?_⟩
  · intro r s e
    change j r • FreePair.first X.x + j s • FreePair.first X.y = (0 : Fin 2 → X.M)
    rw [he.basis.apply_map _ (mul_comm _ _), he.basis.apply_map _ (mul_comm _ _)]
    funext i
    fin_cases i
    · exact e
    · simp [FreePair.first]
  · rw [sq, omega_mul_omega_eq_mk]
    exact QuadraticAlgebra.ext rfl (map_zero X.p)

theorem adjoin [CharZero K] (s : K) : X.Adjoins s := by
  by_cases hs : ∃ t, t^2 = s
  · obtain ⟨r, hr⟩ := hs
    exact X.adjoin_split hr
  push Not at hs
  obtain ⟨a, rfl⟩ := X.onto s
  have h : X.p (2*a) ≠ 0 := by
    rw [map_mul, map_ofNat]
    exact mul_ne_zero two_ne_zero (fun he => hs 0 (by rw [he]; norm_num))
  obtain ⟨b,hb⟩ := (X.units (2*a) h).exists_right_inv
  exact X.adjoin_field hb hs

end LocalModel

end Gromov.CurvedNonlinear.Frontier
end
