module

public import gromov.curved.quadratic.range
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-! Any element moved by a field derivative can be made infinite at a valuation trivial on the constants. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K]

open Polynomial IsLocalRing

def fixed (δ : Derivation ℚ K K) : Subfield K where
  carrier := {u | δ u = 0}
  zero_mem' := map_zero _
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun {x y} hx hy => by change δ (x+y) = 0; rw [map_add,hx,hy,add_zero]
  mul_mem' := fun {x y} hx hy => by
    change δ (x*y) = 0
    rw [Derivation.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
  neg_mem' := fun {u} hu => by change δ (-u) = 0; rw [map_neg,hu,neg_zero]
  inv_mem' := fun {u} hu => by change δ u⁻¹ = 0; rw [Derivation.leibniz_inv,hu,smul_zero]

def over (δ : Derivation ℚ K K) : Derivation (fixed δ) K K where
  toFun := δ
  map_add' := map_add _
  map_smul' := by
    intro a b
    change δ (a.val * b) = a.val * δ b
    rw [Derivation.leibniz,show δ a.val = 0 from a.property,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

theorem transcend {δ : Derivation ℚ K K} {u : K} (hu : δ u ≠ 0) :
    Transcendental (fixed δ) u := by
  intro ha
  have hn := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval (fixed δ) u)
  have he := (over δ).map_aeval (minpoly (fixed δ) u) u
  rw [minpoly.aeval,map_zero,smul_eq_mul] at he
  exact mul_ne_zero hn hu he.symm

def Pole (δ : Derivation ℚ K K) (u : K) (V : ValuationSubring K) :=
  (∀ a, δ a = 0 → a ∈ V) ∧ ∃ x : V, (x : K) = u⁻¹ ∧ residue V x = 0

theorem pole {δ : Derivation ℚ K K} {u : K} (hu : δ u ≠ 0) :
    ∃ V : ValuationSubring K, Pole δ u V := by
  have hn : u ≠ 0 := fun h => hu (by rw [h,map_zero])
  have hi : δ u⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hn))) hu
  let f := (aeval (R := fixed δ) u⁻¹).toRingHom
  let g := evalRingHom (0 : fixed δ)
  have he : RingHom.ker f = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (transcendental_iff_injective.mp (transcend hi))
  obtain ⟨V,a,ha,hr⟩ := dominate (RingHom.ker_isPrime g) bot_le f he
  refine ⟨V,fun b hb => ?_,a X,?_,?_⟩
  · have hh : (a (C ⟨b,hb⟩) : K) = b := by
      change V.toSubring.subtype.comp a (C _) = _
      rw [ha]
      exact aeval_C _ _
    exact hh ▸ (a (C ⟨b,hb⟩)).property
  · change V.toSubring.subtype.comp a X = _
    rw [ha]
    exact aeval_X _
  change X ∈ RingHom.ker ((residue V).comp a)
  rw [hr,RingHom.mem_ker]
  exact eval_X (x := (0 : fixed δ))

end Gromov.Curved.Conormal.Pencil
end
