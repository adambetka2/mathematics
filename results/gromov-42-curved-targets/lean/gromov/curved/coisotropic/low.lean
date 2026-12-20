module

public import gromov.curved.coisotropic.capacity
public import gromov.curved.slice.cone

@[expose] public section

/-! Only relations on the low-order symbol are needed. Any compatible first variation of this subalgebra extends to the field. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded

def low (n q : ℕ) : Subalgebra ℚ (Symb n q) where
  carrier := {F | ∀ l u, Order (vertical l u) F 0}
  add_mem' := by
    intro x y hx hy l u j hj
    rw [dx_add,hx l u j hj,hy l u j hj,add_zero]
  mul_mem' := by
    intro x y hx hy l u j hj
    rw [dx_mul,hx l u j hj,hy l u j hj,zero_mul,mul_zero,add_zero]
  algebraMap_mem' := fun r l u j _ => Derivation.map_algebraMap (Slice.lift (vertical l u j)) r

lemma entries (A : Adapter p ν) (i : Fin n ⊕ ν) (s : SymSlot n) :
    A.bundle i s ∈ low n q := by
  intro l u j hj
  let f : SymSlot n → Fin n ⊕ ν := fun _ => i
  change dx (vertical l u j) (A.bundle.submatrix f _root_.id s s) = 0
  rw [A.sub]
  apply symbol_fixed (A.fc f) (A.fd f) (move_U _ _ _)
  intro k a b
  change Ambient.motion _ _ j (H k a b) = 0
  simp [move_H,hj.ne']

def velocity (u : Fin n → Pol n q) : Derivation ℚ (Symb n q) (Symb n q) :=
  ∑ i : Fin n, (C (u i) : Symb n q) • (pderiv (R := Pol n q) i).restrictScalars ℚ

lemma velocity_apply (u : Fin n → Pol n q) (F : Symb n q) :
    velocity u F = speed u F := by
  let L : Derivation ℚ (Symb n q) (Symb n q) →ₗ[Symb n q] Symb n q :=
    { toFun := fun d => d F, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change L (velocity u) = _
  rw [velocity,map_sum,speed]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem on_low {R : Type} [CommRing R] [Algebra ℚ R] (T : Subalgebra ℚ R)
    (ψ : R →+* K) (d e : Derivation ℚ R R) (a : K)
    (h : ∀ F ∈ T, ψ F = 0 → ψ (d F) = a * ψ (e F)) :
    ∃ δ : Derivation ℚ K K, ∀ F ∈ T, δ (ψ F) = ψ (d F) - a * ψ (e F) := by
  let β : R →ₐ[ℚ] K := { ψ with
    commutes' := fun r => DFunLike.congr_fun
      (RingHom.ext_rat (ψ.comp (algebraMap ℚ R)) (algebraMap ℚ K)) r }
  let f := fun F : T => ψ (d F.val) - a * ψ (e F.val)
  have he : ∃ δ : Derivation ℚ K K, ∀ x : T, δ (β x.val) = f x := by
    apply Extension.extend (β.comp T.val)
    · intro x y
      simp only [f,Subalgebra.coe_add,map_add]
      ring
    · intro x y
      change f (x*y) = ψ x.val * f y + ψ y.val * f x
      simp only [f,Subalgebra.coe_mul,Derivation.leibniz,smul_eq_mul,map_add,map_mul]
      ring
    · intro r
      change ψ (d (algebraMap ℚ R r)) - a * ψ (e (algebraMap ℚ R r)) = 0
      simp
    · intro x hx
      exact sub_eq_zero.mpr (h x.val x.property hx)
  obtain ⟨δ,hδ⟩ := he
  exact ⟨δ,fun F hF => hδ ⟨F,hF⟩⟩

end Gromov.Curved.Conormal.Coisotropic
end
