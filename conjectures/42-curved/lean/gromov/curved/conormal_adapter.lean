module

public import gromov.curved.conormal_lift

@[expose] public section

/-! First-derivative weights isolate n divergence rows and independently movable normal rows, using one pivot frame. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K : Type} [Field K] [CharZero K] (p : Pol n q →+* K)

def frozen (p : Pol n q →+* K) : Subring (Pol n q) where
  carrier := {x | (∀ δ : Derivation ℚ (Pol n q) (Pol n q), (∀ r i, δ (U r i) = 0) → δ x = 0) ∧
    (∀ δ : Derivation ℚ K K, (∀ r i, δ (p (U r i)) = 0) → δ (p x) = 0)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hy⟩ ⟨hx',hy'⟩
    exact ⟨fun δ h => by simp [hx δ h,hx' δ h],fun δ h => by simp [hy δ h,hy' δ h]⟩
  neg_mem' := by
    rintro x ⟨hx,hy⟩
    exact ⟨fun δ h => by simp [hx δ h],fun δ h => by simp [hy δ h]⟩
  mul_mem' := by
    rintro x y ⟨hx,hy⟩ ⟨hx',hy'⟩
    exact ⟨fun δ h => by simp [Derivation.leibniz,hx δ h,hx' δ h],
      fun δ h => by simp [Derivation.leibniz,hy δ h,hy' δ h]⟩

def full (p : Pol n q →+* K) :=
  Function.Injective ((Matrix.of fun r i => p (U r i)).mulVec)

open Classical in
structure Adapter (p : Pol n q →+* K) (ν : Type) [Fintype ν] where
  count : q ≤ n + Fintype.card ν
  index : ν ↪ Fin q
  scale : Pol n q
  unit : p scale ≠ 0
  tangent : Fin n → Fin q → Pol n q
  normal : ν → Fin q → Pol n q
  ft : ∀ i r, tangent i r ∈ frozen p
  fn : ∀ l r, normal l r ∈ frozen p
  dual : ∀ i j, (∑ r, tangent i r * U r j) = if i = j then scale else 0
  annihilate : ∀ l j, (∑ r, normal l r * U r j) = 0
  pivot : ∀ l t, normal l (index t) = if l = t then scale else 0

theorem adapt (h : full p) : ∃ (ν : Type) (_ : Fintype ν), Nonempty (Adapter p ν) := by
  classical
  let L := frozen p
  let A : Matrix (Fin q) (Fin n) L := Matrix.of fun r i =>
    ⟨U r i,⟨fun _ h => h r i,fun _ h => h r i⟩⟩
  let φ := L.subtype
  have hA (r i) : φ (A r i) = U r i := rfl
  obtain ⟨s,hs⟩ := select_rows _ (show Function.Injective (A.map (p.comp φ)).mulVec from h)
  let J := A.submatrix s id
  let B := J.adjugate * picker L s
  let N := J.det • (1 : Matrix (Fin q) (Fin q) L) - A * B
  have hb : B * A = J.det • (1 : Matrix (Fin n) (Fin n) L) := by
    rw [show B = J.adjugate * _ from rfl,Matrix.mul_assoc,picker_mul]
    exact Matrix.adjugate_mul J
  have hn : N * A = 0 := by
    simp [N,Matrix.sub_mul,Matrix.mul_assoc,hb,Matrix.mul_smul,Matrix.smul_mul]
  let ν := {r : Fin q // r ∉ Set.range s}
  have hc : q ≤ n + Fintype.card ν := by
    have hu := Fintype.card_range_le s
    rw [Fintype.card_fin] at hu
    have ht := Fintype.card_subtype_compl (fun r => r ∈ Set.range s)
    rw [Fintype.card_fin] at ht
    change Fintype.card ν = q - Fintype.card (Set.range s) at ht
    omega
  refine ⟨ν,inferInstance,⟨⟨hc,Function.Embedding.subtype _,φ J.det,?_,
    (fun i r => φ (B i r)),(fun l r => φ (N l.val r)),fun i r => (B i r).property,
    fun l r => (N l.val r).property,?_,?_,?_⟩⟩⟩
  · change (p.comp φ) J.det ≠ 0
    rw [RingHom.map_det]
    exact hs
  · intro i j
    have he := congrArg φ (congrArg (fun M : Matrix (Fin n) (Fin n) L => M i j) hb)
    by_cases hij : i = j <;> simpa [Matrix.mul_apply,Matrix.one_apply,hij,hA] using he
  · intro l j
    have he := congrArg φ (congrArg (fun M : Matrix (Fin q) (Fin n) L => M l.val j) hn)
    simpa [Matrix.mul_apply,hA] using he
  · intro l t
    have hz (i) : B i t.val = 0 := by
      have hh (j) : s j ≠ t.val := fun he => t.property ⟨j,he⟩
      simp [B,Matrix.mul_apply,picker,hh]
    have he : l.val = t.val ↔ l = t := Subtype.val_inj
    change φ (N l.val t.val) = _
    by_cases hlt : l = t <;> simp [N,Matrix.mul_apply,hz,he,hlt]

end Ambient

end Gromov.Curved.Conormal
end
