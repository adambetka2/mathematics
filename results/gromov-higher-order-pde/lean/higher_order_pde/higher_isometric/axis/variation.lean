module

public import higher_order_pde.higher_isometric.skip_result
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Tangent-space counting for overlapping submatrices. All but a space of
B errors of a given infinitesimal matrix change come from field derivations. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {L J I R B D : Type} [Field L] [Algebra ℝ L]
  [Fintype I] [Fintype J] [Fintype R] [Fintype B] [Fintype D]
  [DecidableEq J]

def Varies (Z : Matrix R J L) (E : (B → L) →ₗ[L] Matrix R J L) : Prop :=
  ∀ Y : Matrix R J L, ∃ (δ : Derivation ℝ L L) (e : B → L),
    ∀ r j, Y r j = δ (Z r j) + E e r j

def Within (S : I → Finset J) (v : I → J → L) : Prop :=
  ∀ i j, j ∉ S i → v i j = 0

def insertZeros (L : Type) [Field L] (S : I → Finset J) :
    (∀ i, ↥(S i) → L) →ₗ[L] (I → J → L) where
  toFun w i j := if h : j ∈ S i then w i ⟨j,h⟩ else 0
  map_add' w u := by ext i j; simp only [Pi.add_apply]; split <;> simp
  map_smul' c w := by ext i j; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

omit [Algebra ℝ L] [Fintype I] [Fintype J] in
lemma inside_lift {S : I → Finset J} {v : I → J → L} (h : Within S v) :
    ∃ w, insertZeros L S w = v := by
  refine ⟨fun i j => v i j, ?_⟩
  ext i j
  change (if _ : j ∈ S i then v i j else 0) = v i j
  split
  · rfl
  · exact (h i j ‹_›).symm

omit [Algebra ℝ L] [Fintype I] [Fintype R] [DecidableEq J] in
theorem matrix_action {v : I → J → L} (hi : LinearIndependent L v) (y : I → R → L) :
    ∃ Y : Matrix R J L, ∀ i, Y.mulVec (v i) = y i := by
  classical
  let V : Matrix I J L := Matrix.of v
  have h : LinearIndependent L V.row := hi
  choose x hx using fun r => h.mulVec_surjective (fun i => y i r)
  refine ⟨Matrix.of x, fun i => funext fun r => ?_⟩
  have e := congrFun (hx r) i
  simpa only [V,Matrix.mulVec,Matrix.of_apply,dotProduct,mul_comm] using e

omit [DecidableEq J] [Fintype R] [Fintype B] in
lemma varied_kernel {Z : Matrix R J L} {v : J → L} (hv : Z.mulVec v = 0)
    {Y : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L}
    {δ : Derivation ℝ L L} {e : B → L} (h : ∀ r j, Y r j = δ (Z r j) + E e r j) :
    Y.mulVec v = (E e).mulVec v - Z.mulVec (fun j => δ (v j)) := by
  ext r
  have he := congrArg δ (congrFun hv r)
  simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,map_zero,map_sum,Derivation.leibniz,
    smul_eq_mul,Finset.sum_add_distrib] at he
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,h,add_mul,Finset.sum_add_distrib]
  rw [show (∑ j, δ (Z r j) * v j) = ∑ j, v j * δ (Z r j) from
    Finset.sum_congr rfl fun j _ => mul_comm _ _]
  linear_combination he

def linearTest (S : I → Finset J) (Z : Matrix R J L)
    (E : (B → L) →ₗ[L] Matrix R J L) (v : I → J → L) (H : (I → J → L) →ₗ[L] (D → L)) :
    ((∀ i, ↥(S i) → L) × (B → L)) →ₗ[L] ((I → R → L) × (D → L)) where
  toFun t := (fun i => (E t.2).mulVec (v i) - Z.mulVec (insertZeros L S t.1 i),
    H (insertZeros L S t.1))
  map_add' t u := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [Matrix.add_mulVec,Matrix.mulVec_add]; abel
    · simp
  map_smul' c t := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_sub]
    · simp

/-- Each independent extra test on the allowed entries that can be held fixed
during variations costs a degree of freedom in the space of errors. -/
theorem count_tests {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L} (move : Varies Z E)
    {S : I → Finset J} (hs : ∀ i, (S i).card ≤ Fintype.card R)
    {v : I → J → L} (hi : LinearIndependent L v) (hz : ∀ i, Z.mulVec (v i) = 0)
    (H : (I → J → L) →ₗ[L] (D → L))
    (hH : ∀ d, ∃ w, Within S w ∧ H w = d)
    (hf : ∀ δ : Derivation ℝ L L, ∃ w, Within S w ∧ H w = 0 ∧
      ∀ i, Z.mulVec (w i) = Z.mulVec (fun j => δ (v i j))) :
    Fintype.card D ≤ Fintype.card B := by
  classical
  have hsurj : Function.Surjective (linearTest S Z E v H) := by
    rintro ⟨y,d⟩
    obtain ⟨w, hw, hd⟩ := hH d
    obtain ⟨Y,hY⟩ := matrix_action hi (fun i => y i + Z.mulVec (w i))
    obtain ⟨δ,e,he⟩ := move Y
    obtain ⟨u,hu,hu0,hue⟩ := hf δ
    have hu' : Within S (u + w) := fun i j h => by simp [hu i j h,hw i j h]
    obtain ⟨b,hb⟩ := inside_lift hu'
    refine ⟨(b,e),Prod.ext (funext fun i => ?_) ?_⟩
    · change (E e).mulVec (v i) - Z.mulVec (insertZeros L S b i) = y i
      rw [hb, Pi.add_apply, Matrix.mulVec_add,hue,← sub_sub,← varied_kernel (hz i) he,hY]
      exact add_sub_cancel_right _ _
    · change H (insertZeros L S b) = d
      rw [hb,map_add,hd,hu0,zero_add]
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_pi_fintype L (M := fun i => ↥(S i) → L)] at h
  simp only [Module.finrank_pi,Fintype.card_coe] at h
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  omega

end HigherOrderPDE.HigherIsometric.Axis
