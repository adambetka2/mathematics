module

public import higher_order_pde.higher_isometric.axis.leading
public import gromov.selection

@[expose] public section

/-! An injective leading matrix gives an actual minor. A determinant
with nonzero residue allows elimination modulo saturated equations. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {L : Type} [Field L] [Algebra ℝ L]
  {δ : Derivation ℝ L L} {m n : ℕ} {u v a b : L}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype I] in
lemma lead_det {A B : Matrix J J L} {d : J → ℕ}
    (h : ∀ i j, Leading δ (d i) (A i j) (B i j)) :
    Leading δ (∑ i, d i) A.det B.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply lead_sum
  intro σ _
  have g : Leading δ (∑ i, d (σ i)) (∏ i, A (σ i) i) (∏ i, B (σ i) i) :=
    lead_prod (d := fun i => d (σ i)) fun i _ => h (σ i) i
  rw [Equiv.sum_comp σ d] at g
  simpa only [zero_add] using
    (lead_const (δ.map_intCast (Equiv.Perm.sign σ : ℤ))).mul g

theorem leading_minor [CharZero L] {A B : Matrix I J L} {d : I → ℕ}
    (h : ∀ i j, Leading δ (d i) (A i j) (B i j))
    (hi : ∀ x, B.mulVec x = 0 → x = 0) : ∃ r : J → I, (A.submatrix r id).det ≠ 0 := by
  have inj : Function.Injective B.mulVec := by
    intro x y he
    exact sub_eq_zero.mp (hi _ (by rw [Matrix.mulVec_sub,he,sub_self]))
  obtain ⟨r,hr⟩ := select_rows B inj
  refine ⟨r,fun hz => ?_⟩
  have ht := lead_det (A := A.submatrix r id) (B := B.submatrix r id) (d := d ∘ r)
    (fun i j => h (r i) j)
  have he := ht.1
  rw [hz,(lead_zero δ (∑ i, (d ∘ r) i)).1,mul_zero] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hr) he.symm

section Eliminate

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Algebra ℝ L] [Fintype I] in
theorem eliminate {p : R →+* L} (hp : (RingHom.ker p).IsPrime)
    {A : Matrix I J R} {S : Submodule R W} {u : J → W}
    (h : ∀ i, ∑ j, A i j • u j ∈ sat S hp)
    (hr : ∃ r : J → I, ((A.map p).submatrix r id).det ≠ 0) : ∀ j, u j ∈ sat S hp := by
  obtain ⟨r,hr⟩ := hr
  let M := A.submatrix r id
  intro j
  have hdet : M.det ∉ RingHom.ker p := by
    rw [RingHom.mem_ker,RingHom.map_det]
    exact hr
  apply cancel_sat hp hdet
  have hh : ∑ i, M.adjugate j i • (∑ k, M i k • u k) ∈ sat S hp :=
    (sat S hp).sum_mem fun i _ => (sat S hp).smul_mem _ (h (r i))
  simp only [Finset.smul_sum,smul_smul] at hh
  rw [Finset.sum_comm] at hh
  simp only [← Finset.sum_smul,← Matrix.mul_apply,Matrix.adjugate_mul] at hh
  simpa [Matrix.one_apply] using hh

end Eliminate

end HigherOrderPDE.HigherIsometric.Axis
