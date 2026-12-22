module

public import Gromov.Bendings.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings
open Filter Topology Set Matrix Targets Rigidity Unification

variable {q : ℕ} {M : Type} [TopologicalSpace M] {X V : M → R q} {p : M}

lemma midpoint_unit (hf : Full X) {B : MatQ q} {b : R q}
    (h : ∀ᶠ z in 𝓝 p, (1 + B) *ᵥ V z = (B - 1) *ᵥ X z + b) :
    IsUnit (1 + B) := by
  apply vecMul_injective_iff_isUnit.mp
  intro u v huv
  change u ᵥ* (1 + B) = v ᵥ* (1 + B) at huv
  let w := u - v
  have hw : w ᵥ* (1 + B) = 0 := by rw [show w = u - v from rfl, sub_vecMul, huv, sub_self]
  have hz : w ᵥ* (B - 1) = 0 := by
    apply hf p _ (-(w ⬝ᵥ b))
    filter_upwards [h] with z he
    have e := congrArg (fun y => w ⬝ᵥ y) he
    rw [dotProduct_mulVec,hw,zero_dotProduct,dotProduct_add,dotProduct_mulVec] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  rw [vecMul_add,vecMul_one] at hw
  rw [vecMul_sub,vecMul_one] at hz
  apply sub_eq_zero.mp
  change w = 0
  funext i
  have h₁ := congrFun hw i
  have h₂ := congrFun hz i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at h₁ h₂ ⊢
  linarith

lemma cayley_skew {B A : MatQ q} (ho : Bᵀ * B = 1) (hu : IsUnit (1 + B))
    (ha : (1 + B) * A = B - 1) : Aᵀ = -A := by
  have ht := (isUnit_transpose _).mpr hu
  apply hu.mul_right_inj.mp
  apply ht.mul_left_inj.mp
  rw [mul_assoc, ← transpose_mul, ha, mul_neg, ha, neg_mul, transpose_sub, transpose_add,
    transpose_one, add_mul, one_mul, mul_sub, mul_eq_one_comm.mp ho, mul_one, sub_mul,
    one_mul, mul_add, mul_eq_one_comm.mp ho, mul_one]
  abel

theorem of_congruent (hf : Full X) {t : ℝ} (ht : t ≠ 0)
    (h : Congruent (X - t • V) (X + t • V) p) :
    ∃ (A : MatQ q) (b : R q), Aᵀ = -A ∧ ∀ᶠ z in 𝓝 p, V z = A *ᵥ X z + b := by
  obtain ⟨B,b,ho,he⟩ := h
  have hm : ∀ᶠ z in 𝓝 p, (1 + B) *ᵥ (t • V) z = (B - 1) *ᵥ X z + b := by
    filter_upwards [he] with z hz
    rw [Pi.add_apply,Pi.sub_apply,mulVec_sub] at hz
    rw [add_mulVec,one_mulVec,sub_mulVec,one_mulVec]
    calc
      _ = (X z + (t • V) z) + B *ᵥ (t • V) z - X z := by abel
      _ = _ := by rw [hz]; abel
  have hu := midpoint_unit hf hm
  let A := (1 + B)⁻¹ * (B - 1)
  have hd := (isUnit_iff_isUnit_det _).mp hu
  have ha : (1 + B) * A = B - 1 := by
    unfold A
    rw [← mul_assoc,mul_nonsing_inv _ hd,one_mul]
  refine ⟨t⁻¹ • A,t⁻¹ • ((1 + B)⁻¹ *ᵥ b),?_,?_⟩
  · rw [transpose_smul,cayley_skew ho hu ha,smul_neg]
  filter_upwards [hm] with z hz
  have e : (t • V) z = A *ᵥ X z + (1 + B)⁻¹ *ᵥ b := by
    apply mulVec_injective_of_isUnit hu
    rw [hz,mulVec_add,mulVec_mulVec,ha,mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
  rw [smul_mulVec,← smul_add,← e,Pi.smul_apply,inv_smul_smul₀ ht]

end Gromov.Bendings
end
