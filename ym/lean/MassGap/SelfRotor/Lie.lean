module

public import MassGap.SelfRotor.Heat

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

open Matrix Gromov.Physics Gromov.Physics.YangMills
open scoped Matrix
open YMMassGap.ContinuumTarget

variable {d : ℕ} (L : MetricLieAlg d) (x : Vec d)

def SiteLaw (u : Fin d → Fin 6 → Vec d) : Prop :=
  ∀ a, ∑ e, u a e = L.adMat (eVec a) *ᵥ x

def price (u : Fin d → Fin 6 → Vec d) :=
  ∑ a, ∑ j, ∑ e, (u a e j)^2

theorem casimir {c : ℝ} (h : HasAdjointCasimir L c) :
    (∑ a, (L.adMat (eVec a) *ᵥ x) ⬝ᵥ (L.adMat (eVec a) *ᵥ x)) =
      c * (x ⬝ᵥ x) := by
  have he := congrArg (fun M => x ⬝ᵥ ((M : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) h
  simp only [sum_mulVec,dotProduct_sum,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro a _
  rw [← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

theorem electric {c : ℝ} (h : HasAdjointCasimir L c)
    {u : Fin d → Fin 6 → Vec d} (hu : SiteLaw L x u) :
    c/6 * (x ⬝ᵥ x) ≤ price u := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<6),← casimir L x h]
  unfold price
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [← hu a,dotProduct,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  simp only [Finset.sum_apply,← sq]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 6 => (1:ℝ)) (fun e => u a e j)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_ofNat] at hs
  exact hs.trans_eq (mul_comm _ _)

theorem gauge (g : Gauge) (y : Vec g.d)
    {u : Fin g.d → Fin 6 → Vec g.d} (h : SiteLaw g.alg y u) :
    g.ca/6 * (y ⬝ᵥ y) ≤ price u := electric g.alg y g.casimir h

theorem two (y : Vec 3) {u : Fin 3 → Fin 6 → Vec 3}
    (h : SiteLaw su2 y u) : (y ⬝ᵥ y)/3 ≤ price u := by
  convert electric su2 y su2_hasAdjointCasimir h using 1
  ring

theorem three (y : Vec 8) {u : Fin 8 → Fin 6 → Vec 8}
    (h : SiteLaw su3 y u) : (y ⬝ᵥ y)/2 ≤ price u := by
  convert electric su3 y su3_hasAdjointCasimir h using 1
  ring

end YMMassGap.SelfRotor
