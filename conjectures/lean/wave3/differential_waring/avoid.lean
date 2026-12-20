module
public import wave3.differential_waring.regular
public import wave3.formal_realizations.proof
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
@[expose] public section
noncomputable section
namespace Wave3.Waring.Strata
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open TopologicalSpace Topology Set Module Matrix Gromov.Avoid
open scoped ContDiff
variable {n p m : ℕ}

lemma witness (A : Param n m) (h : ¬ Function.Surjective (Formal.powers p A).mulVec) :
    ∃ (b : Slots n p) (s : SymSlotP n p), b s = 1 ∧ ∀ j, eval (b,A j) = 0 := by
  classical
  let B := Formal.powers p A
  have hd : (B * Bᵀ).det = 0 := by
    by_contra hn
    apply h
    intro w
    exact ⟨Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ w),by
      change B *ᵥ _ = _
      rw [mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mulVec]⟩
  obtain ⟨b,hb,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [← mulVec_mulVec] at he
  replace he := congr(dotProduct b $he)
  rw [dotProduct_mulVec,dotProduct_zero,← mulVec_transpose,dotProduct_self_eq_zero] at he
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hb
  change b s ≠ 0 at hs
  refine ⟨(b s)⁻¹ • b,s,inv_mul_cancel₀ hs,fun j => ?_⟩
  change (((b s)⁻¹ • b) ᵥ* B) j = 0
  rw [← mulVec_transpose,mulVec_smul,he,smul_zero]
  rfl

theorem perturb (hn : 0 < n) (p : ℕ) (u : R n → Param n (symDim n p + n))
    (S : Set (R n)) (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) :
    Dense {A : Param n (symDim n p + n) |
      ∀ x ∈ S, Function.Surjective (Formal.powers p (u x + A)).mulVec} := by
  let m := symDim n p+n
  let U := ⋃ t : Tag n m p, Gromov.Avoid.regular (test u t)
  let B := Prod.fst '' U
  have hr : dimH B ≤ dimH U :=
    (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
  have hB : Dense Bᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply hr.trans_lt
    unfold U
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (b := ↑(finrank ℝ (Param n m) - 1)) (iSup_le (fun i => ?_))
      (Nat.cast_lt.mpr ?_)
    · refine (regular_dim (test u i)).trans ?_
      apply Nat.cast_le.mpr
      simp only [Data,finrank_prod,Slots,Gromov.Targets.R,finrank_pi,Fintype.card_fin,
        symSlotP_card,finrank_self,m]
      omega
    · have hpos : 0 < m := by unfold m;omega
      simp only [Param,Gromov.Targets.R,finrank_pi_fintype,finrank_self,mul_one,Fintype.card_fin,
        Finset.sum_const,Finset.card_univ,smul_eq_mul]
      exact Nat.sub_lt (Nat.mul_pos hpos hn) (by decide)
  refine hB.mono ?_
  intro A hA x hx
  by_contra h
  obtain ⟨b,s,hs,hb⟩ := witness (u x+A) h
  obtain ⟨t,ht⟩ := covered hn u (A,x,b) (hu x hx) s hs hb
  exact hA ⟨(A,x,b),mem_iUnion.mpr ⟨t,ht⟩,rfl⟩
end Wave3.Waring.Strata
