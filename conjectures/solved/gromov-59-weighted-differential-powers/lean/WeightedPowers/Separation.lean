module

public import WeightedPowers.ClosedCone
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

variable {T : Form ℝ n}

lemma grid_linear (L : GridValues n p d →L[ℝ] ℝ) (u : GridValues n p d) :
    L u = ∑ i, L (Pi.single i 1) * u i := by
  conv_lhs => rw [← Finset.univ_sum_single u,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Pi.single i (u i) : GridValues n p d) = u i • Pi.single i 1 by
    funext j; simp [Pi.single_apply],map_smul,smul_eq_mul,mul_comm]

lemma mem_of_dual (hp : 0 < p) (he : Even p) (h : Dual p d T) :
    restrictGrid p d T ∈ sums (generators n p d) := by
  by_contra hn
  have hs := scalable_columns n d hp false false
  obtain ⟨L,u,hl,hu⟩ :=
    geometric_hahn_banach_point_closed (convex_sums hs) (closed_sums hp he) hn
  have hu₀ := hu _ (sums_zero _)
  rw [map_zero] at hu₀
  apply (not_le_of_gt (hl.trans hu₀))
  rw [grid_linear]
  apply h
  intro P Q hPQ
  change 0 ≤ ∑ i, L (Pi.single i 1) * col p d P Q i
  rw [← grid_linear]
  have hc : col p d P Q ∈ generators n p d :=
    ⟨_,_,hPQ,by simp [SignRule],rfl⟩
  by_contra! hneg
  have ht := hu _ (sums_smul hs (sums_single hc) (div_pos_of_neg_of_neg hu₀ hneg).le)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne] at ht
  exact lt_irrefl _ ht

lemma dual_of_mem (h : restrictGrid p d T ∈ sums (generators n p d)) : Dual p d T := by
  intro c hc
  obtain ⟨m,u,hu,hw⟩ := h
  change 0 ≤ ∑ j, c j * restrictGrid p d T j
  rw [← hw]
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  obtain ⟨P,Q,hs,_,hcol⟩ := hu i
  rw [← hcol]
  exact hc _ _ hs

theorem classification : Classification := by
  intro n p d hp he T ht
  have hp₀ : 0 < p := by omega
  refine ⟨⟨?_,?_⟩,unrestricted_test hp he ht⟩
  · intro h
    exact dual_of_mem (mem_of_restricted hp₀ he ht (polynomial_iff.mp h))
  intro h
  exact polynomial_iff.mpr (test_suffices hp₀ ht (test_of_mem hp₀ (mem_of_dual hp₀ he h)))

theorem global_criterion (hp : 2 ≤ p) (he : Even p) :
    WeightedSum (polynomials ℝ n) p T ↔ ∃ d : ℕ, BoundedForm p d T ∧ Dual p d T := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := some_bound (by omega : 0 < p) (polynomial_iff.mp h)
    exact ⟨d,hd,(classification _ _ _ hp he T hd).1.mp h⟩
  rintro ⟨d,hd,h⟩
  exact (classification _ _ _ hp he T hd).1.mpr h

end Wave3.Weighted.EvenPowers
end
