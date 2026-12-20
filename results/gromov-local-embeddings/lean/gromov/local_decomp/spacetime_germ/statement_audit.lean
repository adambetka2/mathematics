import gromov.local_decomp.spacetime_germ.statement

/-!
Independent audit of `Gromov.LocalDecomp.SpacetimeGerm.Statement` against existing
`Gromov.LocalDecomp` definitions and Mathlib, verified with `-DwarningAsError=true`
before any main theorems are proved.

Checks:
1. Exact signature conventions (`signature 3 1`, `signature 10 1`, `pseudoFlatMatrix 3 1`).
2. Nullity `IsTimeFirstNull` of all 7 prescribed covectors `cov1`–`cov7` in time-first signature.
3. Exact bijectivity and inner-product correspondence of `toTimeFirst` / `toTimeLast`.
4. Exact implications `ExplicitSpacetimeGerm → SpacetimeFlatGerm` (`RegularPseudoFlatGerm 3 1 10 1`)
   and `SpacetimeFlatGerm → SpacetimeLocalEmbed` (via `PseudoEmbed.local_pseudo_embedding_of_flat_germ`).
5. Explicit quantifier unpacking of `SpacetimeFlatGerm` and `SpacetimeLocalEmbed` (domains,
   regularity, injectivity, immersion, closed-ball coverage, signs).
6. Nonvacuous examples: Minkowski metric satisfies `PseudoRiemannianAt`, `spacetimeMap 0 = 0`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Metric Set Topology Gromov.Targets Gromov.Nash Gromov.LocalDecomp
open Gromov.LocalDecomp.SpacetimeGerm

namespace Gromov.LocalDecomp.SpacetimeGerm.StatementAudit

/-! ### 1. Signature and Flat-Matrix Audit -/

theorem signature_3_1_values :
    signature 3 1 0 = 1 ∧ signature 3 1 1 = 1 ∧
    signature 3 1 2 = 1 ∧ signature 3 1 3 = -1 := by
  simp [signature]

theorem signature_10_1_values :
    (∀ r : Fin 11, r.val < 10 → signature 10 1 r = 1) ∧
    signature 10 1 10 = -1 := by
  refine ⟨fun r hr => by simp [signature, hr], by simp [signature]⟩

theorem pseudoFlatMatrix_3_1_entries (i j : Fin 4) :
    pseudoFlatMatrix 3 1 i j =
      if i = j then (if i.val < 3 then 1 else -1) else 0 := by
  simp [pseudoFlatMatrix, signature]

/-! ### 2. Nullity of All Seven Prescribed Covectors -/

theorem cov1_null : IsTimeFirstNull cov1 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov1
  simp [Fin.sum_univ_four]

theorem cov2_null : IsTimeFirstNull cov2 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov2
  simp [Fin.sum_univ_five]
  norm_num

theorem cov3_null : IsTimeFirstNull cov3 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov3
  simp [Fin.sum_univ_six]
  norm_num

theorem cov4_null : IsTimeFirstNull cov4 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov4
  simp [Fin.sum_univ_seven]
  norm_num

theorem cov5_null : IsTimeFirstNull cov5 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov5
  simp [Fin.sum_univ_eight]
  norm_num

theorem cov6_null : IsTimeFirstNull cov6 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov6
  simp [Fin.sum_univ_succ]
  norm_num

theorem cov7_null : IsTimeFirstNull cov7 := by
  unfold IsTimeFirstNull timeFirstInner timeFirstSharp timeFirstSign cov7
  simp [Fin.sum_univ_succ]
  norm_num

/-! ### 3. Coordinate Permutation and Sign Correspondence -/

theorem toTimeLast_toTimeFirst {p : ℕ} (v : R (p + 1)) :
    toTimeLast (toTimeFirst v) = v := by
  funext r
  unfold toTimeLast toTimeFirst
  by_cases hr : r.val < p
  · simp only [hr, ↓reduceDIte]
    have hne : (r.val + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
  · simp only [hr, ↓reduceDIte, Fin.val_zero]
    congr 1
    ext; simp only; omega

theorem toTimeFirst_toTimeLast {p : ℕ} (v : R (p + 1)) :
    toTimeFirst (toTimeLast v) = v := by
  funext r
  unfold toTimeFirst toTimeLast
  by_cases hr : r.val = 0
  · simp only [hr, ↓reduceDIte, lt_self_iff_false]
    congr 1; ext; exact hr.symm
  · have hlt : r.val - 1 < p := by omega
    simp only [hr, ↓reduceDIte, hlt]
    congr 1; ext; dsimp; omega

theorem timeFirstInner_eq_signature_toTimeLast {p : ℕ} (u v : R (p + 1)) :
    timeFirstInner u v =
      ∑ r : Fin (p + 1), signature p 1 r * toTimeLast u r * toTimeLast v r := by
  let e : Fin (p + 1) ≃ Fin (p + 1) :=
    { toFun := fun r => if h : r.val = 0 then ⟨p, Nat.lt_succ_self p⟩ else ⟨r.val - 1, by omega⟩
      invFun := fun r => if h : r.val < p then ⟨r.val + 1, by omega⟩ else 0
      left_inv := fun r => by
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceDIte, lt_self_iff_false]
          ext; exact hr.symm
        · have hlt : r.val - 1 < p := by omega
          simp only [hr, ↓reduceDIte, hlt]
          ext; dsimp; omega
      right_inv := fun r => by
        by_cases hr : r.val < p
        · have hne : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hr, ↓reduceDIte, hne, Nat.add_sub_cancel]
        · simp only [hr, ↓reduceDIte, Fin.val_zero]
          ext; dsimp; omega }
  refine Fintype.sum_equiv e _ _ fun r => ?_
  by_cases hr : r.val = 0
  · have hr0 : r = 0 := Fin.ext hr
    subst hr0
    simp [e, timeFirstSign, signature, toTimeLast]
  · have hlt : r.val - 1 < p := by omega
    have he : e r = ⟨r.val - 1, by omega⟩ := by
      simp [e]; intro h0; exact absurd (congrArg Fin.val h0) hr
    rw [he]
    have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin (p + 1)) = r := by
      ext; dsimp; omega
    simp only [timeFirstSign, hr, ↓reduceIte, signature, hlt, toTimeLast, ↓reduceDIte, hidx]

/-! ### 4. Implications Between Custom Formulation and Original Targets -/

theorem explicitSpacetimeGerm_implies_target (h : ExplicitSpacetimeGerm) :
    SpacetimeFlatGerm := by
  rcases h with ⟨hsm, hiso, r₀, k, S, hr₀, hdom⟩
  exact ⟨spacetimeMap, r₀, hr₀, hsm, fun x _ => hiso x, k, S, hdom⟩

theorem spacetimeFlatGerm_implies_localEmbed (h : SpacetimeFlatGerm) :
    SpacetimeLocalEmbed :=
  fun hg => PseudoEmbed.local_pseudo_embedding_of_flat_germ h hg

theorem spacetimeFlatGerm_unpack (h : SpacetimeFlatGerm) :
    ∃ (f₀ : R 4 → R 11) (r₀ : ℝ), 0 < r₀ ∧
      ContDiff ℝ ∞ f₀ ∧
      (∀ x ∈ closedBall (0 : R 4) r₀, pseudoPhi 10 1 f₀ x = pseudoFlatMatrix 3 1) ∧
      ∃ (k : ℕ) (S : Machine 4 11 k),
        ∀ x ∈ closedBall (0 : R 4) r₀, jet k f₀ x ∈ S.domain := h

theorem spacetimeLocalEmbed_unpack (h : SpacetimeLocalEmbed)
    {g : R 4 → Mat 4} (hg : PseudoRiemannianAt (p := 3) (m := 1) g 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ f : R 4 → R 11,
      ContDiff ℝ ∞ f ∧
      Set.InjOn f (ball (0 : R 4) r) ∧
      (∀ x ∈ ball (0 : R 4) r, Function.Injective (fderiv ℝ f x)) ∧
      ∀ x ∈ ball (0 : R 4) r, pseudoPhi 10 1 f x = g x :=
  h hg

/-! ### 5. Nonvacuous Examples -/

theorem minkowski_metric_pseudoRiemannianAt :
    PseudoRiemannianAt (p := 3) (m := 1) (fun _ : R 4 => pseudoFlatMatrix 3 1) 0 := by
  refine ⟨⟨⟨Set.univ, isOpen_univ, trivial, contDiffOn_const⟩,
    Filter.Eventually.of_forall fun _ i j => ?_⟩, ContinuousLinearEquiv.refl ℝ (R 4), ?_⟩
  · by_cases hij : i = j <;> simp [pseudoFlatMatrix, hij, Ne.symm]
  · intro i j
    simp only [ContinuousLinearEquiv.refl_apply, basisVector, Pi.single_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro a _ ha; simp [ha]

theorem spacetimeMap_at_zero : spacetimeMap 0 = 0 := by
  have h0 : toTimeFirst (0 : R 4) = 0 := by funext r; unfold toTimeFirst; split_ifs <;> rfl
  have hstep {m : ℕ} (l : R (m + 1)) : nullStep l (0 : R (m + 1)) = 0 := by
    funext r
    unfold nullStep covEval
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    refine Fin.lastCases ?_ ?_ r <;> simp
  funext r
  unfold spacetimeMap mapStep7 mapStep6 mapStep5 mapStep4 mapStep3 mapStep2 mapStep1 mapStep0
  rw [h0, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  unfold toTimeLast
  split_ifs <;> rfl

#print axioms signature_3_1_values
#print axioms signature_10_1_values
#print axioms pseudoFlatMatrix_3_1_entries
#print axioms cov1_null
#print axioms cov2_null
#print axioms cov3_null
#print axioms cov4_null
#print axioms cov5_null
#print axioms cov6_null
#print axioms cov7_null
#print axioms toTimeLast_toTimeFirst
#print axioms toTimeFirst_toTimeLast
#print axioms timeFirstInner_eq_signature_toTimeLast
#print axioms explicitSpacetimeGerm_implies_target
#print axioms spacetimeFlatGerm_implies_localEmbed
#print axioms spacetimeFlatGerm_unpack
#print axioms spacetimeLocalEmbed_unpack
#print axioms minkowski_metric_pseudoRiemannianAt
#print axioms spacetimeMap_at_zero

end Gromov.LocalDecomp.SpacetimeGerm.StatementAudit
end
