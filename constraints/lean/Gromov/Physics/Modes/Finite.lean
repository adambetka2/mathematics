module

public import Gromov.Physics.Modes.Separate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

variable {V W F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem finite_correction (K : Submodule ℝ V) (A : V →L[ℝ] F) (z : ℕ → V)
    (hz : ∀ n, z n ∈ K) {C : ℝ} (hb : ∀ n, ‖z n‖ ≤ C) :
    ∃ (u : ℕ → V) (φ : ℕ → ℕ) (v : V), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      ∀ n, u n ∈ K ∧ A (u n) = A (z n) := by
  let T := A.comp K.subtypeL
  let I := LinearMap.range T.toLinearMap
  let y (n : ℕ) : I := T.rangeRestrict ⟨z n,hz n⟩
  have he (n) : y n ∈ Metric.closedBall (0:I) (‖A‖*C) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖A (z n)‖ ≤ _
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  let _ : ProperSpace I := FiniteDimensional.proper ℝ _
  obtain ⟨b,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq he
  obtain ⟨g,hg⟩ := T.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    T.toLinearMap.range_rangeRestrict
  let B : I →L[ℝ] V := K.subtypeL.comp (LinearMap.toContinuousLinearMap g)
  refine ⟨B ∘ y,φ,B b,hφ,(B.continuous.tendsto b).comp ht,fun n => ⟨(g (y n)).2,?_⟩⟩
  exact congrArg (fun w : I => w.val) (LinearMap.congr_fun hg (y n))

theorem survives {K : Submodule ℝ V} {T : V →L[ℝ] W} {z : ℕ → V} {C ε : ℝ}
    (hε : 0 < ε) (hz : ∀ n, z n ∈ K ∧ ‖z n‖ ≤ C)
    (hd : ∀ n m, m < n → ε ≤ ‖T (z n) - T (z m)‖) (A : V →L[ℝ] F) :
    ∃ x ∈ K, A x = 0 ∧ ‖x‖ ≤ 2*C+1 ∧ ε/2 ≤ ‖T x‖ := by
  obtain ⟨u,φ,v,hφ,hu,h⟩ := finite_correction K A z (fun n => (hz n).1) (fun n => (hz n).2)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq 1 one_pos
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp ((T.continuous.tendsto v).comp hu).cauchySeq
    (ε/2) (by positivity)
  let i := φ (N+M+1)
  let j := φ (N+M)
  let e := u i - u j
  have he : ‖e‖ ≤ 1 := by
    have hh := hN (N+M+1) (by omega) (N+M) (by omega)
    rw [dist_eq_norm] at hh
    exact hh.le
  have he' : ‖T e‖ ≤ ε/2 := by
    have hh := hM (N+M+1) (by omega) (N+M) (by omega)
    rw [dist_eq_norm] at hh
    rw [show e = u i - u j from rfl, map_sub]
    exact hh.le
  refine ⟨z i - z j - e,K.sub_mem (K.sub_mem (hz i).1 (hz j).1)
    (K.sub_mem (h i).1 (h j).1),?_,?_,?_⟩
  · simp only [e,map_sub,(h i).2,(h j).2,sub_self]
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hz i).2 (hz j).2)) he)
  · have hl := hd i j (hφ (Nat.lt_succ_self _))
    rw [← map_sub] at hl
    have hh := norm_add_le (T (z i - z j - e)) (T e)
    rw [← map_add,sub_add_cancel] at hh
    linarith

end Gromov.Physics.Modes
