module

public import Gromov.Physics.CostLaw

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Exponents
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

open Polynomial

def Small (p : Polynomial ℝ) (k : ℕ) : Prop :=
  ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    |p.eval s| ≤ M*s^(k+1)

def Large (p : Polynomial ℝ) (k : ℕ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    c*s^k ≤ |p.eval s|

lemma away {p : Polynomial ℝ} (h : p.eval 0 ≠ 0) (k : ℕ) : Large p k := by
  let c := |p.eval 0|/2
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ᶠ s in 𝓝 (0:ℝ), c < |p.eval s| :=
    p.continuous.abs.continuousAt.eventually (lt_mem_nhds (show c < |p.eval 0| by
      unfold c at *; linarith))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨c,min 1 (δ/2),hc,by positivity,fun s hs hs' => ?_⟩
  have hd : dist s 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hs]; linarith [hs'.trans (min_le_right _ _)]
  exact (mul_le_of_le_one_right hc.le (pow_le_one₀ hs.le (hs'.trans (min_le_left _ _)))).trans
    (hh hd).le

theorem dichotomy (p : Polynomial ℝ) (k : ℕ) : Small p k ∨ Large p k := by
  induction k generalizing p with
  | zero =>
    by_cases h : p.eval 0 = 0
    · obtain ⟨q,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans h)
      obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
        q.continuous.continuousOn
      left
      refine ⟨max 1 M,1,by positivity,one_pos,fun s hs hs' => ?_⟩
      have hh : |q.eval s| ≤ max 1 M := (hM s ⟨hs.le,hs'⟩).trans (le_max_right _ _)
      rw [eval_mul,eval_X,abs_mul,abs_of_pos hs,Nat.zero_add,pow_one,mul_comm]
      gcongr
    · exact .inr (away h _)
  | succ k ih =>
    by_cases h : p.eval 0 = 0
    · obtain ⟨q,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans h)
      rcases ih q with ⟨M,δ,hM,hδ,hh⟩|⟨c,δ,hc,hδ,hh⟩
      · left
        refine ⟨M,δ,hM,hδ,fun s hs hs' => ?_⟩
        rw [eval_mul,eval_X,abs_mul,abs_of_pos hs,pow_succ s (k+1),← mul_assoc,mul_comm s]
        exact mul_le_mul_of_nonneg_right (hh s hs hs') hs.le
      · right
        refine ⟨c,δ,hc,hδ,fun s hs hs' => ?_⟩
        rw [eval_mul,eval_X,abs_mul,abs_of_pos hs,pow_succ,← mul_assoc,mul_comm s]
        exact mul_le_mul_of_nonneg_right (hh s hs hs') hs.le
    · exact .inr (away h _)

end Gromov.Physics.Exponents
