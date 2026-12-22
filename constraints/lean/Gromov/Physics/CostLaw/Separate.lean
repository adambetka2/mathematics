module

public import Gromov.Physics.CostLaw.Signals

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

def inside (s t : ℝ) := s^2/(|t|+s^2)
def midway (s t : ℝ) := s*|t|/(|t|^2+s^2)

variable {s t e : ℝ}

theorem separate (hs : 0 < s) (hs' : s ≤ 1) (t : ℝ) :
    inside s t * midway s t ≤ s ∧ inside s t * |t| ≤ s ∧ midway s t * |t| ≤ s := by
  unfold inside midway
  refine ⟨?_,?_,?_⟩
  · rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ s*|t|^3 by positivity,
      show 0 ≤ s^3*|t|^2 by positivity,show 0 ≤ s^5 by positivity]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs' (n := 1)) (by
      positivity : 0 ≤ s*|t|),show 0 ≤ s^3 by positivity]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ s^3 by positivity]

lemma split_small (he : 0 < e) (h : s ≤ e^2) {a b : ℝ} (hab : a*b ≤ s) :
    a ≤ e ∨ b ≤ e := by
  by_contra! hh
  have he' := mul_lt_mul_of_pos_right hh.1 he
  have he'' := mul_lt_mul_of_pos_left hh.2 (he.trans hh.1)
  nlinarith only [hab,h,he',he'']

theorem two_miss (hs : 0 < s) (hs' : s ≤ 1) (he : 0 < e) (h : s ≤ e^2) (u v : ℝ) :
    (inside s u ≤ e ∧ inside s v ≤ e) ∨ (midway s u ≤ e ∧ midway s v ≤ e) ∨
    (|u| ≤ e ∧ |v| ≤ e) := by
  have H (t : ℝ) :
      (inside s t ≤ e ∨ midway s t ≤ e) ∧ (inside s t ≤ e ∨ |t| ≤ e) ∧
        (midway s t ≤ e ∨ |t| ≤ e) := by
    obtain ⟨h₁,h₂,h₃⟩ := separate hs hs' t
    exact ⟨split_small he h h₁,split_small he h h₂,split_small he h h₃⟩
  have hu := H u
  have hv := H v
  tauto

variable {f : Y}

lemma weak_signal {d : ℕ} (hs : 0 < s) (he : 0 < e) (h : s^d * ‖f‖ ≤ e)
    (hi : ∀ i, |s^d * Q t (s^2) f i| ≤ e) : s^d * profile t (s^2) f ≤ 2*e := by
  have hu : s^d*‖Q t (s^2) f‖ ≤ e := by
    have hh : ‖s^d • Q t (s^2) f‖ ≤ e := by
      refine (pi_norm_le_iff_of_nonneg he.le).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact hi i
    rwa [norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hs] at hh
  unfold profile; rw [mul_add]; linarith

theorem inner_small (hf : data f = innerRows) (hs : 0 < s) (ht : |t| ≤ 1)
    (he : 0 < e) (h : s^8*‖f‖ ≤ e) (hu : inside s t ≤ e) :
    s^8 * profile t (s^2) f ≤ 2*e := by
  refine weak_signal hs he h fun i => ?_
  rw [inner_signal hf hs ht]
  split
  · rw [abs_of_pos (by positivity : 0 < s^2/(|t|+s^2))]
    exact hu
  · simpa using he.le

theorem middle_small (hf : data f = middleRows) (hs : 0 < s) (ht : |t| ≤ 1)
    (he : 0 < e) (h : s^5*‖f‖ ≤ e) (hu : midway s t ≤ e) (hs' : 2*s ≤ e) :
    s^5 * profile t (s^2) f ≤ 2*e := by
  refine weak_signal hs he h fun i => ?_
  rw [middle_signal hf hs ht]
  split_ifs
  · rw [abs_div,abs_of_pos (by positivity : 0 < |t|^2+s^2),abs_mul,abs_of_pos hs]
    exact hu
  · rw [abs_of_pos (by positivity : 0 < s/(1+s^2)),div_le_iff₀ (by positivity)]
    nlinarith only [hs,hs',show 0 ≤ e*s^2 by positivity]
  · rw [abs_of_pos (by positivity : 0 < 2*s/(1+s^2)),div_le_iff₀ (by positivity)]
    nlinarith only [hs',show 0 ≤ e*s^2 by positivity]
  · simpa using he.le

theorem outer_small (hf : data f = outerRows) (hs : 0 < s) (ht : |t| ≤ 1)
    (he : 0 < e) (h : s^2*‖f‖ ≤ e) (hu : |t| ≤ e) :
    s^2 * profile t (s^2) f ≤ 2*e := by
  refine weak_signal hs he h fun i => ?_
  rw [outer_signal hf hs ht]
  split
  · rw [abs_div,abs_of_pos (by positivity : 0 < 1+s^2),div_le_iff₀ (by positivity)]
    nlinarith only [hu,show 0 ≤ e*s^2 by positivity]
  · simpa using he.le

end Gromov.Physics.CostLaw
