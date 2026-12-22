module

public import Gromov.Physics.CostLaw.Three

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def sumPoly {n : ℕ} (a : Fin n → ℝ) (s : ℝ) := ∑ u, a u * s^u.val

def Bound {n : ℕ} (a : Fin n → ℝ) (k d : ℕ) : Prop :=
  ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    s^d * |sumPoly a s| ≤ M * s^k

open Weight

theorem read_bound {n : ℕ} (a : Fin n → ℝ) (k d : ℕ) :
    Bound a k d ↔ ∀ u : Fin n, d + u.val < k → a u = 0 := by
  constructor
  · rintro ⟨M,δ,hm,hδ,h⟩ u hu
    by_contra hn
    obtain ⟨C,hc,H⟩ := Weight.interpolate n
    have hz : k-d ≤ u.val := by
      apply exponent_le (abs_pos.mpr hn) (mul_pos hc hm) hδ
      intro s hs hs'
      let z (j : Fin n) := a j * s^j.val
      have hd (i : Fin n) : |∑ j, z j * Weight.node i ^ j.val| ≤ M * s^(k-d) := by
        have hi := Weight.node_pos i
        have ht : s * Weight.node i ≤ s := mul_le_of_le_one_right hs.le (Weight.node_le i)
        have hw := h _ (mul_pos hs hi) (ht.trans hs')
        have hb : |sumPoly a (s*Weight.node i)| ≤ M*(s*Weight.node i)^(k-d) := by
          apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos hs hi) d)).mp
          rw [mul_left_comm _ M,← pow_add,Nat.add_sub_of_le (by omega : d ≤ k)]
          exact hw
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos hs hi).le ht (k-d)) hm.le)
        simpa only [sumPoly,z,mul_pow,mul_assoc] using hb
      have ha := H z (M*s^(k-d)) (by positivity) hd u
      rw [show z u = a u*s^u.val from rfl,abs_mul,abs_pow,abs_of_pos hs] at ha
      rwa [mul_assoc]
    omega
  · intro h
    let M := (∑ u, |a u|) + 1
    refine ⟨M,1,by unfold M; positivity,one_pos,fun s hs hs' => ?_⟩
    have h₀ : (∑ u, |a u|) ≤ M := by unfold M; linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hs.le k))
    unfold sumPoly
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hs.le d)).trans
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro u _
    by_cases hz : d+u.val < k
    · simp [h u hz]
    rw [abs_mul,abs_pow,abs_of_pos hs,mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs' (le_of_not_gt hz)) (abs_nonneg _)

end Gromov.Physics.Fixed
