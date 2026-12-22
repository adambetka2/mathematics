module

public import Gromov.Physics.CostLaw.Uniform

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

open MomentTable Weight

def data (f : Y) := raw (Moments.table f)

theorem data_bound : ∃ C : ℝ, 0 < C ∧ ∀ f : Y, ∀ l, |data f l| ≤ C * ‖f‖ := by
  obtain ⟨C,hc,h⟩ := interpolate_box 11 4
  let T (u : Fin 11 × Fin 4) := node u.1 ^ 2 • system (node u.2) (node u.1 ^ 2)
  obtain ⟨K,hK⟩ := (Set.finite_range fun u => ‖T u‖).bddAbove
  have hn := (lt_max_iff.mpr (.inl one_pos) : 0 < max 1 K)
  refine ⟨C * max 1 K,by positivity,fun f l => ?_⟩
  let i := (addr l).mode
  have he (u : Fin 11) (v : Fin 4) :
      |evaluate (coeff addr (data f) i) (1*node u) (1*node v)| ≤ max 1 K*‖f‖ := by
    rw [one_mul,one_mul]
    change |Dipole.polynomial (data f) i (node u) (node v)| ≤ _
    have ht : |node v| ≤ 1 := by rw [abs_of_pos (node_pos _)]; exact node_le _
    rw [show data f = raw (Moments.table f) from rfl,← matches_all 1 _ (node_pos u)
      (node_le u) _ ht]
    change |T (u,v) f i| ≤ _
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (((T (u,v)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hK (Set.mem_range_self _)).trans (le_max_right _ _))
        (norm_nonneg _)))
  have ha := h _ 1 1 _ zero_le_one zero_le_one (by positivity) he
    (addr l).radius (addr l).parameter
  simpa only [one_pow,mul_one,i,coeff_at addr_injective,mul_assoc] using ha

def short (v : Fin 82 → ℝ) (i : Fin 10) (s t : ℝ) : ℝ :=
  ∑ l : Fin 35, let a := addr (l.castAdd 47)
               if a.mode = i then v (l.castAdd 47) * t^a.parameter.val * s^a.radius.val else 0

def denom (i : Fin 10) (s t : ℝ) : ℝ := s^8*(|t|^MomentTable.power i + s^2)

theorem denom_pos (i : Fin 10) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < denom i s t := by
  unfold denom; positivity

theorem affine_degree (l : Fin 35) : (addr (l.castAdd 47)).parameter.val ≤ 1 := by
  fin_cases l <;> decide

theorem bounded_grade (l : Fin 47) : grade (addr (l.natAdd 35)) ≤ 0 := by
  fin_cases l <;> decide

theorem affine (v : Fin 82 → ℝ) (i : Fin 10) (s t a : ℝ) :
    a * short v i s t = (a-t)*short v i s 0 + t*short v i s a := by
  unfold short
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  split
  · have hh := affine_degree l
    have ha : (addr (l.castAdd 47)).parameter.val = 0 ∨
        (addr (l.castAdd 47)).parameter.val = 1 := by omega
    rcases ha with h|h <;> rw [h] <;> simp <;> ring
  · simp

theorem tail (v : Fin 82 → ℝ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ l, |v l| ≤ M)
    (i : Fin 10) {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : |t| ≤ 1) :
    |Dipole.polynomial v i s t - short v i s t| ≤ (47*M)*denom i s t := by
  rw [Dipole.polynomial,evaluation,Fin.sum_univ_add (a := 35) (b := 47)]
  unfold short
  dsimp only
  rw [add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  have hb : (47*M)*denom i s t = ∑ _l : Fin 47, M*denom i s t := by simp; ring
  rw [hb]
  apply sum_le_sum
  intro l _
  have hp := denom_pos i hs t
  split
  · rename_i he
    obtain ⟨h₁,h₂⟩ := (grade_le _ 0 (by decide)).mp (bounded_grade l)
    rw [he] at h₂
    have hu := monomial h₁ h₂ hs.le hs' ht
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hs]
    rw [mul_assoc,mul_comm (|t|^_)]
    exact mul_le_mul (h _) hu (by positivity) hm
  · rw [abs_zero]
    positivity

theorem comparison : ∃ C : ℝ, 0 < C ∧ ∀ (f : Y) (i : Fin 10) (s t : ℝ),
    0 < s → s ≤ 1 → |t| ≤ 1 →
      |denom i s t * Q t (s^2) f i - short (data f) i s t| ≤ (C*‖f‖)*denom i s t := by
  obtain ⟨C,hc,h⟩ := data_bound
  refine ⟨47*C,by positivity,fun f i s t hs hs' ht => ?_⟩
  have he : Dipole.polynomial (data f) i s t = denom i s t * Q t (s^2) f i :=
    (matches_all 1).at hs hs' ht f i
  rw [← he,mul_assoc (47:ℝ) C]
  exact tail _ (by positivity) (h f) i hs hs' ht

end Gromov.Physics.CostLaw
