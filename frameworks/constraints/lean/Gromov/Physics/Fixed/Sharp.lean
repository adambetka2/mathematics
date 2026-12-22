module

public import Gromov.Physics.Fixed.Solution
public import Gromov.Physics.Exponents.Real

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

open Polynomial in
def poly (a : Fin 11 → ℝ) (d : ℕ) :=
  Polynomial.X^(d+1) * ∑ u, C (a u) * Polynomial.X^u.val

open Polynomial in
theorem evaluate (a : Fin 11 → ℝ) (d : ℕ) {s : ℝ} (hs : 0 < s) :
    |(poly a d).eval s| = s^(d+1) * |sumPoly a s| := by
  simp [poly,eval_finsetSum,sumPoly,abs_mul,abs_pow,abs_of_pos hs]

theorem large (a : Fin 11 → ℝ) (d k : ℕ) (h : ¬Bound a k d) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
      c*s^k ≤ s^(d+1) * |sumPoly a s| := by
  rcases Exponents.dichotomy (poly a d) k with ⟨M,η,hm,hη,hh⟩|⟨c,η,hc,hη,hh⟩
  · exfalso
    refine h ⟨M,η,hm,hη,fun s hs hs' => ?_⟩
    have hu := hh s hs hs'
    rw [evaluate a d hs,pow_succ,pow_succ] at hu
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith
  · refine ⟨c,η,hc,hη,fun s hs hs' => ?_⟩
    rw [← evaluate a d hs]; exact hh s hs hs'

def Lower (f : Y) (t : ℝ) (d : ℕ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    ∀ x, L t (s^2) x = f → c ≤ s^d * ‖x‖

theorem lower (f : Y) {t : ℝ} (ht : |t| ≤ 1) (d : ℕ) (h : ¬CostAt f t d) :
    Lower f t (d+1) := by
  rw [cost_iff f ht,← test_iff f ht] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [priced_iff f ht] at hi
  obtain ⟨c,η,hc,hη,hi'⟩ := large _ _ _ hi
  obtain ⟨B,hb,hh⟩ := difference f ht i d
  obtain ⟨_,K,_,hk,hK⟩ := divisor i t
  obtain ⟨C,δ,hC,hδ,_,H⟩ := right_inverse
  have hC' : 0 < C := by linarith
  refine ⟨c/(4*C*K),min (min (Real.sqrt δ) 1) (min η (c/(2*B))), by positivity,by positivity,
    fun s hs hs' x hx => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (show (s ≤ Real.sqrt δ ∧ s ≤ 1) ∧ s ≤ η ∧ s ≤ c/(2*B) by
    simpa only [le_min_iff] using hs')
  obtain ⟨R,hR⟩ := H t _ ht (pow_pos hs 2) ((Real.le_sqrt hs.le hδ.le).mp h₁)
  have hl := hR.lower x
  rw [hx] at hl
  have hq : |Q t (s^2) f i| ≤ 2*C*‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left (norm_nonneg f)).trans hl)
  have hq' := mul_le_mul (hK s hs h₂).2 (mul_le_mul_of_nonneg_left hq (pow_nonneg hs.le d))
    (by positivity) (by positivity)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hh s hs h₂)).1 hs.le
  have hv := mul_le_mul_of_nonneg_left hq' hs.le
  have hw := (le_div_iff₀ (by positivity : 0 < 2*B)).mp h₄
  have hsml := mul_le_mul_of_nonneg_right hw (pow_nonneg hs.le (index i t))
  have hz := hi' s hs h₃
  rw [div_le_iff₀ (by positivity : 0 < 4*C*K)]
  apply (mul_le_mul_iff_left₀ (pow_pos hs (index i t))).mp
  rw [pow_succ] at hz ⊢
  linarith only [hu,hv,hz,hsml]

end Gromov.Physics.Fixed
