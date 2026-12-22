module

public import Gromov.Physics.CostLaw.Interpolate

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

def profile (t r : ℝ) (f : Y) := ‖f‖ + ‖Q t r f‖

def sampled (r : ℝ) (p : ℝ → Prop) : Prop := p 0 ∧ p 1 ∧ p (Real.sqrt r)

theorem sample_profile : ∃ K : ℝ, 0 < K ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 →
    ∀ (f : Y) (M : ℝ), profile 0 (s^2) f ≤ M → profile 1 (s^2) f ≤ M →
      profile s (s^2) f ≤ M → ∀ t : ℝ, |t| ≤ 1 → profile t (s^2) f ≤ K*M := by
  obtain ⟨C,hc,h⟩ := comparison
  refine ⟨4*(1+C),by positivity,fun {s} hs hs' f M h₀ h₁ h₂ t ht => ?_⟩
  have hf : ‖f‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans h₀
  have hm := (norm_nonneg f).trans hf
  let B := (1+C)*M
  have hb : 0 ≤ B := by unfold B; positivity
  have bound (i : Fin 10) (a : ℝ) (ha : |a| ≤ 1) (hq : profile a (s^2) f ≤ M) :
      |short (data f) i s a| ≤ B * denom i s a := by
    have hu : |Q a (s^2) f i| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left (norm_nonneg f)).trans hq)
    have hd := denom_pos i hs a
    have he := h f i s a hs hs' ha
    have hx : |denom i s a * Q a (s^2) f i| ≤ denom i s a * M := by
      rw [abs_mul,abs_of_pos hd]
      gcongr
    have hz : C*‖f‖*denom i s a ≤ C*M*denom i s a := by gcongr
    unfold B
    exact abs_le.mpr (by constructor <;>
      linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hx).1,(abs_le.mp hx).2,hz])
  have hq : ‖Q t (s^2) f‖ ≤ (3*B+C*M) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3*B+C*M)).mpr fun i => ?_
    have ha := node_pos i hs
    have hi : profile (node i s) (s^2) f ≤ M := by unfold node; split <;> assumption
    have hw := interpolate (data f) i hs ht hb (bound i 0 (by norm_num) h₀)
      (bound i _ (by rw [abs_of_pos ha]; exact node_le i hs') hi)
    have hd := denom_pos i hs t
    have he := h f i s t hs hs' ht
    have hz : C*‖f‖*denom i s t ≤ C*M*denom i s t := by gcongr
    rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ hd, ← abs_of_pos hd, ← abs_mul,abs_of_pos hd]
    exact abs_le.mpr (by constructor <;>
      linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hw).1,(abs_le.mp hw).2,hz])
  unfold profile
  unfold B at hq
  linarith only [hf,hq]

def Feasible (f : Y) (M r t : ℝ) : Prop := ∃ x : X, L t r x = f ∧ ‖x‖ ≤ M

theorem three : ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ r : ℝ, 0 < r → r ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
      ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧
        ∀ (f : Y) (M : ℝ), sampled r (Feasible f M r) → ‖R f‖ ≤ K*M := by
  obtain ⟨C,δ,hc,hδ,hδ',H⟩ := right_inverse
  obtain ⟨B,hb,hh⟩ := sample_profile
  have hc' : 0 < C := by linarith
  refine ⟨14*C^3*B*(2*C),δ,by positivity,hδ,hδ',fun r hr hr' t ht => ?_⟩
  obtain ⟨R,hR⟩ := H t r ht hr hr'
  refine ⟨R,hR.right,fun f M hm => ?_⟩
  have test (u : ℝ) (hu : |u| ≤ 1) (hs : Feasible f M r u) :
      profile u r f ≤ 2*C*M := by
    obtain ⟨x,hx,hb'⟩ := hs
    obtain ⟨S,hS⟩ := H u r hu hr hr'
    rw [← hx]
    exact (hS.lower x).trans (mul_le_mul_of_nonneg_left hb' (by positivity))
  have hs := Real.sqrt_pos.mpr hr
  have hs' : Real.sqrt r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hw := hh hs hs' f (2*C*M)
  rw [Real.sq_sqrt hr.le] at hw
  have hd := hw (test 0 (by norm_num) hm.1) (test 1 (by norm_num) hm.2.1)
    (test _ (by rw [abs_of_pos hs]; exact hs') hm.2.2) t ht
  exact (hR.upper f).trans ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 14*C^3)).trans
    (le_of_eq (by ring)))

end Gromov.Physics.CostLaw
