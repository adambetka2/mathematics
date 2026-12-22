module

public import Gromov.Physics.NonlinearCost.Observations

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking WeakConstraint

open Gromov.Physics.CostLaw

theorem measured :
    ∃ B K η : ℝ, 0 < B ∧ 0 < K ∧ 0 < η ∧
    ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → 0 < s →
    ∀ f : Y, B*s*profile t r f ≤ d t r →
      (∃ x, Solves t r s x f ∧ ‖x‖ ≤ K*profile t r f) ∧
      ∀ x, Solves t r s x f → profile t r f ≤ K*‖x‖ := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  obtain ⟨C,a,hC,ha,_,h⟩ := right_inverse
  have hc : 0 < C := lt_of_lt_of_le one_pos hC
  have hB := H.Bpos
  have hη := H.cut
  refine ⟨28*C^3*B,max (28*C^3) (4*C),min η a,by positivity,by positivity,by positivity,
    fun t r s ht hr hr' hs f hf => ?_⟩
  obtain ⟨R,hR⟩ := h t r ht hr (hr'.trans (min_le_right _ _))
  have hu : ‖R f‖ ≤ 14*C^3*profile t r f := hR.upper f
  have hn : 2*‖R f‖ ≤ region t r s B := by
    apply (mem_region _ _ hB hs).mpr
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B*s),hf]
  have he := near H ht hr (hr'.trans (min_le_left _ _)) hs (hR.right f) hn
  obtain ⟨x,hx,hb⟩ := he.up _ (hR.right f)
  refine ⟨⟨x,hx,le_trans (b := 28*C^3*profile t r f) (by linarith only [hb,hu])
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold profile; positivity))⟩,
    fun y hy => ?_⟩
  obtain ⟨z,hz,hz'⟩ := he.down y hy
  have hh : profile t r (L t r z) ≤ 2*C*‖z‖ := hR.lower z
  rw [hz] at hh
  exact le_trans (b := 4*C*‖y‖)
    (by linarith only [hh,mul_le_mul_of_nonneg_left hz' hc.le])
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem three_small :
    ∃ B K η : ℝ, 0 < B ∧ 0 < K ∧ 0 < η ∧
    ∀ r : ℝ, 0 < r → r ≤ η → ∀ (f : Y) (M : ℝ), B*Real.sqrt r*M ≤ r^4 →
      sampled r (Possible f M r) → ∀ t : ℝ, |t| ≤ 1 → Possible f (K*M) r t := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  obtain ⟨D,a,hD,ha,_,h⟩ := CostLaw.three
  have hB := H.Bpos
  have hη := H.cut
  refine ⟨max B (4*B*D),4*D,min η a,by positivity,by positivity,by positivity,
    fun r hr hr' f M hM hq t ht => ?_⟩
  have h₀ := hr'.trans (min_le_left _ _)
  have hs := Real.sqrt_pos.mpr hr
  have hm : 0 ≤ M := by
    obtain ⟨x,_,hb⟩ := hq.1
    exact (norm_nonneg _).trans hb
  have hc (z : ℝ) (hz : |z| ≤ 1) (hp : Possible f M r z) : Feasible f (2*M) r z := by
    obtain ⟨x,hx,hb⟩ := hp
    have hn : ‖x‖ ≤ region z r (Real.sqrt r) B := by
      apply (mem_region _ _ hB hs).mpr
      exact le_trans (by gcongr; exact le_max_left _ _) (hM.trans (d_lower z hr))
    obtain ⟨y,hy,hu⟩ := H.project hz hr h₀ hs hx hn
    exact ⟨y,hy,hu.trans (by gcongr)⟩
  have hg : |Real.sqrt r| ≤ 1 := by
    rw [abs_of_pos hs,Real.sqrt_le_one]
    exact (h₀.trans H.small).trans (by norm_num)
  obtain ⟨R,hR,hu⟩ := h r hr (hr'.trans (min_le_right _ _)) t ht
  have he := hu f (2*M) ⟨hc 0 (by simp) hq.1,hc 1 (by simp) hq.2.1,hc _ hg hq.2.2⟩
  have hn : 2*‖R f‖ ≤ region t r (Real.sqrt r) B := by
    apply (mem_region _ _ hB hs).mpr
    refine le_trans (b := 4*B*D*Real.sqrt r*M) ?_ (le_trans ?_ (hM.trans (d_lower t hr)))
    · linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B*Real.sqrt r)]
    · gcongr; exact le_max_right _ _
  obtain ⟨x,hx,hb⟩ := H.lift ht hr h₀ hs _ (hR f) hn
  exact ⟨x,hx,by linarith only [he,hb]⟩

end Gromov.Physics.NonlinearCost
