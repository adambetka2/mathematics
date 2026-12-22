module

public import MassGap.Bending.Fourier

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Metric Set Filter Topology
namespace YMMassGap.Bending.Glue

def lower := {z : ℂ | z.im ≤ 0}
def upper := {z : ℂ | 0 ≤ z.im}
def join (f g : ℂ → ℂ) (z : ℂ) : ℂ := if z.im ≤ 0 then f z else g z

theorem across {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f lower)
    (hg : DifferentiableOn ℂ g upper) {z : ℂ}
    (h : ∀ᶠ u in 𝓝 z, u.im = 0 → f u = g u) :
    DifferentiableAt ℂ (join f g) z := by
  have ha (hu : z.im ≤ 0) : HasDerivWithinAt (join f g) (derivWithin f lower z) lower z :=
    (hf z hu).hasDerivWithinAt.congr (fun _ hx => ite_eq_left (show _ ≤ _ from hx))
      (ite_eq_left hu)
  have hb (hu : 0 ≤ z.im) : HasDerivWithinAt (join f g) (derivWithin g upper z) upper z := by
    refine (hg z hu).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with x hx he
      unfold join
      split
      next hle => exact he (le_antisymm hle hx)
      next => rfl
    · unfold join
      split
      next hle => exact h.self_of_nhds (le_antisymm hle hu)
      next => rfl
  rcases lt_trichotomy z.im 0 with hz|hz|hz
  · exact ((ha hz.le).hasDerivAt (continuous_im.continuousAt.eventually
      (ge_mem_nhds hz))).differentiableAt
  · have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz]
    have hi : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 z.re :=
      ofRealCLM.hasDerivAt
    have hl := ha hz.le
    have hu := hb hz.ge
    have hh : derivWithin f lower z = derivWithin g upper z := by
      have h₁ := hl
      have h₂ := hu
      conv at h₁ => arg 4; rw [← he]
      conv at h₂ => arg 4; rw [← he]
      have h₃ := h₁.comp_hasDerivAt z.re hi
        (Eventually.of_forall fun x => show (x:ℂ).im ≤ 0 by simp)
      have h₄ := h₂.comp_hasDerivAt z.re hi
        (Eventually.of_forall fun x => show 0 ≤ (x:ℂ).im by simp)
      simpa using h₃.unique h₄
    rw [← hh] at hu
    have hh' : lower ∪ upper = univ := eq_univ_of_forall fun u => le_total u.im 0
    have hj := hl.union hu
    rw [hh',hasDerivWithinAt_univ] at hj
    exact hj.differentiableAt
  · exact ((hb hz.le).hasDerivAt (continuous_im.continuousAt.eventually
      (le_mem_nhds hz))).differentiableAt

end YMMassGap.Bending.Glue
