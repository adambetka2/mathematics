module

public import Gromov.Physics.Prescribe.Deviation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Prescribe
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U} {t r s C D K ε δ A b : ℝ}
  {S : Y × U →L[ℝ] X} {x y : X}

def fits (t r s c : ℝ) (p : Y × U) : Prop := s*price t r p ≤ c*d t r

theorem fits_zero {c : ℝ} (hc : 0 < c) (hr : 0 < r) : fits t r s c (0 : Y × U) := by
  simpa [fits,price,profile] using (mul_pos hc (d_pos t hr)).le

structure Section (t r s K c ε : ℝ) (U : Submodule ℝ Out) (σ : Y × U → X) : Prop where
  zero : σ 0 = 0
  solves : ∀ p, fits t r s c p → Realizes t r s (σ p) p
  lower : ∀ p : Y × U, fits t r s c p → ∀ x, Realizes t r s x p → price t r p ≤ K*‖x‖
  stable : ∀ p q, fits t r s c p → fits t r s c q →
    price t r (p-q) ≤ K*‖σ p - σ q‖ ∧ ‖σ p - σ q‖ ≤ K*price t r (p-q)
  slice : ∀ (f : Y) (u v : U), fits t r s c (f,u) → fits t r s c (f,v) →
    ‖u-v‖ ≤ ‖curvature s (σ (f,u)) - curvature s (σ (f,v))‖ ∧
    ‖curvature s (σ (f,u)) - curvature s (σ (f,v)) - (u.val-v.val)‖ ≤ ε*‖u-v‖

namespace Patch
variable (h : Patch t r s K δ A b ε P S)
include h

theorem fits_bound {p : Y × U} (hp : fits t r s (b/(2*K)) p) :
    2*K*price t r p ≤ radius t r s b := by
  have hk := h.cost_pos
  unfold fits at hp
  rw [div_mul_eq_mul_div] at hp
  apply (le_div_iff₀' h.regular.scale).mpr
  exact le_trans (le_of_eq (by ring)) ((le_div_iff₀ (by positivity)).mp hp)

theorem origin : Realizes t r s (0:X) (0 : Y × U) := by
  apply h.identifies (by rw [norm_zero]; exact h.pos.le)
  rw [h.chart.origin,map_zero]

theorem lower_all {p : Y × U} (hp : fits t r s (b/(2*K)) p)
    (hx : Realizes t r s x p) : price t r p ≤ 2*K*‖x‖ := by
  by_cases hn : ‖x‖ ≤ radius t r s b
  · simpa only [sub_zero] using h.lower hn (by rw [norm_zero]; exact h.pos.le) hx h.origin
  have hk : 1 ≤ 2*K := by linarith only [h.cost]
  exact (le_mul_of_one_le_left (Freedom.nonneg t r p) hk).trans ((h.fits_bound hp).trans
    ((le_of_not_ge hn).trans (le_mul_of_one_le_left (norm_nonneg _) hk)))

theorem section_exists :
    ∃ σ : Y × U → X, Section t r s (2*K) (b/(2*K)) (2*ε) U σ := by
  classical
  let c := b/(2*K)
  have he (p : Y × U) : ∃ x, fits t r s c p →
      ‖x‖ ≤ radius t r s b ∧ change S (defect t r s P) x = S p := by
    by_cases hp : fits t r s c p
    · obtain ⟨x,hx,_⟩ := h.solve p (h.fits_bound hp)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose σ hσ using he
  have hu (p) (hp : fits t r s c p) : Realizes t r s (σ p) p :=
    h.identifies (hσ p hp).1 (hσ p hp).2
  refine ⟨σ,?_,hu,fun _ hp _ hx => h.lower_all hp hx,fun p q hp hq => ?_,
    fun f u v hp hq => ?_⟩
  · have hc : 0 < c := div_pos h.cut.pos (mul_pos (by norm_num) h.cost_pos)
    obtain ⟨hn,hz⟩ := hσ 0 (fits_zero hc h.positive)
    exact h.chart.inj hn (by rw [norm_zero]; exact h.pos.le) (by rw [hz,map_zero,h.chart.origin])
  · obtain ⟨hx,hx'⟩ := hσ p hp
    obtain ⟨hy,hy'⟩ := hσ q hq
    exact ⟨h.lower hx hy (hu p hp) (hu q hq),h.upper hx hy hx' hy'⟩
  · obtain ⟨hx,hx'⟩ := hσ _ hp
    obtain ⟨hy,hy'⟩ := hσ _ hq
    exact ⟨h.projection_lower (hu _ hp) (hu _ hq),h.slice hx hy hx' hy'⟩

end Patch

end Gromov.Physics.Prescribe
