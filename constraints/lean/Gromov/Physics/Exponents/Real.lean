module

public import Gromov.Physics.Exponents.Sharp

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

def Rate (f : Y) (a : ℝ) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x : X, L t r x = f ∧ r^a * ‖x‖ ≤ D

variable {f : Y} {a b : ℝ} {d : ℕ} {j : Fin 3}

lemma half (d : ℕ) {r : ℝ} (hr : 0 < r) : r^((d:ℝ)/2) = Real.sqrt r ^ d := by
  rw [show (d:ℝ)/2 = (1/2)*d by ring,Real.rpow_mul_natCast hr.le,Real.sqrt_eq_rpow]

theorem rate_half (f : Y) (d : ℕ) : Rate f (d/2) ↔ Order f d := by
  unfold Rate Order
  constructor <;> rintro ⟨D,δ,hd,hδ,h⟩ <;> refine ⟨D,δ,hd,hδ,fun t r ht hr hr' => ?_⟩ <;>
    simpa only [half d hr] using h t r ht hr hr'

theorem Rate.mono (h : Rate f a) (hab : a ≤ b) : Rate f b := by
  obtain ⟨D,δ,hd,hδ,H⟩ := h
  refine ⟨D,min 1 δ,hd,by positivity,fun t r ht hr hr' => ?_⟩
  obtain ⟨x,hx,he⟩ := H t r ht hr (hr'.trans (min_le_right _ _))
  exact ⟨x,hx,(mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hr (hr'.trans (min_le_left _ _)) hab) (norm_nonneg _)).trans he⟩

theorem lower_rate (h : Lower f d j) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ x : X, L (path j (Real.sqrt r)) r x = f → c ≤ r^((d:ℝ)/2) * ‖x‖ := by
  obtain ⟨c,η,hc,hη,H⟩ := h
  refine ⟨c,η^2,hc,by positivity,fun r hr hr' x hx => ?_⟩
  rw [half d hr]
  exact H _ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_iff.mpr ⟨hη.le,hr'⟩)
    x (by rwa [Real.sq_sqrt hr.le])

theorem necessary (h : Lower f d j) (ha : Rate f a) : (d:ℝ)/2 ≤ a := by
  by_contra! hbad
  obtain ⟨c,δ,hc,hδ,H⟩ := lower_rate h
  obtain ⟨D,η,hd,hη,G⟩ := ha
  have he : 0 < (d:ℝ)/2 - a := sub_pos.mpr hbad
  have hn : ∀ᶠ r in 𝓝 (0:ℝ), r^((d:ℝ)/2-a)*D < c :=
    ((Real.continuous_rpow_const he.le).mul (continuous_const (y := D))).continuousAt.eventually
      (gt_mem_nhds (by simpa [Real.zero_rpow he.ne'] using hc))
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp hn
  let r := min (min 1 (ε/2)) (min δ η)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ ε/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₃ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄ : r ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hs : Real.sqrt r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa⟩
  obtain ⟨x,hx,hu⟩ := G _ _ (path_bound j (Real.sqrt_pos.mpr hr) hs) hr hr₄
  have hl := H r hr hr₃ x hx
  have ht := hsmall (y := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; linarith)
  apply (not_le_of_gt ht)
  calc
    _ ≤ _ := hl
    _ = r^((d:ℝ)/2-a) * (r^a*‖x‖) := by rw [← mul_assoc, ← Real.rpow_add hr,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hr _).le

theorem exact_powers (hf : f ≠ 0) :
    ∃ d : ℕ, d ≤ 8 ∧ d ≠ 7 ∧ (∀ a : ℝ, Rate f a ↔ (d:ℝ)/2 ≤ a) ∧
      ∃ j : Fin 3, ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ x : X, L (path j (Real.sqrt r)) r x = f → c ≤ r^((d:ℝ)/2) * ‖x‖ := by
  obtain ⟨d,h₁,h₂,hu,j,hl⟩ := sharp hf
  exact ⟨d,h₁,h₂,fun _ => ⟨necessary hl, fun h => ((rate_half f d).mpr hu).mono h⟩,
    j,lower_rate hl⟩

end Gromov.Physics.Exponents
