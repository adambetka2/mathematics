module

public import Gromov.Physics.Fixed.Sharp
public import Gromov.Physics.Exponents.Classify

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

def Rate (f : Y) (t a : ℝ) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ r : ℝ, 0 < r → r ≤ δ → ∃ x : X, L t r x = f ∧ r^a * ‖x‖ ≤ D

variable {t a b : ℝ} {d : ℕ} {f : Y}

theorem Rate.mono (h : Rate f t a) (hab : a ≤ b) : Rate f t b := by
  obtain ⟨D,δ,hd,hδ,H⟩ := h
  refine ⟨D,min 1 δ,hd,by positivity,fun r hr hr' => ?_⟩
  obtain ⟨x,hx,he⟩ := H r hr (hr'.trans (min_le_right _ _))
  exact ⟨x,hx,(mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hr (hr'.trans (min_le_left _ _)) hab) (norm_nonneg _)).trans he⟩

theorem rate_half (f : Y) (t : ℝ) (d : ℕ) : Rate f t (d/2) ↔ CostAt f t d := by
  unfold Rate CostAt
  constructor <;> rintro ⟨D,δ,hd,hδ,h⟩ <;> refine ⟨D,δ,hd,hδ,fun r hr hr' => ?_⟩ <;>
    simpa only [Exponents.half d hr] using h r hr hr'

theorem necessary (h : Lower f t d) (ha : Rate f t a) : (d:ℝ)/2 ≤ a := by
  by_contra! hbad
  obtain ⟨c,δ,hc,hδ,H⟩ := h
  obtain ⟨D,η,hd,hη,G⟩ := ha
  have he : 0 < (d:ℝ)/2 - a := sub_pos.mpr hbad
  have hn : ∀ᶠ r in 𝓝 (0:ℝ), r^((d:ℝ)/2-a)*D < c :=
    ((Real.continuous_rpow_const he.le).mul (continuous_const (y := D))).continuousAt.eventually
      (gt_mem_nhds (by simpa [Real.zero_rpow he.ne'] using hc))
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp hn
  let r := min (ε/2) (min (δ^2) η)
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : r ≤ ε/2 := min_le_left _ _
  have hr₃ : r ≤ δ^2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄ : r ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x,hx,hu⟩ := G _ hr hr₄
  have hl := H _ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_iff.mpr ⟨hδ.le,hr₃⟩)
    x (by rwa [Real.sq_sqrt hr.le])
  rw [← Exponents.half d hr] at hl
  have ht := hsmall (y := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; linarith)
  apply (not_le_of_gt ht)
  calc
    _ ≤ _ := hl
    _ = r^((d:ℝ)/2-a) * (r^a*‖x‖) := by rw [← mul_assoc, ← Real.rpow_add hr,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hr _).le

theorem rate_index (f : Y) (ht : |t| ≤ 1) (ha : 0 ≤ a) :
    Rate f t a ↔ CostAt f t (Exponents.index a).val := by
  constructor
  · intro h
    by_cases h₁ : 8 ≤ ⌊2*a⌋₊
    · have he : (Exponents.index a).val = 8 := min_eq_left h₁
      rw [he]
      obtain ⟨D,δ,hd,hδ,H⟩ := Exponents.top f
      exact ⟨D,δ,hd,hδ,fun r => H t r ht⟩
    by_contra hn
    have hh := necessary (lower f ht _ hn) h
    have he : (Exponents.index a).val = ⌊2*a⌋₊ := min_eq_right (le_of_not_ge h₁)
    rw [he,Nat.cast_add,Nat.cast_one] at hh
    linarith [Nat.lt_floor_add_one (2*a)]
  · intro h
    apply ((rate_half _ _ _).mpr h).mono
    have he : ((Exponents.index a).val:ℝ) ≤ (⌊2*a⌋₊:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    linarith [Nat.floor_le (show 0 ≤ 2*a by positivity)]

end Gromov.Physics.Fixed
