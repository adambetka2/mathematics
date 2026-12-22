module

public import Gromov.Physics.Projected.Bridge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Bridge

open Gromov.Physics.Einstein.SharpCost
open Transfer MomentTable Measurements Module

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L : ℝ → ℝ → X →L[ℝ] Y} {E : ℝ → ℝ → Y →L[ℝ] State}
  {μ : Y →ₗ[ℝ] Source} {ε C : ℝ}

variable [CompleteSpace Y]

theorem HasTests.ranks (h : HasTests L E ε C) (hc : 1 ≤ C) (he : 0 < ε)
    (hm : Matches E μ ε) (hu : Function.Surjective μ) (d : Fin 9) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ Cost L f d.val) ∧
      finrank ℝ (Y ⧸ S) = Profile.ranks d := by
  have ht : Function.Surjective (measure.comp μ) := measure_onto.comp hu
  obtain ⟨S,hS,hc'⟩ := measured_codim (measure.comp μ) ht (fun i => d.val < level i)
  refine ⟨S, fun f => ?_, hc'.trans (Profile.count d)⟩
  rw [h.cost_iff hc he hm f d.val (by omega),Profile.classified (μ f) d.val (by omega)]
  exact hS f

theorem HasTests.two_momenta (h : HasTests L E ε C) (hc : 1 ≤ C) (he : 0 < ε)
    (hm : Matches E μ ε) (f : Y) :
    Cost L f 6 ↔ μ f 2 0 = 0 ∧ μ f 3 0 = 0 :=
  (h.cost_iff hc he hm f 6 (by decide)).trans (Observable.two_momenta (μ f))

theorem HasTests.flat (h : HasTests L E ε C) (hc : 1 ≤ C) (he : 0 < ε)
    (hm : Matches E μ ε) (f : Y) :
    Cost L f 4 ↔ Observable.Flat (μ f) :=
  (h.cost_iff hc he hm f 4 (by decide)).trans (Observable.ten_moments (μ f))

theorem HasTests.fixed (h : HasTests L E ε C) (hc : 1 ≤ C) (he : 0 < ε)
    (hm : Matches E μ ε) (f : Y) (hf : Observable.Eight (μ f))
    (t : ℝ) (ht : |t| ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s ≤ δ → ∃ x, L t (s^2) x = f ∧ s^4 * ‖x‖ ≤ D := by
  obtain ⟨η,hη,hηε,hη1,H⟩ := h.solvers hc he
  choose D hD δ hδ hbound using Dipole.fixed_background (μ f) hf t ht
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  have hdi := hD i
  have hdj := hδ j
  have hc' : 0 < C := by linarith
  refine ⟨14*C^3*(‖f‖+D i),by positivity,min (δ j) η,by positivity,?_⟩
  intro s hs hs'
  have hu := hs'.trans (min_le_right _ _)
  obtain ⟨R,hR⟩ := H s hs hu t ht
  have hq : s^4 * ‖measureAt E s t f‖ ≤ D i := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hs 4)).mp
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D i / s^4)).mpr fun l => ?_
    rw [Real.norm_eq_abs, le_div_iff₀ (pow_pos hs 4), mul_comm]
    have hδl := (hs'.trans (min_le_left _ _)).trans (hj l (Finset.mem_univ _))
    exact ((hm.bound_iff hs (hu.trans hηε) ht f l 4 (by decide) _).mp
      (hbound l s hs hδl)).trans (hi l (Finset.mem_univ _))
  refine ⟨R f,hR.right f,?_⟩
  have h1 := mul_le_of_le_one_left (norm_nonneg f) (pow_le_one₀ hs.le (hu.trans hη1) (n := 4))
  calc
    _ ≤ s^4 * (14*C^3*(‖f‖+‖measureAt E s t f‖)) :=
      mul_le_mul_of_nonneg_left (hR.upper f) (by positivity)
    _ = 14*C^3*(s^4*‖f‖+s^4*‖measureAt E s t f‖) := by ring
    _ ≤ _ := by gcongr

theorem HasTests.dipole (h : HasTests L E ε C) (hc : 1 ≤ C) (he : 0 < ε)
    (hm : Matches E μ ε) (f : Y) (hf : Observable.Eight (μ f)) (hy : μ f 0 2 = -1) :
    (∀ t : ℝ, |t| ≤ 1 → ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s ≤ δ → ∃ x, L t (s^2) x = f ∧ s^4 * ‖x‖ ≤ D) ∧
    Cost L f 5 ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → ∀ x, L s (s^2) x = f →
      1/12 ≤ 2*C * (s^5 * ‖x‖)) := by
  refine ⟨h.fixed hc he hm f hf,(h.cost_iff hc he hm f 5 (by decide)).mpr
    ((Observable.half_power _).mpr hf),?_⟩
  obtain ⟨η,hη,hηε,hη1,H⟩ := h.solvers hc he
  obtain ⟨δ,hδ,hh⟩ := Dipole.dipole_lower _ hf hy
  refine ⟨min δ η,by positivity,?_⟩
  intro s hs hs' x hx
  have hu := hs'.trans (min_le_right _ _)
  have ht : |s| ≤ 1 := by rw [abs_of_pos hs]; exact hu.trans hη1
  obtain ⟨R,hR⟩ := H s hs hu s ht
  have hl := hR.lower x
  rw [hx] at hl
  have hi : |measureAt E s s f 8| ≤ 2*C*‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left (norm_nonneg f)).trans hl)
  have h0 := hh s hs (hs'.trans (min_le_left _ _))
  rw [hm.at hs (hu.trans hηε) ht, show power 8 = 2 by decide,
    mul_div_cancel_left₀ _ (by positivity : s^8*(|s|^2+s^2) ≠ 0)] at h0
  linarith only [h0,mul_le_mul_of_nonneg_left hi (pow_pos hs 5).le]

end Gromov.Physics.Projected.Bridge
