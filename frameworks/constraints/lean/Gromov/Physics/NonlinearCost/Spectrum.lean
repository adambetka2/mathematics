module

public import Gromov.Physics.NonlinearCost.Compare
public import Gromov.Physics.Exponents

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking WeakConstraint

def Rate (f : Y) (a : ℝ) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x : X, Solves t r (Real.sqrt r) x (r^8 • f) ∧ r^a * ‖x‖ ≤ D * r^8

variable {f : Y} {t r a : ℝ}

theorem divide (hr : 0 < r) (ht : |t| ≤ 1) (he : Probes f r) (x : X)
    (hx : Solves t r (Real.sqrt r) x (r^8 • f)) :
    ∃ z, L t r z = f ∧ r^8 * ‖z‖ ≤ 2*‖x‖ := by
  obtain ⟨y,hy,hb⟩ := (he _ ht).1.down x hx
  have hp := pow_pos hr 8
  refine ⟨(r^8)⁻¹ • y,by rw [map_smul,hy,inv_smul_smul₀ hp.ne'],?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_inv_cancel_left₀ hp.ne']
  exact hb

theorem rate_iff (f : Y) (a : ℝ) : Rate f a ↔ Exponents.Rate f a := by
  obtain ⟨η,hη,_,he⟩ := probes f
  constructor
  · rintro ⟨D,δ,hD,hδ,h⟩
    refine ⟨2*D,min η δ,by positivity,by positivity,fun t r ht hr hr' => ?_⟩
    obtain ⟨x,hx,hb⟩ := h t r ht hr (hr'.trans (min_le_right _ _))
    obtain ⟨z,hz,hz'⟩ := divide hr ht (he r hr (hr'.trans (min_le_left _ _))) x hx
    refine ⟨z,hz,?_⟩
    apply le_of_mul_le_mul_left _ (pow_pos hr 8)
    linarith only [mul_le_mul_of_nonneg_left hz' (Real.rpow_nonneg hr.le a),hb]
  · rintro ⟨D,δ,hD,hδ,h⟩
    refine ⟨2*D,min η δ,by positivity,by positivity,fun t r ht hr hr' => ?_⟩
    obtain ⟨x,hx,hb⟩ := h t r ht hr (hr'.trans (min_le_right _ _))
    obtain ⟨y,hy,hy'⟩ := (he _ hr (hr'.trans (min_le_left _ _)) _ ht).1.up (r^8 • x)
      (by rw [map_smul,hx])
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr 8)] at hy'
    exact ⟨y,hy,by linarith only [mul_le_mul_of_nonneg_left hy' (Real.rpow_nonneg hr.le a),
      mul_le_mul_of_nonneg_right hb (pow_pos hr 8).le]⟩

theorem exact_powers (hf : f ≠ 0) :
    ∃ d : ℕ, d ≤ 8 ∧ d ≠ 7 ∧ (∀ a : ℝ, Rate f a ↔ (d:ℝ)/2 ≤ a) ∧
      ∃ j : Fin 3, ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ x : X, Solves (Exponents.path j (Real.sqrt r)) r (Real.sqrt r) x (r^8 • f) →
          c*r^8 ≤ r^((d:ℝ)/2) * ‖x‖ := by
  obtain ⟨d,hd,hn,h,j,c,δ,hc,hδ,hb⟩ := Exponents.exact_powers hf
  obtain ⟨η,hη,hη',he⟩ := probes f
  refine ⟨d,hd,hn,fun a => (rate_iff _ _).trans (h a),j,c/2,min η δ,by positivity,
    by positivity,fun r hr hr' x hx => ?_⟩
  have h₀ := hr'.trans (min_le_left _ _)
  have hs : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr (h₀.trans (hη'.trans (by norm_num)))
  obtain ⟨z,hz,hz'⟩ := divide hr (Exponents.path_bound j (Real.sqrt_pos.mpr hr) hs)
    (he _ hr h₀) x hx
  linarith only [mul_le_mul_of_nonneg_left hz' (Real.rpow_nonneg hr.le ((d:ℝ)/2)),
    mul_le_mul_of_nonneg_right (hb r hr (hr'.trans (min_le_right _ _)) z hz) (pow_pos hr 8).le]

theorem codimension (ha : 0 ≤ a) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ Rate f a) ∧
      Module.finrank ℝ (Y ⧸ S) = (![26,24,16,15,10,8,2,2,0] : Fin 9 → ℕ) (Exponents.index a) := by
  simp_rw [rate_iff]
  exact Exponents.codimension ha

theorem realized (d : ℕ) (hd : d ≤ 8) (hn : d ≠ 7) :
    ∃ φ, Exponents.compactLoad φ ≠ 0 ∧
      ∀ a : ℝ, Rate (Exponents.compactLoad φ) a ↔ (d:ℝ)/2 ≤ a := by
  simp_rw [rate_iff]
  exact Exponents.realized d hd hn

end Gromov.Physics.NonlinearCost
