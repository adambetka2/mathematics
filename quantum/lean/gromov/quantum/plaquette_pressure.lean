module

public import gromov.quantum.plaquettes
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Selecting couplings from a pressure with logarithmic growth
quantum/notes/plaquettes.md §3. The second derivative below means the
a.e. density obtained by differentiating the monotone right derivative.
No absolute continuity or finite-volume derivative convergence is assumed.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology
namespace Gromov.Quantum.PlaquettePressure

def right (p : ℝ → ℝ) (x : ℝ) := derivWithin p (Ioi x) x
def chordConstant (C : ℝ) := 9 * Real.log 2 + 4*C

variable {p : ℝ → ℝ} {C R S : ℝ}

/-- The two O(1) errors in the logarithmic estimate cost 4C after
division by the chord length R/2. -/
theorem chord (hr : 2 ≤ R)
    (logarithmic : ∀ x : ℝ, 1 ≤ x → |p x + (9/2)*Real.log x| ≤ C) :
    p (R/2) - p R ≤ chordConstant C / 2 := by
  have a := (abs_le.mp (logarithmic (R/2) (by linarith))).2
  have b := (abs_le.mp (logarithmic R (by linarith))).1
  rw [Real.log_div (by linarith : R ≠ 0) (by norm_num)] at a
  unfold chordConstant
  linarith

theorem right_lower (hc : ConvexOn ℝ (Ioi 0) p) (hr : 2 ≤ R)
    (logarithmic : ∀ x : ℝ, 1 ≤ x → |p x + (9/2)*Real.log x| ≤ C) :
    -(chordConstant C/R) ≤ right p R := by
  have r : 0 < R := by linarith
  have ir : R ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq]
  have h := (hc.slope_le_leftDeriv_of_mem_interior
    (show R/2 ∈ Ioi (0:ℝ) from half_pos r) ir (by linarith)).trans
    (hc.leftDeriv_le_rightDeriv_of_mem_interior ir)
  apply le_trans _ h
  rw [slope_def_field, ← neg_div, div_le_div_iff₀ r (by linarith : 0 < R-R/2)]
  linarith only [mul_le_mul_of_nonneg_right (chord hr logarithmic) r.le]

theorem right_upper (hc : ConvexOn ℝ (Ioi 0) p) (hd : AntitoneOn p (Ioi 0))
    (hs : 0 < S) : right p S ≤ 0 := by
  have is : S ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq]
  have t : S+1 ∈ Ioi (0:ℝ) := show 0 < S+1 by linarith
  apply (hc.rightDeriv_le_slope_of_mem_interior is t (by linarith)).trans
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd hs t (by linarith))) (by linarith)

theorem monotone (hc : ConvexOn ℝ (Ioi 0) p) : MonotoneOn (right p) (Ioi 0) := by
  unfold right
  simpa only [isOpen_Ioi.interior_eq] using hc.monotoneOn_rightDeriv

theorem density_nonnegative (hc : ConvexOn ℝ (Ioi 0) p) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (right p) x := by
  rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
  exact (monotone hc).derivWithin_nonneg

theorem budget (hc : ConvexOn ℝ (Ioi 0) p) (hd : AntitoneOn p (Ioi 0))
    (hr : 2 ≤ R) (hrs : R ≤ S)
    (logarithmic : ∀ x : ℝ, 1 ≤ x → |p x + (9/2)*Real.log x| ≤ C) :
    IntegrableOn (deriv (right p)) (Icc R S) ∧
    (∫ x in Icc R S, deriv (right p) x) ≤ chordConstant C/R := by
  have r : 0 < R := by linarith
  have m : MonotoneOn (right p) (uIcc R S) := by
    rw [uIcc_of_le hrs]
    exact (monotone hc).mono (fun x hx => r.trans_le hx.1)
  have h := m.intervalIntegral_deriv_mem_uIcc
  have h0 := sub_nonneg.mpr (m (by simp) (by simp) hrs)
  rw [uIcc_of_le h0, intervalIntegral.integral_of_le hrs,
    ← integral_Icc_eq_integral_Ioc] at h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mp m.intervalIntegrable_deriv, ?_⟩
  apply h.2.trans
  linarith only [right_upper hc hd (r.trans_le hrs), right_lower hc hr logarithmic]

/-- Uniform selection from the pressure asymptotic. Good may quantify
over every local limit, support and coefficient choice at once. -/
theorem selection (hc : ConvexOn ℝ (Ioi 0) p) (hd : AntitoneOn p (Ioi 0))
    (hr : 2 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (logarithmic : ∀ x : ℝ, 1 ≤ x → |p x + (9/2)*Real.log x| ≤ C)
    (Good : ℝ → Prop)
    (valid : ∀ᵐ β ∂volume.restrict (Icc R ((1+δ)*R)), Good β) :
    ∃ S : Set ℝ, S ⊆ Icc R ((1+δ)*R) ∧ δ*R/2 ≤ volume.real S ∧
      ∀ β ∈ S, Good β ∧ deriv (right p) β ≤ 2*chordConstant C/(δ*R^2) := by
  have r : 0 < R := by linarith
  have c := (abs_nonneg _).trans (logarithmic 1 le_rfl)
  have hc' : 0 < chordConstant C := by
    unfold chordConstant
    linarith only [c, Real.log_pos (by norm_num : (1:ℝ) < 2)]
  obtain ⟨hi,hb⟩ := budget hc hd hr (by nlinarith : R ≤ (1+δ)*R) logarithmic
  apply Plaquettes.select_couplings r hδ hc' (deriv (right p)) Good _ hi hb valid
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact density_nonnegative hc (r.trans_le hx.1)


open Plaquettes Susceptibility
open scoped RealInnerProductSpace

/-- Equations (1) and (2) with the pressure budget discharged. The lattice
inputs are the logarithmic pressure estimate, convexity and monotonicity,
the lower bound for the spatial variance, and the a.e. covariance bound. -/
theorem correction (hc : ConvexOn ℝ (Ioi 0) p) (hd : AntitoneOn p (Ioi 0))
    (hr : 2 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1)
    (logarithmic : ∀ x : ℝ, 1 ≤ x → |p x + (9/2)*Real.log x| ≤ C)
    {I : ℝ → Type*} (V : ℝ → Type*) [∀ β, NormedAddCommGroup (V β)]
    [∀ β, InnerProductSpace ℝ (V β)]
    (U : ∀ β, V β →L[ℝ] V β) (vac : ∀ β, V β) (block : ∀ β, Transfer.Block (U β) (vac β))
    (v : ∀ β, I β → V β) (mass : ∀ β, I β → ℝ) (hm : ∀ β i, 0 ≤ mass β i)
    (variance : ∀ β ∈ Set.Icc R ((1+δ)*R), ∀ i,
      2*mass β i ≤ ((6*β+4)*(594*β+386))*‖v β i‖^2)
    (cov : ∀ᵐ β ∂volume.restrict (Set.Icc R ((1+δ)*R)), ∀ i N,
      window (fun k => ⟪v β i,(U β)^[k] (v β i)⟫) N ≤ (N:ℝ)*(deriv (right p) β*mass β i)) :
    ∃ S : Set ℝ, S ⊆ Set.Icc R ((1+δ)*R) ∧ δ*R/2 ≤ volume.real S ∧
      ∀ β ∈ S, ∀ i, Integrated (U β) (v β i) (19334*chordConstant C/δ) ∧
        ∀ b : ℕ, ‖(U β)^[b] (v β i)‖^2 ≤
          (19334*chordConstant C/δ)*‖v β i‖^2/(2*b+1) := by

  have r : 0 < R := by linarith
  have c := (abs_nonneg _).trans (logarithmic 1 le_rfl)
  have hc' : 0 < chordConstant C := by
    unfold chordConstant
    linarith only [c, Real.log_pos (by norm_num : (1:ℝ) < 2)]
  obtain ⟨hi,hb⟩ := budget hc hd hr (by nlinarith : R ≤ (1+δ)*R) logarithmic
  apply uniform_correction hr hδ hw hc' (deriv (right p)) _ hi hb V U vac block v mass hm variance cov
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact density_nonnegative hc (r.trans_le hx.1)

end Gromov.Quantum.PlaquettePressure
