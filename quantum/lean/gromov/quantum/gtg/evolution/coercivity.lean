module

public import gromov.quantum.gtg.evolution.pde

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

open MeasureTheory Filter
variable {u v w z : Field} {ν β ρ κ : ℝ}

/-- Spatial coverage from a single pinned zero. The constant is not sharp. -/
theorem pinned (h : Jet u v w z) {t : ℝ} (pin : u t 0 = 0) :
    mass u t ≤ mass w t := by
  have cw := h.cw.slice t
  have point (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : u t x ^ 2 ≤ mass w t := by
    have iw := cw.intervalIntegrable (0:ℝ) x (μ := volume)
    have iw2 := (cw.pow 2).intervalIntegrable (0:ℝ) x (μ := volume)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h.space t y) iw
    rw [pin,sub_zero] at e
    have a : (∫ y in (0:ℝ)..x, 2*u t x*w t y - u t x^2) ≤ ∫ y in (0:ℝ)..x, w t y^2 :=
      intervalIntegral.integral_mono_on hx.1
        ((iw.const_mul _).sub intervalIntegrable_const) iw2
        (fun y _ => by nlinarith only [sq_nonneg (w t y-u t x)])
    rw [intervalIntegral.integral_sub (iw.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, e, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at a
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (le_refl 0) hx.1 hx.2
      (Eventually.of_forall fun y => sq_nonneg (w t y))
      ((cw.pow 2).intervalIntegrable _ _))
    nlinarith only [a,mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (u t x))]
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (((h.cu.slice t).pow 2).intervalIntegrable (0:ℝ) 1 (μ := volume))
    (intervalIntegrable_const (c := mass w t)) point
  simpa [intervalIntegral.integral_const, mass, total] using hh

theorem gradient_decay (h : Jet u v w z) (hn : 0 ≤ ν) (hk : 0 ≤ κ)
    {r s k : ℝ} (hrs : r ≤ s)
    (eq : ∀ t ∈ Icc r s, ∀ x, v t x = ν*z t x - β*u t x*w t x + ρ*u t x - κ*u t x^3)
    (grad : ∀ t ∈ Icc r s, k*mass u t ≤ mass w t) :
    mass u s ≤ exp ((2*ρ-2*ν*k)*(s-r)) * mass u r := by
  have loss (t : ℝ) (ht : t ∈ Icc r s) : 2*ν*k*mass u t ≤ diss ν κ u w t := by
    rw [mul_assoc (2*ν)]
    refine le_trans (mul_le_mul_of_nonneg_left (grad t ht) (by positivity : 0 ≤ 2*ν)) ?_
    unfold mass diss total
    rw [← intervalIntegral.integral_const_mul]
    have iw := ((h.cw.slice t).pow 2).intervalIntegrable (0:ℝ) 1 (μ := volume)
    have iu := ((h.cu.slice t).pow 4).intervalIntegrable (0:ℝ) 1 (μ := volume)
    exact intervalIntegral.integral_mono_on zero_le_one (iw.const_mul _)
      ((iw.const_mul _).add (iu.const_mul _)) fun x _ => le_add_of_nonneg_right (by positivity)
  obtain ⟨l,hpos,step⟩ := Flow.window hrs (fun t ht => parabolic h (eq t ht)) loss
  exact (le_add_of_nonneg_right hpos).trans_eq step
/-- Diffusion dominates linear reaction for ν > ρ, independently of transport. -/
theorem pinned_decay (h : Jet u v w z) (hn : 0 ≤ ν) (hk : 0 ≤ κ)
    {r s : ℝ} (hrs : r ≤ s) (pin : ∀ t ∈ Icc r s, u t 0 = 0)
    (eq : ∀ t ∈ Icc r s, ∀ x, v t x = ν*z t x - β*u t x*w t x + ρ*u t x - κ*u t x^3) :
    mass u s ≤ exp ((2*ρ-2*ν)*(s-r)) * mass u r := by
  simpa only [mul_one] using gradient_decay h hn hk hrs eq (k := 1)
    (fun t ht => by rw [one_mul]; exact pinned h (pin t ht))

end Gromov.Quantum.GTG.Evolution
