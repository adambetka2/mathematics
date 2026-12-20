module

public import gromov.quantum.gtg.evolution.coercivity

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

open MeasureTheory
variable {J : Type*} [Fintype J]

def moment (φ : J → ℝ → ℝ) (f : ℝ → ℝ) (i : J) :=
  ∫ x in (0:ℝ)..1, φ i x * f x

def SpatialOverlap (φ : J → ℝ → ℝ) (L : ℝ) :=
  ∀ c : J → ℝ, (∫ x in (0:ℝ)..1, (∑ i, c i * φ i x)^2) ≤ L * power c

/-- Continuous-function version of the matched GTG estimate. No independence
or invertibility assumption on the spatial sensors. -/
theorem spatial_power {φ : J → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (cf : Continuous f) (cp : ∀ i, Continuous (φ i))
    (hl : 0 < L) (budget : SpatialOverlap φ L) :
    power (moment φ f) ≤ L * ∫ x in (0:ℝ)..1, f x^2 := by
  let c := moment φ f
  let P := fun x => ∑ i, c i * φ i x
  have cont : Continuous P := continuous_finsetSum _ fun i _ => continuous_const.mul (cp i)
  have he : (∫ x in (0:ℝ)..1, P x * f x) = power c := by
    simp only [P,sum_mul]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => c i * φ i x * f x) (fun i _ =>
      (((cp i).const_mul (c i)).mul cf).intervalIntegrable _ _)]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, intervalIntegral.integral_const_mul, c, moment, sq]
  have hi := (cont.mul cf).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have hj := (cont.pow 2).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have hf := (cf.pow 2).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have h : (∫ x in (0:ℝ)..1, 2*L*(P x*f x) - P x^2) ≤
      ∫ x in (0:ℝ)..1, L^2 * f x^2 :=
    intervalIntegral.integral_mono_on zero_le_one ((hi.const_mul _).sub hj)
      (hf.const_mul _) (fun x _ => by nlinarith only [sq_nonneg (P x-L*f x)])
  erw [intervalIntegral.integral_sub (hi.const_mul (2*L)) hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, he] at h
  have hb : (∫ x in (0:ℝ)..1, (P ^ 2) x) ≤ L * power c := budget c
  change power c ≤ _
  apply le_of_mul_le_mul_left _ hl
  linarith only [h,hb]

theorem sensed_decay {u v w z : Field} {ν β ρ κ k L r s : ℝ}
    (h : Jet u v w z) (hn : 0 ≤ ν) (hk : 0 ≤ κ) (hrs : r ≤ s)
    (eq : ∀ t ∈ Icc r s, ∀ x, v t x = ν*z t x - β*u t x*w t x + ρ*u t x - κ*u t x^3)
    {φ : J → ℝ → ℝ} (cp : ∀ i, Continuous (φ i)) (hl : 0 < L)
    (budget : SpatialOverlap φ L)
    (cover : ∀ t ∈ Icc r s, L*(k*mass u t) ≤ power (moment φ (w t))) :
    mass u s ≤ exp ((2*ρ-2*ν*k)*(s-r)) * mass u r := by
  have grad (t : ℝ) (ht : t ∈ Icc r s) : k*mass u t ≤ mass w t :=
    le_of_mul_le_mul_left ((cover t ht).trans (spatial_power (h.cw.slice t) cp hl budget)) hl
  exact gradient_decay h hn hk hrs eq grad

end Gromov.Quantum.GTG.Evolution
