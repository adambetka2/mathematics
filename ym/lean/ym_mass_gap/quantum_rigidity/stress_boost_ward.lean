module

public import ym_mass_gap.quantum_rigidity.stress_boost
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
A sufficient form of transverse boost covariance for stress-boost-bound.md
(4)–(6). The spectral measure includes the spatial difference and the
unboosted exponential. The mixed component has density v in this model.
The remaining integrated tensor terms have a double zero at rapidity zero.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Filter
open scoped Topology
namespace YMMassGap.StressBoostWard
open StressBoost

theorem parallel {x y z E u v w : ℝ} (cons : x*u + y*v + z*w = E)
    (xy : x*v = y*u) (zy : z*v = y*w) :
    y*v = part x y z * E := by
  by_cases h : x^2+y^2+z^2 = 0
  · have a : y = 0 := by nlinarith [sq_nonneg x,sq_nonneg z]
    simp [part,a]
  unfold part
  rw [div_mul_eq_mul_div, eq_div_iff h]
  rw [← cons]
  linear_combination x*y*xy + z*y*zy

def integrand (t E y v s : ℝ) :=
  (sinh s*E + cosh s*y) * exp (-t*(cosh s*E + sinh s*y - E)) *
    (cosh s^4 + 4*cosh s^3*sinh s*v)

theorem derivative (t E y v : ℝ) :
    HasDerivAt (integrand t E y v) (E - t*y^2 + 4*(y*v)) 0 := by
  have a := Real.hasDerivAt_sinh (0:ℝ)
  have b := Real.hasDerivAt_cosh (0:ℝ)
  have c := ((a.mul_const E).add (b.mul_const y)).mul
    (((((b.mul_const E).add (a.mul_const y)).sub_const E).const_mul (-t)).exp)
  have d := (b.pow 4).add ((((b.pow 3).const_mul 4).mul a).mul_const v)
  convert c.mul d using 1
  · funext s
    simp [integrand]
  simp
  ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def wave (t : ℝ) (E y v : X → ℝ) (s : ℝ) (q : X) :=
  integrand t (E q) (y q) (v q) s

theorem differentiated (t : ℝ) (E y v : X → ℝ)
    (ie : Integrable E μ) (iy : Integrable (fun q => y q ^ 2) μ)
    (iv : Integrable (fun q => y q*v q) μ)
    {S : Set ℝ} (hs : S ∈ 𝓝 (0:ℝ))
    (meas : ∀ᶠ s in 𝓝 (0:ℝ), AEStronglyMeasurable (wave t E y v s) μ)
    (i0 : Integrable (wave t E y v 0) μ)
    {B : X → ℝ} (bound : Integrable B μ)
    (lip : ∀ᵐ q ∂μ, LipschitzOnWith (Real.nnabs (B q)) (fun s => wave t E y v s q) S)
    {R : ℝ → ℝ} (rem : DifferentiableAt ℝ R 0)
    (cov : ∀ᶠ s in 𝓝 (0:ℝ), (∫ q, wave t E y v s q ∂μ) + sinh s ^ 2 * R s =
      ∫ q, wave t E y v 0 q ∂μ) :
    t * (∫ q, y q ^ 2 ∂μ) = (∫ q, E q ∂μ) + 4*(∫ q, y q*v q ∂μ) := by
  let D := fun q => E q - t*y q^2 + 4*(y q*v q)
  have d : Integrable D μ := (ie.sub (iy.const_mul t)).add (iv.const_mul 4)
  have a := (hasDerivAt_integral_of_dominated_loc_of_lip (F := wave t E y v)
    (F' := D) hs meas i0 d.aestronglyMeasurable lip bound
    (Eventually.of_forall fun q => derivative t (E q) (y q) (v q))).2
  have r : HasDerivAt (fun s => sinh s ^ 2 * R s) 0 0 := by
    convert ((Real.hasDerivAt_sinh (0:ℝ)).pow 2).mul rem.hasDerivAt using 1
    simp
  have e := (a.add r).unique ((hasDerivAt_const (0:ℝ) (∫ q, wave t E y v 0 q ∂μ)).congr_of_eventuallyEq cov)
  unfold D at e
  erw [integral_add (ie.sub (iy.const_mul t)) (iv.const_mul 4), Pi.sub_def,
    integral_sub ie (iy.const_mul t), integral_const_mul, integral_const_mul] at e
  linarith

theorem exchange (x y z E : X → ℝ) (R : X → X) (pres : MeasurePreserving R μ μ)
    (hx : ∀ q, x (R q) = x q) (hy : ∀ q, y (R q) = z q)
    (hz : ∀ q, z (R q) = -y q) (he : ∀ q, E (R q) = E q)
    (iy : Integrable (fun q => part (x q) (y q) (z q) * E q) μ) :
    (∫ q, part (x q) (y q) (z q) * E q ∂μ) =
      ∫ q, part (x q) (z q) (y q) * E q ∂μ := by
  have a := integral_map pres.measurable.aemeasurable
    (f := fun q => part (x q) (y q) (z q)*E q)
    (by rw [pres.map_eq]; exact iy.aestronglyMeasurable)
  simpa only [pres.map_eq,part,hx,hy,hz,he,neg_sq] using a

theorem phase_data [IsFiniteMeasure μ] (t h : ℝ) (x y z E u v w : X → ℝ)
    (he : ∀ q, 0 ≤ E q) (my : Measurable y)
    (ie : Integrable E μ) (iexp : Integrable (fun q => exp (E q)) μ)
    (i2 : Integrable (fun q => y q ^ 2) μ)
    (iy : Integrable (fun q => part (x q) (y q) (z q) * E q) μ)
    (iz : Integrable (fun q => part (x q) (z q) (y q) * E q) μ)
    (rot : X → X) (pres : MeasurePreserving rot μ μ)
    (hx : ∀ q, x (rot q) = x q) (hy : ∀ q, y (rot q) = z q)
    (hz : ∀ q, z (rot q) = -y q) (hen : ∀ q, E (rot q) = E q)
    (cons : ∀ᵐ q ∂μ, x q*u q + y q*v q + z q*w q = E q)
    (xy : ∀ᵐ q ∂μ, x q*v q = y q*u q) (zy : ∀ᵐ q ∂μ, z q*v q = y q*w q)
    {S : Set ℝ} (hs : S ∈ 𝓝 (0:ℝ))
    (meas : ∀ᶠ s in 𝓝 (0:ℝ), AEStronglyMeasurable (wave t E y v s) μ)
    (i0 : Integrable (wave t E y v 0) μ)
    {B : X → ℝ} (bound : Integrable B μ)
    (lip : ∀ᵐ q ∂μ, LipschitzOnWith (Real.nnabs (B q)) (fun s => wave t E y v s q) S)
    {R : ℝ → ℝ} (rem : DifferentiableAt ℝ R 0)
    (cov : ∀ᶠ s in 𝓝 (0:ℝ), (∫ q, wave t E y v s q ∂μ) + sinh s ^ 2 * R s =
      ∫ q, wave t E y v 0 q ∂μ) :
    Phase t h (μ.real Set.univ) (∫ q, exp (E q) ∂μ) (∫ q, gap (h*y q) ∂μ) := by
  have e : (fun q => y q*v q) =ᵐ[μ] fun q => part (x q) (y q) (z q)*E q := by
    filter_upwards [cons,xy,zy] with q a b c
    exact parallel a b c
  have a := differentiated t E y v ie i2 (iy.congr e.symm) hs meas i0 bound lip rem cov
  rw [integral_congr_ae e] at a
  exact Phase.of_spectrum (Y := X) μ x y z E he my ie iexp i2 iy iz
    (exchange x y z E rot pres hx hy hz hen iy) a rfl rfl rfl

end YMMassGap.StressBoostWard
