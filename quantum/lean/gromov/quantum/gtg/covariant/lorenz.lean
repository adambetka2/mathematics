module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real
namespace Gromov.Quantum.GTG.Covariant

open Evolution

/-- The Lorenz equations at one time. -/
structure Lorenz (σ ρ b : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : Prop where
  dx : HasDerivAt x (σ*(y t-x t)) t
  dy : HasDerivAt y (x t*(ρ-z t)-y t) t
  dz : HasDerivAt z (x t*y t-b*z t) t

/-- The last two equations driven by a given signal. -/
structure Driven (ρ b : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : Prop where
  dy : HasDerivAt y (x t*(ρ-z t)-y t) t
  dz : HasDerivAt z (x t*y t-b*z t) t

theorem Lorenz.driven {σ ρ b t : ℝ} {x y z : ℝ → ℝ} (h : Lorenz σ ρ b x y z t) :
    Driven ρ b x y z t := ⟨h.dy,h.dz⟩

/-- The quadratic coupling rotates the error and cancels from its energy. -/
theorem Driven.error {ρ b t : ℝ} {x y z u v : ℝ → ℝ}
    (h : Driven ρ b x y z t) (k : Driven ρ b x u v t) :
    Flow (fun s => (y s-u s)^2+(z s-v s)^2)
      (fun s => 2*(y s-u s)^2+2*b*(z s-v s)^2) 0 t := by
  unfold Flow
  convert ((h.dy.sub k.dy).pow 2).add ((h.dz.sub k.dz).pow 2) using 1
  simp only [Pi.sub_apply]
  push_cast
  ring

/-- Two responses to one signal synchronize, however irregular the signal is. -/
theorem Driven.synchronize {ρ b r s : ℝ} {x y z u v : ℝ → ℝ} (hrs : r ≤ s)
    (h : ∀ t ∈ Icc r s, Driven ρ b x y z t) (k : ∀ t ∈ Icc r s, Driven ρ b x u v t) :
    (y s-u s)^2+(z s-v s)^2 ≤
      exp (-(2*min 1 b)*(s-r)) * ((y r-u r)^2+(z r-v r)^2) := by
  obtain ⟨l,hl,e⟩ := Flow.window (k := 2*min 1 b) hrs
    (fun t ht => (h t ht).error (k t ht)) (fun t _ => by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 b) (sq_nonneg (y t-u t))
      have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 b) (sq_nonneg (z t-v t))
      linarith only [h1,h2])
  unfold Step at e
  rw [zero_sub] at e
  linarith only [hl,e]

def radius (σ ρ : ℝ) (x y z : ℝ → ℝ) (t : ℝ) := x t^2+y t^2+(z t-(ρ+σ))^2

/-- Every orbit enters a fixed ball at an explicit rate. The bound concerns a
bounded absorbing set and permits chaotic motion inside it. -/
theorem Lorenz.absorb {σ ρ b r s : ℝ} {x y z : ℝ → ℝ} (hb : 0 ≤ b) {k : ℝ} (hk : 0 < k)
    (k1 : k ≤ 2*σ) (k2 : k ≤ 2) (k3 : k ≤ b) (hrs : r ≤ s)
    (h : ∀ t ∈ Icc r s, Lorenz σ ρ b x y z t) :
    radius σ ρ x y z s ≤ b*(ρ+σ)^2/k +
      exp (-k*(s-r)) * (radius σ ρ x y z r-b*(ρ+σ)^2/k) := by
  obtain ⟨l,hl,e⟩ := Flow.window (g := 0) (k := k)
    (E := fun t => radius σ ρ x y z t-b*(ρ+σ)^2/k)
    (D := fun t => 2*σ*x t^2+2*y t^2+2*b*z t^2-2*b*(ρ+σ)*z t) hrs
    (fun t ht => by
      have q := h t ht
      unfold Flow radius
      convert (((q.dx.pow 2).add (q.dy.pow 2)).add
        ((q.dz.sub_const (ρ+σ)).pow 2)).sub_const (b*(ρ+σ)^2/k) using 1
      push_cast
      ring)
    (fun t _ => by
      have h1 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (x t))
      have h2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg (y t))
      have h3 := mul_le_mul_of_nonneg_right k3 (sq_nonneg (z t-(ρ+σ)))
      have h4 := mul_nonneg hb (sq_nonneg (z t))
      rw [mul_sub, mul_div_cancel₀ _ hk.ne']
      unfold radius
      linarith only [h1,h2,h3,h4])
  unfold Step at e
  rw [zero_sub] at e
  linarith only [hl,e]

/-- An orbit average is fixed by its endpoints. For bounded orbits the mean of
x squared equals b times the mean of z up to one over the window length. -/
theorem Lorenz.mean_square {σ ρ b r s : ℝ} {x y z : ℝ → ℝ} (hσ : σ ≠ 0) (hrs : r ≤ s)
    (h : ∀ t ∈ Icc r s, Lorenz σ ρ b x y z t) :
    (∫ t in r..s, (x t^2-b*z t)) = (z s-x s^2/(2*σ))-(z r-x r^2/(2*σ)) := by
  rw [← uIcc_of_le hrs] at h
  have cx : ContinuousOn x (uIcc r s) := fun t ht => (h t ht).dx.continuousAt.continuousWithinAt
  have cz : ContinuousOn z (uIcc r s) := fun t ht => (h t ht).dz.continuousAt.continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => z t-x t^2/(2*σ))
    (fun t ht => ?_) ((cx.pow 2).sub (continuousOn_const.mul cz)).intervalIntegrable
  convert (h t ht).dz.sub (((h t ht).dx.pow 2).div_const (2*σ)) using 1
  push_cast
  field_simp
  ring

/-- The mean height of every orbit is at most its value at the two nonzero
equilibria, up to one over the window length. The right side depends only on
the starting point, so this holds for chaotic and periodic orbits alike. -/
theorem Lorenz.mean_height {σ ρ b r s : ℝ} {x y z : ℝ → ℝ} (hσ : 0 < σ) (hb : 0 ≤ b)
    (hrs : r ≤ s) (h : ∀ t ∈ Icc r s, Lorenz σ ρ b x y z t) :
    b*(ρ-1)*(∫ t in r..s, (z t-(ρ-1))) ≤
      (y r^2+(z r-(ρ-1))^2)/2+x r^2/(2*σ) := by
  have h' := h
  rw [← uIcc_of_le hrs] at h'
  have cx : ContinuousOn x (uIcc r s) := fun t ht => (h' t ht).dx.continuousAt.continuousWithinAt
  have cy : ContinuousOn y (uIcc r s) := fun t ht => (h' t ht).dy.continuousAt.continuousWithinAt
  have cz : ContinuousOn z (uIcc r s) := fun t ht => (h' t ht).dz.continuousAt.continuousWithinAt
  have c1 : ContinuousOn (fun t => b*(ρ-1)*(z t-(ρ-1))) (uIcc r s) := by fun_prop
  have c2 : ContinuousOn (fun t => (y t-x t)^2+b*(z t-(ρ-1))^2+b*(ρ-1)*(z t-(ρ-1))) (uIcc r s) := by
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (ρ-1)*z t-(y t^2+z t^2)/2-x t^2/(2*σ))
    (f' := fun t => (y t-x t)^2+b*(z t-(ρ-1))^2+b*(ρ-1)*(z t-(ρ-1))) (a := r) (b := s)
    (fun t ht => by
      have q := h' t ht
      convert ((q.dz.const_mul (ρ-1)).sub (((q.dy.pow 2).add (q.dz.pow 2)).div_const 2)).sub
        ((q.dx.pow 2).div_const (2*σ)) using 1
      push_cast
      field_simp
      ring) c2.intervalIntegrable
  have i1 : IntervalIntegrable _ MeasureTheory.volume r s := c1.intervalIntegrable
  have i2 : IntervalIntegrable _ MeasureTheory.volume r s := c2.intervalIntegrable
  have m := intervalIntegral.integral_mono_on hrs i1 i2
    (fun t _ => le_add_of_nonneg_left
      (add_nonneg (sq_nonneg (y t-x t)) (mul_nonneg hb (sq_nonneg (z t-(ρ-1))))))
  rw [intervalIntegral.integral_const_mul, e] at m
  have p : 0 ≤ x s^2/(2*σ) := by positivity
  linarith only [m, p, sq_nonneg (y s), sq_nonneg (z s-(ρ-1))]

end Gromov.Quantum.GTG.Covariant
