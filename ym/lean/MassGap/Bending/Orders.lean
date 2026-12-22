module

public import MassGap.Bending.Locality

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Metric Set Filter Topology MeasureTheory
namespace YMMassGap.Bending.Orders
open Slit

def center (b : ℝ) (f : ℂ → ℂ) (z : ℂ) := Complex.exp (-I*b*z)*f z

theorem norm_center (b : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖center b f z‖ = Real.exp (b*z.im)*‖f z‖ := by
  rw [center,norm_mul,Complex.norm_exp]
  simp

theorem center_diff {f : ℂ → ℂ} {s : Set ℂ} (b : ℝ) (h : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (center b f) s :=
  (show DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-I*b*z)) s by fun_prop).mul h

variable {X : Type*} [MeasurableSpace X] {τ γ m M : ℝ}

structure Fields (X : Type*) [MeasurableSpace X] (τ γ : ℝ) where
  μ : Measure X
  f : X → ℂ → ℂ
  g : X → ℂ → ℂ
  ell : X → ℝ
  R : X → ℝ
  C : X → ℝ
  d : ℝ
  N : ℕ
  hd : 0 ≤ d
  hc : ∀ x, 0 ≤ C x
  hr : ∀ x, R x = 0 ∨ 1 ≤ R x
  reach : ∀ x, |ell x| ≤ d+R x
  coord : Measurable ell
  meas : ∀ s : ℝ, 1 ≤ s → Measurable (fun x => f x (-I*s))
  temper : ∀ a : ℝ, 0 < a → Integrable (fun x =>
    C x*(2+2*R x)^N*Real.exp (-a*R x)) μ
  moment : ∀ a : ℝ, 0 < a → Integrable (fun x =>
    C x*(2+2*R x)^N*Real.exp (-a*R x)*|ell x|) μ
  lower : ∀ x, DifferentiableOn ℂ (f x) Glue.lower
  upper : ∀ x, DifferentiableOn ℂ (g x) Glue.upper
  commute : ∀ x, 1 ≤ R x → ∀ z : ℂ, z.im = 0 → ‖z‖ < R x+1 → f x z = g x z
  below : ∀ x z, z ∈ Glue.lower → ‖f x z‖ ≤ C x*(1+‖z‖)^N*Real.exp (-(2*τ)*z.im)
  above : ∀ x z, z ∈ Glue.upper → ‖g x z‖ ≤ C x*(1+‖z‖)^N*Real.exp (-(2*τ+2*γ)*z.im)

namespace Fields
variable (L : Fields X τ γ)

theorem nonneg (x : X) : 0 ≤ L.R x := by rcases L.hr x with h|h <;> linarith

theorem centered (x : X) (hx : 1 ≤ L.R x) :
    Pair (center (2*τ+γ) (L.f x)) (center (2*τ+γ) (L.g x)) (L.R x) γ (L.C x) L.N := by
  refine ⟨L.hc x,center_diff _ (L.lower x),center_diff _ (L.upper x),?_,?_,?_⟩
  · intro z hz h
    rw [center,center,L.commute x hx z hz h]
  · intro z hz
    rw [norm_center]
    refine (mul_le_mul_of_nonneg_left (L.below x z hz) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add,abs_of_nonpos (show z.im ≤ 0 from hz)]
    ring_nf
  · intro z hz
    rw [norm_center]
    refine (mul_le_mul_of_nonneg_left (L.above x z hz) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add,abs_of_nonneg (show 0 ≤ z.im from hz)]
    ring_nf

def slice : Fourier.Slice X τ γ where
  μ := L.μ
  F := fun s x => L.f x (-I*s)
  ell := L.ell
  R := L.R
  A := fun x => L.C x*(2+2*L.R x)^L.N
  d := L.d
  N := L.N
  hd := L.hd
  ha := by intro x; have := L.hc x;have := L.nonneg x; positivity
  hr := L.nonneg
  reach := L.reach
  meas := L.meas
  coord := L.coord
  temper := L.temper
  moment := L.moment
  split := by
    intro x
    rcases L.hr x with h|h
    · left
      refine ⟨h,fun s hs => ?_⟩
      have hp : 0 < s := by linarith
      have hu := L.below x (-I*s) (by change (-I*(s:ℂ)).im ≤ 0;simp;linarith)
      simp only [norm_mul,norm_neg,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
        one_mul,Complex.mul_im,Complex.I_re,Complex.ofReal_im,Complex.neg_im,
        Complex.I_im,Complex.ofReal_re,zero_add,neg_mul,mul_neg,neg_neg,h,mul_zero,add_zero] at hu ⊢
      refine hu.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have hc := L.hc x
      have ha := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=L.N)) hc
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (by omega))
        (by positivity) (by positivity)
    · right
      have hp : 0 < L.R x := by linarith
      refine ⟨h,_,glue (L.centered x h) hp,fun s hs => ?_⟩
      have hz := (point hp (show 0 ≤ s by linarith)).2.2.1
      have hu : (ray (L.R x) s : ℂ).re ≤ 0 := by
        rw [ofReal_re]
        unfold ray radius
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [seam,ite_eq_left hu,hz,norm_center,← mul_assoc,← Real.exp_add]
      simp

def F (z : ℂ) := ∫ x, L.f x z ∂L.μ
def G (z : ℂ) := ∫ x, L.g x z ∂L.μ

structure ChargeLaw : Prop where
  low : ∀ z : ℂ, z.im = 0 → Integrable (fun x => L.f x z) L.μ
  high : ∀ z : ℂ, z.im = 0 → Integrable (fun x => L.g x z) L.μ
  ward : ∀ z : ℂ, z.im = 0 → (∫ x, (L.f x z-L.g x z) ∂L.μ) = 1
  smoothF : DifferentiableOn ℂ L.F Glue.lower
  smoothG : DifferentiableOn ℂ L.G Glue.upper
  temper : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
    (∀ z : ℂ, z.im ≤ 0 → ‖L.F z-1‖ ≤ A*Real.exp (ε*‖z‖-2*τ*z.im)) ∧
    (∀ z : ℂ, 0 ≤ z.im → ‖L.G z‖ ≤ A*Real.exp (ε*‖z‖-(2*τ+2*γ)*z.im))

theorem jump (h : L.ChargeLaw) : Charge.Jump L.F L.G (2*τ) (2*τ+2*γ) := by
  refine ⟨?_,h.smoothF,h.smoothG,h.temper⟩
  intro z hz
  rw [F,G,← integral_sub (h.low z hz) (h.high z hz),h.ward z hz]

theorem link (s : ℝ) : L.slice.transform s 0 = L.F (-I*s) := by
  simp [Fourier.Slice.transform,Fourier.Slice.mode,Fourier.wave,slice,F]

end Fields

def Data (X : Type*) [MeasurableSpace X] (m M : ℝ) : Prop :=
  ∀ τ ρ : ℝ, 0 < τ → 0 < ρ → ρ < (M-3*τ)/2 →
    ∃ (L : Fields X τ ((M-3*τ)/2)) (C : ℝ) (N : ℕ),
      L.ChargeLaw ∧
      ∀ s : ℝ, 1 ≤ s → ∀ z : ℂ, ‖z‖ ≤ ρ → z.im = 0 →
        ‖L.slice.transform s z‖ ≤ C*(1+s)^N * Real.exp (s*(3*τ+(m-√(m^2+z.re^2))))

theorem inputs (h : Data X m M) : Charge.Inputs X m M := by
  intro τ ρ ht hr hρ
  obtain ⟨L,C,N,hc,he⟩ := h τ ρ ht hr hρ
  have hh := L.jump hc
  rw [show 2*τ+2*((M-3*τ)/2) = M-τ by ring] at hh
  exact ⟨L.slice,C,N,L.F,L.G,hh,fun s _ => L.link s,he⟩

theorem packets (h : Data X m M) : Ward.Packets m M := Charge.packets (inputs h)

theorem threshold (hm : 0 ≤ m) (h : Data X m M) : M ≤ 2*m :=
  Ward.threshold hm (packets h)

end YMMassGap.Bending.Orders
