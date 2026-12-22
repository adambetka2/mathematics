module

public import MassGap.Bending.Slit
public import MassGap.Bending.Spectrum
public import MassGap.Bending.Ward

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
namespace YMMassGap.Bending.Fourier
open Slit

def rate (γ p s : ℝ) : ℝ := s*(γ-√(γ^2-p^2))

def wave (z : ℂ) (l : ℝ) : ℂ := Complex.exp (Complex.I*z*l)

theorem wave_bound (z : ℂ) (l : ℝ) :
    ‖wave z l‖ ≤ Real.exp (|z.im| * |l|) := by
  rw [wave,Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.I_mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  simpa only [abs_mul,abs_neg] using le_abs_self (-z.im*l)

theorem wave_deriv (z : ℂ) (l : ℝ) :
    HasDerivAt (fun z => wave z l) (wave z l*(Complex.I*l)) z := by
  have hh := ((((hasDerivAt_id' z).const_mul Complex.I).mul_const (l:ℂ)).cexp)
  simpa [wave] using hh

structure Slice (X : Type*) [MeasurableSpace X] (τ γ : ℝ) where
  μ : Measure X
  F : ℝ → X → ℂ
  ell : X → ℝ
  R : X → ℝ
  A : X → ℝ
  d : ℝ
  N : ℕ
  hd : 0 ≤ d
  ha : ∀ x, 0 ≤ A x
  hr : ∀ x, 0 ≤ R x
  reach : ∀ x, |ell x| ≤ d+R x
  meas : ∀ s, 1 ≤ s → Measurable (F s)
  coord : Measurable ell
  temper : ∀ b : ℝ, 0 < b → Integrable (fun x => A x*Real.exp (-b*R x)) μ
  moment : ∀ b : ℝ, 0 < b → Integrable (fun x => (A x*Real.exp (-b*R x))*|ell x|) μ
  split : ∀ x, (R x = 0 ∧ ∀ s : ℝ, 1 ≤ s →
      ‖F s x‖ ≤ 2*A x*(1+s)^(N+1)*Real.exp (2*τ*s)) ∨
    (1 ≤ R x ∧ ∃ J : ℂ → ℂ, Glued J (R x) γ (A x) N ∧
      ∀ s : ℝ, 1 ≤ s → ‖F s x‖ = Real.exp ((2*τ+γ)*s)*‖J (ray (R x) s)‖)

variable {X : Type*} [MeasurableSpace X] {τ Γ γ s ρ : ℝ}

namespace Slice
variable (L : Slice X τ Γ)

def mode (s : ℝ) (z : ℂ) (x : X) : ℂ := L.F s x * wave z (L.ell x)

def transform (s : ℝ) (z : ℂ) : ℂ := ∫ x, L.mode s z x ∂L.μ

theorem position (hG : 0 ≤ Γ) (hs : 1 ≤ s) (x : X) :
    ‖L.F s x‖ ≤ 2*L.A x*(1+s)^(L.N+1)*
      Real.exp ((2*τ+Γ)*s-Γ*radius (L.R x) s) := by
  have hp : 0 ≤ s := by linarith
  rcases L.split x with ⟨hr,hh⟩|⟨hr,J,hj,he⟩
  · rw [hr,radius,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq hp,
      show (2*τ+Γ)*s-Γ*s = 2*τ*s by ring]
    exact hh s hs
  · rw [he s hs]
    refine (mul_le_mul_of_nonneg_left (ray_bound hr hp hG hj) (Real.exp_pos _).le).trans_eq ?_
    rw [show (2*τ+Γ)*s-Γ*radius (L.R x) s =
      (2*τ+Γ)*s + -Γ*radius (L.R x) s by ring,Real.exp_add]
    ring

def cap (γ : ℝ) (s : ℝ) (x : X) : ℝ :=
  (L.A x*Real.exp (-(Γ-γ)*L.R x))*(2*(1+s)^(L.N+1)*Real.exp (γ*L.d))

theorem cap_int (hγ : γ < Γ) (s : ℝ) :
    Integrable (L.cap γ s) L.μ := (L.temper _ (sub_pos.mpr hγ)).mul_const _

def power (τ Γ γ p s : ℝ) : ℝ := s*(2*τ+(Γ-γ)) + rate γ p s

theorem bound (hg : 0 < γ) (hγ : γ < Γ) (hs : 1 ≤ s) {z : ℂ} (hz : |z.im| ≤ γ) (x : X) :
    ‖L.mode s z x‖ ≤ L.cap γ s x * Real.exp (power τ Γ γ z.im s) := by
  have hp : 0 ≤ s := by linarith
  have hu := L.ha x
  have hr := L.hr x
  have hh := L.hd
  rw [mode,norm_mul]
  refine (mul_le_mul (L.position (hg.le.trans hγ.le) hs x) (wave_bound _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  have h₀ := Slit.support (R:=L.R x) hg.le (p:=|z.im|) (by rwa [abs_abs]) s
  rw [sq_abs] at h₀
  have hl := mul_le_mul_of_nonneg_left (L.reach x) (abs_nonneg z.im)
  have hc : L.R x ≤ radius (L.R x) s := Real.le_sqrt_of_sq_le (by nlinarith)
  have he : (2*τ+Γ)*s-Γ*radius (L.R x) s + |z.im| * |L.ell x| ≤
      -(Γ-γ)*L.R x+γ*L.d+power τ Γ γ z.im s := by
    unfold power rate
    linarith only [h₀,hl,mul_le_mul_of_nonneg_right hz hh,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hγ.le)]
  rw [mul_assoc (2*L.A x*(1+s)^(L.N+1)),← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans_eq ?_
  unfold cap
  rw [Real.exp_add,Real.exp_add]
  ring

theorem mode_meas (hs : 1 ≤ s) (z : ℂ) : Measurable (L.mode s z) :=
  (L.meas _ hs).mul ((show Continuous (wave z) by unfold wave;fun_prop).measurable.comp L.coord)

theorem mode_int (hg : 0 < γ) (hγ : γ < Γ) (hs : 1 ≤ s) {z : ℂ} (hz : |z.im| ≤ γ) :
    Integrable (L.mode s z) L.μ :=
  ((L.cap_int hγ s).mul_const _).mono' (L.mode_meas hs z).aestronglyMeasurable
    (Eventually.of_forall (L.bound hg hγ hs hz))

theorem integrated (hg : 0 < γ) (hγ : γ < Γ) (hs : 1 ≤ s) {z : ℂ} (hz : |z.im| ≤ γ) :
    ‖L.transform s z‖ ≤ (∫ x, L.cap γ s x ∂L.μ)*Real.exp (power τ Γ γ z.im s) := by
  rw [transform,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (L.mode_int hg hγ hs hz).norm
    ((L.cap_int hγ s).mul_const _) (L.bound hg hγ hs hz))

theorem analytic (hg : 0 < γ) (hγ : γ < Γ) (hs : 1 ≤ s) {z : ℂ} (hz : |z.im| < γ) :
    DifferentiableAt ℂ (L.transform s) z := by
  let G := fun (z : ℂ) x => L.mode s z x * (Complex.I*L.ell x)
  let c := 2*(1+s)^(L.N+1)*Real.exp (γ*L.d)
  let B := fun x => L.A x*Real.exp (-(Γ-γ)*L.R x)*|L.ell x| *
      (c*Real.exp (s*(2*τ+(Γ-γ))+s*γ))
  have hc : Continuous (fun z : ℂ => |z.im|) := Complex.continuous_im.abs
  have hn : {u : ℂ | |u.im| < γ} ∈ 𝓝 z := (isOpen_lt hc continuous_const).mem_nhds hz
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=L.μ) (F:=L.mode s) (F':=G) hn
    (Eventually.of_forall fun u => (L.mode_meas hs u).aestronglyMeasurable)
    (L.mode_int hg hγ hs hz.le)
    ((L.mode_meas hs z).mul ((show Continuous (fun t : ℝ => Complex.I*t) by fun_prop).measurable.comp
      L.coord)).aestronglyMeasurable
    (bound:=B) (by
      refine Eventually.of_forall fun x u hu => ?_
      have hp : 0 ≤ s := by linarith
      have ha := L.ha x
      have hx : |u.im| < γ := hu
      have he := L.bound hg hγ hs hx.le x
      have hl : power τ Γ γ u.im s ≤ s*(2*τ+(Γ-γ))+s*γ := by
        unfold power rate
        linarith only [mul_nonneg hp (Real.sqrt_nonneg (γ^2-u.im^2))]
      have hcap : 0 ≤ L.cap γ s x := by unfold cap;positivity
      have hb := he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) hcap)
      rw [show G u x = L.mode s u x * (Complex.I*L.ell x) from rfl,norm_mul,norm_mul,
        Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq ?_
      unfold B c cap
      ring)
    ((L.moment _ (sub_pos.mpr hγ)).mul_const _)
    (Eventually.of_forall fun x u _ => by
      have he := (wave_deriv u (L.ell x)).const_mul (L.F s x)
      simpa only [G,mode,mul_assoc] using he)
  exact hh.2.differentiableAt

theorem absorb_poly {η : ℝ} (he : 0 < η) (C : ℝ) (N : ℕ) :
    ∀ᶠ s in atTop, C*(1+s)^N ≤ Real.exp (s*η) := by
  have ht := tendsto_atTop_add_const_left _ (1:ℝ) (tendsto_id (α:=ℝ))
  have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
    (ht.atTop_mul_const he)).const_mul (C*Real.exp η/η^N)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (ge_mem_nhds zero_lt_one)] with s hs
  have h₀ : (C*Real.exp η/η^N)*(((1+s)*η)^N*Real.exp (-((1+s)*η))) ≤ 1 := hs
  rw [mul_pow,show -((1+s)*η) = -η+ -(s*η) by ring,Real.exp_add,
    Real.exp_neg,Real.exp_neg] at h₀
  field_simp at h₀
  exact h₀

theorem poly (γ : ℝ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ s in atTop, (∫ x, L.cap γ s x ∂L.μ) ≤ Real.exp (s*η) := by
  let C := (∫ x, L.A x*Real.exp (-(Γ-γ)*L.R x) ∂L.μ)*2*Real.exp (γ*L.d)
  filter_upwards [absorb_poly he C (L.N+1)] with s hs
  unfold cap
  rw [integral_mul_const]
  unfold C at hs
  linarith

end Slice

def LocalData (X : Type*) [MeasurableSpace X] (m M : ℝ) : Prop :=
  ∀ τ ρ : ℝ, 0 < τ → 0 < ρ → ρ < (M-3*τ)/2 →
    ∃ (L : Slice X τ ((M-3*τ)/2)) (C : ℝ) (N : ℕ),
      (∀ s : ℝ, 1 ≤ s → 1 ≤ ‖L.transform s 0‖) ∧
      (∀ s : ℝ, 1 ≤ s → ∀ z : ℂ, ‖z‖ ≤ ρ → z.im = 0 →
        ‖L.transform s z‖ ≤ C*(1+s)^N * Real.exp (s*(3*τ+(m-√(m^2+z.re^2)))))

theorem packets {m M : ℝ} (h : LocalData X m M) : Ward.Packets m M := by
  intro τ ρ η ht hr hρ he
  let γ := (M-3*τ)/2
  let Γ := (M-3*(τ/2))/2
  have hg : 0 < γ := hr.trans hρ
  have hγ : γ < Γ := by unfold γ Γ;linarith
  obtain ⟨L,C,N,hn,hs⟩ := h (τ/2) ρ (by positivity) hr (hρ.trans hγ)
  obtain ⟨s,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((L.poly γ he).and (Slice.absorb_poly he C N))).exists
  have hp : 0 < s := by linarith
  refine ⟨s,L.transform s,hp,hn s h₁,fun z hz => L.analytic hg hγ h₁
    (z.abs_im_le_norm.trans_lt (hz.trans_lt hρ)),?_,?_⟩
  · intro z hz
    refine (L.integrated hg hγ h₁ (z.abs_im_le_norm.trans (hz.trans hρ.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold Slice.power rate γ
    linarith only [mul_pos hp ht]
  · intro z hz hi
    refine (hs s h₁ z hz hi).trans ((mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_pos hp ht]

theorem threshold {m M : ℝ} (hm : 0 ≤ m) (h : LocalData X m M) : M ≤ 2*m :=
  Ward.threshold hm (packets h)

end YMMassGap.Bending.Fourier
