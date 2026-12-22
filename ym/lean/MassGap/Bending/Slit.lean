module

public import MassGap.Bending.TwoAxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Metric Set Filter Topology
namespace YMMassGap.Bending.Slit

def den (u : ℂ) : ℂ := 1-u^2
def Z (R : ℝ) (u : ℂ) : ℂ := I*(2*R*u/den u)
def W (R : ℝ) (u : ℂ) : ℂ := R*((1+u^2)/den u)

variable {u : ℂ} {R γ A : ℝ} {N : ℕ}

theorem den_neg (u : ℂ) : den (-u) = den u := by simp [den]

theorem den_in (hu : ‖u‖ < 1) : den u ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_pow] at he
  nlinarith [norm_nonneg u]

theorem den_bound (hu : ‖u‖ ≤ 1) : ‖den u‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_pow]
  linarith only [pow_le_one₀ (norm_nonneg u) hu (n:=2)]

theorem pair_re (R : ℝ) (hd : den u ≠ 0) :
    (W R u).re + (Z R u).im = R*(1-‖u‖^2)/‖1-u‖^2 := by
  have h : 1-u ≠ 0 := by
    intro he
    apply hd
    rw [← sub_eq_zero.mp he]
    simp [den]
  have he : W R u + 2*R*u/den u = (R:ℂ)*((1+u)/(1-u)) := by
    unfold W
    field_simp
    unfold den
    ring
  rw [Z,Complex.I_mul_im,← Complex.add_re,he,Complex.re_ofReal_mul,Complex.div_re]
  simp only [add_re,add_im,sub_re,sub_im,one_re,one_im,Complex.sq_norm,normSq_apply]
  ring

theorem pair_re_sub (R : ℝ) (hd : den u ≠ 0) :
    (W R u).re - (Z R u).im = R*(1-‖u‖^2)/‖1+u‖^2 := by
  have he := pair_re R (u:=-u) (by rwa [den_neg])
  simpa only [W,Z,den_neg,neg_sq,mul_neg,neg_div,neg_im,norm_neg,sub_eq_add_neg,neg_neg]
    using he

theorem boundary (R : ℝ) (hu : ‖u‖ = 1) (hd : den u ≠ 0) :
    (W R u).re = 0 ∧ (Z R u).im = 0 := by
  have h₁ := pair_re R hd
  have h₂ := pair_re_sub R hd
  rw [hu] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

theorem collar (hR : 0 < R) (hd : den u ≠ 0) :
    (W R u).re - |(Z R u).im| ≤ R := by
  have h₁ : 1 ≤ ‖1-u‖^2 ∨ 1 ≤ ‖1+u‖^2 := by
    simp only [Complex.sq_norm,normSq_apply,one_im,one_re,sub_im,sub_re,add_re,add_im]
    by_cases h : 0 ≤ u.re
    · exact Or.inr (by nlinarith [sq_nonneg u.im])
    · exact Or.inl (by nlinarith [sq_nonneg u.im])
  have ht (x : ℝ) (hx : 1 ≤ x) : R*(1-‖u‖^2)/x ≤ R := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg hR.le (sq_nonneg ‖u‖),mul_le_mul_of_nonneg_left hx hR.le]
  rcases h₁ with h|h
  · linarith only [pair_re R hd,ht _ h,neg_le_abs (Z R u).im]
  · linarith only [pair_re_sub R hd,ht _ h,le_abs_self (Z R u).im]

structure Glued (J : ℂ → ℂ) (R γ A : ℝ) (N : ℕ) : Prop where
  size : 0 ≤ A
  diff : ∀ u, ‖u‖ < 1 → DifferentiableAt ℂ J u
  cuts : ∀ u, ‖u‖ ≤ 1 → den u ≠ 0 → ContinuousWithinAt J (closedBall 0 1) u
  growth : ∀ u, ‖u‖ ≤ 1 → den u ≠ 0 →
    ‖J u‖*‖den u‖^N ≤ A*Real.exp (-γ*|(Z R u).im|)

def aux (J : ℂ → ℂ) (R γ : ℝ) (N : ℕ) (u : ℂ) : ℂ :=
  J u*(den u)^(N+1)*Complex.exp (γ*W R u)

variable {J : ℂ → ℂ}

theorem aux_est (h : Glued J R γ A N) (hu : ‖u‖ ≤ 1) :
    ‖aux J R γ N u‖ ≤ A*Real.exp (γ*((W R u).re-|(Z R u).im|))*‖den u‖ := by
  by_cases hd : den u = 0
  · simp [aux,hd]
  rw [aux,norm_mul,norm_mul,norm_pow,pow_succ,Complex.norm_exp,Complex.re_ofReal_mul]
  have hh := mul_le_mul_of_nonneg_right (h.growth u hu hd)
    (show 0 ≤ ‖den u‖*Real.exp (γ*(W R u).re) by positivity)
  rw [show γ*((W R u).re-|(Z R u).im|) = -γ*|(Z R u).im| + γ*(W R u).re by ring,Real.exp_add]
  linarith only [hh]

theorem aux_regular (hR : 0 < R) (hg : 0 ≤ γ) (h : Glued J R γ A N) :
    DiffContOnCl ℂ (aux J R γ N) (ball 0 1) := by
  constructor
  · intro u hu
    have hu' : ‖u‖ < 1 := by simpa [mem_ball] using hu
    have hd := den_in hu'
    have hdd : DifferentiableAt ℂ den u := by unfold den;fun_prop
    have hw : DifferentiableAt ℂ (W R) u := by unfold W;fun_prop (disch:=assumption)
    have hp : DifferentiableAt ℂ (fun z => den z ^ (N+1)) u := by fun_prop
    exact (((h.diff u hu').mul hp).mul
      ((differentiableAt_const _).mul hw).cexp).differentiableWithinAt
  · rw [closure_ball _ one_ne_zero]
    intro u hu
    have hu' : ‖u‖ ≤ 1 := by simpa [mem_closedBall] using hu
    have cd : Continuous den := by unfold den;fun_prop
    by_cases hd : den u = 0
    · have hlim := (cd.continuousWithinAt (x:=u) (s:=closedBall 0 1)).norm.tendsto.const_mul
        (A*Real.exp (γ*R))
      rw [hd,norm_zero,mul_zero] at hlim
      rw [ContinuousWithinAt,show aux J R γ N u = 0 by simp [aux,hd],
        tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
      refine (aux_est h hz').trans ?_
      by_cases he : den z = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (collar hR he) hg)) h.size) (norm_nonneg _)
    · have hw : ContinuousAt (W R) u := by unfold W;fun_prop (disch:=assumption)
      exact ((h.cuts u hu' hd).mul (cd.continuousWithinAt.pow (N+1))).mul
        (continuousWithinAt_const.mul hw.continuousWithinAt).cexp

theorem gain (hR : 0 < R) (hg : 0 ≤ γ) (h : Glued J R γ A N)
    (hu : ‖u‖ < 1) :
    ‖J u‖*‖den u‖^(N+1) ≤ 2*A*Real.exp (-γ*(W R u).re) := by
  have hh : ‖aux J R γ N u‖ ≤ 2*A := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (aux_regular hR hg h) ?_ (subset_closure (by simpa [mem_ball] using hu))
    rw [frontier_ball _ one_ne_zero]
    intro v hv
    have hn : ‖v‖ = 1 := by simpa [mem_sphere] using hv
    by_cases hd : den v = 0
    · simp [aux,hd,h.size]
    refine (aux_est h hn.le).trans ?_
    obtain ⟨hw,hz⟩ := boundary R hn hd
    rw [hw,hz,abs_zero,sub_zero,mul_zero,Real.exp_zero,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (den_bound hn.le) h.size
  rw [aux,norm_mul,norm_mul,norm_pow,Complex.norm_exp,Complex.re_ofReal_mul] at hh
  rwa [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]

def radius (R s : ℝ) : ℝ := √(R^2+s^2)
def ray (R s : ℝ) : ℝ := -s/(R+radius R s)

variable {s : ℝ}

theorem point (hR : 0 < R) (hs : 0 ≤ s) :
    ‖(ray R s : ℂ)‖ < 1 ∧ ‖den (ray R s)‖ = 2*R/(R+radius R s) ∧
    Z R (ray R s) = -I*(s:ℂ) ∧ (W R (ray R s)).re = radius R s := by
  have hr : s ≤ radius R s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hp := hs.trans hr
  have he : (radius R s)^2 = R^2+s^2 := Real.sq_sqrt (by positivity)
  have hh : 1-(ray R s)^2 = 2*R/(R+radius R s) := by
    unfold ray
    field_simp
    linarith
  have hd : den (ray R s) = ((2*R/(R+radius R s):ℝ):ℂ) := by
    rw [← hh]
    simp [den]
  have h₁ : 2*R*ray R s/(2*R/(R+radius R s)) = -s := by
    unfold ray
    field_simp
  have h₂ : R*((1+(ray R s)^2)/(2*R/(R+radius R s))) = radius R s := by
    rw [show 1+(ray R s)^2 = 2-2*R/(R+radius R s) by linarith only [hh]]
    field_simp
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,ray,abs_div,abs_neg,abs_of_nonneg hs,
      abs_of_pos (by positivity : 0 < R+radius R s),div_lt_one (by positivity)]
    linarith
  · rw [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  · rw [Z,hd,show 2*(R:ℂ)*ray R s/↑(2*R/(R+radius R s)) = -(s:ℂ) by exact_mod_cast h₁]
    ring
  · rw [W,hd,show (R:ℂ)*((1+(ray R s : ℂ)^2)/↑(2*R/(R+radius R s))) =
        (radius R s:ℂ) by exact_mod_cast h₂,ofReal_re]

theorem ray_bound (hR : 1 ≤ R) (hs : 0 ≤ s) (hg : 0 ≤ γ) (h : Glued J R γ A N) :
    ‖J (ray R s)‖ ≤ (2*A*(1+s)^(N+1))*Real.exp (-γ*radius R s) := by
  have hR' : 0 < R := by linarith
  obtain ⟨hu,hd,_,hw⟩ := point hR' hs
  have he := gain hR' hg h hu
  rw [hd,hw] at he
  have hr : radius R s ≤ R+s := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hp : 0 ≤ radius R s := Real.sqrt_nonneg _
  have hh : 1 ≤ (2*R/(R+radius R s))*(1+s) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  have hl := one_le_pow₀ hh (n:=N+1)
  rw [mul_pow] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (norm_nonneg (J (ray R s))),
    mul_le_mul_of_nonneg_right he (show 0 ≤ (1+s)^(N+1) by positivity)]

theorem support {p : ℝ} (hg : 0 ≤ γ) (hp : |p| ≤ γ) (s : ℝ) :
    p*R+s*√(γ^2-p^2) ≤ γ*radius R s := by
  have hh : 0 ≤ γ^2-p^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2)
  have h₁ : (radius R s)^2 = R^2+s^2 := Real.sq_sqrt (by positivity)
  have h₂ := Real.sq_sqrt hh
  have h₃ : 0 ≤ γ*radius R s := mul_nonneg hg (Real.sqrt_nonneg _)
  have h₄ : (p*R+s*√(γ^2-p^2))^2 ≤ (γ*radius R s)^2 := by
    rw [mul_pow γ,h₁]
    linarith only [congrArg (fun x => (R^2+s^2)*x) h₂, sq_nonneg (p*s-R*√(γ^2-p^2))]
  nlinarith

end YMMassGap.Bending.Slit
