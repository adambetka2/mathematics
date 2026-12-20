module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The cost of a long constant signal above a spectral gap

Test a real-linear functional on a stationary Hilbert-space path.
The only spectral input is the scalar real Gram kernel. Each filter
uses finitely many times in the prescribed closed interval.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Real Filter Set Polynomial.Chebyshev
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.Charge

def pulse (M d : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  (T ℝ j).eval (cosh (M*d)*cos (u*d))

theorem pulse_zero (M d u : ℝ) : pulse M d 0 u = 1 := by simp [pulse]

theorem pulse_one (M d u : ℝ) : pulse M d 1 u = cosh (M*d)*cos (u*d) := by
  simp [pulse]

theorem pulse_add_two (M d : ℝ) (j : ℕ) (u : ℝ) :
    pulse M d (j+2) u =
      2*(cosh (M*d)*cos (u*d))*pulse M d (j+1) u - pulse M d j u := by
  simp only [pulse,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,T_add_two,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]

theorem pulse_dc (M d : ℝ) (j : ℕ) :
    pulse M d j 0 = cosh (j*(M*d)) := by simp [pulse,T_real_cosh]

theorem cheb_upper (j : ℕ) (y : ℝ) {x : ℝ} (h : |x| ≤ cosh y) :
    |(T ℝ j).eval x| ≤ cosh (j*y) := by
  rcases le_total |x| 1 with h1 | h1
  · exact (abs_eval_T_real_le_one _ h1).trans (one_le_cosh _)
  have e : |(T ℝ j).eval x| = |(T ℝ j).eval (|x|)| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,T_eval_neg,abs_mul,abs_unit_intCast,one_mul]
  have z : |arcosh (|x|)| ≤ |y| := cosh_le_cosh.mp (by rwa [cosh_arcosh h1])
  rw [e,← cosh_arcosh h1,T_real_cosh,Int.cast_natCast,abs_of_pos (cosh_pos _),
    cosh_le_cosh,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left z (abs_nonneg _)

theorem pulse_le (M d : ℝ) (j : ℕ) (u : ℝ) :
    |pulse M d j u| ≤ cosh (j*(M*d)) := by
  apply cheb_upper
  rw [abs_mul,abs_of_pos (cosh_pos _)]
  exact mul_le_of_le_one_right (cosh_pos _).le (abs_cos_le_one _)

theorem cosh_cos {x : ℝ} (hx : x ∈ Icc 0 (π/2)) : cosh x * cos x ≤ 1 := by
  let f y := cosh y * cos y
  let g y := sinh y * cos y + cosh y * -sin y
  let I := Icc 0 (π/2)
  have z : 0 ∈ I := left_mem_Icc.mpr (by positivity)
  have dg (y : ℝ) : HasDerivAt g (-2 * sinh y * sin y) y := by
    convert (((hasDerivAt_sinh y).mul (hasDerivAt_cos y)).add
      ((hasDerivAt_cosh y).mul (hasDerivAt_sin y).neg)) using 1
    simp only [Pi.neg_apply]
    ring
  have ag : AntitoneOn g I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (by unfold g; fun_prop)
      (fun y _ => (dg y).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨hl,hu⟩ := interior_subset hy
    have sn := sin_nonneg_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos])
    have sh := sinh_nonneg_iff.mpr hl
    nlinarith [mul_nonneg sn sh]
  have af : AntitoneOn f I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Icc _ _) (by unfold f; fun_prop)
      (fun y _ => ((hasDerivAt_cosh y).mul (hasDerivAt_cos y)).hasDerivWithinAt) ?_
    intro y hy
    simpa [g] using ag z (interior_subset hy) (interior_subset hy).1
  simpa [f] using af z hx hx.1

theorem pulse_gap {M d u : ℝ} (hm : 0 ≤ M) (hu : M ≤ u)
    (hd : 0 ≤ d) (h : u*d ≤ π/2) (j : ℕ) : |pulse M d j u| ≤ 1 := by
  have hz := mul_nonneg (hm.trans hu) hd
  have hp := cos_nonneg_of_mem_Icc (x:=u*d) ⟨by linarith [Real.pi_pos],h⟩
  apply abs_eval_T_real_le_one
  rw [abs_of_nonneg (mul_nonneg (cosh_pos _).le hp)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hp) (cosh_cos ⟨hz,h⟩)
  rw [cosh_le_cosh,abs_of_nonneg (mul_nonneg hm hd),abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_right hu hd

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : Measure ℝ} {v : ℝ → H} {M d L : ℝ}

def stage (M d : ℝ) (v : ℝ → H) : ℕ → ℝ → H
  | 0 => v
  | 1 => fun t => (cosh (M*d)/2) • (v (t+d)+v (t-d))
  | j+2 => fun t => cosh (M*d) • (stage M d v (j+1) (t+d) + stage M d v (j+1) (t-d))
    - stage M d v j t

theorem signal (hd : 0 ≤ d) (f : H →ₗ[ℝ] ℂ) {a : ℂ}
    (h : ∀ t : ℝ, |t| ≤ L → f (v t) = a) (j : ℕ) (t : ℝ) (hL : |t|+j*d ≤ L) :
    f (stage M d v j t) = pulse M d j 0 • a := by
  induction j using Nat.twoStepInduction generalizing t with
  | zero =>
    rw [stage,pulse_zero,one_smul]
    exact h t (by simpa using hL)
  | one =>
    rw [stage,map_smul,map_add,h,h,pulse_one]
    · simp [← two_smul ℝ]
      ring
    · norm_num at hL
      linarith [abs_sub t d,abs_of_nonneg hd]
    · norm_num at hL
      linarith [abs_add_le t d,abs_of_nonneg hd]
  | more j h0 h1 =>
    push_cast at hL
    have e : |t+d| + ↑(j+1)*d ≤ L := by
      push_cast
      linarith [abs_add_le t d,abs_of_nonneg hd]
    have b : |t-d| + ↑(j+1)*d ≤ L := by
      push_cast
      linarith [abs_sub t d,abs_of_nonneg hd]
    rw [stage,map_sub,map_smul,map_add,h1 _ e,h1 _ b,h0 _ (by linarith),pulse_add_two]
    simp only [zero_mul,cos_zero,mul_one,← add_smul,smul_smul,← sub_smul]
    congr 1
    ring

theorem int_wave {p : ℝ → ℝ} (hp : Integrable p ρ) (M d : ℝ) (j : ℕ) (t : ℝ) :
    Integrable (fun u => cos (u*t)*pulse M d j u*p u) ρ := by
  have hc : Continuous (fun u => cos (u*t)*pulse M d j u) := by
    refine Continuous.mul (by fun_prop) ((T ℝ j).continuous.comp ?_)
    fun_prop
  refine (hp.norm.const_mul (cosh (j*(M*d)))).mono' (hc.aestronglyMeasurable.mul
    hp.aestronglyMeasurable) (.of_forall fun u => ?_)
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (abs_cos_le_one _)).trans (pulse_le _ _ _ _)) (norm_nonneg _)

theorem side {p : ℝ → ℝ} (hp : Integrable p ρ) {w : H} (r : ℝ)
    (h : ∀ t, ⟪v t,w⟫_ℝ = ∫ u, cos (u*(t-r))*p u ∂ρ) (M d : ℝ) (j : ℕ) (t : ℝ) :
    ⟪stage M d v j t,w⟫_ℝ = ∫ u, cos (u*(t-r))*pulse M d j u*p u ∂ρ := by
  induction j using Nat.twoStepInduction generalizing t with
  | zero => simp [stage,h,pulse_zero]
  | one =>
    have i s : Integrable (fun u => cos (u*s)*p u) ρ := by
      simpa only [pulse_zero,mul_one] using int_wave hp M d 0 s
    rw [stage,real_inner_smul_left,inner_add_left,h,h,← integral_add (i _) (i _),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [show t+d-r=t-r+d by ring,show t-d-r=t-r-d by ring,
      pulse_one,mul_add,mul_sub,cos_add,cos_sub]
    ring
  | more j h0 h1 =>
    have i := int_wave hp M d
    rw [stage,inner_sub_left,real_inner_smul_left,inner_add_left,h1,h1,h0,
      ← integral_add (i _ _) (i _ _),← integral_const_mul]
    erw [← integral_sub (((i (j+1) (t+d-r)).add (i (j+1) (t-d-r))).const_mul _) (i _ _)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [show t+d-r=t-r+d by ring,show t-d-r=t-r-d by ring,
      Pi.add_apply,pulse_add_two,mul_add,mul_sub,cos_add,cos_sub]
    ring

variable [IsFiniteMeasure ρ]

theorem int_pulse (M d : ℝ) (j : ℕ) : Integrable (pulse M d j) ρ := by
  simpa using int_wave (integrable_const (μ:=ρ) (1:ℝ)) M d j 0

theorem int_sq_pulse (M d : ℝ) (j : ℕ) :
    Integrable (fun u => pulse M d j u ^ 2) ρ := by
  simpa [sq] using int_wave (int_pulse (ρ:=ρ) M d j) M d j 0

theorem gram (h : ∀ s t, ⟪v t,v s⟫_ℝ = ∫ u, cos (u*(t-s)) ∂ρ) (M d : ℝ) (j : ℕ) :
    ‖stage M d v j 0‖ ^ 2 = ∫ u, pulse M d j u ^ 2 ∂ρ := by
  have b (t : ℝ) : ⟪v t,stage M d v j 0⟫_ℝ =
      ∫ u, cos (u*(t-0))*pulse M d j u ∂ρ := by
    rw [real_inner_comm]
    have w s := (h t s).trans (show (∫ u, cos (u*(s-t)) ∂ρ) =
        ∫ u, cos (u*(s-t))*1 ∂ρ by simp)
    simpa [sub_zero,cos_neg] using side (integrable_const (μ:=ρ) 1) t w M d j 0
  rw [← real_inner_self_eq_norm_sq,side (int_pulse M d j) 0 b M d j 0]
  simp [sq]

theorem major_pulse {M L : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (support : ∀ᵐ u ∂ρ, M ≤ u) :
    Tendsto (fun j : ℕ => ∫ u, max 1 (pulse M (L/j) j u ^ 2) ∂ρ) atTop
      (𝓝 (∫ _ : ℝ, (1:ℝ) ∂ρ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => cosh (M*L) ^ 2)
  · intro j
    exact ((integrable_const (1:ℝ)).sup (int_sq_pulse M (L/j) j)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    filter_upwards with u
    rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    have h1 := one_le_cosh (M*L)
    refine max_le (by nlinarith) ?_
    have a : |pulse M (L/j) j u| ≤ cosh (M*L) := by
      by_cases hj : j = 0
      · simp [hj,pulse_zero]
      have h : (j:ℝ)*(M*(L/j)) = M*L := by field_simp
      simpa only [h] using pulse_le M (L/j) j u
    exact sq_le_sq.mpr (a.trans (le_abs_self _))
  · filter_upwards [support] with u hu
    apply tendsto_const_nhds.congr'
    have h : Tendsto (fun j : ℕ => u*(L/(j:ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=u)).mul
        ((tendsto_const_nhds (x:=L)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [h.eventually (gt_mem_nhds (half_pos Real.pi_pos))] with j hj
    have le := pulse_gap hm hu (div_nonneg hl (Nat.cast_nonneg j)) (le_of_lt hj) j
    have b := sq_le_sq.mpr (le.trans (le_abs_self _))
    rw [one_pow] at b
    exact (max_eq_left b).symm

/-- Only the real scalar Gram function and a real-linear signal are needed. -/
theorem plateau (hm : 0 ≤ M) (hl : 0 ≤ L)
    (support : ∀ᵐ u ∂ρ, M ≤ u)
    (h : ∀ s t, ⟪v t,v s⟫_ℝ = ∫ u, cos (u*(t-s)) ∂ρ)
    (f : H →ₗ[ℝ] ℂ) {K : ℝ} (hk : 0 ≤ K) (bound : ∀ u, ‖f u‖ ≤ K*‖u‖)
    {a : ℂ} (const : ∀ t : ℝ, |t| ≤ L → f (v t) = a) :
    cosh (M*L)*‖a‖ ≤ K*‖v 0‖ := by
  have mass : (∫ _ : ℝ, (1:ℝ) ∂ρ) = ‖v 0‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using (h 0 0).symm
  have lim := (major_pulse hm hl support).const_mul (K^2)
  rw [mass,← mul_pow] at lim
  apply le_of_sq_le_sq _ (by positivity)
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with j hj
  let d := L/(j:ℝ)
  have pd : 0 ≤ d := div_nonneg hl (by positivity)
  have eq : (j:ℝ)*d = L := by unfold d; field_simp
  have y := bound (stage M d v j 0)
  rw [signal pd f const _ _ (by rw [abs_zero,zero_add,eq]),pulse_dc,norm_smul,
    Real.norm_eq_abs,abs_of_pos (cosh_pos _),mul_left_comm (j:ℝ),eq] at y
  refine le_trans (pow_le_pow_left₀ (by positivity) y 2) ?_
  rw [mul_pow,gram h]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have i := int_sq_pulse (ρ:=ρ) M d j
  exact integral_mono i ((integrable_const _).sup i) (fun _ => le_max_right _ _)
end

end YMMassGap.Shift.Charge
