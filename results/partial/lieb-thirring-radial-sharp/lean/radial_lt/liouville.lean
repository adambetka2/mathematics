module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section

namespace RadialLiebThirring

open MeasureTheory Set Filter Topology

/-! ### 1. Hyperbolic-Foliation Liouville Weight and Exact Positivity Shield -/

/-- Hyperbolic foliation weight `w_s(t) = 1 + exp(2(t - s))`. -/
def liouvilleWeight (s t : ℝ) : ℝ :=
  1 + Real.exp (2 * (t - s))

/-- Exact Liouville effective potential `Q̃_s(t) = (1 + 6 e^{2(t-s)}) / (4 (1 + e^{2(t-s)})^3)`. -/
def liouvillePotential (s t : ℝ) : ℝ :=
  (1 + 6 * Real.exp (2 * (t - s))) / (4 * (1 + Real.exp (2 * (t - s))) ^ 3)

lemma liouvilleWeight_pos (s t : ℝ) : 0 < liouvilleWeight s t := by
  unfold liouvilleWeight
  have : 0 < Real.exp (2 * (t - s)) := Real.exp_pos _
  linarith

lemma liouvillePotential_pos (s t : ℝ) : 0 < liouvillePotential s t := by
  unfold liouvillePotential
  have hexp : 0 < Real.exp (2 * (t - s)) := Real.exp_pos _
  positivity

/-- Amplitude factor `a_s(t) = w_s(t)^{-1/4}` of the Liouville transformation. -/
def liouvilleAmp (s t : ℝ) : ℝ :=
  (liouvilleWeight s t) ^ (-(1 / 4 : ℝ))

/-- Boundary term `B_s(t) = -(e^{2(t-s)} / (2 w_s(t)^{3/2})) v(ξ(t))^2`. -/
def liouvilleBoundary (s : ℝ) (v ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Real.exp (2 * (t - s)) / (2 * (liouvilleWeight s t) ^ ((3 : ℝ) / 2))) * (v (ξ t)) ^ 2

lemma hasDerivAt_liouvilleWeight (s t : ℝ) :
    HasDerivAt (liouvilleWeight s) (2 * Real.exp (2 * (t - s))) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * (x - s)) (2 * 1) t :=
    ((hasDerivAt_id t).sub_const s).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (2 * (x - s)))
      (Real.exp (2 * (t - s)) * (2 * 1)) t := h1.exp
  have h3 := h2.const_add (1 : ℝ)
  unfold liouvilleWeight
  convert h3 using 1
  ring

lemma hasDerivAt_liouvilleAmp (s t : ℝ) :
    HasDerivAt (liouvilleAmp s)
      (-(1 / 2 : ℝ) * Real.exp (2 * (t - s)) * (liouvilleWeight s t) ^ (-(5 / 4 : ℝ))) t := by
  have hw := hasDerivAt_liouvilleWeight s t
  have hpos := liouvilleWeight_pos s t
  have ha := hw.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hpos.ne')
  unfold liouvilleAmp
  convert ha using 1
  have hexp : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- Derivative of `a_s(t) * a_s'(t) = -e^{2(t-s)} / (2 w_s(t)^{3/2})`. -/
lemma hasDerivAt_liouvilleCoeff (s t : ℝ) :
    HasDerivAt
      (fun x => -(Real.exp (2 * (x - s)) / (2 * (liouvilleWeight s x) ^ ((3 : ℝ) / 2))))
      (Real.exp (2 * (t - s)) * (Real.exp (2 * (t - s)) - 2) /
        (2 * (liouvilleWeight s t) ^ ((5 : ℝ) / 2))) t := by
  have hw := hasDerivAt_liouvilleWeight s t
  have hpos := liouvilleWeight_pos s t
  have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (2 * (x - s)))
      (2 * Real.exp (2 * (t - s))) t := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * (x - s)) (2 * 1) t :=
      ((hasDerivAt_id t).sub_const s).const_mul (2 : ℝ)
    convert h1.exp using 1; ring
  have hpow_d : HasDerivAt (fun x => (liouvilleWeight s x) ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * (liouvilleWeight s t) ^ ((3 : ℝ) / 2 - 1) *
        (2 * Real.exp (2 * (t - s)))) t := by
    convert hw.rpow_const (p := (3 : ℝ) / 2) (Or.inl hpos.ne') using 1
    ring
  have hden_d := hpow_d.const_mul (2 : ℝ)
  have hden_ne : 2 * (liouvilleWeight s t) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have hquot := (hexp_d.div hden_d hden_ne).neg
  convert hquot using 1
  set y : ℝ := Real.exp (2 * (t - s))
  set w : ℝ := liouvilleWeight s t
  have hw_eq : w = 1 + y := rfl
  have hwp : 0 < w := hpos
  have hp1 : w ^ ((3 : ℝ) / 2) = w * w ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hwp, Real.rpow_one]
  have hp2 : w ^ ((5 : ℝ) / 2) = w ^ 2 * w ^ ((1 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = (2 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hwp,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp3 : w ^ ((3 : ℝ) / 2 - 1) = w ^ ((1 : ℝ) / 2) := by
    congr 1; norm_num
  have hsq : (w ^ ((1 : ℝ) / 2)) ^ 2 = w := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwp.le]; norm_num
  have hhalf_ne : w ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hwp _).ne'
  rw [hp3, hp1, hp2]
  field_simp [hwp.ne', hhalf_ne]
  rw [hw_eq]
  ring

/-- **Exact Pointwise `C^1` Liouville Quadratic-Form Identity**:
For `u(t) = w_s(t)^{-1/4} v(ξ(t))` with `ξ'(t) = √(w_s(t))`,
`(u'(t))^2 + (1/4) u(t)^2 = √(w_s(t)) (v'(ξ(t)))^2 + √(w_s(t)) Q̃_s(t) v(ξ(t))^2 + B_s'(t)`. -/
theorem liouville_pointwise_form_identity {s t v' : ℝ} {v ξ : ℝ → ℝ}
    (hξ : HasDerivAt ξ (Real.sqrt (liouvilleWeight s t)) t)
    (hv : HasDerivAt v v' (ξ t)) :
    ∃ u' B' : ℝ,
      HasDerivAt (fun x => liouvilleAmp s x * v (ξ x)) u' t ∧
      HasDerivAt (liouvilleBoundary s v ξ) B' t ∧
      u' ^ 2 + (1 / 4 : ℝ) * (liouvilleAmp s t * v (ξ t)) ^ 2 =
        Real.sqrt (liouvilleWeight s t) * v' ^ 2 +
          Real.sqrt (liouvilleWeight s t) * liouvillePotential s t * (v (ξ t)) ^ 2 + B' := by
  have ha := hasDerivAt_liouvilleAmp s t
  have hvξ : HasDerivAt (fun x => v (ξ x)) (v' * Real.sqrt (liouvilleWeight s t)) t :=
    hv.comp t hξ
  have hu := ha.mul hvξ
  have hc := hasDerivAt_liouvilleCoeff s t
  have hv2 : HasDerivAt (fun x => (v (ξ x)) ^ 2)
      (2 * v (ξ t) * (v' * Real.sqrt (liouvilleWeight s t))) t := by
    convert hvξ.mul hvξ using 1
    · ext x; simp [sq]
    · ring
  have hB := hc.mul hv2
  refine ⟨_, _, hu, hB, ?_⟩
  set y : ℝ := Real.exp (2 * (t - s))
  set w : ℝ := liouvilleWeight s t
  set V : ℝ := v (ξ t)
  have hwp : 0 < w := liouvilleWeight_pos s t
  have hw_eq : w = 1 + y := rfl
  set r : ℝ := w ^ ((1 : ℝ) / 4)
  have hrp : 0 < r := Real.rpow_pos_of_pos hwp _
  have hr4 : r ^ 4 = w := by
    dsimp [r]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hwp.le]; norm_num
  have hsqrt : Real.sqrt w = r ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwp.le]; norm_num
  have hamp : liouvilleAmp s t = r⁻¹ := by
    unfold liouvilleAmp; dsimp [r]; rw [Real.rpow_neg hwp.le]
  have hr5 : w ^ (-(5 / 4 : ℝ)) = (r ^ 5)⁻¹ := by
    dsimp [r]; rw [Real.rpow_neg hwp.le, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hwp.le]; norm_num
  have hr6 : w ^ ((3 : ℝ) / 2) = r ^ 6 := by
    dsimp [r]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hwp.le]; norm_num
  have hr10 : w ^ ((5 : ℝ) / 2) = r ^ 10 := by
    dsimp [r]; rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hwp.le]; norm_num
  unfold liouvillePotential
  change (-(1 / 2 : ℝ) * y * w ^ (-(5 / 4 : ℝ)) * V + liouvilleAmp s t * (v' * Real.sqrt w)) ^ 2 +
      (1 / 4 : ℝ) * (liouvilleAmp s t * V) ^ 2 =
    Real.sqrt w * v' ^ 2 + Real.sqrt w * ((1 + 6 * y) / (4 * (1 + y) ^ 3)) * V ^ 2 +
      (y * (y - 2) / (2 * w ^ ((5 : ℝ) / 2)) * V ^ 2 +
        -(y / (2 * w ^ ((3 : ℝ) / 2))) * (2 * V * (v' * Real.sqrt w)))
  rw [hamp, hr5, hr6, hr10, hsqrt, ← hw_eq]
  field_simp [hrp.ne', hwp.ne']
  rw [← hr4] at hw_eq
  rw [show y = r ^ 4 - 1 by linarith [hw_eq], ← hr4]
  ring

/-- **Integrated Liouville Positivity Shield (`C^1` Quadratic-Form Lower Bound)**:
For any `C^1` compactly supported function `v` vanishing at `ξ(A)` and `ξ(B)` (`A ≤ B`),
the `L²(ℝ)` quadratic form of `-∂_t^2 + 1/4 + λ w_s(t) - U(t)` evaluated on
`u(t) = w_s(t)^{-1/4} v(ξ(t))` strictly dominates the Liouville-transformed 1D quadratic form
`∫_{ξ(A)}^{ξ(B)} (v'(ξ))^2 dξ + ∫_A^B (λ - U(t)/w_s(t)) √(w_s(t)) v(ξ(t))^2 dt`! -/
theorem liouville_quadratic_form_lower_bound {s A B lam : ℝ} (hAB : A ≤ B)
    {U v v' ξ : ℝ → ℝ}
    (hξ : ∀ t ∈ Icc A B, HasDerivAt ξ (Real.sqrt (liouvilleWeight s t)) t)
    (hv : ∀ t ∈ Icc A B, HasDerivAt v (v' (ξ t)) (ξ t))
    (hv' : ContinuousOn v' (ξ '' Icc A B))
    (hU : ContinuousOn U (Icc A B))
    (hvA : v (ξ A) = 0) (hvB : v (ξ B) = 0) :
    ∫ t in A..B,
      ((deriv (fun x => liouvilleAmp s x * v (ξ x)) t) ^ 2 +
        (1 / 4 : ℝ) * (liouvilleAmp s t * v (ξ t)) ^ 2 +
        lam * liouvilleWeight s t * (liouvilleAmp s t * v (ξ t)) ^ 2 -
        U t * (liouvilleAmp s t * v (ξ t)) ^ 2) ≥
      (∫ z in (ξ A)..(ξ B), (v' z) ^ 2) +
        ∫ t in A..B, (lam - U t / liouvilleWeight s t) *
          Real.sqrt (liouvilleWeight s t) * (v (ξ t)) ^ 2 := by
  have hξ_u : ∀ t ∈ uIcc A B, HasDerivAt ξ (Real.sqrt (liouvilleWeight s t)) t := by
    rwa [uIcc_of_le hAB]
  have hv_u : ∀ t ∈ uIcc A B, HasDerivAt v (v' (ξ t)) (ξ t) := by
    rwa [uIcc_of_le hAB]
  have hξ_cont : ContinuousOn ξ (Icc A B) := fun t ht =>
    (hξ t ht).continuousAt.continuousWithinAt
  have hvξ_cont : ContinuousOn (fun t => v (ξ t)) (Icc A B) := fun t ht =>
    ((hv t ht).comp t (hξ t ht)).continuousAt.continuousWithinAt
  have hv'ξ_cont : ContinuousOn (fun t => v' (ξ t)) (Icc A B) :=
    hv'.comp hξ_cont (mapsTo_image ξ (Icc A B))
  have hw_cont : Continuous (liouvilleWeight s) := by
    unfold liouvilleWeight; fun_prop
  have hsqrt_cont : Continuous (fun t => Real.sqrt (liouvilleWeight s t)) :=
    Real.continuous_sqrt.comp hw_cont
  -- Explicit formula for `B'(t)` on `[A, B]`:
  let B' : ℝ → ℝ := fun t =>
    Real.exp (2 * (t - s)) * (Real.exp (2 * (t - s)) - 2) /
      (2 * (liouvilleWeight s t) ^ ((5 : ℝ) / 2)) * (v (ξ t)) ^ 2 +
    -(Real.exp (2 * (t - s)) / (2 * (liouvilleWeight s t) ^ ((3 : ℝ) / 2))) *
      (2 * v (ξ t) * (v' (ξ t) * Real.sqrt (liouvilleWeight s t)))
  have hB_deriv : ∀ t ∈ uIcc A B, HasDerivAt (liouvilleBoundary s v ξ) (B' t) t := by
    intro t ht
    rw [uIcc_of_le hAB] at ht
    have hc := hasDerivAt_liouvilleCoeff s t
    have hvξ : HasDerivAt (fun x => v (ξ x)) (v' (ξ t) * Real.sqrt (liouvilleWeight s t)) t :=
      (hv t ht).comp t (hξ t ht)
    have hv2 : HasDerivAt (fun x => (v (ξ x)) ^ 2)
        (2 * v (ξ t) * (v' (ξ t) * Real.sqrt (liouvilleWeight s t))) t := by
      convert hvξ.mul hvξ using 1
      · ext x; simp [sq]
      · ring
    exact hc.mul hv2
  have hB'_cont : ContinuousOn B' (Icc A B) := by
    dsimp [B']
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.mul ?_ (hvξ_cont.pow 2)
      refine ContinuousOn.div (by fun_prop) ?_ (fun t _ => by have := liouvilleWeight_pos s t; positivity)
      exact continuous_const.continuousOn.mul
        ((hw_cont.continuousOn).rpow_const fun t _ => Or.inl (liouvilleWeight_pos s t).ne')
    · refine ContinuousOn.mul ?_
        ((continuous_const.continuousOn.mul hvξ_cont).mul (hv'ξ_cont.mul hsqrt_cont.continuousOn))
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div (by fun_prop) ?_ (fun t _ => by have := liouvilleWeight_pos s t; positivity)
      exact continuous_const.continuousOn.mul
        ((hw_cont.continuousOn).rpow_const fun t _ => Or.inl (liouvilleWeight_pos s t).ne')
  have hB_int : ∫ t in A..B, B' t = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv
      (hB'_cont.intervalIntegrable_of_Icc hAB)
    rw [hftc]
    unfold liouvilleBoundary
    rw [hvA, hvB]; ring
  -- Pointwise equality on `[A, B]` of the integrand:
  let f_kinetic : ℝ → ℝ := fun t => Real.sqrt (liouvilleWeight s t) * (v' (ξ t)) ^ 2
  let f_shield : ℝ → ℝ := fun t =>
    Real.sqrt (liouvilleWeight s t) * liouvillePotential s t * (v (ξ t)) ^ 2
  let f_pot : ℝ → ℝ := fun t =>
    (lam - U t / liouvilleWeight s t) * Real.sqrt (liouvilleWeight s t) * (v (ξ t)) ^ 2
  have hpt : ∀ t ∈ Icc A B,
      (deriv (fun x => liouvilleAmp s x * v (ξ x)) t) ^ 2 +
        (1 / 4 : ℝ) * (liouvilleAmp s t * v (ξ t)) ^ 2 +
        lam * liouvilleWeight s t * (liouvilleAmp s t * v (ξ t)) ^ 2 -
        U t * (liouvilleAmp s t * v (ξ t)) ^ 2 =
      f_kinetic t + f_shield t + B' t + f_pot t := by
    intro t ht
    obtain ⟨u', B't, hu', hB't, hid⟩ := liouville_pointwise_form_identity (hξ t ht) (hv t ht)
    rw [hu'.deriv]
    have hBeq : B't = B' t := hB't.unique (hB_deriv t (by rwa [uIcc_of_le hAB]))
    rw [hBeq] at hid
    have hamp_sq : (liouvilleAmp s t) ^ 2 = (Real.sqrt (liouvilleWeight s t))⁻¹ := by
      unfold liouvilleAmp
      have hwp := liouvilleWeight_pos s t
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hwp.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hwp.le]
      congr 1; norm_num
    have hpot_id : lam * liouvilleWeight s t * (liouvilleAmp s t * v (ξ t)) ^ 2 -
        U t * (liouvilleAmp s t * v (ξ t)) ^ 2 = f_pot t := by
      dsimp [f_pot]
      rw [mul_pow, hamp_sq]
      have hwp := liouvilleWeight_pos s t
      have hsq : (Real.sqrt (liouvilleWeight s t)) ^ 2 = liouvilleWeight s t :=
        Real.sq_sqrt hwp.le
      have hsq_ne : Real.sqrt (liouvilleWeight s t) ≠ 0 := (Real.sqrt_pos.mpr hwp).ne'
      field_simp [hwp.ne', hsq_ne]
      rw [hsq]
    dsimp [f_kinetic, f_shield] at hid ⊢
    linarith
  have hcongr : ∫ t in A..B,
      ((deriv (fun x => liouvilleAmp s x * v (ξ x)) t) ^ 2 +
        (1 / 4 : ℝ) * (liouvilleAmp s t * v (ξ t)) ^ 2 +
        lam * liouvilleWeight s t * (liouvilleAmp s t * v (ξ t)) ^ 2 -
        U t * (liouvilleAmp s t * v (ξ t)) ^ 2) =
      ∫ t in A..B, (f_kinetic t + f_shield t + B' t + f_pot t) :=
    intervalIntegral.integral_congr fun t ht => hpt t (by rwa [uIcc_of_le hAB] at ht)
  -- Integrability of each piece on `[A, B]`:
  have hint_kin : IntervalIntegrable f_kinetic volume A B :=
    (hsqrt_cont.continuousOn.mul (hv'ξ_cont.pow 2)).intervalIntegrable_of_Icc hAB
  have hQ_cont : Continuous (liouvillePotential s) := by
    unfold liouvillePotential
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    have : 0 < 1 + Real.exp (2 * (t - s)) := liouvilleWeight_pos s t
    positivity
  have hint_shield : IntervalIntegrable f_shield volume A B :=
    ((hsqrt_cont.continuousOn.mul hQ_cont.continuousOn).mul
      (hvξ_cont.pow 2)).intervalIntegrable_of_Icc hAB
  have hint_B' : IntervalIntegrable B' volume A B :=
    hB'_cont.intervalIntegrable_of_Icc hAB
  have hint_pot : IntervalIntegrable f_pot volume A B :=
    (((continuous_const.continuousOn.sub
      (hU.div hw_cont.continuousOn fun t _ => (liouvilleWeight_pos s t).ne')).mul
      hsqrt_cont.continuousOn).mul (hvξ_cont.pow 2)).intervalIntegrable_of_Icc hAB
  -- Change of variables for the kinetic term `∫_A^B (v'(ξ(t)))^2 √(w_s(t)) dt = ∫_{ξ A}^{ξ B} (v' z)^2 dz`:
  have hcov : ∫ t in A..B, f_kinetic t = ∫ z in (ξ A)..(ξ B), (v' z) ^ 2 := by
    have hv'2 : ContinuousOn (fun z => (v' z) ^ 2) (ξ '' uIcc A B) := by
      rw [uIcc_of_le hAB]
      exact fun z hz => (hv' z hz).pow 2
    have hsub := intervalIntegral.integral_comp_mul_deriv' hξ_u
      (hsqrt_cont.continuousOn) hv'2
    have hcomm : ∫ t in A..B, f_kinetic t =
        ∫ t in A..B, v' (ξ t) ^ 2 * Real.sqrt (liouvilleWeight s t) :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hcomm]
    simpa only [Function.comp_apply] using hsub
  -- Positivity of the Liouville shield integral:
  have hshield_nonneg : 0 ≤ ∫ t in A..B, f_shield t :=
    intervalIntegral.integral_nonneg hAB fun t _ => by
      dsimp [f_shield]
      have h1 := Real.sqrt_nonneg (liouvilleWeight s t)
      have h2 := (liouvillePotential_pos s t).le
      positivity
  rw [ge_iff_le, hcongr,
    intervalIntegral.integral_add ((hint_kin.add hint_shield).add hint_B') hint_pot,
    intervalIntegral.integral_add (hint_kin.add hint_shield) hint_B',
    intervalIntegral.integral_add hint_kin hint_shield,
    hB_int, add_zero, hcov]
  linarith

/-! ### 2. Exact Hyperbolic Beta Integral & Semiclassical Constant Identity -/

/-- Textbook semiclassical Lieb–Thirring constant `L_{γ, d}^{cl} = Γ(γ+1) / ((4π)^{d/2} Γ(γ+d/2+1))`. -/
def L_cl (γ : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (γ + 1) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (γ + (d : ℝ) / 2 + 1))

/-- Surface area `|S^{d-1}| = 2 π^{d/2} / Γ(d/2)` of the unit sphere in `ℝ^d`. -/
def sphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

/-- Elementary real Beta integral from Mathlib's `Complex.Gamma_mul_Gamma_eq_betaIntegral`. -/
lemma real_betaIntegral_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hc := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have hcast_beta : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, Complex.ofReal_mul, ← Complex.ofReal_cpow hx0,
      ← Complex.ofReal_cpow hx1]
  rw [hcast_beta, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hc
  have hreal : Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) :=
    Complex.ofReal_injective hc
  have hGpos : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [eq_div_iff hGpos, mul_comm]
  exact hreal.symm

/-- **Exact Hyperbolic Beta Integral**:
For every `γ > 0`, `α > 0`, and `t : ℝ`,
`∫_{-∞}^∞ e^{-2γs} / (1 + e^{2(t - s)})^{γ + α} ds = (1/2) (Γ(γ) Γ(α) / Γ(γ + α)) e^{-2γt}`. -/
theorem hyperbolic_beta_integral {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (t : ℝ) :
    ∫ s : ℝ, Real.exp (-2 * γ * s) / (1 + Real.exp (2 * (t - s))) ^ (γ + α) =
      (1 / 2 : ℝ) * (Real.Gamma γ * Real.Gamma α / Real.Gamma (γ + α)) *
        Real.exp (-2 * γ * t) := by
  let f : ℝ → ℝ := fun s => Real.exp (-2 * γ * s) / (1 + Real.exp (2 * (t - s))) ^ (γ + α)
  let φ : ℝ → ℝ := fun s => (1 + Real.exp (2 * (t - s)))⁻¹
  let φ' : ℝ → ℝ := fun s => 2 * Real.exp (2 * (t - s)) / (1 + Real.exp (2 * (t - s))) ^ 2
  let g : ℝ → ℝ := fun y => y ^ (α - 1) * (1 - y) ^ (γ - 1)
  have hφ_pos : ∀ s, 0 < φ s := fun s => by dsimp [φ]; positivity
  have hφ_lt1 : ∀ s, φ s < 1 := fun s => by
    dsimp [φ]
    rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos (2 * (t - s))]
  have hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => 2 * (t - x)) (-2) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 1 + Real.exp (2 * (t - x)))
        (Real.exp (2 * (t - s)) * (-2)) s := (h1.exp).const_add (1 : ℝ)
    have h3 := h2.inv (by positivity : (1 + Real.exp (2 * (t - s))) ≠ 0)
    convert h3 using 1
    dsimp [φ']; ring
  have hpt : ∀ s : ℝ, f s = (1 / 2 : ℝ) * Real.exp (-2 * γ * t) * (g (φ s) * φ' s) := by
    intro s
    dsimp [f, g, φ, φ']
    set e : ℝ := Real.exp (2 * (t - s))
    have he : 0 < e := Real.exp_pos _
    have hw : 0 < 1 + e := by linarith
    have h1sub : 1 - (1 + e)⁻¹ = e / (1 + e) := by field_simp [hw.ne']; ring
    rw [h1sub, Real.inv_rpow hw.le, Real.div_rpow he.le hw.le]
    have hexp_s : Real.exp (-2 * γ * s) = Real.exp (-2 * γ * t) * e ^ γ := by
      dsimp [e]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp_s]
    have he1 : e ^ (γ - 1) * e = e ^ γ := by
      conv_rhs => rw [show γ = (γ - 1) + 1 by ring]
      rw [Real.rpow_add he, Real.rpow_one]
    have hw1 : (1 + e) ^ (α - 1) * (1 + e) ^ (γ - 1) * (1 + e) ^ 2 = (1 + e) ^ (γ + α) := by
      rw [← Real.rpow_add hw, ← Real.rpow_natCast (1 + e) 2, ← Real.rpow_add hw]
      congr 1; ring
    have hw1_ne : (1 + e) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
    have hw2_ne : (1 + e) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
    have hw3_ne : (1 + e) ^ (γ + α) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
    rw [← hw1, ← he1]
    field_simp [hw.ne', hw1_ne, hw2_ne]
  -- Finite interval substitution on `[-n, n]`:
  have hinterval : ∀ a b : ℝ, a ≤ b →
      ∫ s in a..b, f s =
        (1 / 2 : ℝ) * Real.exp (-2 * γ * t) * ∫ y in (φ a)..(φ b), g y := by
    intro a b hab
    have hcongr : ∫ s in a..b, f s =
        (1 / 2 : ℝ) * Real.exp (-2 * γ * t) * ∫ s in a..b, g (φ s) * φ' s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => hpt s
    rw [hcongr]
    congr 1
    have hφ'_cont : ContinuousOn φ' (uIcc a b) := by
      dsimp [φ']
      exact (Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)).continuousOn
    have hg_cont : ContinuousOn g (φ '' uIcc a b) := by
      intro y hy
      rcases hy with ⟨s, _, rfl⟩
      have hy0 : 0 < φ s := hφ_pos s
      have hy1 : 0 < 1 - φ s := by linarith [hφ_lt1 s]
      have h1 : ContinuousAt (fun x : ℝ => x ^ (α - 1)) (φ s) :=
        Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne')
      have h2 : ContinuousAt (fun x : ℝ => (1 - x) ^ (γ - 1)) (φ s) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hy1.ne')).comp
          (continuous_const.sub continuous_id).continuousAt
      exact (h1.mul h2).continuousWithinAt
    exact intervalIntegral.integral_comp_mul_deriv' (fun s _ => hφ_deriv s) hφ'_cont hg_cont
  -- Limits of `φ (-n) → 0` and `φ n → 1`:
  have hφ_bot : Tendsto (fun n : ℕ => φ (-(n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (t - (-(n : ℝ)))) atTop atTop := by
      have : (fun n : ℕ => 2 * (t - (-(n : ℝ)))) = fun n : ℕ => 2 * (n : ℝ) + 2 * t := by
        ext n; ring
      rw [this]
      exact Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => 1 + Real.exp (2 * (t - (-(n : ℝ))))) atTop atTop := by
      refine Filter.tendsto_atTop.2 fun b => ?_
      filter_upwards [(Real.tendsto_exp_atTop.comp h1).eventually
        (Filter.eventually_ge_atTop (b - 1))] with n hn
      simp only [Function.comp_apply] at hn
      linarith
    exact tendsto_inv_atTop_zero.comp h2
  have hφ_top : Tendsto (fun n : ℕ => φ (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (t - (n : ℝ))) atTop atBot := by
      have : (fun n : ℕ => 2 * (t - (n : ℝ))) = fun n : ℕ => (-2) * (n : ℝ) + 2 * t := by
        ext n; ring
      rw [this]
      exact Filter.Tendsto.atBot_add
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => 1 + Real.exp (2 * (t - (n : ℝ)))) atTop (𝓝 (1 + 0)) :=
      (Real.tendsto_exp_atBot.comp h1).const_add (1 : ℝ)
    rw [add_zero] at h2
    simpa [φ] using h2.inv₀ one_ne_zero
  -- Beta integrand `g` is `IntervalIntegrable` on `[0, 1]`:
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hc := Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (γ : ℂ))
      (by simpa using hα) (by simpa using hγ)
    have hre : IntervalIntegrable (fun x : ℝ =>
        ((x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((γ : ℂ) - 1)).re) volume 0 1 :=
      ⟨hc.1.re, hc.2.re⟩
    refine hre.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    dsimp [g]
    have hcast : ((x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((γ : ℂ) - 1)) =
        ((x ^ (α - 1) * (1 - x) ^ (γ - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, Complex.ofReal_mul, ← Complex.ofReal_cpow hx0,
        ← Complex.ofReal_cpow hx1]
    rw [hcast, Complex.ofReal_re]
  -- Continuity of `u ↦ ∫ y in 0..u, g y` on `[0, 1]` gives convergence of `∫_{φ(-n)}^{φ(n)} g`:
  have hg_cont_int : ContinuousOn (fun u => ∫ y in (0 : ℝ)..u, g y) (Icc 0 1) := by
    have hg_uIcc : IntegrableOn g (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hg_int
    have h := intervalIntegral.continuousOn_primitive_interval hg_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have hlim_beta : Tendsto (fun n : ℕ => ∫ y in (φ (-(n : ℝ)))..(φ (n : ℝ)), g y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, g y)) := by
    have hsplit : ∀ n : ℕ, ∫ y in (φ (-(n : ℝ)))..(φ (n : ℝ)), g y =
        (∫ y in (0 : ℝ)..(φ (n : ℝ)), g y) - (∫ y in (0 : ℝ)..(φ (-(n : ℝ))), g y) := by
      intro n
      have h1 : IntervalIntegrable g volume 0 (φ (-(n : ℝ))) :=
        hg_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨(hφ_pos _).le, (hφ_lt1 _).le⟩)))
      have h2 : IntervalIntegrable g volume (φ (-(n : ℝ))) (φ (n : ℝ)) :=
        hg_int.mono_set (uIcc_subset_uIcc
          (mem_uIcc.mpr (Or.inl ⟨(hφ_pos _).le, (hφ_lt1 _).le⟩))
          (mem_uIcc.mpr (Or.inl ⟨(hφ_pos _).le, (hφ_lt1 _).le⟩)))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    simp_rw [hsplit]
    have htop_lim : Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..(φ (n : ℝ)), g y) atTop
        (𝓝 (∫ y in (0 : ℝ)..1, g y)) :=
      (hg_cont_int.continuousWithinAt (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_top
          (Eventually.of_forall fun n => ⟨(hφ_pos _).le, (hφ_lt1 _).le⟩))
    have hbot_lim : Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..(φ (-(n : ℝ))), g y) atTop
        (𝓝 (∫ y in (0 : ℝ)..0, g y)) :=
      (hg_cont_int.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_bot
          (Eventually.of_forall fun n => ⟨(hφ_pos _).le, (hφ_lt1 _).le⟩))
    rw [intervalIntegral.integral_same] at hbot_lim
    simpa only [sub_zero] using htop_lim.sub hbot_lim
  -- Combine with `integrable_of_intervalIntegral_norm_tendsto` and `intervalIntegral_tendsto_integral`:
  set I : ℝ := (1 / 2 : ℝ) * Real.exp (-2 * γ * t) * ∫ y in (0 : ℝ)..1, g y
  have hf_cont : Continuous f := by
    dsimp [f]
    refine Continuous.div (by fun_prop) ?_ (fun s => by positivity)
    exact Continuous.rpow_const (by fun_prop) (fun s => Or.inl (by positivity))
  have hf_nonneg : ∀ s, 0 ≤ f s := fun s => by dsimp [f]; positivity
  have hlim_f : Tendsto (fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), f s) atTop (𝓝 I) := by
    have heq : (fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), f s) =
        fun n : ℕ => (1 / 2 : ℝ) * Real.exp (-2 * γ * t) *
          ∫ y in (φ (-(n : ℝ)))..(φ (n : ℝ)), g y := by
      ext n
      exact hinterval (-(n : ℝ)) (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [heq]
    exact hlim_beta.const_mul _
  have hlim_norm : Tendsto (fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), ‖f s‖) atTop (𝓝 I) := by
    have heq : (fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), ‖f s‖) =
        fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), f s := by
      ext n
      exact intervalIntegral.integral_congr fun s _ => Real.norm_of_nonneg (hf_nonneg s)
    rwa [heq]
  have ha_bot : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hf_int : Integrable f volume :=
    integrable_of_intervalIntegral_norm_tendsto I
      (fun n => hf_cont.integrableOn_Ioc) ha_bot hb_top hlim_norm
  have hlim_full := intervalIntegral_tendsto_integral hf_int ha_bot hb_top
  have hEq : ∫ s : ℝ, f s = I := tendsto_nhds_unique hlim_full hlim_f
  rw [hEq]
  dsimp [I, g]
  rw [real_betaIntegral_eq hα hγ, mul_comm (Real.Gamma α) (Real.Gamma γ), add_comm α γ]
  ring

/-- Integrability of the hyperbolic Beta kernel `s ↦ e^{-2γs} / (1 + e^{2(t - s)})^{γ + α}` on `ℝ`. -/
theorem hyperbolic_beta_integrable {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (t : ℝ) :
    Integrable (fun s : ℝ => Real.exp (-2 * γ * s) / (1 + Real.exp (2 * (t - s))) ^ (γ + α))
      volume := by
  have hval := hyperbolic_beta_integral hγ hα t
  by_contra hnot
  rw [integral_undef hnot] at hval
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (Real.Gamma γ * Real.Gamma α / Real.Gamma (γ + α)) *
      Real.exp (-2 * γ * t) := by
    have h1 := Real.Gamma_pos_of_pos hγ
    have h2 := Real.Gamma_pos_of_pos hα
    have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < γ + α)
    positivity
  linarith

/-- Exact dimensional Gamma product identity `Γ((d-1)/2) Γ(d/2) = (√π / 2^{d-2}) (d - 2)!` for `d ≥ 3`. -/
lemma gamma_half_prod (d : ℕ) (hd : 3 ≤ d) :
    Real.Gamma (((d : ℝ) - 1) / 2) * Real.Gamma ((d : ℝ) / 2) =
      Real.sqrt Real.pi / (2 : ℝ) ^ (d - 2) * (Nat.factorial (d - 2) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  induction k with
  | zero =>
    norm_num
    have h32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [h32]; ring
  | succ k ih =>
    have hstep1 : (((k + 1 + 3 : ℕ) : ℝ) / 2) = (((k + 3 : ℕ) : ℝ) - 1) / 2 + 1 := by
      push_cast; ring
    have hstep2 : (((k + 1 + 3 : ℕ) : ℝ) - 1) / 2 = ((k + 3 : ℕ) : ℝ) / 2 := by
      push_cast; ring
    have hpos : (((k + 3 : ℕ) : ℝ) - 1) / 2 ≠ 0 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
    rw [hstep1, hstep2, Real.Gamma_add_one hpos]
    have hrearr :
        Real.Gamma (((k + 3 : ℕ) : ℝ) / 2) *
          ((((k + 3 : ℕ) : ℝ) - 1) / 2 * Real.Gamma ((((k + 3 : ℕ) : ℝ) - 1) / 2)) =
        ((((k + 3 : ℕ) : ℝ) - 1) / 2) *
          (Real.Gamma ((((k + 3 : ℕ) : ℝ) - 1) / 2) * Real.Gamma (((k + 3 : ℕ) : ℝ) / 2)) := by
      ring
    rw [hrearr, ih (by omega)]
    have hsub1 : k + 1 + 3 - 2 = (k + 3 - 2) + 1 := by omega
    rw [hsub1, pow_succ, Nat.factorial_succ]
    have hsub2 : k + 3 - 2 = k + 1 := by omega
    rw [hsub2]
    push_cast
    ring

/-- **Exact Semiclassical Constant Identity (ALL `d ≥ 3, γ > 0`)**:
The product of all normalization factors from the Choquet integral, hyperbolic foliation,
supercritical 1D sharp Lieb–Thirring constant `L_{γ + (d-1)/2, 1}^{cl}`, and hyperbolic Beta
integral equals `L_{γ, d}^{cl} * |S^{d-1}|` identically! -/
theorem semiclassical_constant_identity {d : ℕ} (hd : 3 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    (1 / (Nat.factorial (d - 2) : ℝ)) *
      (2 * γ / (γ + ((d : ℝ) - 1) / 2)) *
      L_cl (γ + ((d : ℝ) - 1) / 2) 1 *
      ((1 / 2 : ℝ) * (Real.Gamma γ * Real.Gamma (((d : ℝ) - 1) / 2) /
        Real.Gamma (γ + ((d : ℝ) - 1) / 2))) =
      L_cl γ d * sphereArea d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hgt : 0 < γ + ((d : ℝ) - 1) / 2 := by linarith
  have hGγ : Real.Gamma (γ + 1) = γ * Real.Gamma γ := Real.Gamma_add_one hγ.ne'
  have hGgt : Real.Gamma (γ + ((d : ℝ) - 1) / 2 + 1) =
      (γ + ((d : ℝ) - 1) / 2) * Real.Gamma (γ + ((d : ℝ) - 1) / 2) :=
    Real.Gamma_add_one hgt.ne'
  have hGgt_ne : Real.Gamma (γ + ((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hgt).ne'
  have hGd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGden_ne : Real.Gamma (γ + (d : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4pi_1 : (4 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
    rw [Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4pi_d : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ d * Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) hpi_pos.le]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
    rw [this, Real.rpow_natCast]
  have hgamma_d := gamma_half_prod d hd
  have h2pow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 2) * 4 := by
    have : d = (d - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hgamma_d' : Real.Gamma (((d : ℝ) - 1) / 2) =
      Real.sqrt Real.pi / (2 : ℝ) ^ (d - 2) * (Nat.factorial (d - 2) : ℝ) /
        Real.Gamma ((d : ℝ) / 2) := by
    rw [eq_div_iff hGd_ne]
    exact hgamma_d
  unfold L_cl sphereArea
  have hexp_eq : γ + ((d : ℝ) - 1) / 2 + (1 : ℕ) / 2 + 1 = γ + (d : ℝ) / 2 + 1 := by
    push_cast; ring
  rw [hexp_eq, hGgt, hGγ, h4pi_1, h4pi_d, h2pow, hgamma_d']
  set c : ℝ := γ + ((d : ℝ) - 1) / 2
  set Ggt : ℝ := Real.Gamma c
  have hc_ne : c ≠ 0 := hgt.ne'
  have hGgt_ne' : Ggt ≠ 0 := hGgt_ne
  have hfac_ne : (Nat.factorial (d - 2) : ℝ) ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hpid_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ (d - 2) ≠ 0 := by positivity
  field_simp [hfac_ne, hc_ne, hGgt_ne', hGd_ne, hGden_ne, hsqrt_ne, hpid_ne, h2_ne]
  ring

/-- Explicit evaluation: `L_{1, 3}^{cl} = 1 / (15 π²)`. -/
theorem L_cl_one_three : L_cl 1 3 = 1 / (15 * Real.pi ^ 2) := by
  unfold L_cl
  have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG72 : Real.Gamma ((1 : ℝ) + (3 : ℕ) / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (1 : ℝ) + (3 : ℕ) / 2 + 1 = (5 / 2 : ℝ) + 1 := by push_cast; norm_num
    have h2 : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
    have h3 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      h3, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h4pi32 : (4 * Real.pi) ^ (((3 : ℕ) : ℝ) / 2) = 8 * Real.pi * Real.sqrt Real.pi := by
    push_cast
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by positivity : (0 : ℝ) < 4 * Real.pi), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [hG2, hG72, h4pi32]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne, hsqrt_ne]
  exact hsq.symm

/-- Explicit evaluation: `|S^2| = 4 π`. -/
theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  unfold sphereArea
  have hG32 : Real.Gamma (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    push_cast
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi32 : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    push_cast
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hG32, hpi32]
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq_ne]
  ring

/-- Exact Laptev–Weidl dimensional lifting identity: `L_{γ + d₂/2, d₁}^{cl} * L_{γ, d₂}^{cl} = L_{γ, d₁ + d₂}^{cl}`. -/
theorem L_cl_lifting_identity {d₁ d₂ : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    L_cl (γ + (d₂ : ℝ) / 2) d₁ * L_cl γ d₂ = L_cl γ (d₁ + d₂) := by
  unfold L_cl
  have hG_ne : Real.Gamma (γ + (d₂ : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (4 * Real.pi) ^ ((d₁ : ℝ) / 2) * (4 * Real.pi) ^ ((d₂ : ℝ) / 2) =
      (4 * Real.pi) ^ (((d₁ + d₂ : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 4 * Real.pi)]
    congr 1; push_cast; ring
  have hexp : γ + (d₂ : ℝ) / 2 + (d₁ : ℝ) / 2 + 1 = γ + ((d₁ + d₂ : ℕ) : ℝ) / 2 + 1 := by
    push_cast; ring
  rw [hexp, ← hpow]
  have h1 : (4 * Real.pi) ^ ((d₁ : ℝ) / 2) ≠ 0 := by positivity
  have h2 : (4 * Real.pi) ^ ((d₂ : ℝ) / 2) ≠ 0 := by positivity
  have h4 : Real.Gamma (γ + ((d₁ + d₂ : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG_ne, h1, h2, h4]

end RadialLiebThirring
