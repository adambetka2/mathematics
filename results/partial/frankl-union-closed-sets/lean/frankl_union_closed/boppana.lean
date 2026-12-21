module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# The Golden-Ratio Binary Entropy Inequality (Boppana 2023 / Alweiss–Huang–Sellke 2022)

This module proves the sharp 2-variable binary entropy inequality underlying the
`(3 - √5) / 2 ≈ 0.381966` lower bound on Frankl's Union-Closed Sets Conjecture:

For all `u, v ∈ [0, 1]`,
```
  cPhi * (u * binEnt v + v * binEnt u) ≤ binEnt (u * v)
```
where `phi = (1 + √5) / 2` is the golden ratio, `cPhi = phi / 2`, and
`binEnt x = -x log x - (1 - x) log (1 - x)` (for `x ∈ (0, 1)`, `0` otherwise).

## Exact Analytic Proof Architecture (Zero Numerical Grids)
1. **Boundary cases (`u ∈ {0, 1}` or `v ∈ {0, 1}`):** immediate from `binEnt 0 = binEnt 1 = 0`
   and `cPhi < 1`.
2. **Log-coordinate concavity reduction (`u, v ∈ (0, 1)`):** setting `x = -log u > 0`,
   `y = -log v > 0`, and `f(x) = e^x * binEnt(e^{-x}) = x - (e^x - 1) log(1 - e^{-x})`,
   the inequality becomes `cPhi * (f x + f y) ≤ f (x + y)`. Direct differentiation gives
   `f'(x) = -e^x log(1 - e^{-x})` and `f''(x) ≤ 0` on `(0, ∞)` (via `log w ≤ w - 1`), so
   `f` is concave on `(0, ∞)` and `f x + f y ≤ 2 f ((x + y)/2)`.
3. **1-variable reduction (`g(z) := f(2z) - phi * f(z) ≥ 0` on `(0, ∞)`):**
   - `g'(z) = e^{2z} ψ(e^{-z})` where `ψ(t) = (phi * t - 2) log(1 - t) - 2 log(1 + t)`.
   - Exact zeros `g(log phi) = 0`, `ψ(0) = 0`, `ψ'(0) = 0`, `ψ(1/phi) = 0`.
   - Exact strict inequality `ψ'(1/phi) = -2 phi log phi + (3 - phi) < 0` via the elementary
     bound `2(u - 1)/(u + 1) ≤ log u` for `u ≥ 1`, yielding `ψ'(1/phi) ≤ -(√5 - 2)/phi < 0`.
   - Second derivative `ψ''(t) = P(t) / ((1 - t)^2 (1 + t)^2)` where
     `P(t) = (4 - 2 phi) - 3 phi t + 4 t^2 + phi t^3` is strictly convex on `[0, 1]` with
     `P(0) > 0`, `P(1/2) < 0`, `P(1/phi) < 0`, `P(1) > 0`, yielding two roots `0 < r₁ < 1/phi < r₂ < 1`.
   - Monotonicity and convexity of `ψ` establish `ψ > 0` on `(0, 1/phi)` (so `g(z) ≥ g(log phi) = 0`
     for `z ≥ log phi`), while on `(1/phi, 1)`, `ψ` is negative on `(1/phi, r₂]` and strictly convex
     on `[r₂, 1)`, hence changes sign at most once; combined with `lim_{z → 0⁺} g(z) = 0` and
     `g(log phi) = 0`, this yields `g(z) ≥ 0` for all `z > 0`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace FranklUnionClosed

open Real Set Filter Topology

/-! ## 1. Binary Entropy and Golden Ratio Constants -/

/-- Natural-logarithm binary entropy on `[0, 1]`, extended by `0` outside `(0, 1)`. -/
def binEnt (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0 else -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- The golden ratio `φ = (1 + √5) / 2`. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The Boppana–AHS entropy constant `c_φ = φ / 2 = (1 + √5) / 4`. -/
def cPhi : ℝ := phi / 2

/-- The Gilmer–AHS–Boppana abundance threshold `(3 - √5) / 2 = 1 - 1/φ ≈ 0.381966`. -/
def goldenThreshold : ℝ := (3 - Real.sqrt 5) / 2

/-! ### Golden Ratio Algebraic Identities -/

lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < 5 := by norm_num
  have := Real.sqrt_lt_sqrt (by positivity) h
  simpa using this

lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have h : (5 : ℝ) < 3 ^ 2 := by norm_num
  have := Real.sqrt_lt_sqrt (by positivity) h
  simpa using this

lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

lemma phi_pos : 0 < phi := by
  unfold phi
  linarith [sqrt_five_gt_two]

lemma one_lt_phi : 1 < phi := by
  unfold phi
  linarith [sqrt_five_gt_two]

lemma phi_lt_two : phi < 2 := by
  unfold phi
  linarith [sqrt_five_lt_three]

lemma cPhi_pos : 0 < cPhi := by
  unfold cPhi
  linarith [phi_pos]

lemma cPhi_lt_one : cPhi < 1 := by
  unfold cPhi
  linarith [phi_lt_two]

lemma two_mul_cPhi : 2 * cPhi = phi := by
  unfold cPhi
  ring

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 := sqrt_five_sq
  nlinarith

lemma inv_phi_eq : 1 / phi = phi - 1 := by
  have hpos : phi ≠ 0 := phi_pos.ne'
  field_simp [hpos]
  linarith [phi_sq]

lemma inv_phi_pos : 0 < 1 / phi := by
  exact div_pos one_pos phi_pos

lemma inv_phi_lt_one : 1 / phi < 1 := by
  rw [div_lt_one phi_pos]
  exact one_lt_phi

lemma one_sub_inv_phi : 1 - 1 / phi = 1 / phi ^ 2 := by
  have hpos : phi ≠ 0 := phi_pos.ne'
  field_simp [hpos]
  linarith [phi_sq]

lemma one_add_inv_phi : 1 + 1 / phi = phi := by
  have hpos : phi ≠ 0 := phi_pos.ne'
  field_simp [hpos]
  linarith [phi_sq]

lemma goldenThreshold_eq_one_sub_inv_phi : goldenThreshold = 1 - 1 / phi := by
  unfold goldenThreshold
  rw [inv_phi_eq]
  unfold phi
  ring

lemma phi_mul_one_sub_goldenThreshold : phi * (1 - goldenThreshold) = 1 := by
  rw [goldenThreshold_eq_one_sub_inv_phi]
  have hpos : phi ≠ 0 := phi_pos.ne'
  field_simp [hpos]
  ring

lemma goldenThreshold_pos : 0 < goldenThreshold := by
  unfold goldenThreshold
  linarith [sqrt_five_lt_three]

lemma goldenThreshold_lt_half : goldenThreshold < 1 / 2 := by
  unfold goldenThreshold
  linarith [sqrt_five_gt_two]

/-! ### Basic Properties of `binEnt` -/

lemma binEnt_eq_negMulLog {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEnt x = Real.negMulLog x + Real.negMulLog (1 - x) := by
  unfold binEnt Real.negMulLog
  split_ifs with h
  · rcases h with h0 | h1
    · have hx : x = 0 := le_antisymm h0 hx0
      simp [hx]
    · have hx : x = 1 := le_antisymm hx1 h1
      simp [hx]
  · ring

@[simp] lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

@[simp] lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    push Not at h2
    rcases h1 with h1 | h1 <;> linarith
  · exfalso
    push Not at h1
    rcases h2 with h2 | h2 <;> linarith
  · rw [sub_sub_cancel]; ring

lemma binEnt_nonneg (x : ℝ) : 0 ≤ binEnt x := by
  unfold binEnt
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have h1 : 0 ≤ Real.negMulLog x := Real.negMulLog_nonneg h.1.le h.2.le
    have h2 : 0 ≤ Real.negMulLog (1 - x) := Real.negMulLog_nonneg (by linarith) (by linarith)
    unfold Real.negMulLog at h1 h2
    linarith

lemma binEnt_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  unfold binEnt
  have h : ¬(x ≤ 0 ∨ 1 ≤ x) := by push Not; exact ⟨hx0, hx1⟩
  simp [h]

/-! ## 2. Elementary Padé Lower Bound `2(u - 1)/(u + 1) ≤ log u` -/

private lemma two_mul_sub_div_add_le_log {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) / (u + 1) ≤ Real.log u := by
  let h : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt h ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [mem_Ici.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ici.mp ht]
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun x => 2 * (x - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun x => x + 1) 1 t := (hasDerivAt_id t).add_const (1 : ℝ)
    have hq : HasDerivAt (fun x => 2 * (x - 1) / (x + 1))
        ((2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2) t := h2.div h3 ht1
    convert h1.sub hq using 1
    field_simp [ht0, ht1]
    ring
  have hmono : MonotoneOn h (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have ht_pos : 0 < t := by linarith [mem_Ici.mp (interior_subset ht)]
      positivity
  have h0 : h 1 ≤ h u := hmono (le_rfl : (1 : ℝ) ≤ 1) hu hu
  simp only [h, Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

/-! ## 3. Log-Coordinate Transform `f` and Its Concavity on `(0, ∞)` -/

/-- `f(x) = e^x * binEnt(e^{-x}) = x - (e^x - 1) * log(1 - e^{-x})` for `x > 0`. -/
private def fLog (x : ℝ) : ℝ :=
  x - (Real.exp x - 1) * Real.log (1 - Real.exp (-x))

/-- Derivative `f'(x) = -e^x * log(1 - e^{-x})`. -/
private def fLog' (x : ℝ) : ℝ :=
  -Real.exp x * Real.log (1 - Real.exp (-x))

private lemma fLog_eq_exp_mul_binEnt {x : ℝ} (hx : 0 < x) :
    fLog x = Real.exp x * binEnt (Real.exp (-x)) := by
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [binEnt_of_mem_Ioo hexp_pos hexp_lt, Real.log_exp]
  unfold fLog
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    x - (Real.exp x - 1) * Real.log (1 - Real.exp (-x))
        = Real.exp x * (-Real.exp (-x) * -x) -
            Real.exp x * ((1 - Real.exp (-x)) * Real.log (1 - Real.exp (-x))) := by
          have h1 : Real.exp x * (-Real.exp (-x) * -x) = x := by
            calc Real.exp x * (-Real.exp (-x) * -x)
                = (Real.exp x * Real.exp (-x)) * x := by ring
              _ = x := by rw [hmul, one_mul]
          have h2 : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
            calc Real.exp x * (1 - Real.exp (-x))
                = Real.exp x - Real.exp x * Real.exp (-x) := by ring
              _ = Real.exp x - 1 := by rw [hmul]
          rw [h1, ← mul_assoc, h2]
    _ = Real.exp x * (-Real.exp (-x) * -x - (1 - Real.exp (-x)) * Real.log (1 - Real.exp (-x))) := by
          ring

private lemma hasDerivAt_fLog {x : ℝ} (hx : 0 < x) : HasDerivAt fLog (fLog' x) x := by
  have h1m_pos : 0 < 1 - Real.exp (-x) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]
  have h1m_ne : 1 - Real.exp (-x) ≠ 0 := h1m_pos.ne'
  have h_neg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).fun_neg
  have h_em : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x h_neg
  have h_1me : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub h_em
  have h_log : HasDerivAt (fun t => Real.log (1 - Real.exp (-t)))
      (Real.exp (-x) / (1 - Real.exp (-x))) x :=
    h_1me.log h1m_ne
  have h_ep : HasDerivAt (fun t => Real.exp t - 1) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).sub_const (1 : ℝ)
  have h_full : HasDerivAt fLog
      (1 - (Real.exp x * Real.log (1 - Real.exp (-x)) +
        (Real.exp x - 1) * (Real.exp (-x) / (1 - Real.exp (-x))))) x :=
    (hasDerivAt_id x).fun_sub (h_ep.fun_mul h_log)
  refine h_full.congr_deriv ?_
  unfold fLog'
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hnum : (Real.exp x - 1) * Real.exp (-x) = 1 - Real.exp (-x) := by
    calc (Real.exp x - 1) * Real.exp (-x)
        = Real.exp x * Real.exp (-x) - Real.exp (-x) := by ring
      _ = 1 - Real.exp (-x) := by rw [hmul]
  field_simp [h1m_ne]
  nlinarith [hnum]

private lemma hasDerivAt_fLog' {x : ℝ} (hx : 0 < x) :
    HasDerivAt fLog' (-Real.exp x * Real.log (1 - Real.exp (-x)) - 1 / (1 - Real.exp (-x))) x := by
  have h1m_pos : 0 < 1 - Real.exp (-x) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]
  have h1m_ne : 1 - Real.exp (-x) ≠ 0 := h1m_pos.ne'
  have h_neg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).fun_neg
  have h_em : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x h_neg
  have h_1me : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub h_em
  have h_log : HasDerivAt (fun t => Real.log (1 - Real.exp (-t)))
      (Real.exp (-x) / (1 - Real.exp (-x))) x := h_1me.log h1m_ne
  have h_nep : HasDerivAt (fun t => -Real.exp t) (-Real.exp x) x := (Real.hasDerivAt_exp x).fun_neg
  have h_prod : HasDerivAt fLog'
      (-Real.exp x * Real.log (1 - Real.exp (-x)) +
        (-Real.exp x) * (Real.exp (-x) / (1 - Real.exp (-x)))) x :=
    h_nep.fun_mul h_log
  refine h_prod.congr_deriv ?_
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1m_ne]
  linear_combination -hmul

private lemma fLog_second_deriv_nonpos {x : ℝ} (hx : 0 < x) :
    -Real.exp x * Real.log (1 - Real.exp (-x)) - 1 / (1 - Real.exp (-x)) ≤ 0 := by
  set t := Real.exp (-x)
  have ht_pos : 0 < t := Real.exp_pos (-x)
  have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have h1mt_pos : 0 < 1 - t := by linarith
  have hw_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr h1mt_pos
  have hlog : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos hw_pos
  rw [Real.log_inv] at hlog
  have hkey : -Real.log (1 - t) ≤ t / (1 - t) := by
    have hsub : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp [h1mt_pos.ne']
      ring
    linarith
  have hmul : Real.exp x * t = 1 := by
    simp only [t, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hstep : Real.exp x * (-Real.log (1 - t)) ≤ Real.exp x * (t / (1 - t)) :=
    mul_le_mul_of_nonneg_left hkey (Real.exp_pos x).le
  have hrhs : Real.exp x * (t / (1 - t)) = 1 / (1 - t) := by
    rw [← mul_div_assoc, hmul]
  linarith

private lemma concaveOn_fLog : ConcaveOn ℝ (Ioi (0 : ℝ)) fLog := by
  have hanti : AntitoneOn fLog' (Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact fun x hx => (hasDerivAt_fLog' hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hasDerivAt_fLog' (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      rw [(hasDerivAt_fLog' hx').deriv]
      exact fLog_second_deriv_nonpos hx'
  have hanti' : AntitoneOn (deriv fLog) (interior (Ioi (0 : ℝ))) := by
    intro x hx y hy hxy
    have hx' : 0 < x := interior_subset hx
    have hy' : 0 < y := interior_subset hy
    rw [(hasDerivAt_fLog hx').deriv, (hasDerivAt_fLog hy').deriv]
    exact hanti hx' hy' hxy
  exact hanti'.concaveOn_of_deriv (convex_Ioi 0)
    (fun x hx => (hasDerivAt_fLog hx).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_fLog (interior_subset hx)).differentiableAt.differentiableWithinAt)

/-! ## 4. The 1-Variable Reduction `g(z) = f(2z) - φ f(z) ≥ 0` -/

/-- `g(z) = f(2z) - φ f(z)`. -/
private def gLog (z : ℝ) : ℝ := fLog (2 * z) - phi * fLog z

/-- Auxiliary function `ψ(t) = (φ t - 2) log(1 - t) - 2 log(1 + t)` on `[0, 1)`. -/
private def psi (t : ℝ) : ℝ := (phi * t - 2) * Real.log (1 - t) - 2 * Real.log (1 + t)

/-- First derivative `ψ'(t) = φ log(1 - t) + φ + (2 - φ)/(1 - t) - 2/(1 + t)`. -/
private def dpsi (t : ℝ) : ℝ :=
  phi * Real.log (1 - t) + phi + (2 - phi) / (1 - t) - 2 / (1 + t)

/-- Cubic numerator `P(t) = (4 - 2φ) - 3φ t + 4 t^2 + φ t^3` of `ψ''(t)`. -/
private def polyP (t : ℝ) : ℝ :=
  (4 - 2 * phi) - 3 * phi * t + 4 * t ^ 2 + phi * t ^ 3

/-- Derivative `P'(t) = -3φ + 8t + 3φ t^2`. -/
private def dpolyP (t : ℝ) : ℝ :=
  -3 * phi + 8 * t + 3 * phi * t ^ 2

private lemma hasDerivAt_polyP (t : ℝ) : HasDerivAt polyP (dpolyP t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (4 - 2 * phi) - 3 * phi * x) (0 - 3 * phi * 1) t :=
    (hasDerivAt_const t (4 - 2 * phi)).fun_sub ((hasDerivAt_id t).const_mul (3 * phi))
  have h2 : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (4 * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul 4
  have h3 : HasDerivAt (fun x : ℝ => phi * x ^ 3) (phi * (3 * t ^ 2)) t :=
    (hasDerivAt_pow 3 t).const_mul phi
  have hfull : HasDerivAt polyP ((0 - 3 * phi * 1 + 4 * (2 * t ^ 1)) + phi * (3 * t ^ 2)) t :=
    (h1.fun_add h2).fun_add h3
  refine hfull.congr_deriv ?_
  unfold dpolyP
  ring

private lemma hasDerivAt_dpolyP (t : ℝ) : HasDerivAt dpolyP (8 + 6 * phi * t) t := by
  have h1 : HasDerivAt (fun x : ℝ => -3 * phi + 8 * x) (0 + 8 * 1) t :=
    (hasDerivAt_const t (-3 * phi)).fun_add ((hasDerivAt_id t).const_mul 8)
  have h2 : HasDerivAt (fun x : ℝ => 3 * phi * x ^ 2) (3 * phi * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul (3 * phi)
  have hfull : HasDerivAt dpolyP (0 + 8 * 1 + 3 * phi * (2 * t ^ 1)) t :=
    h1.fun_add h2
  refine hfull.congr_deriv ?_
  ring

private lemma strictConvexOn_polyP : StrictConvexOn ℝ (Icc (0 : ℝ) 1) polyP := by
  have hmono : StrictMonoOn dpolyP (Ioo (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · exact fun t _ => (hasDerivAt_dpolyP t).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := interior_subset ht
      rw [(hasDerivAt_dpolyP t).deriv]
      have hphi := phi_pos
      nlinarith [ht'.1]
  have hmono' : StrictMonoOn (deriv polyP) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_polyP x).deriv, (hasDerivAt_polyP y).deriv]
    exact hmono hx hy hxy
  exact hmono'.strictConvexOn_of_deriv (convex_Icc 0 1)
    (fun t _ => (hasDerivAt_polyP t).continuousAt.continuousWithinAt)

private lemma polyP_zero_pos : 0 < polyP 0 := by
  unfold polyP
  linarith [phi_lt_two]

private lemma polyP_half_neg : polyP (1 / 2) < 0 := by
  unfold polyP phi
  have h5 : (53 : ℝ) ^ 2 < (27 * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, sqrt_five_sq]
    norm_num
  have hlt : (53 : ℝ) < 27 * Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

private lemma polyP_inv_phi_neg : polyP (1 / phi) < 0 := by
  unfold polyP
  rw [inv_phi_eq]
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  have hval : (4 - 2 * phi) - 3 * phi * (phi - 1) + 4 * (phi - 1) ^ 2 + phi * (phi - 1) ^ 3 =
      11 - 7 * phi := by
    linear_combination (phi ^ 2 - 2 * phi + 3) * hsq
  rw [hval]
  unfold phi
  have h5 : (15 : ℝ) ^ 2 < (7 * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, sqrt_five_sq]
    norm_num
  have hlt : (15 : ℝ) < 7 * Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

private lemma polyP_one_pos : 0 < polyP 1 := by
  unfold polyP
  linarith [phi_lt_two]

private lemma hasDerivAt_psi {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt psi (dpsi t) t := by
  have h1m : 1 - t ≠ 0 := by linarith
  have h1p : 1 + t ≠ 0 := by linarith
  have h_lin : HasDerivAt (fun x => phi * x - 2) phi t := by
    simpa using ((hasDerivAt_id t).const_mul phi).sub_const (2 : ℝ)
  have h_1m : HasDerivAt (fun x => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h_log1m : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := h_1m.log h1m
  have h_1p : HasDerivAt (fun x => 1 + x) 1 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
  have h_log1p : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := h_1p.log h1p
  have h_full : HasDerivAt psi
      (phi * Real.log (1 - t) + (phi * t - 2) * (-1 / (1 - t)) - 2 * (1 / (1 + t))) t :=
    (h_lin.fun_mul h_log1m).fun_sub (h_log1p.const_mul 2)
  refine h_full.congr_deriv ?_
  unfold dpsi
  field_simp [h1m, h1p]
  ring

private lemma hasDerivAt_dpsi {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt dpsi (polyP t / ((1 - t) ^ 2 * (1 + t) ^ 2)) t := by
  have h1m : 1 - t ≠ 0 := by linarith
  have h1p : 1 + t ≠ 0 := by linarith
  have h_1m : HasDerivAt (fun x => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h_log1m : HasDerivAt (fun x => phi * Real.log (1 - x)) (phi * (-1 / (1 - t))) t :=
    (h_1m.log h1m).const_mul phi
  have h_add : HasDerivAt (fun x => phi * Real.log (1 - x) + phi) (phi * (-1 / (1 - t))) t :=
    h_log1m.add_const phi
  have h_div1m : HasDerivAt (fun x => (2 - phi) / (1 - x))
      ((0 * (1 - t) - (2 - phi) * (-1)) / (1 - t) ^ 2) t :=
    (hasDerivAt_const t (2 - phi)).fun_div h_1m h1m
  have h_1p : HasDerivAt (fun x => 1 + x) 1 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
  have h_div1p : HasDerivAt (fun x => 2 / (1 + x))
      ((0 * (1 + t) - 2 * 1) / (1 + t) ^ 2) t :=
    (hasDerivAt_const t (2 : ℝ)).fun_div h_1p h1p
  have h_full : HasDerivAt dpsi
      (phi * (-1 / (1 - t)) + (0 * (1 - t) - (2 - phi) * (-1)) / (1 - t) ^ 2 -
        (0 * (1 + t) - 2 * 1) / (1 + t) ^ 2) t :=
    (h_add.fun_add h_div1m).fun_sub h_div1p
  refine h_full.congr_deriv ?_
  unfold polyP
  field_simp [h1m, h1p]
  ring

private lemma psi_zero : psi 0 = 0 := by
  simp [psi]

private lemma dpsi_zero : dpsi 0 = 0 := by
  unfold dpsi
  simp

private lemma psi_inv_phi : psi (1 / phi) = 0 := by
  unfold psi
  rw [one_sub_inv_phi, one_add_inv_phi]
  have hpos : phi ≠ 0 := phi_pos.ne'
  have h1 : phi * (1 / phi) - 2 = -1 := by field_simp [hpos]; ring
  rw [h1, Real.log_div one_ne_zero (pow_ne_zero 2 hpos), Real.log_one, Real.log_pow]
  push_cast
  ring

private lemma dpsi_inv_phi_neg : dpsi (1 / phi) < 0 := by
  unfold dpsi
  rw [one_sub_inv_phi, one_add_inv_phi]
  have hpos : phi ≠ 0 := phi_pos.ne'
  have hlog_eq : Real.log (1 / phi ^ 2) = -2 * Real.log phi := by
    rw [Real.log_div one_ne_zero (pow_ne_zero 2 hpos), Real.log_one, Real.log_pow]
    push_cast
    ring
  have hterm : phi + (2 - phi) / (1 / phi ^ 2) - 2 / phi = 3 - phi := by
    have hsq := phi_sq
    field_simp [hpos]
    nlinarith [hsq]
  rw [hlog_eq]
  have hbound : 2 * (phi - 1) / (phi + 1) ≤ Real.log phi :=
    two_mul_sub_div_add_le_log one_lt_phi.le
  have halg : (3 - phi) - 2 * phi * (2 * (phi - 1) / (phi + 1)) = (3 - 2 * phi) / phi := by
    have hsq := phi_sq
    have hp1 : phi + 1 ≠ 0 := by linarith [phi_pos]
    field_simp [hpos, hp1]
    nlinarith [hsq]
  have hneg : 3 - 2 * phi < 0 := by
    unfold phi
    linarith [sqrt_five_gt_two]
  have hdiv_neg : (3 - 2 * phi) / phi < 0 := div_neg_of_neg_of_pos hneg phi_pos
  have hmul_le : 2 * phi * (2 * (phi - 1) / (phi + 1)) ≤ 2 * phi * Real.log phi :=
    mul_le_mul_of_nonneg_left hbound (by linarith [phi_pos])
  linarith

private lemma hasDerivAt_gLog {z : ℝ} (hz : 0 < z) :
    HasDerivAt gLog (Real.exp (2 * z) * psi (Real.exp (-z))) z := by
  have h2z : 0 < 2 * z := by linarith
  have h1 : HasDerivAt (fun x => fLog (2 * x)) (fLog' (2 * z) * 2) z := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    exact (hasDerivAt_fLog h2z).comp z hlin
  have h2 : HasDerivAt (fun x => phi * fLog x) (phi * fLog' z) z :=
    (hasDerivAt_fLog hz).const_mul phi
  have hfull : HasDerivAt gLog (fLog' (2 * z) * 2 - phi * fLog' z) z :=
    h1.fun_sub h2
  refine hfull.congr_deriv ?_
  set t := Real.exp (-z)
  have ht_pos : 0 < t := Real.exp_pos (-z)
  have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have h1mt_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have he2m : Real.exp (-(2 * z)) = t ^ 2 := by
    simp only [t, sq, ← Real.exp_add]
    congr 1; ring
  have he2 : Real.exp (2 * z) * t = Real.exp z := by
    simp only [t, ← Real.exp_add]
    congr 1; ring
  have hfact : 1 - Real.exp (-(2 * z)) = (1 - t) * (1 + t) := by
    rw [he2m]; ring
  unfold fLog' psi
  rw [hfact, Real.log_mul h1mt_pos.ne' h1pt_pos.ne']
  have hkey : Real.exp (2 * z) * (phi * t) = phi * Real.exp z := by
    calc Real.exp (2 * z) * (phi * t) = phi * (Real.exp (2 * z) * t) := by ring
      _ = phi * Real.exp z := by rw [he2]
  linear_combination -Real.log (1 - t) * hkey

private lemma gLog_log_phi : gLog (Real.log phi) = 0 := by
  unfold gLog fLog
  have hpos : 0 < phi := phi_pos
  have hne : phi ≠ 0 := hpos.ne'
  have hexp1 : Real.exp (Real.log phi) = phi := Real.exp_log hpos
  have hexp2 : Real.exp (2 * Real.log phi) = phi ^ 2 := by
    rw [two_mul, Real.exp_add, hexp1, sq]
  have hexpm1 : Real.exp (-Real.log phi) = 1 / phi := by
    rw [Real.exp_neg, hexp1, one_div]
  have hexpm2 : Real.exp (-(2 * Real.log phi)) = 1 / phi ^ 2 := by
    rw [Real.exp_neg, hexp2, one_div]
  have h1m1 : 1 - 1 / phi = 1 / phi ^ 2 := one_sub_inv_phi
  have h1m2 : 1 - 1 / phi ^ 2 = 1 / phi := by
    have hsq := phi_sq
    field_simp [hne]
    linarith
  rw [hexp1, hexp2, hexpm1, hexpm2, h1m1, h1m2]
  have hlog1 : Real.log (1 / phi) = -Real.log phi := by
    rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 / phi ^ 2) = -2 * Real.log phi := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [hlog1, hlog2]
  have hsq := phi_sq
  linear_combination (-Real.log phi) * hsq

/-! ### Sign Analysis of `P` and `ψ` on `(0, 1)` -/

/-- Exact sign profile of `ψ` on `(0, 1)`:
- `ψ > 0` on `(0, 1/φ)`,
- there exists `r₂ ∈ (1/φ, 1)` such that `ψ < 0` on `(1/φ, r₂]` and `ψ` is strictly convex on `[r₂, 1)`. -/
private lemma psi_profile :
    (∀ t ∈ Ioo (0 : ℝ) (1 / phi), 0 < psi t) ∧
    ∃ r₂ ∈ Ioo (1 / phi) 1,
      (∀ t ∈ Ioc (1 / phi) r₂, psi t < 0) ∧
      StrictConvexOn ℝ (Ico r₂ 1) psi := by
  have hP_cont : Continuous polyP := by unfold polyP; fun_prop
  -- Locate the two roots r₁ ∈ (0, 1/2) and r₂ ∈ (1/2, 1) of P by IVT
  have hr1_ex : ∃ r₁ ∈ Icc (0 : ℝ) (1 / 2), polyP r₁ = 0 := by
    have h0 : (0 : ℝ) ∈ Icc (polyP (1 / 2)) (polyP 0) :=
      ⟨polyP_half_neg.le, polyP_zero_pos.le⟩
    exact intermediate_value_Icc' (by norm_num) hP_cont.continuousOn h0
  rcases hr1_ex with ⟨r₁, hr₁_mem, hr₁_eq⟩
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1 (by rintro rfl; linarith [polyP_zero_pos])
  have hr₁_lt_half : r₁ < 1 / 2 :=
    lt_of_le_of_ne hr₁_mem.2 (by rintro rfl; linarith [polyP_half_neg])
  have hr2_ex : ∃ r₂ ∈ Icc (1 / 2 : ℝ) 1, polyP r₂ = 0 := by
    have h0 : (0 : ℝ) ∈ Icc (polyP (1 / 2)) (polyP 1) :=
      ⟨polyP_half_neg.le, polyP_one_pos.le⟩
    exact intermediate_value_Icc (by norm_num) hP_cont.continuousOn h0
  rcases hr2_ex with ⟨r₂, hr₂_mem, hr₂_eq⟩
  have hr₂_gt_half : 1 / 2 < r₂ :=
    lt_of_le_of_ne hr₂_mem.1 (by rintro rfl; linarith [polyP_half_neg])
  have hr₂_lt_one : r₂ < 1 :=
    lt_of_le_of_ne hr₂_mem.2 (by rintro rfl; linarith [polyP_one_pos])
  have hr1_lt_r2 : r₁ < r₂ := hr₁_lt_half.trans hr₂_gt_half
  -- Strict convexity of P determines its exact sign on [0, r₁), (r₁, r₂), (r₂, 1]
  have hP_pos_left : ∀ t ∈ Ico (0 : ℝ) r₁, 0 < polyP t := by
    intro t ht
    have hconv := strictConvexOn_polyP
    have hw_pos : 0 < (1 / 2 - r₁) / (1 / 2 - t) :=
      div_pos (by linarith) (by linarith [ht.2])
    have hw2_pos : 0 < (r₁ - t) / (1 / 2 - t) :=
      div_pos (by linarith [ht.2]) (by linarith [ht.2])
    have hw_sum : (1 / 2 - r₁) / (1 / 2 - t) + (r₁ - t) / (1 / 2 - t) = 1 := by
      have hne : (1 / 2 : ℝ) - t ≠ 0 := by linarith [ht.2]
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have hcomb : (1 / 2 - r₁) / (1 / 2 - t) * t + (r₁ - t) / (1 / 2 - t) * (1 / 2) = r₁ := by
      have hne : (1 / 2 : ℝ) - t ≠ 0 := by linarith [ht.2]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hne_th : t ≠ 1 / 2 := by linarith [ht.2]
    have hlt := hconv.2 ht_mem hhalf_mem hne_th hw_pos hw2_pos hw_sum
    simp only [smul_eq_mul] at hlt
    rw [hcomb, hr₁_eq] at hlt
    have hneg_term : (r₁ - t) / (1 / 2 - t) * polyP (1 / 2) < 0 :=
      mul_neg_of_pos_of_neg hw2_pos polyP_half_neg
    have hpos_term : 0 < (1 / 2 - r₁) / (1 / 2 - t) * polyP t := by linarith
    exact pos_of_mul_pos_right hpos_term hw_pos.le
  have hP_neg_mid : ∀ t ∈ Ioo r₁ r₂, polyP t < 0 := by
    intro t ht
    have hconv := strictConvexOn_polyP
    have hw1_pos : 0 < (r₂ - t) / (r₂ - r₁) := div_pos (by linarith [ht.2]) (by linarith)
    have hw2_pos : 0 < (t - r₁) / (r₂ - r₁) := div_pos (by linarith [ht.1]) (by linarith)
    have hw_sum : (r₂ - t) / (r₂ - r₁) + (t - r₁) / (r₂ - r₁) = 1 := by
      have hne : r₂ - r₁ ≠ 0 := by linarith
      field_simp [hne]; ring
    have hcomb : (r₂ - t) / (r₂ - r₁) * r₁ + (t - r₁) / (r₂ - r₁) * r₂ = t := by
      have hne : r₂ - r₁ ≠ 0 := by linarith
      field_simp [hne]; ring
    have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr₁_pos.le, by linarith⟩
    have hr2_Icc : r₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hr₂_lt_one.le⟩
    have hlt := hconv.2 hr1_Icc hr2_Icc hr1_lt_r2.ne hw1_pos hw2_pos hw_sum
    simp only [smul_eq_mul] at hlt
    rw [hcomb, hr₁_eq, hr₂_eq] at hlt
    linarith
  have hP_pos_right : ∀ t ∈ Ioc r₂ 1, 0 < polyP t := by
    intro t ht
    have hconv := strictConvexOn_polyP
    have hw1_pos : 0 < (t - r₂) / (t - 1 / 2) :=
      div_pos (by linarith [ht.1]) (by linarith [ht.1])
    have hw2_pos : 0 < (r₂ - 1 / 2) / (t - 1 / 2) :=
      div_pos (by linarith) (by linarith [ht.1])
    have hw_sum : (t - r₂) / (t - 1 / 2) + (r₂ - 1 / 2) / (t - 1 / 2) = 1 := by
      have hne : t - 1 / 2 ≠ 0 := by linarith [ht.1]
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have hcomb : (t - r₂) / (t - 1 / 2) * (1 / 2) + (r₂ - 1 / 2) / (t - 1 / 2) * t = r₂ := by
      have hne : t - 1 / 2 ≠ 0 := by linarith [ht.1]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hne_ht : (1 / 2 : ℝ) ≠ t := by linarith [ht.1]
    have hlt := hconv.2 hhalf_mem ht_mem hne_ht hw1_pos hw2_pos hw_sum
    simp only [smul_eq_mul] at hlt
    rw [hcomb, hr₂_eq] at hlt
    have hneg_term : (t - r₂) / (t - 1 / 2) * polyP (1 / 2) < 0 :=
      mul_neg_of_pos_of_neg hw1_pos polyP_half_neg
    have hpos_term : 0 < (r₂ - 1 / 2) / (t - 1 / 2) * polyP t := by linarith
    exact pos_of_mul_pos_right hpos_term hw2_pos.le
  -- Deduce r₁ < 1/φ < r₂ since P(1/φ) < 0
  have hinv_gt_r1 : r₁ < 1 / phi := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [hP_pos_left (1 / phi) ⟨inv_phi_pos.le, hlt⟩, polyP_inv_phi_neg]
    · linarith [heq ▸ hr₁_eq, polyP_inv_phi_neg]
  have hinv_lt_r2 : 1 / phi < r₂ := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [hP_pos_right (1 / phi) ⟨hlt, inv_phi_lt_one.le⟩, polyP_inv_phi_neg]
    · linarith [heq ▸ hr₂_eq, polyP_inv_phi_neg]
  -- Monotonicity of ψ' on [0, r₁], [r₁, r₂], [r₂, 1)
  have hdpsi_inc_left : StrictMonoOn dpsi (Icc 0 r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r₁) ?_ ?_
    · exact fun t ht => (hasDerivAt_dpsi (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_dpsi (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      have hden : 0 < (1 - t) ^ 2 * (1 + t) ^ 2 := by
        have h1 : 0 < 1 - t := by linarith [ht.2]
        have h2 : 0 < 1 + t := by linarith [ht.1]
        positivity
      exact div_pos (hP_pos_left t ⟨ht.1.le, ht.2⟩) hden
  have hdpsi_pos_left : ∀ t ∈ Ioc 0 r₁, 0 < dpsi t := by
    intro t ht
    rw [← dpsi_zero]
    exact hdpsi_inc_left ⟨le_rfl, hr₁_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hdpsi_r1_pos : 0 < dpsi r₁ := hdpsi_pos_left r₁ ⟨hr₁_pos, le_rfl⟩
  have hdpsi_dec_mid : StrictAntiOn dpsi (Icc r₁ r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) ?_ ?_
    · exact fun t ht => (hasDerivAt_dpsi (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_dpsi (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      have hden : 0 < (1 - t) ^ 2 * (1 + t) ^ 2 := by
        have h1 : 0 < 1 - t := by linarith [ht.2]
        have h2 : 0 < 1 + t := by linarith [ht.1]
        positivity
      exact div_neg_of_neg_of_pos (hP_neg_mid t ht) hden
  -- Locate unique zero s₁ ∈ (r₁, 1/φ) of ψ'
  have hs1_ex : ∃ s₁ ∈ Icc r₁ (1 / phi), dpsi s₁ = 0 := by
    have hdpsi_cont : ContinuousOn dpsi (Icc r₁ (1 / phi)) := fun t ht =>
      (hasDerivAt_dpsi (by linarith [ht.1]) (by linarith [ht.2, inv_phi_lt_one])).continuousAt.continuousWithinAt
    exact intermediate_value_Icc' hinv_gt_r1.le hdpsi_cont ⟨dpsi_inv_phi_neg.le, hdpsi_r1_pos.le⟩
  rcases hs1_ex with ⟨s₁, hs₁_mem, hs₁_eq⟩
  have hs₁_gt_r1 : r₁ < s₁ :=
    lt_of_le_of_ne hs₁_mem.1 (by rintro rfl; linarith [hdpsi_r1_pos])
  have hs₁_lt_inv : s₁ < 1 / phi :=
    lt_of_le_of_ne hs₁_mem.2 (by rintro rfl; linarith [dpsi_inv_phi_neg])
  -- ψ is strictly increasing on [0, s₁] and strictly decreasing on [s₁, r₂]
  have hpsi_inc : StrictMonoOn psi (Icc 0 s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s₁) ?_ ?_
    · exact fun t ht => (hasDerivAt_psi (by linarith [ht.1]) (by linarith [ht.2, inv_phi_lt_one])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_psi (by linarith [ht.1]) (by linarith [ht.2, inv_phi_lt_one])).deriv]
      by_cases htr : t ≤ r₁
      · exact hdpsi_pos_left t ⟨ht.1, htr⟩
      · push Not at htr
        rw [← hs₁_eq]
        exact hdpsi_dec_mid ⟨htr.le, by linarith [ht.2]⟩ ⟨hs₁_gt_r1.le, by linarith⟩ ht.2
  have hpsi_dec : StrictAntiOn psi (Icc s₁ r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s₁ r₂) ?_ ?_
    · exact fun t ht => (hasDerivAt_psi (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_psi (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      rw [← hs₁_eq]
      exact hdpsi_dec_mid ⟨hs₁_gt_r1.le, by linarith⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1
  -- Strict convexity of ψ on [r₂, 1)
  have hpsi_sconv : StrictConvexOn ℝ (Ico r₂ 1) psi := by
    have hdpsi_inc_right : StrictMonoOn dpsi (Ioo r₂ 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo r₂ 1) ?_ ?_
      · exact fun t ht => (hasDerivAt_dpsi (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : t ∈ Ioo r₂ 1 := interior_subset ht
        rw [(hasDerivAt_dpsi (by linarith [ht'.1]) ht'.2).deriv]
        have hden : 0 < (1 - t) ^ 2 * (1 + t) ^ 2 := by
          have h1 : 0 < 1 - t := by linarith [ht'.2]
          have h2 : 0 < 1 + t := by linarith [ht'.1]
          positivity
        exact div_pos (hP_pos_right t ⟨ht'.1, ht'.2.le⟩) hden
    have hd_mono : StrictMonoOn (deriv psi) (interior (Ico r₂ 1)) := by
      rw [interior_Ico]
      intro x hx y hy hxy
      rw [(hasDerivAt_psi (by linarith [hx.1]) hx.2).deriv,
          (hasDerivAt_psi (by linarith [hy.1]) hy.2).deriv]
      exact hdpsi_inc_right hx hy hxy
    exact hd_mono.strictConvexOn_of_deriv (convex_Ico r₂ 1)
      (fun t ht => (hasDerivAt_psi (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt)
  -- Assemble final sign profile
  refine ⟨?_, r₂, ⟨hinv_lt_r2, hr₂_lt_one⟩, ?_, hpsi_sconv⟩
  · intro t ht
    by_cases hts : t ≤ s₁
    · rw [← psi_zero]
      exact hpsi_inc ⟨le_rfl, by linarith⟩ ⟨ht.1.le, hts⟩ ht.1
    · push Not at hts
      rw [← psi_inv_phi]
      exact hpsi_dec ⟨hts.le, by linarith [ht.2]⟩ ⟨hs₁_lt_inv.le, hinv_lt_r2.le⟩ ht.2
  · intro t ht
    rw [← psi_inv_phi]
    exact hpsi_dec ⟨hs₁_lt_inv.le, hinv_lt_r2.le⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1

/-! ### Limit `lim_{z → 0⁺} g(z) = 0` and Global Nonnegativity `g(z) ≥ 0` -/

private lemma fLog_tendsto_zero' : Tendsto fLog (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hcont : Continuous (fun x : ℝ =>
      Real.exp x * (x * Real.exp (-x) + Real.negMulLog (1 - Real.exp (-x)))) := by
    fun_prop
  have hval : Real.exp 0 * ((0 : ℝ) * Real.exp (-0) + Real.negMulLog (1 - Real.exp (-0))) = 0 := by
    simp
  have htend : Tendsto (fun x : ℝ =>
      Real.exp x * (x * Real.exp (-x) + Real.negMulLog (1 - Real.exp (-x))))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hval] at h0
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [fLog_eq_exp_mul_binEnt hx]
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [binEnt_of_mem_Ioo hexp_pos hexp_lt, Real.log_exp]
  unfold Real.negMulLog
  ring

private lemma gLog_tendsto_zero : Tendsto gLog (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hmul : Tendsto (fun z : ℝ => 2 * z) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun z : ℝ => 2 * z) := by fun_prop
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos two_pos hz
  have h1 : Tendsto (fun z => fLog (2 * z)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    fLog_tendsto_zero'.comp hmul
  have h2 : Tendsto (fun z => phi * fLog z) (nhdsWithin 0 (Ioi 0)) (nhds (phi * 0)) :=
    fLog_tendsto_zero'.const_mul phi
  have h3 : Tendsto (fun z => fLog (2 * z) - phi * fLog z) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using h1.sub h2
  exact h3

private lemma gLog_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ gLog z := by
  rcases psi_profile with ⟨hpsi_pos, r₂, ⟨hr₂_gt, hr₂_lt⟩, hpsi_neg_mid, hpsi_sconv⟩
  have hlogphi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi
  by_cases hz_ge : Real.log phi ≤ z
  · -- Case 1: z ≥ log φ ⇒ g' > 0 on (log φ, ∞), so g(z) ≥ g(log φ) = 0
    have hmono : MonotoneOn gLog (Ici (Real.log phi)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.log phi)) ?_ ?_ ?_
      · exact fun x hx => (hasDerivAt_gLog (lt_of_lt_of_le hlogphi_pos hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hasDerivAt_gLog (lt_of_lt_of_le hlogphi_pos (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := hlogphi_pos.trans hx
        rw [(hasDerivAt_gLog hx_pos).deriv]
        have hexp_lt : Real.exp (-x) < 1 / phi := by
          rw [one_div, ← Real.exp_log phi_pos, ← Real.exp_neg]
          exact Real.exp_lt_exp.mpr (neg_lt_neg hx)
        have hpsi : 0 < psi (Real.exp (-x)) := hpsi_pos _ ⟨Real.exp_pos (-x), hexp_lt⟩
        exact (mul_pos (Real.exp_pos (2 * x)) hpsi).le
    rw [← gLog_log_phi]
    exact hmono (le_rfl : Real.log phi ≤ Real.log phi) hz_ge hz_ge
  · -- Case 2: 0 < z < log φ
    push Not at hz_ge
    by_cases hpos_ex : ∃ t ∈ Ioo (1 / phi) 1, 0 < psi t
    · -- Subcase 2a: ψ becomes positive somewhere in (r₂, 1), hence has a unique root t₁ ∈ (r₂, 1)
      rcases hpos_ex with ⟨tpos, htpos_mem, htpos_gt⟩
      have htpos_gt_r2 : r₂ < tpos := by
        by_contra hle
        push Not at hle
        linarith [hpsi_neg_mid tpos ⟨htpos_mem.1, hle⟩]
      have hpsi_r2_neg : psi r₂ < 0 := hpsi_neg_mid r₂ ⟨hr₂_gt, le_rfl⟩
      have hpsi_cont : ContinuousOn psi (Icc r₂ tpos) := fun t ht =>
        (hasDerivAt_psi (by linarith [ht.1, inv_phi_pos]) (by linarith [ht.2, htpos_mem.2])).continuousAt.continuousWithinAt
      have ht1_ex : ∃ t₁ ∈ Icc r₂ tpos, psi t₁ = 0 :=
        intermediate_value_Icc htpos_gt_r2.le hpsi_cont ⟨hpsi_r2_neg.le, htpos_gt.le⟩
      rcases ht1_ex with ⟨t₁, ht₁_mem, ht₁_eq⟩
      have ht₁_gt_r2 : r₂ < t₁ := lt_of_le_of_ne ht₁_mem.1 (by rintro rfl; linarith)
      have ht₁_lt_one : t₁ < 1 := lt_of_le_of_lt ht₁_mem.2 htpos_mem.2
      have ht₁_pos : 0 < t₁ := lt_trans (lt_trans inv_phi_pos hr₂_gt) ht₁_gt_r2
      -- By convexity on [r₂, 1): ψ ≤ 0 on (1/φ, t₁] and ψ ≥ 0 on [t₁, 1)
      have hpsi_le_left : ∀ t ∈ Ioo (1 / phi) t₁, psi t ≤ 0 := by
        intro t ht
        by_cases htr : t ≤ r₂
        · exact (hpsi_neg_mid t ⟨ht.1, htr⟩).le
        · push Not at htr
          have hw1 : 0 < (t₁ - t) / (t₁ - r₂) := div_pos (by linarith [ht.2]) (by linarith)
          have hw2 : 0 < (t - r₂) / (t₁ - r₂) := div_pos (by linarith) (by linarith)
          have hsum : (t₁ - t) / (t₁ - r₂) + (t - r₂) / (t₁ - r₂) = 1 := by
            have hne : t₁ - r₂ ≠ 0 := by linarith
            field_simp [hne]; ring
          have hcomb : (t₁ - t) / (t₁ - r₂) * r₂ + (t - r₂) / (t₁ - r₂) * t₁ = t := by
            have hne : t₁ - r₂ ≠ 0 := by linarith
            field_simp [hne]; ring
          have hlt := hpsi_sconv.2 ⟨le_rfl, hr₂_lt⟩ ⟨ht₁_gt_r2.le, ht₁_lt_one⟩
            ht₁_gt_r2.ne hw1 hw2 hsum
          simp only [smul_eq_mul] at hlt
          rw [hcomb, ht₁_eq] at hlt
          have hneg : (t₁ - t) / (t₁ - r₂) * psi r₂ < 0 := mul_neg_of_pos_of_neg hw1 hpsi_r2_neg
          linarith
      have hpsi_ge_right : ∀ t ∈ Ioo t₁ 1, 0 ≤ psi t := by
        intro t ht
        have hw1 : 0 < (t - t₁) / (t - r₂) := div_pos (by linarith [ht.1]) (by linarith [ht.1])
        have hw2 : 0 < (t₁ - r₂) / (t - r₂) := div_pos (by linarith) (by linarith [ht.1])
        have hsum : (t - t₁) / (t - r₂) + (t₁ - r₂) / (t - r₂) = 1 := by
          have hne : t - r₂ ≠ 0 := by linarith [ht.1]
          field_simp [hne]; ring
        have hcomb : (t - t₁) / (t - r₂) * r₂ + (t₁ - r₂) / (t - r₂) * t = t₁ := by
          have hne : t - r₂ ≠ 0 := by linarith [ht.1]
          field_simp [hne]; ring
        have hlt := hpsi_sconv.2 ⟨le_rfl, hr₂_lt⟩ ⟨by linarith [ht.1], ht.2⟩
          (by linarith [ht.1]) hw1 hw2 hsum
        simp only [smul_eq_mul] at hlt
        rw [hcomb, ht₁_eq] at hlt
        have hneg : (t - t₁) / (t - r₂) * psi r₂ < 0 := mul_neg_of_pos_of_neg hw1 hpsi_r2_neg
        have hpos : 0 < (t₁ - r₂) / (t - r₂) * psi t := by linarith
        exact (pos_of_mul_pos_right hpos hw2.le).le
      set z₁ := -Real.log t₁
      have hz₁_pos : 0 < z₁ := neg_pos.mpr (Real.log_neg ht₁_pos ht₁_lt_one)
      have hz₁_lt : z₁ < Real.log phi := by
        have ht₁_gt_inv : 1 / phi < t₁ := hr₂_gt.trans ht₁_gt_r2
        have hlog_lt := Real.log_lt_log inv_phi_pos ht₁_gt_inv
        rw [one_div, Real.log_inv] at hlog_lt
        linarith
      by_cases hzz1 : z ≤ z₁
      · -- On (0, z₁], g' ≥ 0 so g is increasing from lim_{w → 0⁺} g(w) = 0
        have hmono : MonotoneOn gLog (Ioc 0 z₁) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 z₁) ?_ ?_ ?_
          · exact fun x hx => (hasDerivAt_gLog hx.1).continuousAt.continuousWithinAt
          · exact fun x hx => (hasDerivAt_gLog (interior_subset hx).1).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Ioc] at hx
            rw [(hasDerivAt_gLog hx.1).deriv]
            have hexp_gt : t₁ < Real.exp (-x) := by
              rw [← Real.exp_log ht₁_pos]
              exact Real.exp_lt_exp.mpr (by linarith [hx.2])
            have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1)
            exact mul_nonneg (Real.exp_pos (2 * x)).le (hpsi_ge_right _ ⟨hexp_gt, hexp_lt⟩)
        have hev : ∀ᶠ w in nhdsWithin (0 : ℝ) (Ioi 0), gLog w ≤ gLog z := by
          filter_upwards [Ioo_mem_nhdsGT hz] with w hw
          exact hmono ⟨hw.1, hw.2.le.trans hzz1⟩ ⟨hz, hzz1⟩ hw.2.le
        exact le_of_tendsto gLog_tendsto_zero hev
      · -- On [z₁, log φ], g' ≤ 0 so g(z) ≥ g(log φ) = 0
        push Not at hzz1
        have hanti : AntitoneOn gLog (Icc z₁ (Real.log phi)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc z₁ (Real.log phi)) ?_ ?_ ?_
          · exact fun x hx => (hasDerivAt_gLog (lt_of_lt_of_le hz₁_pos hx.1)).continuousAt.continuousWithinAt
          · exact fun x hx => (hasDerivAt_gLog (lt_of_lt_of_le hz₁_pos (interior_subset hx).1)).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hasDerivAt_gLog (hz₁_pos.trans hx.1)).deriv]
            have hexp_gt : 1 / phi < Real.exp (-x) := by
              rw [one_div, ← Real.exp_log phi_pos, ← Real.exp_neg]
              exact Real.exp_lt_exp.mpr (neg_lt_neg hx.2)
            have hexp_lt : Real.exp (-x) < t₁ := by
              rw [← Real.exp_log ht₁_pos]
              exact Real.exp_lt_exp.mpr (by linarith [hx.1])
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * x)).le
              (hpsi_le_left _ ⟨hexp_gt, hexp_lt⟩)
        rw [← gLog_log_phi]
        exact hanti ⟨hzz1.le, hz_ge.le⟩ ⟨hz₁_lt.le, le_rfl⟩ hz_ge.le
    · -- Subcase 2b: ψ ≤ 0 on all of (1/φ, 1) ⇒ g' ≤ 0 on (0, log φ) ⇒ g(z) ≥ g(log φ) = 0
      push Not at hpos_ex
      have hanti : AntitoneOn gLog (Ioc 0 (Real.log phi)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.log phi)) ?_ ?_ ?_
        · exact fun x hx => (hasDerivAt_gLog hx.1).continuousAt.continuousWithinAt
        · exact fun x hx => (hasDerivAt_gLog (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          rw [(hasDerivAt_gLog hx.1).deriv]
          have hexp_gt : 1 / phi < Real.exp (-x) := by
            rw [one_div, ← Real.exp_log phi_pos, ← Real.exp_neg]
            exact Real.exp_lt_exp.mpr (neg_lt_neg hx.2)
          have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * x)).le
            (hpos_ex _ ⟨hexp_gt, hexp_lt⟩)
      rw [← gLog_log_phi]
      exact hanti ⟨hz, hz_ge.le⟩ ⟨hlogphi_pos, le_rfl⟩ hz_ge.le

/-! ## 5. Main Theorem: The Boppana–AHS Golden-Ratio Binary Entropy Inequality -/

/-- **Boppana–Alweiss–Huang–Sellke Golden-Ratio Binary Entropy Inequality (2022/2023):**
For all `u, v ∈ [0, 1]`,
```
  (φ / 2) * (u * binEnt v + v * binEnt u) ≤ binEnt (u * v).
```
-/
theorem boppana_ineq {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    cPhi * (u * binEnt v + v * binEnt u) ≤ binEnt (u * v) := by
  -- Boundary cases u = 0, u = 1, v = 0, v = 1
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · simp only [one_mul, binEnt_one, mul_zero, add_zero]
    calc cPhi * binEnt v ≤ 1 * binEnt v :=
          mul_le_mul_of_nonneg_right cPhi_lt_one.le (binEnt_nonneg v)
      _ = binEnt v := one_mul _
  rcases eq_or_lt_of_le hv1 with rfl | hv_lt
  · simp only [mul_one, binEnt_one, mul_zero, zero_add, one_mul]
    calc cPhi * binEnt u ≤ 1 * binEnt u :=
          mul_le_mul_of_nonneg_right cPhi_lt_one.le (binEnt_nonneg u)
      _ = binEnt u := one_mul _
  -- Interior case: u, v ∈ (0, 1)
  set x := -Real.log u
  set y := -Real.log v
  have hx : 0 < x := neg_pos.mpr (Real.log_neg hu_pos hu_lt)
  have hy : 0 < y := neg_pos.mpr (Real.log_neg hv_pos hv_lt)
  have hu_eq : Real.exp (-x) = u := by simp [x, Real.exp_log hu_pos]
  have hv_eq : Real.exp (-y) = v := by simp [y, Real.exp_log hv_pos]
  have huv_eq : Real.exp (-(x + y)) = u * v := by
    rw [neg_add, Real.exp_add, hu_eq, hv_eq]
  -- Concavity of f on (0, ∞): f(x) + f(y) ≤ 2 * f((x + y) / 2)
  have hconc := concaveOn_fLog.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [hmid] at hconc
  have hf_sum : fLog x + fLog y ≤ 2 * fLog ((x + y) / 2) := by linarith
  -- Apply 1-variable inequality g((x + y) / 2) ≥ 0
  have hg := gLog_nonneg (z := (x + y) / 2) (by linarith)
  unfold gLog at hg
  have h2mid : 2 * ((x + y) / 2) = x + y := by ring
  rw [h2mid] at hg
  have hmain_f : cPhi * (fLog x + fLog y) ≤ fLog (x + y) := by
    calc cPhi * (fLog x + fLog y)
        ≤ cPhi * (2 * fLog ((x + y) / 2)) := mul_le_mul_of_nonneg_left hf_sum cPhi_pos.le
      _ = phi * fLog ((x + y) / 2) := by rw [← mul_assoc, mul_comm cPhi 2, two_mul_cPhi]
      _ ≤ fLog (x + y) := by linarith
  -- Translate back to u = exp(-x), v = exp(-y)
  have hexp_pos : 0 < Real.exp (x + y) := Real.exp_pos (x + y)
  have hfx : fLog x = Real.exp (x + y) * (v * binEnt u) := by
    rw [fLog_eq_exp_mul_binEnt hx, hu_eq, ← hv_eq, Real.exp_add]
    have hmul : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp x * binEnt u
        = Real.exp x * (Real.exp y * Real.exp (-y)) * binEnt u := by rw [hmul, mul_one]
      _ = Real.exp x * Real.exp y * (Real.exp (-y) * binEnt u) := by ring
  have hfy : fLog y = Real.exp (x + y) * (u * binEnt v) := by
    rw [fLog_eq_exp_mul_binEnt hy, hv_eq, ← hu_eq, Real.exp_add]
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp y * binEnt v
        = Real.exp y * (Real.exp x * Real.exp (-x)) * binEnt v := by rw [hmul, mul_one]
      _ = Real.exp x * Real.exp y * (Real.exp (-x) * binEnt v) := by ring
  have hfxy : fLog (x + y) = Real.exp (x + y) * binEnt (u * v) := by
    rw [fLog_eq_exp_mul_binEnt (by linarith), huv_eq]
  rw [hfx, hfy, hfxy] at hmain_f
  have hscaled : Real.exp (x + y) * (cPhi * (u * binEnt v + v * binEnt u)) ≤
      Real.exp (x + y) * binEnt (u * v) := by
    linarith
  exact le_of_mul_le_mul_left hscaled hexp_pos

end FranklUnionClosed
