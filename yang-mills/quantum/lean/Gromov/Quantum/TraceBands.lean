module

public import Gromov.Quantum.VacuumJet
public import Gromov.Quantum.TraceBands.Contraction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Gromov.Quantum.Transfer YMMassGap
open scoped RealInnerProductSpace
namespace Gromov.Quantum.TraceBands

structure Bands (U a E A C P Q : ℝ) : Prop where
  low : 0 ≤ A
  high : 0 ≤ C
  live : 0 < A+C
  first : (1-E/3)*A ≤ P
  rest : (1-2*E/9)*C ≤ Q
  total : P+Q ≤ U*(A+C)
  cancel : P ≤ (U-a)*A+U*C

variable {U a E A C P Q t x b : ℝ}

theorem two_band (h : Bands U a E A C P Q) (ht : 0 < t) (ht' : t ≤ 1)
    (hx : x ≤ 1-U+(1-t)*a) (hx' : U ≤ t*(1-2*x/3)) : 3*x ≤ E := by
  by_contra! hlt
  have hh : 0 < A/3 + 2*t*C/9 := by
    rcases lt_or_eq_of_le h.low with hp | hp
    · have hc := h.high
      positivity
    · have hc : 0 < C := by linarith only [h.live, hp]
      rw [← hp]
      positivity
  linarith only [h.first, mul_le_mul_of_nonneg_left h.rest ht.le,
    mul_le_mul_of_nonneg_left h.total ht.le,
    mul_le_mul_of_nonneg_left h.cancel (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_right hx h.low, mul_le_mul_of_nonneg_right hx' h.high,
    mul_pos (sub_pos.mpr hlt) hh]

theorem quadratic (h : Bands U a E A C P Q) (hU : 0 < U) (hu : U ≤ 1/3)
    (ha : U = a + U^2/2) : 3 * (1 - 7*U^2/2) ≤ E := by
  apply two_band (t := 3*U) h (by positivity) (by linarith)
  · linarith only [ha, congrArg (fun r : ℝ => r*U) ha, pow_pos hU 3]
  · linarith only [pow_pos hU 3]

theorem basic (h : Bands U a E A C P Q) (hu : U ≤ 1) :
    3 * (1-U) ≤ E := by
  apply two_band (t := 1) h (by norm_num) le_rfl <;> linarith

theorem tenth (h : Bands U (8*b/3) E A C P Q) (h0 : 0 ≤ b) (hb : b ≤ 1/10)
    (hu : U = 1 - Real.sqrt (1-16*b/3)) : 2322/1000 ≤ E := by
  have hp : 0 ≤ 1-16*b/3 := by linarith
  have hh := Real.sq_sqrt hp
  have hl := Real.sqrt_nonneg (1-16*b/3)
  have hc : U ≤ 317/1000 := by
    rw [hu]
    nlinarith
  have hc' : U - 8*b/3 ≤ (317/1000:ℝ)^2/2 := by
    have hu' : U - 8*b/3 = U^2/2 := by rw [hu]; linarith only [hh]
    have hbound : 0 ≤ U := by rw [hu]; nlinarith
    rw [hu']; nlinarith
  have hcert := two_band (t := 656/1000) (x := 774/1000) h
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  linarith

theorem two_band_opt (h : Bands U a E A C P Q)
    (hU0 : 0 < U) (hU1 : U ≤ 1) (ha0 : 0 < a) (haU : a ≤ U) :
    let r := 1 - U
    let x := (r + a + 3 / 2 - Real.sqrt ((r + a - 3 / 2) ^ 2 + 6 * a * U)) / 2
    3 * x ≤ E := by
  dsimp only
  let r := 1 - U
  let D := (r + a - 3 / 2) ^ 2 + 6 * a * U
  let x := (r + a + 3 / 2 - Real.sqrt D) / 2
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hquad : (r + a - x) * (1 - 2 * x / 3) = a * U := by
    dsimp only [x]
    have : 12 * ((r + a - (r + a + 3 / 2 - Real.sqrt D) / 2) *
        (1 - 2 * ((r + a + 3 / 2 - Real.sqrt D) / 2) / 3) - a * U) =
        2 * (Real.sqrt D ^ 2 - D) := by dsimp only [D]; ring
    linarith
  have hx_lt : 2 * x / 3 < 1 := by
    have hgt : r + a - 3 / 2 < Real.sqrt D := by
      rcases le_or_gt (r + a - 3 / 2) 0 with hle | hpos
      · exact hle.trans_lt (Real.sqrt_pos.mpr hDpos)
      · rw [← sq_lt_sq₀ hpos.le (Real.sqrt_nonneg D), hsqD]
        dsimp only [D]; nlinarith
    dsimp only [x]; linarith
  have hx_ge_r : r ≤ x := by
    have hle : Real.sqrt D ≤ 3 / 2 + a - r := by
      have hpos : 0 ≤ 3 / 2 + a - r := by dsimp only [r]; linarith
      rw [← sq_le_sq₀ (Real.sqrt_nonneg D) hpos, hsqD]
      dsimp only [D, r]; nlinarith
    dsimp only [x]; linarith
  have h12x : 0 < 1 - 2 * x / 3 := sub_pos.mpr hx_lt
  let t := U / (1 - 2 * x / 3)
  have ht0 : 0 < t := div_pos hU0 h12x
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one h12x]
    have hle : a * U ≤ a * (1 - 2 * x / 3) := by
      rw [← hquad]
      exact mul_le_mul_of_nonneg_right (by linarith) h12x.le
    exact le_of_mul_le_mul_left hle ha0
  have hx1 : x ≤ 1 - U + (1 - t) * a := by
    dsimp only [t]
    have hmul : (r + a - x - a * (U / (1 - 2 * x / 3))) * (1 - 2 * x / 3) = 0 := by
      have hne : 1 - 2 * x / 3 ≠ 0 := h12x.ne'
      rw [sub_mul, mul_assoc a, div_mul_cancel₀ _ hne, hquad, sub_self]
    have hzero : r + a - x - a * (U / (1 - 2 * x / 3)) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right h12x.ne'
    dsimp only [r] at hzero
    linarith
  have hx2 : U ≤ t * (1 - 2 * x / 3) := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ h12x.ne']
  exact two_band h ht0 ht1 hx1 hx2

theorem tenth_sharp (h : Bands U (8 * b / 3) E A C P Q) (h0 : 0 ≤ b) (hb : b ≤ 1 / 10)
    (hu : U = 1 - Real.sqrt (1 - 16 * b / 3)) : 232493 / 100000 ≤ E := by
  have hp : 0 ≤ 1 - 16 * b / 3 := by linarith
  have hh := Real.sq_sqrt hp
  have hl := Real.sqrt_nonneg (1 - 16 * b / 3)
  have hsqrt_lo : 68313005 / 100000000 ≤ Real.sqrt (1 - 16 * b / 3) := by
    rw [← sq_le_sq₀ (by norm_num) hl, hh]; linarith
  have hU_hi : U ≤ 31686995 / 100000000 := by rw [hu]; linarith
  have hU_nn : 0 ≤ U := by rw [hu]; nlinarith
  have hdiff : U - 8 * b / 3 = U ^ 2 / 2 := by rw [hu]; linarith only [hh]
  have hcert := two_band (t := 655575 / 1000000) (x := 7749767 / 10000000) h
    (by norm_num) (by norm_num)
    (by nlinarith [hdiff, hU_hi, hU_nn])
    (by linarith [hU_hi])
  linarith

theorem remainder {R : ℝ} (hb : 0 < b) (h : b ≤ 1/210)
    (hr : R ≤ (183808/81)*b^4 + 2^22*b^6) :
    R ≤ 2400*b^4 ∧ R < 71/1260*b^2 := by
  have h2 : b^2 ≤ (1/210:ℝ)^2 := by nlinarith
  have hh : R ≤ 2400*b^4 := by
    linarith only [hr, mul_le_mul_of_nonneg_right h2 (show 0 ≤ b^4 by positivity),
      show 0 < b^4 by positivity]
  exact ⟨hh, by linarith only [hh, mul_le_mul_of_nonneg_right h2 (sq_nonneg b),
                         pow_pos hb 2]⟩

theorem quadratic_shift_bound {δ R : ℝ} (hb : 0 < b) (h : b ≤ 1/210) (hr : R ≤ 2400*b^4)
    (hi : δ/3 ≤ 71/1260*b^2 + 128/9*b^2*δ + R)
    (lo : 71/1260*b^2 ≤ δ/3 + 128/9*b^2*δ + R) :
    |δ-71/420*b^2| ≤ 7220*b^4 ∧ 0 < δ := by
  have h2 : b^2 ≤ (1/210:ℝ)^2 := by nlinarith
  have h4 : 0 < b^4 := by positivity
  have h6 := mul_le_mul_of_nonneg_right h2 h4.le
  have hh : |δ-71/420*b^2| ≤ 7220*b^4 := by
    rw [abs_le]
    constructor
    · by_contra! hlt
      have hp := mul_lt_mul_of_pos_left hlt (show 0 < 1/3+128/9*b^2 by positivity)
      linarith only [hp, lo, hr, h4, pow_pos hb 6]
    · by_contra! hlt
      have hp := mul_lt_mul_of_pos_left hlt (show 0 < 1/3-128/9*b^2 by linarith)
      linarith only [hp, hi, hr, h4, h6]
  exact ⟨hh, by linarith only [(abs_le.mp hh).1, mul_le_mul_of_nonneg_right h2 (sq_nonneg b),
                         pow_pos hb 2]⟩

theorem rotation (S : ContinuousOSSystem) {m τ s : ℝ} (hm : 0 < m)
    (ht : 0 < τ) (hs : 0 < s) (hs' : s < 1)
    (h : HasContinuousGap (osContSemigroup S) (osContVac S) m)
    (hcost : s^2 ≤ 1 - Real.exp (-m*τ)) :
    VacuumJet.Slope (osContSemigroup S τ) (osContVac S) s := by
  apply VacuumJet.slope_of_floor (blockCont S ht.le) hs hs'
  intro v hv
  exact (mul_le_mul_of_nonneg_right hcost (sq_nonneg _)).trans
    ((continuous_iff_block S hm ht).mp h v hv)

theorem transport {R N : ℝ → ℝ} {p v S : ℝ} (hn : 0 < N p)
    (hr : HasDerivAt R (-2*S*R p + (R p/N p)*v) p)
    (hd : HasDerivAt N v p) :
    HasDerivAt (fun z => R z/N z) (-2*S*(R p/N p)) p := by
  convert hr.div hd hn.ne' using 1
  field_simp
  ring

theorem movement {ev : ℝ → ℝ} {p S W : ℝ}
    (hw : HasDerivAt ev (-W) p) (hs : HasDerivAt ev (-2*S*ev p) p) :
    W = 2*ev p*S := by
  linarith only [hw.unique hs]

theorem trace_response {κ b ev : ℝ → ℝ} {u ξ S : ℝ}
    (hk : HasDerivAt κ ((2*ξ-1)*κ u) u)
    (hb : HasDerivAt b (-4*ξ*b u) u)
    (he : HasDerivAt ev (-2*S*ev (b u)) (b u)) :
    κ u * ev (b u) + deriv (fun z => κ z * ev (b z)) u =
    ξ*(2+8*b u*S)*(κ u * ev (b u)) := by
  have hh := hk.mul (he.comp u hb)
  rw [show deriv (fun z => κ z * ev (b z)) u = _ from hh.deriv]
  simp only [Function.comp_apply]
  ring

theorem threshold {E : ℝ → ℝ} {u τ A : ℝ}
    (hw : HasDerivAt E (A - E u) u) :
    HasDerivAt (fun v => Real.exp (2*τ*E v) - Real.exp (τ*E v))
      (τ*(2*Real.exp (2*τ*E u)-Real.exp (τ*E u))*(A-E u)) u := by
  convert (hw.const_mul (2*τ)).exp.sub (hw.const_mul τ).exp using 1
  ring

theorem budget {E B E' B' : ℝ → ℝ} {u v : ℝ} (hu : u ≤ v)
    (he : ∀ t ∈ Set.Icc u v, HasDerivAt E (E' t) t)
    (hb : ∀ t ∈ Set.Icc u v, HasDerivAt B (B' t) t)
    (h : ∀ t ∈ Set.Icc u v, (1-B' t)*E t ≤ E t + E' t) :
    E u * Real.exp (B u - B v) ≤ E v := by
  let f := fun t => E t * Real.exp (B t)
  have hf (t) (ht : t ∈ Set.Icc u v) :
      HasDerivAt f ((E' t + B' t*E t)*Real.exp (B t)) t := by
    convert (he t ht).mul (hb t ht).exp using 1
    ring
  have hm : MonotoneOn f (Set.Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t (interior_subset ht)).deriv]
      exact mul_nonneg (by linarith only [h t (interior_subset ht)]) (Real.exp_pos _).le
  rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
  exact hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu

end Gromov.Quantum.TraceBands
