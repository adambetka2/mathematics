module
public import hadamard_det.fischer_hadamard
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section
noncomputable section

/-!
# Universal Two-Moment Eigenvalue Product Bound, Barba (1933) & Ehlich–Wojtas (1964)

Proves a unified sharp spectral optimization theorem:

* **`prod_le_of_sum_and_sum_sq`**: Among all nonnegative vectors `λ : Fin n → ℝ` (`n ≥ 2`) with
  fixed sum `∑ λ_i = S > 0` and lower-bounded second moment `∑ λ_i² ≥ Q` (`S²/n < Q < S²`), the
  product `∏ λ_i` is uniquely maximized by one large eigenvalue `a` and `n - 1` equal smaller
  eigenvalues `b`:
  `∏ i, λ i ≤ a * b ^ (n - 1)`.

From this single theorem plus Fischer's block inequality (`fischer_partition`), we deduce two
classical sharp upper bounds on the **Hadamard Maximal Determinant Problem** (ProofAtlas `#372`):

* **`barba_odd_bound` (Barba 1933)**: For every odd `n ≥ 1` and every `±1` matrix `A`,
  `(det A)² ≤ (2n - 1)(n - 1)^{n-1}`.
* **`ehlich_wojtas_mod4_bound` (Ehlich 1964, Wojtas 1964)**: For every `n ≡ 2 (mod 4)` and
  every `±1` matrix `A`,
  `(det A)² ≤ (2n - 2)²(n - 2)^{n-2}` (i.e. `|det A| ≤ (2n - 2)(n - 2)^{n/2 - 1}`).
-/

namespace HadamardDet
open scoped Matrix
open Matrix

/-! ### 1. Elementary Calculus Lemmas -/

/-- For every `t > 1`, `log t < (t - t⁻¹) / 2`.
Proof: `h(x) = (x - x⁻¹) / 2 - log x` has `h(1) = 0` and `h'(x) = (x - 1)² / (2 x²) > 0` for `x > 1`. -/
lemma log_lt_half_sub_inv {t : ℝ} (ht : 1 < t) : Real.log t < (t - t⁻¹) / 2 := by
  let h : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - Real.log x
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h ((x - 1) ^ 2 / (2 * x ^ 2)) x := fun x (hx : 0 < x) => by
    have h1 : HasDerivAt (fun y : ℝ => y - y⁻¹) (1 - -(x ^ 2)⁻¹) x :=
      (hasDerivAt_id x).sub (hasDerivAt_inv hx.ne')
    have h2 : HasDerivAt (fun y : ℝ => (y - y⁻¹) / 2) ((1 - -(x ^ 2)⁻¹) / 2) x :=
      h1.div_const 2
    have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have hsub := h2.sub h3
    refine hsub.congr_deriv ?_
    field_simp [hx.ne']
    ring
  have hcont : ContinuousOn h (Set.Ici 1) := fun x (hx : 1 ≤ x) =>
    (hderiv x (show (0 : ℝ) < x by linarith)).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn h (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun x hx => by
      have hx1 : 1 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
      rw [(hderiv x (show (0 : ℝ) < x by linarith)).deriv]
      have hpos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
      positivity
  have hlt : h 1 < h t := hstrict (show (1 : ℝ) ≤ 1 from le_rfl) (le_of_lt ht) ht
  have h1 : h 1 = 0 := by simp [h]
  dsimp only [h] at hlt h1
  linarith

/-- The normalized log-product of a two-value distribution with relative std-dev `r > 0`
and ratio parameter `u = √(k / (n - k)) ∈ (0, 1 / r)`. -/
def twoValLogProd (r u : ℝ) : ℝ :=
  (u ^ 2 / (1 + u ^ 2)) * Real.log (1 + r / u) +
  (1 / (1 + u ^ 2)) * Real.log (1 - r * u)

/-- **`twoValLogProd r` is strictly decreasing on `(0, 1 / r)`** for every `r > 0`.
Its derivative factors identically as `(2u / (1+u²)²) * (log(a/b) - (a/b - b/a)/2) < 0`
where `a = 1 + r/u > 1 > 1 - r u = b > 0`. -/
lemma twoValLogProd_strictAnti {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (twoValLogProd r) (Set.Ioo 0 (1 / r)) := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / r),
      HasDerivAt (twoValLogProd r)
        ((2 * u / (1 + u ^ 2) ^ 2) *
          (Real.log ((1 + r / u) / (1 - r * u)) -
            (((1 + r / u) / (1 - r * u)) - ((1 - r * u) / (1 + r / u))) / 2)) u := by
    intro u ⟨hu0, hur⟩
    have ha_pos : 0 < 1 + r / u := by positivity
    have hru_lt : r * u < 1 := by
      have h := mul_lt_mul_of_pos_left hur hr
      rwa [mul_one_div_cancel hr.ne'] at h
    have hb_pos : 0 < 1 - r * u := by linarith
    have hden_pos : 0 < 1 + u ^ 2 := by positivity
    -- Derivative of `u^2 / (1 + u^2)`
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) (2 * u / (1 + u ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      exact (hnum.fun_div hden hden_pos.ne').congr_deriv (by field_simp [hden_pos.ne']; ring)
    -- Derivative of `1 / (1 + u^2)`
    have hd2 : HasDerivAt (fun x : ℝ => 1 / (1 + x ^ 2)) (-(2 * u) / (1 + u ^ 2) ^ 2) u := by
      have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      exact ((hasDerivAt_const u (1 : ℝ)).fun_div hden hden_pos.ne').congr_deriv
        (by field_simp [hden_pos.ne']; ring)
    -- Derivative of `log (1 + r / u)`
    have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 + r / x)) (-(r / u ^ 2) / (1 + r / u)) u := by
      have hinner : HasDerivAt (fun x : ℝ => 1 + r / x) (-(r / u ^ 2)) u := by
        have hinv : HasDerivAt (fun x : ℝ => r / x) (-(r / u ^ 2)) u :=
          ((hasDerivAt_const u r).fun_div (hasDerivAt_id u) hu0.ne').congr_deriv
            (by simp only [id_eq]; field_simp [hu0.ne']; ring)
        exact ((hasDerivAt_const u (1 : ℝ)).fun_add hinv).congr_deriv (by ring)
      exact (hinner.log ha_pos.ne')
    -- Derivative of `log (1 - r * u)`
    have hd4 : HasDerivAt (fun x : ℝ => Real.log (1 - r * x)) ((-r) / (1 - r * u)) u := by
      have hinner : HasDerivAt (fun x : ℝ => 1 - r * x) (-r) u := by
        have hmul : HasDerivAt (fun x : ℝ => r * x) r u := by
          simpa using (hasDerivAt_id u).const_mul r
        exact ((hasDerivAt_const u (1 : ℝ)).fun_sub hmul).congr_deriv (by ring)
      exact (hinner.log hb_pos.ne')
    have hsum := (hd1.fun_mul hd3).fun_add (hd2.fun_mul hd4)
    refine hsum.congr_deriv ?_
    rw [Real.log_div ha_pos.ne' hb_pos.ne']
    have ha_ne : 1 + r / u ≠ 0 := ha_pos.ne'
    have hb_ne : 1 - r * u ≠ 0 := hb_pos.ne'
    have hrat : u ^ 2 / (1 + u ^ 2) * (-(r / u ^ 2) / (1 + r / u)) +
        1 / (1 + u ^ 2) * (-r / (1 - r * u)) =
        -(2 * u / (1 + u ^ 2) ^ 2) *
          (((1 + r / u) / (1 - r * u) - (1 - r * u) / (1 + r / u)) / 2) := by
      set a := 1 + r / u
      set b := 1 - r * u
      have hab_diff : a - b = r * (1 + u ^ 2) / u := by
        dsimp only [a, b]; field_simp [hu0.ne']; ring
      have htrap : (a / b - b / a) / 2 = (a - b) * (1 / a + 1 / b) / 2 := by
        field_simp [ha_ne, hb_ne]; ring
      rw [htrap, hab_diff]
      have hlhs : u ^ 2 / (1 + u ^ 2) * (-(r / u ^ 2) / a) + 1 / (1 + u ^ 2) * (-r / b) =
          -(r / (1 + u ^ 2)) * (1 / a + 1 / b) := by
        field_simp [hu0.ne', hden_pos.ne', ha_ne, hb_ne]; ring
      have hrhs : -(2 * u / (1 + u ^ 2) ^ 2) * (r * (1 + u ^ 2) / u * (1 / a + 1 / b) / 2) =
          -(r / (1 + u ^ 2)) * (1 / a + 1 / b) := by
        field_simp [hu0.ne', hden_pos.ne']
      rw [hlhs, hrhs]
    calc 2 * u / (1 + u ^ 2) ^ 2 * Real.log (1 + r / u) +
          u ^ 2 / (1 + u ^ 2) * (-(r / u ^ 2) / (1 + r / u)) +
          (-(2 * u) / (1 + u ^ 2) ^ 2 * Real.log (1 - r * u) +
            1 / (1 + u ^ 2) * (-r / (1 - r * u)))
        = 2 * u / (1 + u ^ 2) ^ 2 * (Real.log (1 + r / u) - Real.log (1 - r * u)) +
          (u ^ 2 / (1 + u ^ 2) * (-(r / u ^ 2) / (1 + r / u)) +
            1 / (1 + u ^ 2) * (-r / (1 - r * u))) := by ring
      _ = 2 * u / (1 + u ^ 2) ^ 2 * (Real.log (1 + r / u) - Real.log (1 - r * u)) +
          -(2 * u / (1 + u ^ 2) ^ 2) *
            (((1 + r / u) / (1 - r * u) - (1 - r * u) / (1 + r / u)) / 2) := by rw [hrat]
      _ = 2 * u / (1 + u ^ 2) ^ 2 *
          (Real.log (1 + r / u) - Real.log (1 - r * u) -
            ((1 + r / u) / (1 - r * u) - (1 - r * u) / (1 + r / u)) / 2) := by ring
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / r))
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hu' : u ∈ Set.Ioo (0 : ℝ) (1 / r) := by simpa only [interior_Ioo] using hu
  rw [(hderiv u hu').deriv]
  obtain ⟨hu0, hur⟩ := hu'
  have hru_lt : r * u < 1 := by
    have h := mul_lt_mul_of_pos_left hur hr
    rwa [mul_one_div_cancel hr.ne'] at h
  have hb_pos : 0 < 1 - r * u := by linarith
  have ha_gt : 1 - r * u < 1 + r / u := by
    have : 0 < r / u := div_pos hr hu0
    have : 0 < r * u := mul_pos hr hu0
    linarith
  have ht_gt : 1 < (1 + r / u) / (1 - r * u) := (one_lt_div hb_pos).mpr ha_gt
  have hlog := log_lt_half_sub_inv ht_gt
  have hinv_eq : ((1 + r / u) / (1 - r * u))⁻¹ = (1 - r * u) / (1 + r / u) := by
    rw [inv_div]
  rw [hinv_eq] at hlog
  have hpref : 0 < 2 * u / (1 + u ^ 2) ^ 2 := by positivity
  exact mul_neg_of_pos_of_neg hpref (by linarith)

/-! ### 2. Three-Distinct-Values Elimination via Exact Circle Deformation -/

/-- Given three pairwise distinct positive reals `x, y, z`, there exist `x', y', z' > 0`
with the same sum and sum of squares, and strictly larger product `x' * y' * z' > x * y * z`. -/
lemma no_three_distinct_max {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    ∃ x' y' z' : ℝ, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      x' + y' + z' = x + y + z ∧
      x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      x * y * z < x' * y' * z' := by
  let m : ℝ := (x + y + z) / 3
  let s3 : ℝ := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u1 : ℝ := x - m
  let u2 : ℝ := y - m
  let u3 : ℝ := z - m
  let w1 : ℝ := (y - z) / s3
  let w2 : ℝ := (z - x) / s3
  let w3 : ℝ := (x - y) / s3
  have hu_sum : u1 + u2 + u3 = 0 := by simp only [u1, u2, u3, m]; ring
  have hw_sum : w1 + w2 + w3 = 0 := by simp only [w1, w2, w3]; ring
  have huw : u1 * w1 + u2 * w2 + u3 * w3 = 0 := by
    simp only [u1, u2, u3, w1, w2, w3, m]; ring
  have hw_sq : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by
    have hmul : s3 ^ 2 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) = s3 ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by
      have h1 : s3 ^ 2 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) =
          (y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2 := by
        simp only [w1, w2, w3]; field_simp [hs3_pos.ne']
      rw [h1, hs3_sq]
      simp only [u1, u2, u3, m]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hs3_pos.ne') hmul
  let X : ℝ → ℝ := fun t => m + Real.cos t * u1 + Real.sin t * w1
  let Y : ℝ → ℝ := fun t => m + Real.cos t * u2 + Real.sin t * w2
  let Z : ℝ → ℝ := fun t => m + Real.cos t * u3 + Real.sin t * w3
  have hX0 : X 0 = x := by simp [X, u1]
  have hY0 : Y 0 = y := by simp [Y, u2]
  have hZ0 : Z 0 = z := by simp [Z, u3]
  have hsum_t : ∀ t, X t + Y t + Z t = x + y + z := fun t => by
    have : X t + Y t + Z t = 3 * m + Real.cos t * (u1 + u2 + u3) + Real.sin t * (w1 + w2 + w3) := by
      simp only [X, Y, Z]; ring
    rw [this, hu_sum, hw_sum]; simp only [m]; ring
  have hsq_t : ∀ t, X t ^ 2 + Y t ^ 2 + Z t ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := fun t => by
    have hexp : X t ^ 2 + Y t ^ 2 + Z t ^ 2 =
        3 * m ^ 2 + 2 * m * Real.cos t * (u1 + u2 + u3) + 2 * m * Real.sin t * (w1 + w2 + w3) +
        Real.cos t ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) +
        2 * Real.cos t * Real.sin t * (u1 * w1 + u2 * w2 + u3 * w3) +
        Real.sin t ^ 2 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by
      simp only [X, Y, Z]; ring
    rw [hexp, hu_sum, hw_sum, huw, hw_sq]
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have h0 : 3 * m ^ 2 + (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by
      simp only [u1, u2, u3, m]; ring
    calc 3 * m ^ 2 + 2 * m * Real.cos t * 0 + 2 * m * Real.sin t * 0 +
          Real.cos t ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) + 2 * Real.cos t * Real.sin t * 0 +
          Real.sin t ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)
        = 3 * m ^ 2 + (Real.cos t ^ 2 + Real.sin t ^ 2) * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by ring
      _ = 3 * m ^ 2 + (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by rw [hcs, one_mul]
      _ = x ^ 2 + y ^ 2 + z ^ 2 := h0
  let P : ℝ → ℝ := fun t => X t * Y t * Z t
  have hdX : HasDerivAt X w1 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) m).add ((Real.hasDerivAt_cos 0).mul_const u1)).add
      ((Real.hasDerivAt_sin 0).mul_const w1)
    exact h.congr_deriv (by simp)
  have hdY : HasDerivAt Y w2 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) m).add ((Real.hasDerivAt_cos 0).mul_const u2)).add
      ((Real.hasDerivAt_sin 0).mul_const w2)
    exact h.congr_deriv (by simp)
  have hdZ : HasDerivAt Z w3 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) m).add ((Real.hasDerivAt_cos 0).mul_const u3)).add
      ((Real.hasDerivAt_sin 0).mul_const w3)
    exact h.congr_deriv (by simp)
  let d0 : ℝ := -((x - y) * (y - z) * (z - x)) / s3
  have hdP : HasDerivAt P d0 0 := by
    have h := (hdX.fun_mul hdY).fun_mul hdZ
    refine h.congr_deriv ?_
    rw [hX0, hY0, hZ0]
    simp only [d0, w1, w2, w3]
    field_simp [hs3_pos.ne']
    ring
  have hd0_ne : d0 ≠ 0 := by
    simp only [d0]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy)
      (sub_ne_zero.mpr hyz)) (sub_ne_zero.mpr hzx))) hs3_pos.ne'
  have hcontX : Continuous X := (continuous_const.add (Real.continuous_cos.mul continuous_const)).add
    (Real.continuous_sin.mul continuous_const)
  have hcontY : Continuous Y := (continuous_const.add (Real.continuous_cos.mul continuous_const)).add
    (Real.continuous_sin.mul continuous_const)
  have hcontZ : Continuous Z := (continuous_const.add (Real.continuous_cos.mul continuous_const)).add
    (Real.continuous_sin.mul continuous_const)
  have hpos_nhds : ∀ᶠ t in nhds (0 : ℝ), 0 < X t ∧ 0 < Y t ∧ 0 < Z t :=
    (hcontX.continuousAt.eventually (lt_mem_nhds (hX0.symm ▸ hx))).and
      ((hcontY.continuousAt.eventually (lt_mem_nhds (hY0.symm ▸ hy))).and
        (hcontZ.continuousAt.eventually (lt_mem_nhds (hZ0.symm ▸ hz))))
  -- Use `HasDerivAt.tendsto_slope_zero_right` / `_left` to pick small `t` with `P t > P 0`!
  rcases lt_or_gt_of_ne hd0_ne with hneg | hpos
  · have hlim := hdP.tendsto_slope_zero_left
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), t⁻¹ • (P t - P 0) < 0 := by
      simpa only [zero_add] using hlim.eventually (gt_mem_nhds hneg)
    have hboth : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
        (0 < X t ∧ 0 < Y t ∧ 0 < Z t) ∧ t⁻¹ • (P t - P 0) < 0 ∧ t < 0 :=
      (hpos_nhds.filter_mono nhdsWithin_le_nhds).and (hev.and self_mem_nhdsWithin)
    obtain ⟨t, ⟨hXt, hYt, hZt⟩, hslope, ht_neg⟩ := hboth.exists
    rw [smul_eq_mul] at hslope
    have hPgt : P 0 < P t := by
      have hinv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_neg
      nlinarith
    rw [show P 0 = x * y * z by simp [P, hX0, hY0, hZ0]] at hPgt
    exact ⟨X t, Y t, Z t, hXt, hYt, hZt, hsum_t t, hsq_t t, hPgt⟩
  · have hlim := hdP.tendsto_slope_zero_right
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ • (P t - P 0) := by
      simpa only [zero_add] using hlim.eventually (lt_mem_nhds hpos)
    have hboth : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (0 < X t ∧ 0 < Y t ∧ 0 < Z t) ∧ 0 < t⁻¹ • (P t - P 0) ∧ 0 < t :=
      (hpos_nhds.filter_mono nhdsWithin_le_nhds).and (hev.and self_mem_nhdsWithin)
    obtain ⟨t, ⟨hXt, hYt, hZt⟩, hslope, ht_pos⟩ := hboth.exists
    rw [smul_eq_mul] at hslope
    have hPgt : P 0 < P t := by
      have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    rw [show P 0 = x * y * z by simp [P, hX0, hY0, hZ0]] at hPgt
    exact ⟨X t, Y t, Z t, hXt, hYt, hZt, hsum_t t, hsq_t t, hPgt⟩

/-! ### 3. Master Two-Moment Eigenvalue Product Maximization Theorem -/

/-- Helper comparing any two-value configuration `(x, y)` (multiplicities `k` and `n - k`)
against the extremal `(1, n - 1)` configuration `(a, b)` with the same sum `S` and sum of squares `Q`. -/
private lemma two_val_prod_le {n k : ℕ} (hn : 2 ≤ n) (hk_pos : 1 ≤ k) (hk_lt : k < n)
    {S Q x y : ℝ} (hS : 0 < S) (hQ_gt : S ^ 2 / (n : ℝ) < Q) (hQ_lt : Q < S ^ 2)
    (hyx : y < x) (hy_pos : 0 < y)
    (hxy_sum : (k : ℝ) * x + ((n : ℝ) - k) * y = S)
    (hxy_sq : (k : ℝ) * x ^ 2 + ((n : ℝ) - k) * y ^ 2 = Q) :
    x ^ k * y ^ (n - k) ≤
      ((S + Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) / (n : ℝ)) *
      ((S - Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) / (n : ℝ)) ^ (n - 1) := by
  have hx_pos : 0 < x := lt_trans hy_pos hyx
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hvar_pos : 0 < (n : ℝ) * Q - S ^ 2 := by
    have := (div_lt_iff₀ hn_pos).mp hQ_gt
    linarith
  let a : ℝ := (S + Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) / (n : ℝ)
  let b : ℝ := (S - Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) / (n : ℝ)
  have hb_pos : 0 < b := by
    have hlt : ((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1) < S ^ 2 := by
      rw [div_lt_iff₀ hn1_pos]; nlinarith
    have hsq_lt : Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) < S :=
      (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq (Real.sqrt_sq hS.le)
    exact div_pos (by linarith) hn_pos
  have ha_pos : 0 < a := by
    have : 0 ≤ Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := Real.sqrt_nonneg _
    exact div_pos (by linarith) hn_pos
  let r : ℝ := Real.sqrt ((n : ℝ) * Q / S ^ 2 - 1)
  have hr_arg_pos : 0 < (n : ℝ) * Q / S ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (sq_pos_of_pos hS)]
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg_pos
  have hr_sq : r ^ 2 = ((n : ℝ) * Q - S ^ 2) / S ^ 2 := by
    rw [Real.sq_sqrt hr_arg_pos.le]; field_simp [hS.ne']
  let u : ℝ := Real.sqrt ((k : ℝ) / ((n : ℝ) - k))
  let u0 : ℝ := Real.sqrt (1 / ((n : ℝ) - 1))
  have hk_r_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk_lt
    linarith
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hk_r_pos hnk_pos)
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (div_pos one_pos hn1_pos)
  have hu_sq : u ^ 2 = (k : ℝ) / ((n : ℝ) - k) := Real.sq_sqrt (by positivity)
  have hu0_sq : u0 ^ 2 = 1 / ((n : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hu0_le_u : u0 ≤ u := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hn1_pos hnk_pos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    nlinarith
  have hxy_param : x = (S / (n : ℝ)) * (1 + r / u) ∧ y = (S / (n : ℝ)) * (1 - r * u) := by
    have hdiff_pos' : 0 < x - y := sub_pos.mpr hyx
    have hident : (k : ℝ) * ((n : ℝ) - k) * (x - y) ^ 2 = (n : ℝ) * Q - S ^ 2 := by
      have h1 : (n : ℝ) * ((k : ℝ) * x ^ 2 + ((n : ℝ) - k) * y ^ 2) -
          ((k : ℝ) * x + ((n : ℝ) - k) * y) ^ 2 = (k : ℝ) * ((n : ℝ) - k) * (x - y) ^ 2 := by ring
      rw [hxy_sq, hxy_sum] at h1
      exact h1.symm
    have hdiff_eq : x - y = (S / (n : ℝ)) * r * (u + u⁻¹) := by
      have hsq_eq : (x - y) ^ 2 = ((S / (n : ℝ)) * r * (u + u⁻¹)) ^ 2 := by
        have h1 : (x - y) ^ 2 = ((n : ℝ) * Q - S ^ 2) / ((k : ℝ) * ((n : ℝ) - k)) :=
          eq_div_of_mul_eq (by positivity) (by linarith)
        rw [h1]
        have hu_sum_sq : (u + u⁻¹) ^ 2 = (n : ℝ) ^ 2 / ((k : ℝ) * ((n : ℝ) - k)) := by
          have : (u + u⁻¹) ^ 2 = u ^ 2 + 2 + (u ^ 2)⁻¹ := by field_simp [hu_pos.ne']; ring
          rw [this, hu_sq]
          field_simp [hk_r_pos.ne', hnk_pos.ne']
          ring
        calc ((n : ℝ) * Q - S ^ 2) / ((k : ℝ) * ((n : ℝ) - k))
            = (S / (n : ℝ)) ^ 2 * (((n : ℝ) * Q - S ^ 2) / S ^ 2) *
                ((n : ℝ) ^ 2 / ((k : ℝ) * ((n : ℝ) - k))) := by
              field_simp [hS.ne', hn_pos.ne', hk_r_pos.ne', hnk_pos.ne']
          _ = (S / (n : ℝ)) ^ 2 * r ^ 2 * (u + u⁻¹) ^ 2 := by rw [← hr_sq, ← hu_sum_sq]
          _ = ((S / (n : ℝ)) * r * (u + u⁻¹)) ^ 2 := by ring
      have hrhs_pos : 0 < (S / (n : ℝ)) * r * (u + u⁻¹) := by positivity
      nlinarith
    have hx_eq : x = (S / (n : ℝ)) + (((n : ℝ) - k) / (n : ℝ)) * (x - y) := by
      field_simp [hn_pos.ne']; linarith
    have hy_eq : y = (S / (n : ℝ)) - ((k : ℝ) / (n : ℝ)) * (x - y) := by
      field_simp [hn_pos.ne']; linarith
    constructor
    · rw [hx_eq, hdiff_eq]
      have hfac : (((n : ℝ) - k) / (n : ℝ)) * (u + u⁻¹) = u⁻¹ := by
        have h1 : u * (u + u⁻¹) = (n : ℝ) / ((n : ℝ) - k) := by
          have : u * (u + u⁻¹) = u ^ 2 + 1 := by field_simp [hu_pos.ne']
          rw [this, hu_sq]; field_simp [hnk_pos.ne']; ring
        have h2 : (((n : ℝ) - k) / (n : ℝ)) * (u * (u + u⁻¹)) = 1 := by
          rw [h1]; field_simp [hn_pos.ne', hnk_pos.ne']
        field_simp [hu_pos.ne'] at h2 ⊢
        linarith
      calc S / (n : ℝ) + ((n : ℝ) - k) / (n : ℝ) * (S / (n : ℝ) * r * (u + u⁻¹))
          = S / (n : ℝ) * (1 + r * (((n : ℝ) - k) / (n : ℝ) * (u + u⁻¹))) := by ring
        _ = S / (n : ℝ) * (1 + r * u⁻¹) := by rw [hfac]
        _ = S / (n : ℝ) * (1 + r / u) := by rw [div_eq_mul_inv r u]
    · rw [hy_eq, hdiff_eq]
      have hfac : ((k : ℝ) / (n : ℝ)) * (u + u⁻¹) = u := by
        have h1 : u⁻¹ * (u + u⁻¹) = (n : ℝ) / (k : ℝ) := by
          have : u⁻¹ * (u + u⁻¹) = 1 + (u ^ 2)⁻¹ := by field_simp [hu_pos.ne']
          rw [this, hu_sq]; field_simp [hk_r_pos.ne', hnk_pos.ne']; ring
        have h2 : ((k : ℝ) / (n : ℝ)) * (u⁻¹ * (u + u⁻¹)) = 1 := by
          rw [h1]; field_simp [hn_pos.ne', hk_r_pos.ne']
        field_simp [hu_pos.ne'] at h2 ⊢
        linarith
      calc S / (n : ℝ) - (k : ℝ) / (n : ℝ) * (S / (n : ℝ) * r * (u + u⁻¹))
          = S / (n : ℝ) * (1 - r * ((k : ℝ) / (n : ℝ) * (u + u⁻¹))) := by ring
        _ = S / (n : ℝ) * (1 - r * u) := by rw [hfac]
  have hab_param : a = (S / (n : ℝ)) * (1 + r / u0) ∧ b = (S / (n : ℝ)) * (1 - r * u0) := by
    have hru0_mul : S * r * u0 = Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) := by
      have hsq_eq : (S * r * u0) ^ 2 = (Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) ^ 2 := by
        rw [mul_pow, mul_pow, hr_sq, hu0_sq, Real.sq_sqrt (by positivity)]
        field_simp [hS.ne', hn1_pos.ne']
      have h1 : 0 ≤ S * r * u0 := by positivity
      have h2 : 0 ≤ Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) := Real.sqrt_nonneg _
      exact (sq_eq_sq₀ h1 h2).mp hsq_eq
    have hru0_div : S * (r / u0) = Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := by
      have hsq_eq : (S * (r / u0)) ^ 2 = (Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) ^ 2 := by
        rw [mul_pow, div_pow, hr_sq, hu0_sq, Real.sq_sqrt (by positivity)]
        field_simp [hS.ne', hn1_pos.ne']
      have h1 : 0 ≤ S * (r / u0) := by positivity
      have h2 : 0 ≤ Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := Real.sqrt_nonneg _
      exact (sq_eq_sq₀ h1 h2).mp hsq_eq
    constructor
    · dsimp only [a]; rw [← hru0_div]; ring
    · dsimp only [b]; rw [← hru0_mul]; ring
  have hu_lt_inv : u < 1 / r := by
    have h1 : 0 < 1 - r * u :=
      pos_of_mul_pos_right (hxy_param.2 ▸ hy_pos) (div_pos hS hn_pos).le
    rw [lt_div_iff₀ hr_pos]; linarith
  have hu0_lt_inv : u0 < 1 / r := lt_of_le_of_lt hu0_le_u hu_lt_inv
  have hF_le : twoValLogProd r u ≤ twoValLogProd r u0 := by
    rcases eq_or_lt_of_le hu0_le_u with heq | hlt
    · rw [heq]
    · exact (twoValLogProd_strictAnti hr_pos ⟨hu0_pos, hu0_lt_inv⟩ ⟨hu_pos, hu_lt_inv⟩ hlt).le
  have hlog_vstar : Real.log (x ^ k * y ^ (n - k)) = (n : ℝ) * Real.log (S / (n : ℝ)) +
      (n : ℝ) * twoValLogProd r u := by
    rw [Real.log_mul (pow_pos hx_pos k).ne' (pow_pos hy_pos (n - k)).ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub (by omega), hxy_param.1, hxy_param.2]
    have hSn : 0 < S / (n : ℝ) := div_pos hS hn_pos
    have h1a : 0 < 1 + r / u := by positivity
    have h1b : 0 < 1 - r * u := pos_of_mul_pos_right (hxy_param.2 ▸ hy_pos) hSn.le
    rw [Real.log_mul hSn.ne' h1a.ne', Real.log_mul hSn.ne' h1b.ne']
    have hf1 : (n : ℝ) * (u ^ 2 / (1 + u ^ 2)) = (k : ℝ) := by
      rw [hu_sq]; field_simp [hnk_pos.ne', hn_pos.ne']; ring
    have hf2 : (n : ℝ) * (1 / (1 + u ^ 2)) = (n : ℝ) - k := by
      rw [hu_sq]; field_simp [hnk_pos.ne', hn_pos.ne']; ring
    dsimp only [twoValLogProd]
    calc (k : ℝ) * (Real.log (S / (n : ℝ)) + Real.log (1 + r / u)) +
          ((n : ℝ) - k) * (Real.log (S / (n : ℝ)) + Real.log (1 - r * u))
        = (n : ℝ) * Real.log (S / (n : ℝ)) +
          ((k : ℝ) * Real.log (1 + r / u) + ((n : ℝ) - k) * Real.log (1 - r * u)) := by ring
      _ = (n : ℝ) * Real.log (S / (n : ℝ)) +
          ((n : ℝ) * (u ^ 2 / (1 + u ^ 2)) * Real.log (1 + r / u) +
            (n : ℝ) * (1 / (1 + u ^ 2)) * Real.log (1 - r * u)) := by rw [hf1, hf2]
      _ = _ := by ring
  have hlog_ab : Real.log (a * b ^ (n - 1)) = (n : ℝ) * Real.log (S / (n : ℝ)) +
      (n : ℝ) * twoValLogProd r u0 := by
    rw [Real.log_mul ha_pos.ne' (pow_pos hb_pos (n - 1)).ne', Real.log_pow,
      Nat.cast_sub (by omega), Nat.cast_one, hab_param.1, hab_param.2]
    have hSn : 0 < S / (n : ℝ) := div_pos hS hn_pos
    have h1a : 0 < 1 + r / u0 := by positivity
    have h1b : 0 < 1 - r * u0 := pos_of_mul_pos_right (hab_param.2 ▸ hb_pos) hSn.le
    rw [Real.log_mul hSn.ne' h1a.ne', Real.log_mul hSn.ne' h1b.ne']
    have hf1 : (n : ℝ) * (u0 ^ 2 / (1 + u0 ^ 2)) = 1 := by
      rw [hu0_sq]; field_simp [hn1_pos.ne', hn_pos.ne']; ring
    have hf2 : (n : ℝ) * (1 / (1 + u0 ^ 2)) = (n : ℝ) - 1 := by
      rw [hu0_sq]; field_simp [hn1_pos.ne', hn_pos.ne']; ring
    dsimp only [twoValLogProd]
    calc (Real.log (S / (n : ℝ)) + Real.log (1 + r / u0)) +
          ((n : ℝ) - 1) * (Real.log (S / (n : ℝ)) + Real.log (1 - r * u0))
        = (n : ℝ) * Real.log (S / (n : ℝ)) +
          (1 * Real.log (1 + r / u0) + ((n : ℝ) - 1) * Real.log (1 - r * u0)) := by ring
      _ = (n : ℝ) * Real.log (S / (n : ℝ)) +
          ((n : ℝ) * (u0 ^ 2 / (1 + u0 ^ 2)) * Real.log (1 + r / u0) +
            (n : ℝ) * (1 / (1 + u0 ^ 2)) * Real.log (1 - r * u0)) := by rw [hf1, hf2]
      _ = _ := by ring
  have hlog_le : Real.log (x ^ k * y ^ (n - k)) ≤ Real.log (a * b ^ (n - 1)) := by
    rw [hlog_vstar, hlog_ab]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hF_le hn_pos.le)
  exact (Real.log_le_log_iff (mul_pos (pow_pos hx_pos k) (pow_pos hy_pos (n - k)))
    (mul_pos ha_pos (pow_pos hb_pos _))).mp hlog_le

/-- **Master Two-Moment Eigenvalue Product Bound**:
For every `n ≥ 2`, `S > 0`, and `Q` with `S² / n < Q < S²`, define
`a = (S + √((n - 1)(n Q - S²))) / n` and `b = (S - √((n Q - S²) / (n - 1))) / n`.
Then every nonnegative vector `λ : Fin n → ℝ` with `∑ λ_i = S` and `Q ≤ ∑ λ_i²` satisfies
`∏ i, λ i ≤ a * b ^ (n - 1)`. -/
theorem prod_le_of_sum_and_sum_sq {n : ℕ} (hn : 2 ≤ n) {S Q : ℝ}
    (hS : 0 < S) (hQ_gt : S ^ 2 / (n : ℝ) < Q) (hQ_lt : Q < S ^ 2)
    {lam : Fin n → ℝ} (hnn : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin n, lam i = S)
    (hsq : Q ≤ ∑ i : Fin n, (lam i) ^ 2) :
    ∏ i : Fin n, lam i ≤
      ((S + Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) / (n : ℝ)) *
      ((S - Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) / (n : ℝ)) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hvar_pos : 0 < (n : ℝ) * Q - S ^ 2 := by
    have := (div_lt_iff₀ hn_pos).mp hQ_gt
    linarith
  let a : ℝ := (S + Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) / (n : ℝ)
  let b : ℝ := (S - Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) / (n : ℝ)
  -- Check `b > 0`, `a > b`, `a + (n - 1) * b = S`, `a^2 + (n - 1) * b^2 = Q`
  have hb_pos : 0 < b := by
    have hlt : ((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1) < S ^ 2 := by
      rw [div_lt_iff₀ hn1_pos]
      nlinarith
    have hsq_lt : Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) < S :=
      (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq (Real.sqrt_sq hS.le)
    exact div_pos (by linarith) hn_pos
  have ha_pos : 0 < a := by
    have : 0 ≤ Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := Real.sqrt_nonneg _
    exact div_pos (by linarith) hn_pos
  have hab_sum : a + ((n : ℝ) - 1) * b = S := by
    have hsqrt_rel : ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) =
        Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := by
      have hsq_eq : (((n : ℝ) - 1) * Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) ^ 2 =
          (Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hn1_pos.ne']
      have h1 : 0 ≤ ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) := by positivity
      have h2 : 0 ≤ Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := Real.sqrt_nonneg _
      nlinarith
    dsimp only [a, b]
    field_simp [hn_pos.ne']
    linarith
  have hab_sq : a ^ 2 + ((n : ℝ) - 1) * b ^ 2 = Q := by
    have hsqrt_rel : ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) =
        Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := by
      have hsq_eq : (((n : ℝ) - 1) * Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) ^ 2 =
          (Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hn1_pos.ne']
      have h1 : 0 ≤ ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) := by positivity
      have h2 : 0 ≤ Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2)) := Real.sqrt_nonneg _
      nlinarith
    have hsq1 : (Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) ^ 2 =
        ((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2) := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) ^ 2 =
        ((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1) := Real.sq_sqrt (by positivity)
    dsimp only [a, b]
    field_simp [hn_pos.ne']
    have hlin : (S + Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) ^ 2 +
        ((n : ℝ) - 1) * (S - Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) ^ 2 =
        (n : ℝ) * S ^ 2 + ((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2) +
          ((n : ℝ) - 1) * (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1)) := by
      nlinarith [hsqrt_rel, hsq1, hsq2]
    rw [hlin, mul_div_cancel₀ _ hn1_pos.ne']
    ring
  -- Compact feasible region `K`
  let K : Set (Fin n → ℝ) :=
    {v | (∀ i, 0 ≤ v i) ∧ (∑ i : Fin n, v i = S) ∧ (Q ≤ ∑ i : Fin n, (v i) ^ 2)}
  have hlam_mem : lam ∈ K := ⟨hnn, hsum, hsq⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let v0 : Fin n → ℝ := fun i => if i = i0 then a else b
  have hv0_mem : v0 ∈ K := by
    refine ⟨fun i => by dsimp only [v0]; split_ifs <;> linarith, ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, v0 i = ((n : ℝ) - 1) * b := by
        have heq : ∀ i ∈ Finset.univ.erase i0, v0 i = b := fun i hi => by
          simp [v0, (Finset.mem_erase.mp hi).1]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hrest]; simp [v0, hab_sum]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (v0 i) ^ 2 = ((n : ℝ) - 1) * b ^ 2 := by
        have heq : ∀ i ∈ Finset.univ.erase i0, (v0 i) ^ 2 = b ^ 2 := fun i hi => by
          simp [v0, (Finset.mem_erase.mp hi).1]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hrest]; simp [v0, hab_sq]
  have hv0_prod : ∏ i : Fin n, v0 i = a * b ^ (n - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0, v0 i = b ^ (n - 1) := by
      have heq : ∀ i ∈ Finset.univ.erase i0, v0 i = b := fun i hi => by
        simp [v0, (Finset.mem_erase.mp hi).1]
      rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest]; simp [v0]
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {v : Fin n → ℝ | ∀ i, 0 ≤ v i} := by
      have heq : {v : Fin n → ℝ | ∀ i, 0 ≤ v i} = ⋂ i : Fin n, {v : Fin n → ℝ | 0 ≤ v i} := by
        ext v; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {v : Fin n → ℝ | ∑ i : Fin n, v i = S} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {v : Fin n → ℝ | Q ≤ ∑ i : Fin n, (v i) ^ 2} :=
      isClosed_le continuous_const (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hK_sub : K ⊆ Metric.closedBall (0 : Fin n → ℝ) S := by
    intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hS.le).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hv.1 i)]
    calc v i ≤ ∑ j : Fin n, v j := Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)
      _ = S := hv.2.1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : Fin n → ℝ) S).of_isClosed_subset hK_closed hK_sub
  let P : (Fin n → ℝ) → ℝ := fun v => ∏ i : Fin n, v i
  have hP_cont : Continuous P := by fun_prop
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := hK_comp.exists_isMaxOn ⟨v0, hv0_mem⟩ hP_cont.continuousOn
  -- Show `P vstar ≤ a * b ^ (n - 1)`, then `P lam ≤ P vstar ≤ a * b ^ (n - 1)`!
  suffices hmax_le : P vstar ≤ a * b ^ (n - 1) from
    (hvstar_max hlam_mem).trans hmax_le
  have hPstar_pos : 0 < P vstar :=
    lt_of_lt_of_le (by show 0 < ∏ i : Fin n, v0 i; rw [hv0_prod]; positivity) (hvstar_max hv0_mem)
  have hvstar_pos : ∀ i : Fin n, 0 < vstar i := by
    intro i
    rcases lt_or_eq_of_le (hvstar_mem.1 i) with hpos | h0
    · exact hpos
    · exfalso
      have hp0 : P vstar = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      linarith
  -- Step 1: `∑ (vstar i)^2 = Q`
  have hsq_eq : ∑ i : Fin n, (vstar i) ^ 2 = Q := by
    by_contra hne
    have hgt : Q < ∑ i : Fin n, (vstar i) ^ 2 := lt_of_le_of_ne hvstar_mem.2.2 (Ne.symm hne)
    -- `vstar` is not constant, else `∑ v^2 = S^2 / n < Q`
    have hnot_const : ∃ i j : Fin n, vstar i < vstar j := by
      by_contra hall
      push Not at hall
      have heq_all : ∀ i : Fin n, vstar i = S / (n : ℝ) := by
        have hconst : ∀ i j : Fin n, vstar i = vstar j := fun i j =>
          le_antisymm (hall j i) (hall i j)
        intro i
        have hs := hvstar_mem.2.1
        have hsum_c : ∑ j : Fin n, vstar j = (n : ℝ) * vstar i := by
          rw [Finset.sum_congr rfl fun j _ => hconst j i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_c] at hs
        exact (eq_div_iff hn_pos.ne').mpr (by linarith)
      have hsq_c : ∑ i : Fin n, (vstar i) ^ 2 = S ^ 2 / (n : ℝ) := by
        simp_rw [heq_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      linarith
    obtain ⟨i, j, hij⟩ := hnot_const
    have hij_ne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    let diff : ℝ := vstar j - vstar i
    have hdiff_pos : 0 < diff := sub_pos.mpr hij
    let gap : ℝ := (∑ k : Fin n, (vstar k) ^ 2) - Q
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    let ε : ℝ := min (diff / 2) (gap / (2 * diff))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_le1 : ε ≤ diff / 2 := min_le_left _ _
    have hε_le2 : ε ≤ gap / (2 * diff) := min_le_right _ _
    let v' : Fin n → ℝ := fun k =>
      if k = i then vstar i + ε else if k = j then vstar j - ε else vstar k
    have hv'_mem : v' ∈ K := by
      refine ⟨fun k => ?_, ?_, ?_⟩
      · dsimp only [v']; split_ifs
        · linarith [hvstar_pos i]
        · linarith [hvstar_pos i, hε_le1]
        · exact (hvstar_pos k).le
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
        have hs0 := hvstar_mem.2.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)] at hs0
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, v' k =
            ∑ k ∈ (Finset.univ.erase i).erase j, vstar k :=
          Finset.sum_congr rfl fun k hk => by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [v', hki, hkj]
        rw [hrest]; simp only [v', hij_ne.symm, ↓reduceIte]; linarith
      · have hsq_diff : ∑ k : Fin n, (v' k) ^ 2 =
            (∑ k : Fin n, (vstar k) ^ 2) - 2 * ε * (diff - ε) := by
          rw [← Finset.add_sum_erase Finset.univ (fun k => (v' k) ^ 2) (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) (fun k => (v' k) ^ 2)
              (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩),
            ← Finset.add_sum_erase Finset.univ (fun k => (vstar k) ^ 2) (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) (fun k => (vstar k) ^ 2)
              (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (v' k) ^ 2 =
              ∑ k ∈ (Finset.univ.erase i).erase j, (vstar k) ^ 2 :=
            Finset.sum_congr rfl fun k hk => by
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [v', hki, hkj]
          rw [hrest]; simp only [v', hij_ne.symm, ↓reduceIte, diff]; ring
        rw [hsq_diff]
        have h2e : 2 * ε * diff ≤ gap := by
          have h := mul_le_mul_of_nonneg_left hε_le2 (by positivity : (0 : ℝ) ≤ 2 * diff)
          rw [mul_div_cancel₀ _ (by positivity)] at h
          linarith
        have h2sq : 0 ≤ 2 * ε ^ 2 := by positivity
        dsimp only [gap] at h2e
        nlinarith
    have hP'_gt : P vstar < P v' := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ vstar (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) vstar
          (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩),
        ← Finset.mul_prod_erase Finset.univ v' (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) v'
          (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, v' k =
          ∏ k ∈ (Finset.univ.erase i).erase j, vstar k :=
        Finset.prod_congr rfl fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [v', hki, hkj]
      have hrest_pos : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, vstar k :=
        Finset.prod_pos fun k _ => hvstar_pos k
      rw [hrest]; simp only [v', hij_ne.symm, ↓reduceIte]
      have hmul_gt : vstar i * vstar j < (vstar i + ε) * (vstar j - ε) := by
        have : (vstar i + ε) * (vstar j - ε) - vstar i * vstar j = ε * (diff - ε) := by
          simp only [diff]; ring
        nlinarith
      nlinarith
    exact not_lt_of_ge (hvstar_max hv'_mem) hP'_gt
  -- Step 2: `vstar` takes at most 2 distinct values
  have hat_most_two : ∀ i j k : Fin n,
      vstar i = vstar j ∨ vstar j = vstar k ∨ vstar k = vstar i := by
    intro i j k
    by_contra h3
    push Not at h3
    obtain ⟨hxy, hyz, hzx⟩ := h3
    have hij_ne : i ≠ j := fun h => hxy (congrArg vstar h)
    have hjk_ne : j ≠ k := fun h => hyz (congrArg vstar h)
    have hki_ne : k ≠ i := fun h => hzx (congrArg vstar h)
    obtain ⟨x', y', z', hx', hy', hz', hs3, hq3, hp3⟩ :=
      no_three_distinct_max (hvstar_pos i) (hvstar_pos j) (hvstar_pos k) hxy hyz hzx
    let v' : Fin n → ℝ := fun l =>
      if l = i then x' else if l = j then y' else if l = k then z' else vstar l
    have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
    have hmem_k : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjk_ne.symm, Finset.mem_erase.mpr ⟨hki_ne, Finset.mem_univ k⟩⟩
    have hrest_eq : ∀ l ∈ ((Finset.univ.erase i).erase j).erase k, v' l = vstar l := fun l hl => by
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
      simp [v', hli, hlj, hlk]
    have hv'_mem : v' ∈ K := by
      refine ⟨fun l => ?_, ?_, ?_⟩
      · dsimp only [v']; split_ifs <;> linarith [hvstar_pos l]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
        have hs0 := hvstar_mem.2.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hs0
        rw [Finset.sum_congr rfl hrest_eq]
        simp only [v', hij_ne.symm, hki_ne, hjk_ne.symm, ↓reduceIte]; linarith
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
        have hq0 := hvstar_mem.2.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hq0
        rw [Finset.sum_congr rfl fun l hl => by rw [hrest_eq l hl]]
        simp only [v', hij_ne.symm, hki_ne, hjk_ne.symm, ↓reduceIte]; linarith
    have hP'_gt : P vstar < P v' := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ vstar (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) vstar hmem_j,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) vstar hmem_k,
        ← Finset.mul_prod_erase Finset.univ v' (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) v' hmem_j,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) v' hmem_k]
      rw [Finset.prod_congr rfl hrest_eq]
      have hrest_pos : 0 < ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, vstar l :=
        Finset.prod_pos fun l _ => hvstar_pos l
      simp only [v', hij_ne.symm, hki_ne, hjk_ne.symm, ↓reduceIte]
      nlinarith
    exact not_lt_of_ge (hvstar_max hv'_mem) hP'_gt
  -- Step 3: `vstar` takes exactly 2 distinct values `x > y > 0`, with multiplicities `k` and `n - k`
  have htwo_vals : ∃ x y : ℝ, y < x ∧ 0 < y ∧
      (∀ i : Fin n, vstar i = x ∨ vstar i = y) ∧
      (∃ i : Fin n, vstar i = x) ∧ (∃ j : Fin n, vstar j = y) := by
    have hne_pair : ∃ i j : Fin n, vstar i ≠ vstar j := by
      by_contra hall
      push Not at hall
      have hconst : ∀ i : Fin n, vstar i = S / (n : ℝ) := fun i => by
        have hs := hvstar_mem.2.1
        have hsum_c : ∑ j : Fin n, vstar j = (n : ℝ) * vstar i := by
          rw [Finset.sum_congr rfl fun j _ => hall j i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_c] at hs
        exact (eq_div_iff hn_pos.ne').mpr (by linarith)
      have hsq_c : ∑ i : Fin n, (vstar i) ^ 2 = S ^ 2 / (n : ℝ) := by
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      linarith
    obtain ⟨i1, i2, h12⟩ := hne_pair
    rcases lt_or_gt_of_ne h12 with hlt | hgt
    · refine ⟨vstar i2, vstar i1, hlt, hvstar_pos i1, fun l => ?_, ⟨i2, rfl⟩, ⟨i1, rfl⟩⟩
      rcases hat_most_two i1 i2 l with h | h | h
      · exact absurd h h12
      · exact Or.inl h.symm
      · exact Or.inr h
    · refine ⟨vstar i1, vstar i2, hgt, hvstar_pos i2, fun l => ?_, ⟨i1, rfl⟩, ⟨i2, rfl⟩⟩
      rcases hat_most_two i1 i2 l with h | h | h
      · exact absurd h h12
      · exact Or.inr h.symm
      · exact Or.inl h
  obtain ⟨x, y, hyx, hy_pos, hvals, ⟨ix, hix⟩, ⟨iy, hiy⟩⟩ := htwo_vals
  have hx_pos : 0 < x := lt_trans hy_pos hyx
  classical
  let Aset : Finset (Fin n) := Finset.univ.filter fun i => vstar i = x
  let Bset : Finset (Fin n) := Finset.univ.filter fun i => vstar i ≠ x
  let k : ℕ := Aset.card
  have hk_pos : 1 ≤ k := Finset.one_le_card.mpr ⟨ix, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩⟩
  have hB_card : Bset.card = n - k := by
    have hdisj : Disjoint Aset Bset :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Aset ∪ Bset = Finset.univ := by
      ext i; simp [Aset, Bset, em]
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hk_lt : k < n := by
    have hB_pos : 1 ≤ Bset.card :=
      Finset.one_le_card.mpr ⟨iy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hiy]; exact hyx.ne⟩⟩
    omega
  have hB_val : ∀ i ∈ Bset, vstar i = y := fun i hi => by
    have hne : vstar i ≠ x := (Finset.mem_filter.mp hi).2
    exact (hvals i).resolve_left hne
  have hdisjAB : Disjoint Aset Bset := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunionAB : Aset ∪ Bset = Finset.univ := by ext i; simp [Aset, Bset, em]
  have hxy_sum : (k : ℝ) * x + ((n : ℝ) - k) * y = S := by
    have hs := hvstar_mem.2.1
    rw [← hunionAB, Finset.sum_union hdisjAB] at hs
    have hA : ∑ i ∈ Aset, vstar i = (k : ℝ) * x := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ i ∈ Bset, vstar i = ((n : ℝ) - k) * y := by
      rw [Finset.sum_congr rfl hB_val, Finset.sum_const, hB_card, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
    linarith
  have hxy_sq : (k : ℝ) * x ^ 2 + ((n : ℝ) - k) * y ^ 2 = Q := by
    have hs := hsq_eq
    rw [← hunionAB, Finset.sum_union hdisjAB] at hs
    have hA : ∑ i ∈ Aset, (vstar i) ^ 2 = (k : ℝ) * x ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ i ∈ Bset, (vstar i) ^ 2 = ((n : ℝ) - k) * y ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hB_val i hi], Finset.sum_const, hB_card,
        nsmul_eq_mul, Nat.cast_sub (by omega)]
    linarith
  have hPstar_eq : P vstar = x ^ k * y ^ (n - k) := by
    dsimp only [P]
    rw [← hunionAB, Finset.prod_union hdisjAB]
    have hA : ∏ i ∈ Aset, vstar i = x ^ k := by
      rw [Finset.prod_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.prod_const]
    have hB : ∏ i ∈ Bset, vstar i = y ^ (n - k) := by
      rw [Finset.prod_congr rfl hB_val, Finset.prod_const, hB_card]
    rw [hA, hB]
  rw [hPstar_eq]
  exact two_val_prod_le hn hk_pos hk_lt hS hQ_gt hQ_lt hyx hy_pos hxy_sum hxy_sq

/-- Spectral lift of `prod_le_of_sum_and_sum_sq` to any real `PosSemidef` matrix `M`. -/
theorem posSemidef_det_le_of_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hn : 2 ≤ Fintype.card ι)
    {S Q : ℝ} (hS : 0 < S) (hQ_gt : S ^ 2 / (Fintype.card ι : ℝ) < Q) (hQ_lt : Q < S ^ 2)
    (htr : M.trace = S) (htr2 : Q ≤ (M * M).trace) :
    M.det ≤
      ((S + Real.sqrt (((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) * Q - S ^ 2))) /
        (Fintype.card ι : ℝ)) *
      ((S - Real.sqrt (((Fintype.card ι : ℝ) * Q - S ^ 2) / ((Fintype.card ι : ℝ) - 1))) /
        (Fintype.card ι : ℝ)) ^ (Fintype.card ι - 1) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let lam : Fin (Fintype.card ι) → ℝ := fun i => hM.isHermitian.eigenvalues (e i)
  have hnn : ∀ i, 0 ≤ lam i := fun i => hM.eigenvalues_nonneg (e i)
  have hsum : ∑ i : Fin (Fintype.card ι), lam i = S := by
    rw [Equiv.sum_comp e hM.isHermitian.eigenvalues]
    have ht : M.trace = ∑ x : ι, hM.isHermitian.eigenvalues x := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.trace_eq_sum_eigenvalues
    linarith
  have hsq : Q ≤ ∑ i : Fin (Fintype.card ι), (lam i) ^ 2 := by
    rw [Equiv.sum_comp e (fun x => (hM.isHermitian.eigenvalues x) ^ 2),
      ← isHermitian_trace_mul_self_eq_sum_sq hM.isHermitian]
    exact htr2
  have hdet : M.det = ∏ i : Fin (Fintype.card ι), lam i := by
    rw [Equiv.prod_comp e hM.isHermitian.eigenvalues]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.det_eq_prod_eigenvalues
  rw [hdet]
  exact prod_le_of_sum_and_sum_sq hn hS hQ_gt hQ_lt hnn hsum hsq

/-! ### 4. Barba's Sharp Bound (1933) for All Odd `n` -/

/-- Dot product of two `±1` rows of length `n` equals `n - 2 * #{k | u k ≠ v k}`. -/
private lemma sign_dot_eq_sub_two_hamming {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1) [DecidablePred (fun k => u k ≠ v k)] :
    ∑ k : Fin n, u k * v k = (n : ℝ) - 2 * ((Finset.univ.filter fun k => u k ≠ v k).card : ℝ) := by
  have hterm : ∀ k : Fin n, u k * v k = 1 - if u k ≠ v k then (2 : ℝ) else 0 := fun k => by
    rcases hu k with h1 | h1 <;> rcases hv k with h2 | h2 <;> norm_num [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    nsmul_eq_mul]
  ring

/-- **Barba's Sharp Bound (1933)** on the Hadamard Maximal Determinant Problem (ProofAtlas `#372`):
For every odd `n ≥ 1` and every `±1` matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`(det A)² ≤ (2n - 1)(n - 1)^{n - 1}`. -/
theorem barba_odd_bound {n : ℕ} (hodd : Odd n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) :
    (A.det) ^ 2 ≤ (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hb := hadamard_sign_bound hA
    norm_num at hb ⊢
    exact hb
  · rcases hodd with ⟨m, hm⟩
    have hn3 : 3 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let G : Matrix (Fin n) (Fin n) ℝ := A * Aᵀ
    have hG_psd : G.PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Aᵀ
      simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
    have hG_det : G.det = (A.det) ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    have hG_tr : G.trace = (n : ℝ) ^ 2 := by
      simp [G, Matrix.trace, Matrix.diag, hA.gram_diag, sq]
    -- Every off-diagonal entry `G i j` is an odd integer, hence `(G i j)^2 ≥ 1`!
    have hoff_ge : ∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ (G i j) ^ 2 := by
      intro i j _
      classical
      have hd := sign_dot_eq_sub_two_hamming (hA i) (hA j)
      have hGij : G i j = (n : ℝ) - 2 * ((Finset.univ.filter fun r => A i r ≠ A j r).card : ℝ) := by
        simpa only [G, Matrix.mul_apply, Matrix.transpose_apply] using hd
      let d : ℕ := (Finset.univ.filter fun r => A i r ≠ A j r).card
      have hodd_int : G i j = (((n : ℤ) - 2 * (d : ℤ) : ℤ) : ℝ) := by
        rw [hGij]; push_cast [d]; ring
      have hne0 : ((n : ℤ) - 2 * (d : ℤ)) ≠ 0 := by omega
      have habs : (1 : ℤ) ≤ |(n : ℤ) - 2 * (d : ℤ)| := Int.one_le_abs hne0
      have hsq_z : (1 : ℤ) ≤ ((n : ℤ) - 2 * (d : ℤ)) ^ 2 := by
        nlinarith [sq_abs ((n : ℤ) - 2 * (d : ℤ))]
      rw [hodd_int]
      exact_mod_cast hsq_z
    -- Hence `Tr(G^2) = ∑_{i, j} (G i j)^2 ≥ n^3 + n(n - 1)`
    have hG_tr2 : (n : ℝ) ^ 3 + (n : ℝ) * ((n : ℝ) - 1) ≤ (G * G).trace := by
      have hsym : ∀ i j : Fin n, G j i = G i j := fun i j => by
        simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      have htr_eq : (G * G).trace = ∑ i : Fin n, ∑ j : Fin n, (G i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsym i j, sq]
      rw [htr_eq]
      have hrow_ge : ∀ i : Fin n, (n : ℝ) ^ 2 + ((n : ℝ) - 1) ≤ ∑ j : Fin n, (G i j) ^ 2 := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : (G i i) ^ 2 = (n : ℝ) ^ 2 := by rw [show G i i = (n : ℝ) from hA.gram_diag i]
        have hoff_sum : (n : ℝ) - 1 ≤ ∑ j ∈ Finset.univ.erase i, (G i j) ^ 2 := by
          calc (n : ℝ) - 1 = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                  Nat.cast_sub (by omega), Nat.cast_one]
            _ ≤ ∑ j ∈ Finset.univ.erase i, (G i j) ^ 2 :=
                Finset.sum_le_sum fun j hj => hoff_ge i j (Finset.mem_erase.mp hj).1.symm
        linarith
      calc (n : ℝ) ^ 3 + (n : ℝ) * ((n : ℝ) - 1)
          = ∑ _i : Fin n, ((n : ℝ) ^ 2 + ((n : ℝ) - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (G i j) ^ 2 := Finset.sum_le_sum fun i _ => hrow_ge i
    -- Apply `posSemidef_det_le_of_trace_sq` with `S = n^2`, `Q = n^3 + n(n - 1)`!
    let S : ℝ := (n : ℝ) ^ 2
    let Q : ℝ := (n : ℝ) ^ 3 + (n : ℝ) * ((n : ℝ) - 1)
    have hS : 0 < S := sq_pos_of_pos hn_pos
    have hn3_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hQ_gt : S ^ 2 / (Fintype.card (Fin n) : ℝ) < Q := by
      rw [Fintype.card_fin, div_lt_iff₀ hn_pos]
      dsimp only [S, Q]; nlinarith
    have hQ_lt : Q < S ^ 2 := by
      dsimp only [S, Q]; nlinarith
    have hbound := posSemidef_det_le_of_trace_sq hG_psd (by rw [Fintype.card_fin]; exact hn2)
      hS hQ_gt hQ_lt hG_tr hG_tr2
    rw [Fintype.card_fin, hG_det] at hbound
    have hvar : (n : ℝ) * Q - S ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by dsimp only [S, Q]; ring
    have ha_simp : (S + Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) * Q - S ^ 2))) / (n : ℝ) =
        2 * (n : ℝ) - 1 := by
      rw [hvar]
      have hsq : Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) =
          (n : ℝ) * ((n : ℝ) - 1) := by
        rw [show ((n : ℝ) - 1) * ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) = ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 by ring,
          Real.sqrt_sq (by nlinarith)]
      rw [hsq]; dsimp only [S]; field_simp [hn_pos.ne']; ring
    have hb_simp : (S - Real.sqrt (((n : ℝ) * Q - S ^ 2) / ((n : ℝ) - 1))) / (n : ℝ) =
        (n : ℝ) - 1 := by
      rw [hvar, mul_div_cancel_right₀ _ (by linarith : (n : ℝ) - 1 ≠ 0),
        Real.sqrt_sq hn_pos.le]
      dsimp only [S]; field_simp [hn_pos.ne']
    rw [ha_simp, hb_simp] at hbound
    exact hbound

/-! ### 5. Ehlich–Wojtas Sharp Bound (1964) for All `n ≡ 2 (mod 4)` -/

/-- Hamming-distance parity additivity modulo 2 for `±1` vectors. -/
private lemma hamming_parity_add {n : ℕ} {u v w : Fin n → ℝ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1) (hw : ∀ k, w k = 1 ∨ w k = -1)
    [DecidablePred (fun k => u k ≠ v k)] [DecidablePred (fun k => v k ≠ w k)]
    [DecidablePred (fun k => u k ≠ w k)] :
    ((Finset.univ.filter fun k => u k ≠ w k).card) % 2 =
      ((Finset.univ.filter fun k => u k ≠ v k).card +
       (Finset.univ.filter fun k => v k ≠ w k).card) % 2 := by
  have hpoint : ∀ k : Fin n,
      (if u k ≠ w k then (1 : ℕ) else 0) + 2 * (if u k ≠ v k ∧ v k ≠ w k then 1 else 0) =
      (if u k ≠ v k then 1 else 0) + (if v k ≠ w k then 1 else 0) := fun k => by
    rcases hu k with h1 | h1 <;> rcases hv k with h2 | h2 <;> rcases hw k with h3 | h3 <;>
      norm_num [h1, h2, h3]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun k _ => hpoint k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  omega

/-- Principal-block bound used in Ehlich–Wojtas: if an `a × a` `PosSemidef` matrix `M` has
diagonal `n` (`n ≥ 6`) and off-diagonal entries satisfying `(M i j)^2 ≥ 4`, then
`det M ≤ (n + 2 a - 2) * (n - 2)^{a - 1}` for every `a ≥ 1`. -/
private lemma ehlich_block_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn6 : 6 ≤ n) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hdiag : ∀ i : ι, M i i = (n : ℝ))
    (hoff : ∀ i j : ι, i ≠ j → (4 : ℝ) ≤ (M i j) ^ 2)
    (ha1 : 1 ≤ Fintype.card ι) :
    M.det ≤ ((n : ℝ) + 2 * (Fintype.card ι : ℝ) - 2) *
      ((n : ℝ) - 2) ^ (Fintype.card ι - 1) := by
  set a : ℕ := Fintype.card ι
  by_cases ha_eq : a = 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i0⟩ := hne
    have hdet : M.det = M i0 i0 := by
      have e : ι ≃ Fin 1 := Fintype.equivFinOfCardEq ha_eq
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Subsingleton.elim (e.symm 0) i0]
    rw [hdet, hdiag i0, ha_eq]
    simp
  · have ha2 : 2 ≤ a := by omega
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hn_r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    have ha_r : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have htr : M.trace = (a : ℝ) * (n : ℝ) := by
      simp [Matrix.trace, Matrix.diag, hdiag, a]
    have htr2 : (a : ℝ) * (n : ℝ) ^ 2 + 4 * (a : ℝ) * ((a : ℝ) - 1) ≤ (M * M).trace := by
      have hsym : ∀ i j : ι, M j i = M i j := fun i j => by
        have hij := congrFun (congrFun hM.isHermitian.eq j) i
        simpa only [Matrix.conjTranspose_apply, star_trivial] using hij.symm
      have htr_eq : (M * M).trace = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsym i j, sq]
      rw [htr_eq]
      have hrow_ge : ∀ i : ι, (n : ℝ) ^ 2 + 4 * ((a : ℝ) - 1) ≤ ∑ j : ι, (M i j) ^ 2 := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hd : (M i i) ^ 2 = (n : ℝ) ^ 2 := by rw [hdiag i]
        have ho : 4 * ((a : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
          calc 4 * ((a : ℝ) - 1) = ∑ _j ∈ Finset.univ.erase i, (4 : ℝ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
                ring
            _ ≤ ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 :=
                Finset.sum_le_sum fun j hj => hoff i j (Finset.mem_erase.mp hj).1.symm
        linarith
      calc (a : ℝ) * (n : ℝ) ^ 2 + 4 * (a : ℝ) * ((a : ℝ) - 1)
          = ∑ _i : ι, ((n : ℝ) ^ 2 + 4 * ((a : ℝ) - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := Finset.sum_le_sum fun i _ => hrow_ge i
    let S : ℝ := (a : ℝ) * (n : ℝ)
    let Q : ℝ := (a : ℝ) * (n : ℝ) ^ 2 + 4 * (a : ℝ) * ((a : ℝ) - 1)
    have hS : 0 < S := by positivity
    have hQ_gt : S ^ 2 / (a : ℝ) < Q := by
      rw [div_lt_iff₀ ha_pos]
      dsimp only [S, Q]; nlinarith
    have hQ_lt : Q < S ^ 2 := by
      dsimp only [S, Q]
      have h1 : (4 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      have h2 : 0 < (a : ℝ) * ((a : ℝ) - 1) := by nlinarith
      nlinarith
    have hbound := posSemidef_det_le_of_trace_sq hM ha2 hS hQ_gt hQ_lt htr htr2
    have hvar : (a : ℝ) * Q - S ^ 2 = 4 * (a : ℝ) ^ 2 * ((a : ℝ) - 1) := by dsimp only [S, Q]; ring
    have ha_simp : (S + Real.sqrt (((a : ℝ) - 1) * ((a : ℝ) * Q - S ^ 2))) / (a : ℝ) =
        (n : ℝ) + 2 * (a : ℝ) - 2 := by
      rw [hvar]
      have hsq : Real.sqrt (((a : ℝ) - 1) * (4 * (a : ℝ) ^ 2 * ((a : ℝ) - 1))) =
          2 * (a : ℝ) * ((a : ℝ) - 1) := by
        rw [show ((a : ℝ) - 1) * (4 * (a : ℝ) ^ 2 * ((a : ℝ) - 1)) =
          (2 * (a : ℝ) * ((a : ℝ) - 1)) ^ 2 by ring, Real.sqrt_sq (by nlinarith)]
      rw [hsq]; dsimp only [S]; field_simp [ha_pos.ne']; ring
    have hb_simp : (S - Real.sqrt (((a : ℝ) * Q - S ^ 2) / ((a : ℝ) - 1))) / (a : ℝ) =
        (n : ℝ) - 2 := by
      rw [hvar, mul_div_cancel_right₀ _ (by linarith : (a : ℝ) - 1 ≠ 0)]
      have hsq : Real.sqrt (4 * (a : ℝ) ^ 2) = 2 * (a : ℝ) := by
        rw [show 4 * (a : ℝ) ^ 2 = (2 * (a : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hsq]; dsimp only [S]; field_simp [ha_pos.ne']
    simpa only [a, ha_simp, hb_simp] using hbound

/-- **Ehlich–Wojtas Sharp Bound (1964)** on the Hadamard Maximal Determinant Problem
(ProofAtlas `#372`): For every `n ≡ 2 (mod 4)` and every `±1` matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`(det A)² ≤ (2n - 2)²(n - 2)^{n - 2}`. -/
theorem ehlich_wojtas_mod4_bound {n : ℕ} (hmod : n % 4 = 2) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) :
    (A.det) ^ 2 ≤ (2 * (n : ℝ) - 2) ^ 2 * ((n : ℝ) - 2) ^ (n - 2) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hb := hadamard_sign_bound hA
    norm_num at hb ⊢
    exact hb
  · have hn6 : 6 ≤ n := by omega
    have hn_r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    let G : Matrix (Fin n) (Fin n) ℝ := A * Aᵀ
    have hG_psd : G.PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Aᵀ
      simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
    have hG_det : G.det = (A.det) ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    classical
    let i0 : Fin n := ⟨0, by omega⟩
    let p : Fin n → Prop := fun i =>
      (Finset.univ.filter fun k => A i0 k ≠ A i k).card % 2 = 0
    have hfisch := fischer_partition hG_psd p
    let G0 : Matrix {x : Fin n // p x} {x : Fin n // p x} ℝ :=
      G.submatrix (fun i : {x : Fin n // p x} => i.1) (fun i : {x : Fin n // p x} => i.1)
    let G1 : Matrix {x : Fin n // ¬ p x} {x : Fin n // ¬ p x} ℝ :=
      G.submatrix (fun i : {x : Fin n // ¬ p x} => i.1) (fun i : {x : Fin n // ¬ p x} => i.1)
    have hG0_psd : G0.PosSemidef := hG_psd.submatrix (fun i : {x : Fin n // p x} => i.1)
    have hG1_psd : G1.PosSemidef := hG_psd.submatrix (fun i : {x : Fin n // ¬ p x} => i.1)
    have hsame_class_ge4 : ∀ i j : Fin n, (p i ↔ p j) → (4 : ℝ) ≤ (G i j) ^ 2 := by
      intro i j hij_p
      have hpar := hamming_parity_add (hA i) (hA i0) (hA j)
      have hsym_i : (Finset.univ.filter fun k => A i k ≠ A i0 k).card =
          (Finset.univ.filter fun k => A i0 k ≠ A i k).card := by
        congr 1; ext k; simp [ne_comm]
      rw [hsym_i] at hpar
      have heven : (Finset.univ.filter fun k => A i k ≠ A j k).card % 2 = 0 := by
        dsimp only [p] at hij_p
        omega
      let d : ℕ := (Finset.univ.filter fun k => A i k ≠ A j k).card
      have hd_eq : G i j = (n : ℝ) - 2 * (d : ℝ) := by
        simpa only [G, Matrix.mul_apply, Matrix.transpose_apply, d] using
          sign_dot_eq_sub_two_hamming (hA i) (hA j)
      have hmod4_z : ((n : ℤ) - 2 * (d : ℤ)) % 4 = 2 := by omega
      have habs2 : (2 : ℤ) ≤ |(n : ℤ) - 2 * (d : ℤ)| := by
        rcases le_or_gt 0 ((n : ℤ) - 2 * (d : ℤ)) with hnn | hneg
        · rw [abs_of_nonneg hnn]; omega
        · rw [abs_of_neg hneg]; omega
      have hsq4_z : (4 : ℤ) ≤ ((n : ℤ) - 2 * (d : ℤ)) ^ 2 := by
        nlinarith [sq_abs ((n : ℤ) - 2 * (d : ℤ))]
      have hGij_z : G i j = (((n : ℤ) - 2 * (d : ℤ) : ℤ) : ℝ) := by
        rw [hd_eq]; push_cast; ring
      rw [hGij_z]
      exact_mod_cast hsq4_z
    let a : ℕ := Fintype.card {x : Fin n // p x}
    let b : ℕ := Fintype.card {x : Fin n // ¬ p x}
    have hab_n : a + b = n := by
      have e : Fin n ≃ {x : Fin n // p x} ⊕ {x : Fin n // ¬ p x} := (Equiv.sumCompl p).symm
      have hc := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_sum] at hc
      exact hc.symm
    have ha_pos : 1 ≤ a := by
      have hi0 : p i0 := by simp [p]
      exact Fintype.card_pos_iff.mpr ⟨⟨i0, hi0⟩⟩
    have hG0_bd : G0.det ≤ ((n : ℝ) + 2 * (a : ℝ) - 2) * ((n : ℝ) - 2) ^ (a - 1) :=
      ehlich_block_bound hn6 hG0_psd (fun i => hA.gram_diag i.1)
        (fun i j _ => hsame_class_ge4 i.1 j.1 (iff_of_true i.2 j.2)) ha_pos
    rw [← hG_det]
    by_cases hb0 : b = 0
    · have ha_n : a = n := by omega
      have hemp : IsEmpty {x : Fin n // ¬ p x} := Fintype.card_eq_zero_iff.mp hb0
      have hG1_det : G1.det = 1 := Matrix.det_isEmpty
      have hstep : G.det ≤ G0.det := by
        have := hfisch; rw [hG1_det, mul_one] at this; exact this
      calc G.det ≤ G0.det := hstep
        _ ≤ ((n : ℝ) + 2 * (a : ℝ) - 2) * ((n : ℝ) - 2) ^ (a - 1) := hG0_bd
        _ = (3 * (n : ℝ) - 2) * ((n : ℝ) - 2) * ((n : ℝ) - 2) ^ (n - 2) := by
            rw [ha_n]
            have hpow : ((n : ℝ) - 2) ^ (n - 1) = ((n : ℝ) - 2) * ((n : ℝ) - 2) ^ (n - 2) := by
              rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
            rw [hpow]; ring
        _ ≤ (2 * (n : ℝ) - 2) ^ 2 * ((n : ℝ) - 2) ^ (n - 2) := by
            have hcmp : (3 * (n : ℝ) - 2) * ((n : ℝ) - 2) ≤ (2 * (n : ℝ) - 2) ^ 2 := by nlinarith
            have hpow_nn : 0 ≤ ((n : ℝ) - 2) ^ (n - 2) := pow_nonneg (by linarith) _
            exact mul_le_mul_of_nonneg_right hcmp hpow_nn
    · have hb_pos : 1 ≤ b := by omega
      have hG1_bd : G1.det ≤ ((n : ℝ) + 2 * (b : ℝ) - 2) * ((n : ℝ) - 2) ^ (b - 1) :=
        ehlich_block_bound hn6 hG1_psd (fun i => hA.gram_diag i.1)
          (fun i j _ => hsame_class_ge4 i.1 j.1 (iff_of_false i.2 j.2)) hb_pos
      have hG0_nn : 0 ≤ G0.det := hG0_psd.det_nonneg
      have hG1_nn : 0 ≤ G1.det := hG1_psd.det_nonneg
      have hprod_bd : G0.det * G1.det ≤
          (((n : ℝ) + 2 * (a : ℝ) - 2) * ((n : ℝ) - 2) ^ (a - 1)) *
          (((n : ℝ) + 2 * (b : ℝ) - 2) * ((n : ℝ) - 2) ^ (b - 1)) :=
        mul_le_mul hG0_bd hG1_bd hG1_nn
          (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      have hab_r : (a : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hab_n
      have hamgm : ((n : ℝ) + 2 * (a : ℝ) - 2) * ((n : ℝ) + 2 * (b : ℝ) - 2) ≤
          (2 * (n : ℝ) - 2) ^ 2 := by
        nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
      have hpow_eq : ((n : ℝ) - 2) ^ (a - 1) * ((n : ℝ) - 2) ^ (b - 1) =
          ((n : ℝ) - 2) ^ (n - 2) := by
        rw [← pow_add, show (a - 1) + (b - 1) = n - 2 by omega]
      calc G.det ≤ G0.det * G1.det := hfisch
        _ ≤ (((n : ℝ) + 2 * (a : ℝ) - 2) * ((n : ℝ) - 2) ^ (a - 1)) *
            (((n : ℝ) + 2 * (b : ℝ) - 2) * ((n : ℝ) - 2) ^ (b - 1)) := hprod_bd
        _ = (((n : ℝ) + 2 * (a : ℝ) - 2) * ((n : ℝ) + 2 * (b : ℝ) - 2)) *
            ((n : ℝ) - 2) ^ (n - 2) := by rw [← hpow_eq]; ring
        _ ≤ (2 * (n : ℝ) - 2) ^ 2 * ((n : ℝ) - 2) ^ (n - 2) :=
            mul_le_mul_of_nonneg_right hamgm (pow_nonneg (by linarith) _)

end HadamardDet
