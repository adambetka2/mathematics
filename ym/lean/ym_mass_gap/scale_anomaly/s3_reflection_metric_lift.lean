module

public import ym_mass_gap.scale_anomaly.chordal_ricci_nonlinear_bridge

/-!
# Exact S^3 Symmetrized Staple Identity and Concave Cubic Reflection-Coupling Lift Past beta = 1/8

Lifts the unconditional, zero-gauge-fixing, continuous-time S^3 reflection-coupling contraction
threshold on literal 4D SU(2) Wilson lattice gauge theory strictly past the linear chordal ceiling
`beta < 1/8 = 0.125` (temporal `3/20 = 0.150`) of `chordal_ricci_nonlinear_bridge.lean`:

1. **Exact Symmetrized S^3 Wilson Staple-Splitting Identity (`s3_wilson_symmetrized_staple_identity`)**:
   For any four unit vectors `q, q', s, s' in S^3 subset R^4` with midpoint staple
   `s_bar = (s + s') / 2` and staple difference `ds = s - s'`, proves the exact algebraic identity
   `(<s, q'> - <q, s> <q, q'>) + (<q, s'> - <q', s'> <q, q'>)`
   `= (1 - <q, q'>) <q + q', s_bar> + (1/2) (1 + <q, q'>) <q' - q, ds>`
   together with the parallelogram law `||s_bar||^2 + (1/4) ||ds||^2 = 1`.

2. **Exact S^3 vs S^1 Chordal Radial Generator Equivalence (`s3_chordal_radial_generator_eq`)**:
   Proves by `HasDerivAt` calculus that for any `C^2` radial profile `f(rho)` evaluated along
   `rho(r) = 2 sin(r/2)` (`r in (0, pi)`), the Kendall-Cranston reflection generator equals
   `(4 - rho^2) f''(rho) - 3 rho f'(rho)` on `S^3 = SU(2)` versus
   `(4 - rho^2) f''(rho) - rho f'(rho)` on flat `S^1 = U(1)`.

3. **Certified Rational Concave Cubic Metric Lifting Contraction Past 1/8
   (`s3_cubic_metric_beats_one_eighth`)**:
   With the two-term odd cubic `f(rho) = rho - (1/112) rho^3` on `rho in [0, 2]`:
   - `(27/28) rho <= f(rho) <= rho` and `(25/28) <= f'(rho) <= 1`;
   - `(1 - rho^2 / 4) f'(rho) <= 1` (unit off-diagonal Lipschitz constant);
   - Zero-gauge 4D SU(2) Wilson contracts strictly with rate `kappa = 3 / 3640 > 0` for all
     `0 <= beta <= 2 / 15` (`0.13333... > 1/8 = 0.125`);
   - Temporal-gauge 4D SU(2) Wilson contracts strictly with rate `kappa = 3 / 3640 > 0` for all
     `0 <= beta <= 4 / 25` (`0.160 > 3/20 = 0.150`);
   - Gate-1 contrast: on flat `S^1 = U(1)`, the chordal drift `-1 + 24 beta` is strictly positive
     (`+11/5 > 0`) at `beta = 2/15`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Real

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Exact Symmetrized S^3 Wilson Staple-Splitting Identity -/

section S3SymmetrizedStaple

/-- Point in `ℝ⁴` (`S³ = SU(2)` is the unit sphere `v4NormSq q = 1`). -/
structure Vec4 where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def v4Add (a b : Vec4) : Vec4 := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def v4Sub (a b : Vec4) : Vec4 := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def v4Smul (c : ℝ) (a : Vec4) : Vec4 := ⟨c * a.w, c * a.x, c * a.y, c * a.z⟩
def v4Dot (a b : Vec4) : ℝ := a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z
def v4NormSq (a : Vec4) : ℝ := v4Dot a a

/-- **Exact Symmetrized S³ Wilson Staple-Splitting Identity (`s3_wilson_symmetrized_staple_identity`)**:
For EVERY `q, q', s, s' ∈ S³ ⊂ ℝ⁴`, setting `s_bar := (1/2) (s + s')` and `ds := s - s'`,
the exact Wilson Riemannian-gradient coupling derivative `d/dt ⟨q, q'⟩ / β` splits cleanly as:
1. `(⟨s, q'⟩ - ⟨q, s⟩ ⟨q, q'⟩) + (⟨q, s'⟩ - ⟨q', s'⟩ ⟨q, q'⟩)`
   `= (1 - ⟨q, q'⟩) ⟨q + q', s_bar⟩ + (1 / 2) * (1 + ⟨q, q'⟩) ⟨q' - q, ds⟩`,
2. Exact parallelogram law: `‖s_bar‖² + (1 / 4) * ‖ds‖² = 1` (hence `‖s_bar‖² ≤ 1`),
3. Exact norm identities for `q + q'` and `q' - q`:
   `‖q + q'‖² = 2 * (1 + ⟨q, q'⟩)` and `‖q' - q‖² = 2 * (1 - ⟨q, q'⟩)`. -/
theorem s3_wilson_symmetrized_staple_identity {q q' s s' : Vec4}
    (hq : v4NormSq q = 1) (hq' : v4NormSq q' = 1)
    (hs : v4NormSq s = 1) (hs' : v4NormSq s' = 1) :
    let s_bar := v4Smul (1 / 2 : ℝ) (v4Add s s')
    let ds := v4Sub s s'
    let c := v4Dot q q'
    ((v4Dot s q' - v4Dot q s * c) + (v4Dot q s' - v4Dot q' s' * c) =
      (1 - c) * v4Dot (v4Add q q') s_bar + (1 / 2 : ℝ) * (1 + c) * v4Dot (v4Sub q' q) ds) ∧
    (v4NormSq s_bar + (1 / 4 : ℝ) * v4NormSq ds = 1) ∧
    (v4NormSq (v4Add q q') = 2 * (1 + c)) ∧
    (v4NormSq (v4Sub q' q) = 2 * (1 - c)) := by
  intro s_bar ds c
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s_bar ds c v4Smul v4Add v4Sub v4Dot; ring
  · have hpara : v4NormSq s_bar + (1 / 4 : ℝ) * v4NormSq ds =
        (1 / 2 : ℝ) * (v4NormSq s + v4NormSq s') := by
      unfold s_bar ds v4NormSq v4Smul v4Add v4Sub v4Dot; ring
    linarith
  · have hid : v4NormSq (v4Add q q') = v4NormSq q + v4NormSq q' + 2 * c := by
      unfold c v4NormSq v4Add v4Dot; ring
    linarith
  · have hid : v4NormSq (v4Sub q' q) = v4NormSq q + v4NormSq q' - 2 * c := by
      unfold c v4NormSq v4Sub v4Dot; ring
    linarith

end S3SymmetrizedStaple

/-! ## 2. Exact S^3 vs S^1 Chordal Radial Generator Equivalence -/

section ChordalRadialGenerator

/-- **Exact S³ vs S¹ Chordal Radial Generator Equivalence (`s3_chordal_radial_generator_eq`)**:
For any `r ∈ (0, π)` and any function `f` with first and second derivatives `f', f''` at
`ρ := chordalS3 r = 2 sin(r/2)`:
1. `HasDerivAt (fun t => f (chordalS3 t)) (f' ρ * cos(r/2)) r`;
2. `HasDerivAt (fun t => f' (chordalS3 t) * cos(t/2)) (f'' ρ * (cos(r/2))^2 - (1/2) * f' ρ * sin(r/2)) r`;
3. On `S³ = SU(2)`, `4 g''(r) - 4 tan(r/2) g'(r) = (4 - ρ^2) * f'' ρ - 3 * ρ * f' ρ`;
4. On flat `S¹ = U(1)`, `4 g''(r) = (4 - ρ^2) * f'' ρ - ρ * f' ρ`. -/
theorem s3_chordal_radial_generator_eq {f f' : ℝ → ℝ} {f2 r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi)
    (hf1 : HasDerivAt f (f' (chordalS3 r)) (chordalS3 r))
    (hf2 : HasDerivAt f' f2 (chordalS3 r)) :
    let ρ : ℝ := chordalS3 r
    let g1 : ℝ := f' ρ * Real.cos (r / 2)
    let g2 : ℝ := f2 * Real.cos (r / 2) ^ 2 - (1 / 2 : ℝ) * f' ρ * Real.sin (r / 2)
    HasDerivAt (fun t => f (chordalS3 t)) g1 r ∧
    HasDerivAt (fun t => f' (chordalS3 t) * Real.cos (t / 2)) g2 r ∧
    (4 * g2 - 4 * Real.tan (r / 2) * g1 = (4 - ρ ^ 2) * f2 - 3 * ρ * f' ρ) ∧
    (4 * g2 = (4 - ρ ^ 2) * f2 - ρ * f' ρ) := by
  intro ρ g1 g2
  have hch := (s3_chordal_reflection_eigenfunction_exact).1 r
  have hg1 : HasDerivAt (fun t => f (chordalS3 t)) g1 r := hf1.comp r hch.1
  have hg2 : HasDerivAt (fun t => f' (chordalS3 t) * Real.cos (t / 2)) g2 r := by
    have hcomp : HasDerivAt (fun t => f' (chordalS3 t)) (f2 * Real.cos (r / 2)) r := hf2.comp r hch.1
    convert hcomp.mul hch.2 using 1
    dsimp only [g2, ρ]
    ring
  have hc_pos : 0 < Real.cos (r / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : Real.sin (r / 2) ^ 2 + Real.cos (r / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (r / 2)
  have h4rho : 4 - ρ ^ 2 = 4 * Real.cos (r / 2) ^ 2 := by
    dsimp only [ρ]; unfold chordalS3; nlinarith [hsc]
  refine ⟨hg1, hg2, ?_, ?_⟩
  · dsimp only [g1, g2, ρ] at h4rho ⊢
    rw [Real.tan_eq_sin_div_cos, h4rho]
    unfold chordalS3
    field_simp [hc_pos.ne']
    ring
  · dsimp only [g2]
    rw [h4rho]
    dsimp only [ρ]
    unfold chordalS3
    ring

end ChordalRadialGenerator

/-! ## 3. Concave Odd Cubic Metric Lifting Zero-Gauge-Fixing Contraction Past beta = 1/8 -/

section CubicMetricLift

/-- Two-term concave odd cubic reflection metric `f(ρ) = ρ - (1/112) ρ³` on `ρ ∈ [0, 2]`. -/
def s3CubicMetric (ρ : ℝ) : ℝ := ρ - (1 / 112 : ℝ) * ρ ^ 3

/-- Exact first derivative `f'(ρ) = 1 - (3/112) ρ²`. -/
def s3CubicMetricDeriv (ρ : ℝ) : ℝ := 1 - (3 / 112 : ℝ) * ρ ^ 2

/-- Exact second derivative `f''(ρ) = -(6/112) ρ`. -/
def s3CubicMetricDeriv2 (ρ : ℝ) : ℝ := -(6 / 112 : ℝ) * ρ

lemma hasDerivAt_s3CubicMetric (ρ : ℝ) :
    HasDerivAt s3CubicMetric (s3CubicMetricDeriv ρ) ρ ∧
    HasDerivAt s3CubicMetricDeriv (s3CubicMetricDeriv2 ρ) ρ := by
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => t - (1 / 112 : ℝ) * t ^ 3)
        (1 - (1 / 112 : ℝ) * (3 * ρ ^ (3 - 1))) ρ :=
      (hasDerivAt_id ρ).sub ((hasDerivAt_pow 3 ρ).const_mul (1 / 112 : ℝ))
    unfold s3CubicMetric s3CubicMetricDeriv
    convert h1 using 1
    norm_num
    ring
  · have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) - (3 / 112 : ℝ) * t ^ 2)
        (0 - (3 / 112 : ℝ) * (2 * ρ ^ (2 - 1))) ρ :=
      (hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_pow 2 ρ).const_mul (3 / 112 : ℝ))
    unfold s3CubicMetricDeriv s3CubicMetricDeriv2
    convert h2 using 1
    norm_num
    ring

/-- Polynomial upper bound `√(1 - ρ² / 4) ≤ 1 - ρ² / 8 - ρ⁴ / 128` valid for all `ρ ∈ [0, 2]`. -/
lemma sqrt_one_sub_quarter_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    Real.sqrt (1 - ρ ^ 2 / 4) ≤ 1 - ρ ^ 2 / 8 - ρ ^ 4 / 128 := by
  have hx : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hx4 : ρ ^ 2 ≤ 4 := by nlinarith
  have hrhs_nn : 0 ≤ 1 - ρ ^ 2 / 8 - ρ ^ 4 / 128 := by nlinarith
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hid : (1 - ρ ^ 2 / 8 - ρ ^ 4 / 128) ^ 2 - (1 - ρ ^ 2 / 4) =
      ρ ^ 6 / 512 + ρ ^ 8 / 16384 := by ring
  have hnn : 0 ≤ ρ ^ 6 / 512 + ρ ^ 8 / 16384 := by positivity
  linarith

/-- **Unconditional Zero-Gauge-Fixing Reflection-Coupling Lift Past `β = 1/8`
(`s3_cubic_metric_beats_one_eighth`)**:
With the explicit concave cubic metric `f(ρ) = ρ - (1/112) ρ³` on `ρ ∈ [0, 2]`:
1. **Equivalence to chordal distance**: `(27/28) ρ ≤ f(ρ) ≤ ρ` and `25/28 ≤ f'(ρ) ≤ 1`;
2. **Unit off-diagonal Lipschitz constant**: `(1 - ρ²/4) f'(ρ) ≤ 1` on `[0, 2]`;
3. **Zero-gauge 4D `SU(2)` contraction at `β = 2/15 > 1/8`**: for EVERY `0 ≤ β ≤ 2/15` and
   EVERY `ρ ∈ [0, 2]`,
   `(4 - ρ²) f''(ρ) - 3 ρ f'(ρ) + 6 β ρ √(1 - ρ²/4) f'(ρ) + 18 β ρ ≤ -(3 / 3640) * f(ρ)`;
4. **Temporal-gauge 4D `SU(2)` contraction at `β = 4/25 > 3/20`**: for EVERY `0 ≤ β ≤ 4/25` and
   EVERY `ρ ∈ [0, 2]`,
   `(4 - ρ²) f''(ρ) - 3 ρ f'(ρ) + 5 β ρ √(1 - ρ²/4) f'(ρ) + 15 β ρ ≤ -(3 / 3640) * f(ρ)`;
5. **Gate-1 `U(1)` (`S¹`) contrast**: at `β = 2/15`, `1/8 < 2/15` and `3/20 < 4/25`, while the
   flat `S¹` chordal drift coefficient `-1 + 24 * (2/15) = 11/5 > 0`. -/
theorem s3_cubic_metric_beats_one_eighth :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 →
      (27 / 28 : ℝ) * ρ ≤ s3CubicMetric ρ ∧ s3CubicMetric ρ ≤ ρ ∧
      (25 / 28 : ℝ) ≤ s3CubicMetricDeriv ρ ∧ s3CubicMetricDeriv ρ ≤ 1 ∧
      (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤ 1) ∧
    (∀ β ρ : ℝ, 0 ≤ β → β ≤ 2 / 15 → 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        6 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + 18 * β * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ) ∧
    (∀ β ρ : ℝ, 0 ≤ β → β ≤ 4 / 25 → 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        5 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + 15 * β * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ) ∧
    ((1 / 8 : ℝ) < 2 / 15 ∧ (3 / 20 : ℝ) < 4 / 25 ∧ (0 : ℝ) < -1 + 24 * (2 / 15 : ℝ)) := by
  -- Reusable core polynomial inequality at the sharp coupling product `(c_diag = 4/5, c_off = 12/5)`:
  have hcore : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + (12 / 5 : ℝ) * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ := by
    intro ρ hρ0 hρ2
    set x : ℝ := ρ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg ρ
    have hx4 : x ≤ 4 := by dsimp only [x]; nlinarith
    have hf1_nn : 0 ≤ s3CubicMetricDeriv ρ := by
      unfold s3CubicMetricDeriv; nlinarith
    have hsq := sqrt_one_sub_quarter_sq_le hρ0 hρ2
    have hstep1 :
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤
        (4 / 5 : ℝ) * ρ * (1 - x / 8 - x ^ 2 / 128) * s3CubicMetricDeriv ρ := by
      have hfac : 0 ≤ (4 / 5 : ℝ) * ρ * s3CubicMetricDeriv ρ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hfac
      have hl : (4 / 5 : ℝ) * ρ * s3CubicMetricDeriv ρ * Real.sqrt (1 - ρ ^ 2 / 4) =
          (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by ring
      have hr : (4 / 5 : ℝ) * ρ * s3CubicMetricDeriv ρ * (1 - ρ ^ 2 / 8 - ρ ^ 4 / 128) =
          (4 / 5 : ℝ) * ρ * (1 - x / 8 - x ^ 2 / 128) * s3CubicMetricDeriv ρ := by
        dsimp only [x]; ring
      linarith
    -- Factor out `ρ ≥ 0`: the bracket is a cubic `P(x) = -1/70 + x/80 - x^2/280 + 3 x^3 / 17920`.
    have hpoly_eq :
        (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
          (4 / 5 : ℝ) * ρ * (1 - x / 8 - x ^ 2 / 128) * s3CubicMetricDeriv ρ + (12 / 5 : ℝ) * ρ =
        ρ * (-(1 / 70 : ℝ) + (1 / 80 : ℝ) * x - (1 / 280 : ℝ) * x ^ 2 + (3 / 17920 : ℝ) * x ^ 3) := by
      unfold s3CubicMetricDeriv s3CubicMetricDeriv2
      dsimp only [x]
      ring
    -- On `x ∈ [0, 4]`, `x^3 ≤ 4 * x^2`, reducing `P(x)` to a concave quadratic with global max `-3/3640`.
    have hPx :
        -(1 / 70 : ℝ) + (1 / 80 : ℝ) * x - (1 / 280 : ℝ) * x ^ 2 + (3 / 17920 : ℝ) * x ^ 3 ≤
        -(3 / 3640 : ℝ) := by
      have hx3 : x ^ 3 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg x]
      have hquad :
          -(1 / 70 : ℝ) + (1 / 80 : ℝ) * x - (13 / 4480 : ℝ) * x ^ 2 =
          -(3 / 3640 : ℝ) - (13 / 4480 : ℝ) * (x - 28 / 13) ^ 2 := by ring
      nlinarith [sq_nonneg (x - 28 / 13)]
    have hf_le_ρ : s3CubicMetric ρ ≤ ρ := by
      unfold s3CubicMetric
      have : 0 ≤ (1 / 112 : ℝ) * ρ ^ 3 := by positivity
      linarith
    have hmul_ρ := mul_le_mul_of_nonneg_left hPx hρ0
    linarith
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro ρ hρ0 hρ2
    have hρ2_le : ρ ^ 2 ≤ 4 := by nlinarith
    have hρ3_le : ρ ^ 3 ≤ 4 * ρ := by nlinarith
    unfold s3CubicMetric s3CubicMetricDeriv
    refine ⟨by nlinarith, by nlinarith [pow_nonneg hρ0 3], by nlinarith, by nlinarith [sq_nonneg ρ], ?_⟩
    have h1 : 0 ≤ 1 - ρ ^ 2 / 4 := by nlinarith
    have h2 : 1 - ρ ^ 2 / 4 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have h3 : 0 ≤ 1 - 3 / 112 * ρ ^ 2 := by nlinarith
    have h4 : 1 - 3 / 112 * ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    nlinarith
  · intro β ρ hβ0 hβ_hi hρ0 hρ2
    have hf1_nn : 0 ≤ s3CubicMetricDeriv ρ := by unfold s3CubicMetricDeriv; nlinarith
    have hmono1 : 6 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by
      have hcoef : 6 * β ≤ 4 / 5 := by linarith
      have hfac : 0 ≤ ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by positivity
      have hm := mul_le_mul_of_nonneg_right hcoef hfac
      linarith
    have hmono2 : 18 * β * ρ ≤ (12 / 5 : ℝ) * ρ := by nlinarith
    linarith [hcore ρ hρ0 hρ2]
  · intro β ρ hβ0 hβ_hi hρ0 hρ2
    have hf1_nn : 0 ≤ s3CubicMetricDeriv ρ := by unfold s3CubicMetricDeriv; nlinarith
    have hmono1 : 5 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by
      have hcoef : 5 * β ≤ 4 / 5 := by linarith
      have hfac : 0 ≤ ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by positivity
      have hm := mul_le_mul_of_nonneg_right hcoef hfac
      linarith
    have hmono2 : 15 * β * ρ ≤ (12 / 5 : ℝ) * ρ := by nlinarith
    linarith [hcore ρ hρ0 hρ2]

end CubicMetricLift

end YMMassGap.ScaleAnomaly
