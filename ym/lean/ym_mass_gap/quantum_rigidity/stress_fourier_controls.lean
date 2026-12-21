module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Free-scalar 3D Fourier controls and fixed-radius packing asymptotics

Formalizes the paper calculations of:
* `docs/ym/wightman/stress-block.md` §3 ("A massless control that wins at short separation"):
  - 3D rescaling of `‖Z‖²` for `g_t(x) = g(x / √t)` giving `‖Z‖² ≍ t^{3/2}` (`norm_Z_sq_scaling`);
  - massless (`μ = 0`) scaling `t⁸ B₀(t) → C_B > 0`, `|⟨Z, F⟩₀(t)| ≤ C t⁻⁵`, and
    captured fraction `α₀(t) = O(t^{-7/2})` (`massless_block_asymptotics`);
  - massive (`μ > 0`) scaling `t^{9/2} e^{μt} B_μ(t) → C_B' > 0`,
    `t^{3/2} e^{μt/2} ⟨Z, F⟩_μ(t) → C_ov`, and constant-order captured fraction
    (`massive_block_asymptotics`).
* `docs/ym/wightman/stress-packing.md` §4 ("A control for the extra spatial difference"):
  - exact 3D orthogonal symmetry (`∫ p₀² h(‖p‖) = (1/3) ∫ ‖p‖² h(‖p‖)`,
    `∫ p₀⁴ h(‖p‖) = (1/5) ∫ ‖p‖⁴ h(‖p‖)`, angular mean `3/5` of `p₀²/‖p‖²` under `p₀²/‖p‖²`)
    (`coord_moment_symmetries`);
  - exact radial moment ratios under `r⁷ e^{-r}` and `r⁸ e^{-r²/(2μ)}` (`radial_moment_ratios`);
  - convergence of the fixed-radius 3D Fourier averages `E_t[2 ω |ĝ(p)|²]` for
    both `g = f` and `g = ∂₁ f` at `μ > 0` (`2 μ` and `54 μ² / (5 t)`) and
    at `μ = 0` (`16 / t` and `864 / t³`) (`fixed_radius_packing_massive`,
    `fixed_radius_packing_massless`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Metric

namespace YMMassGap.StressFourierControls

/-- Three-dimensional Euclidean momentum/position space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Three-sphere surface area factor `3 * vol(B₁(0))` appearing in `integral_fun_norm_addHaar`. -/
def area3 : ℝ := 3 * volume.real (ball (0 : V) 1)

lemma area3_pos : 0 < area3 := by
  unfold area3
  exact mul_pos (by norm_num) (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne)

/-- Dispersion `ω(μ, p) = √(μ² + ‖p‖²)`. -/
def omega (μ : ℝ) (p : V) : ℝ := √(μ ^ 2 + ‖p‖ ^ 2)

/-- Squared spatial-difference multiplier `|a(p)|² = 4 sin²(p₀ / 2) ‖p‖⁴`. -/
def aSq (p : V) : ℝ := 4 * Real.sin (p 0 / 2) ^ 2 * ‖p‖ ^ 4

/-- Free-scalar prediction norm `B(μ, t) = ∫ |a(p)|² e^{-t ω} / (2 ω) dp`. -/
def B_free (μ t : ℝ) : ℝ :=
  ∫ p : V, aSq p * exp (-t * omega μ p) / (2 * omega μ p)

/-- Free-scalar signed overlap `⟨Z, F⟩(μ, t)` for `g_t(x) = (∂₁ f)(x / √t)`. -/
def overlap_free (μ t : ℝ) (fHat : V → ℝ) : ℝ :=
  ∫ p : V, 2 * t ^ 2 * p 0 * fHat (√t • p) * Real.sin (p 0 / 2) * ‖p‖ ^ 2 *
    exp (-(t * omega μ p) / 2)

/-! ## §1. 3D orthogonal symmetries and radial moment identities -/

/-- Cyclic coordinate permutation `(x, y, z) ↦ (y, z, x)` as a linear isometry on `ℝ³`. -/
def rotC : V ≃ₗᵢ[ℝ] V where
  toFun p := WithLp.toLp 2 ![p 1, p 2, p 0]
  invFun p := WithLp.toLp 2 ![p 2, p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three]
    change ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 + ‖p 0‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2
    ring

/-- 45-degree reflection-rotation `(x, y, z) ↦ ((x + y)/√2, (x - y)/√2, z)` on `ℝ³`. -/
def rot45 : V ≃ₗᵢ[ℝ] V where
  toFun p := WithLp.toLp 2 ![(p 0 + p 1) / √2, (p 0 - p 1) / √2, p 2]
  invFun p := WithLp.toLp 2 ![(p 0 + p 1) / √2, (p 0 - p 1) / √2, p 2]
  map_add' p q := by
    ext i; fin_cases i <;> simp [add_div] <;> ring
  map_smul' c p := by
    ext i; fin_cases i <;> simp <;> ring
  left_inv p := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · change ((p 0 + p 1) / √2 + (p 0 - p 1) / √2) / √2 = p 0
      field_simp [hne]; rw [h2]; ring
    · change ((p 0 + p 1) / √2 - (p 0 - p 1) / √2) / √2 = p 1
      field_simp [hne]; rw [h2]; ring
    · rfl
  right_inv p := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · change ((p 0 + p 1) / √2 + (p 0 - p 1) / √2) / √2 = p 0
      field_simp [hne]; rw [h2]; ring
    · change ((p 0 + p 1) / √2 - (p 0 - p 1) / √2) / √2 = p 1
      field_simp [hne]; rw [h2]; ring
    · rfl
  norm_map' p := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change ((p 0 + p 1) / √2) ^ 2 + ((p 0 - p 1) / √2) ^ 2 + (p 2) ^ 2 =
      (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2
    field_simp [hne]; rw [h2]; ring

lemma norm_sq_three (p : V) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma coord_le_norm (p : V) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  have h1 : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_three]
    fin_cases i
    · change (p 0) ^ 2 ≤ _; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    · change (p 1) ^ 2 ≤ _; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
    · change (p 2) ^ 2 ≤ _; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  calc |p i| = √((p i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(‖p‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖p‖ := Real.sqrt_sq (norm_nonneg p)

/-- Exact 3D spherical moment symmetries via `rotC` and `rot45`
(`docs/ym/wightman/stress-packing.md` §4):
for any radial weight `h : ℝ → ℝ`:
1. `∫ p₀² h(‖p‖) = (1 / 3) ∫ ‖p‖² h(‖p‖)` (when `‖p‖² h(‖p‖)` is integrable);
2. `∫ p₀⁴ h(‖p‖) = (1 / 5) ∫ ‖p‖⁴ h(‖p‖)` and
   `∫ p₀⁴ h(‖p‖) = (3 / 5) ∫ p₀² ‖p‖² h(‖p‖)` (when `‖p‖⁴ h(‖p‖)` is integrable). -/
theorem coord_moment_symmetries {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable (fun p : V => h ‖p‖) volume)
    (hi2 : Integrable (fun p : V => ‖p‖ ^ 2 * h ‖p‖) volume)
    (hi4 : Integrable (fun p : V => ‖p‖ ^ 4 * h ‖p‖) volume) :
    (∫ p : V, (p 0) ^ 2 * h ‖p‖) = (1 / 3 : ℝ) * ∫ p : V, ‖p‖ ^ 2 * h ‖p‖ ∧
    (∫ p : V, (p 0) ^ 4 * h ‖p‖) = (1 / 5 : ℝ) * ∫ p : V, ‖p‖ ^ 4 * h ‖p‖ ∧
    (∫ p : V, (p 0) ^ 4 * h ‖p‖) = (3 / 5 : ℝ) * ∫ p : V, (p 0) ^ 2 * ‖p‖ ^ 2 * h ‖p‖ := by
  have hcomp_int2 : ∀ i : Fin 3, Integrable (fun p : V => (p i) ^ 2 * h ‖p‖) volume := fun i => by
    have hcont : Continuous (fun p : V => (p i) ^ 2) := by fun_prop
    refine hi2.mono (hcont.aestronglyMeasurable.mul hm) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (p i)),
      abs_of_nonneg (sq_nonneg ‖p‖)]
    have hle : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
      have := coord_le_norm p i; nlinarith [abs_nonneg (p i), sq_abs (p i)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hcomp_int4 : ∀ i j : Fin 3,
      Integrable (fun p : V => (p i) ^ 2 * (p j) ^ 2 * h ‖p‖) volume := fun i j => by
    have hcont : Continuous (fun p : V => (p i) ^ 2 * (p j) ^ 2) := by fun_prop
    refine hi4.mono (hcont.aestronglyMeasurable.mul hm) ?_
    filter_upwards with p
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (p i)),
      abs_of_nonneg (sq_nonneg (p j)), abs_of_nonneg (pow_nonneg (norm_nonneg p) 4)]
    have h1 : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
      have := coord_le_norm p i; nlinarith [abs_nonneg (p i), sq_abs (p i)]
    have h2 : (p j) ^ 2 ≤ ‖p‖ ^ 2 := by
      have := coord_le_norm p j; nlinarith [abs_nonneg (p j), sq_abs (p j)]
    have hprod : (p i) ^ 2 * (p j) ^ 2 ≤ ‖p‖ ^ 4 := by
      calc (p i) ^ 2 * (p j) ^ 2 ≤ ‖p‖ ^ 2 * ‖p‖ ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = ‖p‖ ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  have hmpC : MeasurePreserving rotC volume volume := LinearIsometryEquiv.measurePreserving rotC
  have hmp45 : MeasurePreserving rot45 volume volume := LinearIsometryEquiv.measurePreserving rot45
  have heqC : ∀ f : V → ℝ, ∫ p : V, f (rotC p) = ∫ p : V, f p := fun f =>
    hmpC.integral_comp rotC.toHomeomorph.measurableEmbedding f
  have heq45 : ∀ f : V → ℝ, ∫ p : V, f (rot45 p) = ∫ p : V, f p := fun f =>
    hmp45.integral_comp rot45.toHomeomorph.measurableEmbedding f
  -- Cyclic equality of `∫ (p i)² h(‖p‖)`
  have h10 : ∫ p : V, (p 1) ^ 2 * h ‖p‖ = ∫ p : V, (p 0) ^ 2 * h ‖p‖ := by
    have h := heqC (fun p : V => (p 0) ^ 2 * h ‖p‖)
    simp_rw [rotC.norm_map] at h
    exact h
  have h21 : ∫ p : V, (p 2) ^ 2 * h ‖p‖ = ∫ p : V, (p 1) ^ 2 * h ‖p‖ := by
    have h := heqC (fun p : V => (p 1) ^ 2 * h ‖p‖)
    simp_rw [rotC.norm_map] at h
    exact h
  have hsum2 : ∫ p : V, ‖p‖ ^ 2 * h ‖p‖ = 3 * ∫ p : V, (p 0) ^ 2 * h ‖p‖ := by
    have hfun : (fun p : V => ‖p‖ ^ 2 * h ‖p‖) =
        fun p => ((p 0) ^ 2 * h ‖p‖ + (p 1) ^ 2 * h ‖p‖) + (p 2) ^ 2 * h ‖p‖ := by
      ext p; rw [norm_sq_three]; ring
    have h01 : Integrable (fun p : V => (p 0) ^ 2 * h ‖p‖ + (p 1) ^ 2 * h ‖p‖) volume :=
      (hcomp_int2 0).add (hcomp_int2 1)
    rw [hfun, integral_add h01 (hcomp_int2 2),
      integral_add (hcomp_int2 0) (hcomp_int2 1), h21, h10]; ring
  -- Cyclic equalities for degree-4 moments
  have hp4_10 : ∫ p : V, (p 1) ^ 4 * h ‖p‖ = ∫ p : V, (p 0) ^ 4 * h ‖p‖ := by
    have h := heqC (fun p : V => (p 0) ^ 4 * h ‖p‖)
    simp_rw [rotC.norm_map] at h
    exact h
  have hp4_21 : ∫ p : V, (p 2) ^ 4 * h ‖p‖ = ∫ p : V, (p 1) ^ 4 * h ‖p‖ := by
    have h := heqC (fun p : V => (p 1) ^ 4 * h ‖p‖)
    simp_rw [rotC.norm_map] at h
    exact h
  have hm_12 : ∫ p : V, (p 1) ^ 2 * (p 2) ^ 2 * h ‖p‖ =
      ∫ p : V, (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖ := by
    have h := heqC (fun p : V => (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖)
    simp_rw [rotC.norm_map] at h
    exact h
  have hm_20 : ∫ p : V, (p 2) ^ 2 * (p 0) ^ 2 * h ‖p‖ =
      ∫ p : V, (p 1) ^ 2 * (p 2) ^ 2 * h ‖p‖ := by
    have h := heqC (fun p : V => (p 1) ^ 2 * (p 2) ^ 2 * h ‖p‖)
    simp_rw [rotC.norm_map] at h
    exact h
  -- 45-degree rotation identity: `I₄ = 3 * I₂₂`
  have h45_rel : ∫ p : V, (p 0) ^ 4 * h ‖p‖ = 3 * ∫ p : V, (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖ := by
    have h45_eq := heq45 (fun p : V => ((p 0) ^ 4 + (p 1) ^ 4) * h ‖p‖)
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hrot_alg : ∀ p : V,
        (((rot45 p) 0) ^ 4 + ((rot45 p) 1) ^ 4) * h ‖rot45 p‖ =
          (1 / 2 : ℝ) * ((p 0) ^ 4 * h ‖p‖) + (1 / 2 : ℝ) * ((p 1) ^ 4 * h ‖p‖) +
            3 * ((p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖) := fun p => by
      rw [rot45.norm_map p]
      change (((p 0 + p 1) / √2) ^ 4 + ((p 0 - p 1) / √2) ^ 4) * h ‖p‖ = _
      have h4 : (√2 : ℝ) ^ 4 = 4 := by
        calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
          _ = 4 := by rw [h2]; norm_num
      field_simp [hne]
      rw [h4]; ring
    have hi00 : Integrable (fun p : V => (p 0) ^ 4 * h ‖p‖) volume := by
      simpa [pow_succ, mul_assoc] using hcomp_int4 0 0
    have hi11 : Integrable (fun p : V => (p 1) ^ 4 * h ‖p‖) volume := by
      simpa [pow_succ, mul_assoc] using hcomp_int4 1 1
    have hi01 : Integrable (fun p : V => (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖) volume := hcomp_int4 0 1
    have hlhs : ∫ p : V, (((rot45 p) 0) ^ 4 + ((rot45 p) 1) ^ 4) * h ‖rot45 p‖ =
        (1 / 2 : ℝ) * (∫ p : V, (p 0) ^ 4 * h ‖p‖) +
        (1 / 2 : ℝ) * (∫ p : V, (p 1) ^ 4 * h ‖p‖) +
        3 * (∫ p : V, (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖) := by
      simp_rw [hrot_alg]
      have h12 : Integrable (fun p : V => (1 / 2 : ℝ) * ((p 0) ^ 4 * h ‖p‖) +
          (1 / 2 : ℝ) * ((p 1) ^ 4 * h ‖p‖)) volume :=
        (hi00.const_mul _).add (hi11.const_mul _)
      rw [integral_add h12 (hi01.const_mul _),
        integral_add (hi00.const_mul _) (hi11.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hrhs : ∫ p : V, ((p 0) ^ 4 + (p 1) ^ 4) * h ‖p‖ =
        (∫ p : V, (p 0) ^ 4 * h ‖p‖) + ∫ p : V, (p 1) ^ 4 * h ‖p‖ := by
      have hrew : (fun p : V => ((p 0) ^ 4 + (p 1) ^ 4) * h ‖p‖) =
          fun p => (p 0) ^ 4 * h ‖p‖ + (p 1) ^ 4 * h ‖p‖ := by ext p; ring
      rw [hrew, integral_add hi00 hi11]
    rw [hlhs, hrhs, hp4_10] at h45_eq
    linarith
  have hi00 : Integrable (fun p : V => (p 0) ^ 4 * h ‖p‖) volume := by
    simpa [pow_succ, mul_assoc] using hcomp_int4 0 0
  have hi11 : Integrable (fun p : V => (p 1) ^ 4 * h ‖p‖) volume := by
    simpa [pow_succ, mul_assoc] using hcomp_int4 1 1
  have hi22 : Integrable (fun p : V => (p 2) ^ 4 * h ‖p‖) volume := by
    simpa [pow_succ, mul_assoc] using hcomp_int4 2 2
  have hsum4 : ∫ p : V, ‖p‖ ^ 4 * h ‖p‖ = 5 * ∫ p : V, (p 0) ^ 4 * h ‖p‖ := by
    have hfun : (fun p : V => ‖p‖ ^ 4 * h ‖p‖) =
        fun p => (((((p 0) ^ 4 * h ‖p‖ + (p 1) ^ 4 * h ‖p‖) + (p 2) ^ 4 * h ‖p‖) +
          2 * ((p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖)) + 2 * ((p 1) ^ 2 * (p 2) ^ 2 * h ‖p‖)) +
          2 * ((p 2) ^ 2 * (p 0) ^ 2 * h ‖p‖) := by
      ext p
      have hsq := norm_sq_three p
      have h4 : ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 := by ring
      rw [h4, hsq]; ring
    have ha1 : Integrable (fun p : V => (p 0) ^ 4 * h ‖p‖ + (p 1) ^ 4 * h ‖p‖) volume :=
      hi00.add hi11
    have ha2 : Integrable (fun p : V => ((p 0) ^ 4 * h ‖p‖ + (p 1) ^ 4 * h ‖p‖) +
        (p 2) ^ 4 * h ‖p‖) volume := ha1.add hi22
    have ha3 : Integrable (fun p : V => (((p 0) ^ 4 * h ‖p‖ + (p 1) ^ 4 * h ‖p‖) +
        (p 2) ^ 4 * h ‖p‖) + 2 * ((p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖)) volume :=
      ha2.add ((hcomp_int4 0 1).const_mul 2)
    have ha4 : Integrable (fun p : V => ((((p 0) ^ 4 * h ‖p‖ + (p 1) ^ 4 * h ‖p‖) +
        (p 2) ^ 4 * h ‖p‖) + 2 * ((p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖)) +
        2 * ((p 1) ^ 2 * (p 2) ^ 2 * h ‖p‖)) volume :=
      ha3.add ((hcomp_int4 1 2).const_mul 2)
    rw [hfun, integral_add ha4 ((hcomp_int4 2 0).const_mul 2),
      integral_add ha3 ((hcomp_int4 1 2).const_mul 2),
      integral_add ha2 ((hcomp_int4 0 1).const_mul 2),
      integral_add ha1 hi22, integral_add hi00 hi11,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hp4_21, hp4_10, hm_20, hm_12]
    linarith
  have hmix : ∫ p : V, (p 0) ^ 2 * ‖p‖ ^ 2 * h ‖p‖ =
      (5 / 3 : ℝ) * ∫ p : V, (p 0) ^ 4 * h ‖p‖ := by
    have hfun : (fun p : V => (p 0) ^ 2 * ‖p‖ ^ 2 * h ‖p‖) =
        fun p => ((p 0) ^ 4 * h ‖p‖ + (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖) +
          (p 2) ^ 2 * (p 0) ^ 2 * h ‖p‖ := by
      ext p; rw [norm_sq_three]; ring
    have ha : Integrable (fun p : V => (p 0) ^ 4 * h ‖p‖ +
        (p 0) ^ 2 * (p 1) ^ 2 * h ‖p‖) volume := hi00.add (hcomp_int4 0 1)
    rw [hfun, integral_add ha (hcomp_int4 2 0), integral_add hi00 (hcomp_int4 0 1),
      hm_20, hm_12]
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- General exponential-polynomial integrability on `(0, ∞)`:
for `a > 0` and any `n : ℕ`, `r ↦ r^n * exp(-a * r)` is integrable on `Ioi 0`. -/
lemma integrableOn_pow_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-a * r)) (Ioi 0) volume := by
  have hhalf : -(a / 2) < 0 := by linarith
  have hbase : IntegrableOn (fun r : ℝ => exp (-(a / 2) * r)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi hhalf 0
  have hdom : IntegrableOn (fun r : ℝ => ((n.factorial : ℝ) / (a / 2) ^ n) * exp (-(a / 2) * r))
      (Ioi 0) volume := hbase.const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le n) (exp_pos _).le)]
  have hpow : ((a / 2) * r) ^ n / (n.factorial : ℝ) ≤ exp ((a / 2) * r) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg (by positivity) hr.le) n
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : r ^ n ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * exp ((a / 2) * r) := by
    rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
    have h2 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg (by positivity : 0 ≤ a / 2) n))
    have hne : (a / 2) ^ n ≠ 0 := by positivity
    calc r ^ n = ((a / 2) ^ n)⁻¹ * ((a / 2) ^ n * r ^ n) := by field_simp [hne]
      _ ≤ ((a / 2) ^ n)⁻¹ * (exp ((a / 2) * r) * (n.factorial : ℝ)) := h2
      _ = ((n.factorial : ℝ) / (a / 2) ^ n) * exp ((a / 2) * r) := by ring
  calc r ^ n * exp (-a * r)
      ≤ (((n.factorial : ℝ) / (a / 2) ^ n) * exp ((a / 2) * r)) * exp (-a * r) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = ((n.factorial : ℝ) / (a / 2) ^ n) * exp (-(a / 2) * r) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exponential radial moment integration by parts:
`∫_0^∞ r^{n+1} e^{-r} dr = (n + 1) ∫_0^∞ r^n e^{-r} dr` and positivity. -/
lemma exp_moment_integrable (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-r)) (Ioi 0) volume := by
  have h := integrableOn_pow_mul_exp_neg_mul_Ioi (a := 1) zero_lt_one n
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only; rw [neg_one_mul]

lemma exp_moment_pos (n : ℕ) : 0 < ∫ r in Ioi (0 : ℝ), r ^ n * exp (-r) := by
  have hlo : (1 : ℝ) * exp (-2) ≤ ∫ r in Ioi (0 : ℝ), r ^ n * exp (-r) := by
    have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le zero_lt_one hr.1
    have hstep1 : ∫ r in Icc (1 : ℝ) 2, exp (-2) ≤ ∫ r in Icc (1 : ℝ) 2, r ^ n * exp (-r) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        ((exp_moment_integrable n).mono_set hsub) measurableSet_Icc fun r hr => ?_
      have hr1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr.1
      have he : exp (-2) ≤ exp (-r) := exp_le_exp.mpr (by linarith [hr.2])
      calc exp (-2) = 1 * exp (-2) := (one_mul _).symm
        _ ≤ r ^ n * exp (-r) := mul_le_mul hr1 he (exp_pos _).le (by positivity)
    have hstep2 : ∫ r in Icc (1 : ℝ) 2, r ^ n * exp (-r) ≤
        ∫ r in Ioi (0 : ℝ), r ^ n * exp (-r) := by
      refine setIntegral_mono_set (exp_moment_integrable n) ?_ (ae_of_all _ hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.le n) (exp_pos _).le
    have hvol : ∫ _ in Icc (1 : ℝ) 2, exp (-2) = 1 * exp (-2) := by
      simp [Real.volume_real_Icc]; norm_num
    linarith
  linarith [exp_pos (-2)]

lemma exp_moment_succ (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (n + 1) * exp (-r) =
      ((n + 1 : ℕ) : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ n * exp (-r) := by
  have hd : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(x ^ (n + 1) * exp (-x)))
        (r ^ (n + 1) * exp (-r) - ((n + 1 : ℕ) : ℝ) * (r ^ n * exp (-r))) r := fun r _ => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * r ^ n) r :=
      hasDerivAt_pow (n + 1) r
    have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-r)) r := by
      simpa using ((hasDerivAt_id r).neg.exp)
    exact (h1.mul h2).neg.congr_deriv (by ring)
  have hlim_top : Tendsto (fun x : ℝ => -(x ^ (n + 1) * exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).neg
  have hint := (exp_moment_integrable (n + 1)).sub ((exp_moment_integrable n).const_mul ((n + 1 : ℕ) : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim_top
  simp only [zero_pow (Nat.succ_ne_zero n), zero_mul, neg_zero, sub_self] at hftc
  rw [integral_sub (exp_moment_integrable (n + 1))
    ((exp_moment_integrable n).const_mul _), integral_const_mul] at hftc
  linarith

/-- Gaussian radial moment integration by parts:
for `a > 0`, `∫_0^∞ r^{n+2} e^{-a r²} dr = ((n + 1) / (2 a)) ∫_0^∞ r^n e^{-a r²} dr`. -/
lemma gauss_moment_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-a * r ^ 2)) (Ioi 0) volume := by
  have hlin : IntegrableOn (fun r : ℝ => r ^ n * exp (-a * r)) (Ioi 0) volume :=
    integrableOn_pow_mul_exp_neg_mul_Ioi ha n
  have hdom : IntegrableOn (fun r : ℝ => exp a * (r ^ n * exp (-a * r))) (Ioi 0) volume :=
    hlin.const_mul (exp a)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le n) (exp_pos _).le)]
  have hexp : exp (-a * r ^ 2) ≤ exp a * exp (-a * r) := by
    rw [← Real.exp_add]
    refine exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (r - 1)]
  calc r ^ n * exp (-a * r ^ 2) ≤ r ^ n * (exp a * exp (-a * r)) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg hr.le n)
    _ = exp a * (r ^ n * exp (-a * r)) := by ring

lemma gauss_moment_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ n * exp (-a * r ^ 2) := by
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le zero_lt_one hr.1
  have hstep1 : ∫ _ in Icc (1 : ℝ) 2, exp (-4 * a) ≤
      ∫ r in Icc (1 : ℝ) 2, r ^ n * exp (-a * r ^ 2) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((gauss_moment_integrable ha n).mono_set hsub) measurableSet_Icc fun r hr => ?_
    have hr1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr.1
    have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
    have he : exp (-4 * a) ≤ exp (-a * r ^ 2) :=
      exp_le_exp.mpr (by nlinarith)
    calc exp (-4 * a) = 1 * exp (-4 * a) := (one_mul _).symm
      _ ≤ r ^ n * exp (-a * r ^ 2) := mul_le_mul hr1 he (exp_pos _).le (by positivity)
  have hstep2 : ∫ r in Icc (1 : ℝ) 2, r ^ n * exp (-a * r ^ 2) ≤
      ∫ r in Ioi (0 : ℝ), r ^ n * exp (-a * r ^ 2) := by
    refine setIntegral_mono_set (gauss_moment_integrable ha n) ?_ (ae_of_all _ hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le n) (exp_pos _).le
  have hvol : ∫ _ in Icc (1 : ℝ) 2, exp (-4 * a) = exp (-4 * a) := by
    simp [Real.volume_real_Icc]; norm_num
  linarith [exp_pos (-4 * a)]

lemma gauss_moment_step {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (n + 2) * exp (-a * r ^ 2) =
      (((n + 1 : ℕ) : ℝ) / (2 * a)) * ∫ r in Ioi (0 : ℝ), r ^ n * exp (-a * r ^ 2) := by
  have hd : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(x ^ (n + 1) * exp (-a * x ^ 2) / (2 * a)))
        (r ^ (n + 2) * exp (-a * r ^ 2) -
          (((n + 1 : ℕ) : ℝ) / (2 * a)) * (r ^ n * exp (-a * r ^ 2))) r := fun r _ => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * r ^ n) r :=
      hasDerivAt_pow (n + 1) r
    have h2 : HasDerivAt (fun x : ℝ => exp (-a * x ^ 2)) ((-2 * a * r) * exp (-a * r ^ 2)) r := by
      have hsq : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-2 * a * r) r := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
          have hm : HasDerivAt (fun x : ℝ => x * x) (2 * r) r :=
            ((hasDerivAt_id r).mul (hasDerivAt_id r)).congr_deriv (by simp only [id_eq]; ring)
          simpa [sq] using hm
        exact (hp.const_mul (-a)).congr_deriv (by ring)
      exact hsq.exp.congr_deriv (by ring)
    refine (((h1.mul h2).div_const (2 * a)).neg).congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hlim_top : Tendsto (fun x : ℝ => -(x ^ (n + 1) * exp (-a * x ^ 2) / (2 * a))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun x : ℝ => exp a * (x ^ (n + 1) * exp (-a * x)) / (2 * a)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (a * x) ^ (n + 1) * exp (-(a * x))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).comp
          (tendsto_id.const_mul_atTop ha)
      have h2 : Tendsto (fun x : ℝ => x ^ (n + 1) * exp (-a * x)) atTop (𝓝 0) := by
        have hrew : (fun x : ℝ => x ^ (n + 1) * exp (-a * x)) =
            fun x => a⁻¹ ^ (n + 1) * ((a * x) ^ (n + 1) * exp (-(a * x))) := by
          ext x
          rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, neg_mul]
        rw [hrew]
        simpa using h1.const_mul (a⁻¹ ^ (n + 1))
      simpa using (h2.const_mul (exp a)).div_const (2 * a)
    have h0 : Tendsto (fun x : ℝ => x ^ (n + 1) * exp (-a * x ^ 2) / (2 * a)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact div_nonneg (mul_nonneg (pow_nonneg hx _) (exp_pos _).le) (by positivity)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hexp : exp (-a * x ^ 2) ≤ exp a * exp (-a * x) := by
          rw [← Real.exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])
        have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg hx (n + 1))
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    simpa using h0.neg
  have hint := (gauss_moment_integrable ha (n + 2)).sub
    ((gauss_moment_integrable ha n).const_mul (((n + 1 : ℕ) : ℝ) / (2 * a)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim_top
  simp only [zero_pow (Nat.succ_ne_zero n), zero_mul, zero_div, neg_zero, sub_self] at hftc
  rw [integral_sub (gauss_moment_integrable ha (n + 2))
    ((gauss_moment_integrable ha n).const_mul _), integral_const_mul] at hftc
  linarith

/-- Exact radial moment ratios for the `stress-packing.md` §4 models (`r⁷ e^{-r}` and `r⁸ e^{-r²/(2μ)}`). -/
theorem radial_moment_ratios {μ : ℝ} (hμ : 0 < μ) :
    (2 * (∫ r in Ioi (0 : ℝ), r ^ 8 * exp (-r)) / (∫ r in Ioi (0 : ℝ), r ^ 7 * exp (-r)) = 16) ∧
    ((3 / 5 : ℝ) * 2 * (∫ r in Ioi (0 : ℝ), r ^ 10 * exp (-r)) /
      (∫ r in Ioi (0 : ℝ), r ^ 7 * exp (-r)) = 864) ∧
    (2 * μ * (3 / 5 : ℝ) * (∫ r in Ioi (0 : ℝ), r ^ 10 * exp (-(1 / (2 * μ)) * r ^ 2)) /
      (∫ r in Ioi (0 : ℝ), r ^ 8 * exp (-(1 / (2 * μ)) * r ^ 2)) = 54 * μ ^ 2 / 5) := by
  have h7 := exp_moment_pos 7
  have h8g := gauss_moment_pos (show 0 < 1 / (2 * μ) by positivity) 8
  refine ⟨?_, ?_, ?_⟩
  · rw [exp_moment_succ 7]; push_cast; field_simp [h7.ne']; norm_num
  · rw [exp_moment_succ 9, exp_moment_succ 8, exp_moment_succ 7]; push_cast
    field_simp [h7.ne']; norm_num
  · rw [gauss_moment_step (show 0 < 1 / (2 * μ) by positivity) 8]; push_cast
    set I8 := ∫ r in Ioi (0 : ℝ), r ^ 8 * exp (-(1 / (2 * μ)) * r ^ 2)
    have hI8_ne : I8 ≠ 0 := h8g.ne'
    field_simp [hI8_ne, hμ.ne']; ring

/-! ## §2. `‖Z‖²` scaling for `g_t(x) = g(x / √t)` (`stress-block.md` §3) -/

/-- Exact 3D scaling of `‖Z‖² = (2 + 2 μ²/3) ‖g_t‖₂² + (2/3) ‖∇ g_t‖₂²` for
`g_t(x) = g(x / √t)` and `∇g_t(x) = t^{-1/2} h(x / √t)`:
`‖Z‖²(t) = (2 + 2 μ²/3) C₀ t^{3/2} + (2/3) C₁ t^{1/2}` (`≍ t^{3/2}` for `t ≥ 1`). -/
theorem norm_Z_sq_scaling {μ t : ℝ} (ht : 0 < t) (g : V → ℝ) (h : V → V) :
    let s := (√t)⁻¹
    let C0 := ∫ y : V, (g y) ^ 2
    let C1 := ∫ y : V, ‖h y‖ ^ 2
    let normZ2 := (2 + 2 * μ ^ 2 / 3) * (∫ x : V, (g (s • x)) ^ 2) +
      (2 / 3 : ℝ) * (∫ x : V, ‖s • h (s • x)‖ ^ 2)
    normZ2 = (2 + 2 * μ ^ 2 / 3) * C0 * t ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * C1 * t ^ (1 / 2 : ℝ) ∧
    (1 ≤ t → 0 ≤ C0 → 0 ≤ C1 →
      (2 + 2 * μ ^ 2 / 3) * C0 * t ^ (3 / 2 : ℝ) ≤ normZ2 ∧
      normZ2 ≤ ((2 + 2 * μ ^ 2 / 3) * C0 + (2 / 3 : ℝ) * C1) * t ^ (3 / 2 : ℝ)) := by
  intro s C0 C1 normZ2
  have hsq_pos : 0 < √t := Real.sqrt_pos.mpr ht
  have hfin : Module.finrank ℝ V = 3 := by simp [V]
  have hpow3 : (√t) ^ 3 = t ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht.le]
    congr 1; norm_num
  have hI0 : ∫ x : V, (g (s • x)) ^ 2 = t ^ (3 / 2 : ℝ) * C0 := by
    have h1 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure V))
      (fun y : V => (g y) ^ 2) hsq_pos.le
    rw [hfin, smul_eq_mul, hpow3] at h1
    exact h1
  have hI1 : ∫ x : V, ‖s • h (s • x)‖ ^ 2 = t ^ (1 / 2 : ℝ) * C1 := by
    have hnorm : ∀ x : V, ‖s • h (s • x)‖ ^ 2 = t⁻¹ * ‖h (s • x)‖ ^ 2 := fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, inv_pow,
        Real.sq_sqrt ht.le]
    simp_rw [hnorm]
    rw [integral_const_mul]
    have h1 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure V))
      (fun y : V => ‖h y‖ ^ 2) hsq_pos.le
    rw [hfin, smul_eq_mul, hpow3] at h1
    rw [h1, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; norm_num
  have heq : normZ2 = (2 + 2 * μ ^ 2 / 3) * C0 * t ^ (3 / 2 : ℝ) +
      (2 / 3 : ℝ) * C1 * t ^ (1 / 2 : ℝ) := by
    dsimp [normZ2]; rw [hI0, hI1]; ring
  refine ⟨heq, fun ht1 hC0 hC1 => ?_⟩
  have ht_le : t ^ (1 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hterm2_nn : 0 ≤ (2 / 3 : ℝ) * C1 * t ^ (1 / 2 : ℝ) := by positivity
  rw [heq]
  exact ⟨by linarith, by nlinarith⟩

/-! ## §3. Dominated-convergence helpers in 3D -/

/-- Radial integrability in `ℝ³`: `‖k‖^n exp(-‖k‖)` is integrable on `V`. -/
lemma integrable_norm_pow_exp (n : ℕ) :
    Integrable (fun k : V => ‖k‖ ^ n * exp (-‖k‖)) volume := by
  apply (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r => r ^ n * exp (-r))).mpr
  have h := exp_moment_integrable (2 + n)
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [V, pow_add, mul_assoc]

/-- Helper for 3D scaling change of variables `p = R⁻¹ • k`. -/
lemma integral_eq_inv_pow_mul_comp_inv_smul (f : V → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ p : V, f p = (R ^ 3)⁻¹ * ∫ k : V, f (R⁻¹ • k) := by
  have h1 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure V)) f hR.le
  have hfin : Module.finrank ℝ V = 3 := by simp [V]
  rw [hfin, smul_eq_mul] at h1
  rw [h1, inv_mul_cancel_left₀ (pow_pos hR 3).ne']

/-- Radial integral formula in `ℝ³`: `∫ ‖k‖^n exp(-‖k‖) = area3 * ∫_0^∞ r^{n+2} exp(-r) dr`. -/
lemma integral_norm_pow_exp (n : ℕ) :
    ∫ k : V, ‖k‖ ^ n * exp (-‖k‖) = area3 * ∫ r in Ioi (0 : ℝ), r ^ (n + 2) * exp (-r) := by
  rw [integral_fun_norm_addHaar volume (fun r => r ^ n * exp (-r))]
  simp only [V, area3, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hint : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) * (r ^ n * exp (-r)) =
      ∫ r in Ioi (0 : ℝ), r ^ (n + 2) * exp (-r) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [hint, show (↑(3 : ℕ) : ℝ) = 3 by norm_num]; ring

/-- Radial integrability for `‖k‖^n exp(-(√(μ² + ‖k‖²) - μ) / c)` (`μ > 0, c > 0`). -/
lemma integrable_norm_pow_exp_massive {μ c : ℝ} (_hμ : 0 < μ) (hc : 0 < c) (n : ℕ) :
    Integrable (fun k : V => ‖k‖ ^ n * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / c)) volume := by
  have hlin : Integrable (fun k : V => exp (μ / c) * (‖k‖ ^ n * exp (-‖k‖ / c))) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure V)
      (f := fun r => exp (μ / c) * (r ^ n * exp (-r / c)))).mpr
    have h1 := integrableOn_pow_mul_exp_neg_mul_Ioi (a := 1 / c) (by positivity) (2 + n)
    have h1c : IntegrableOn (fun r : ℝ => exp (μ / c) * (r ^ (2 + n) * exp (-(1 / c) * r)))
        (Ioi 0) volume := h1.const_mul (exp (μ / c))
    refine h1c.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [V, finrank_euclideanSpace_fin]
    have hexp : -(1 / c) * r = -r / c := by ring
    rw [hexp, pow_add]; ring
  refine hlin.mono' (by fun_prop) ?_
  filter_upwards with k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) n) (exp_pos _).le)]
  have hsq_ge : ‖k‖ ≤ √(μ ^ 2 + ‖k‖ ^ 2) := by
    calc ‖k‖ = √(‖k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg k)).symm
      _ ≤ √(μ ^ 2 + ‖k‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ])
  have hexp : exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / c) ≤ exp (μ / c) * exp (-‖k‖ / c) := by
    rw [← Real.exp_add]
    refine exp_le_exp.mpr ?_
    have hsub : -(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / c ≤ (μ - ‖k‖) / c :=
      div_le_div_of_nonneg_right (by linarith) hc.le
    linarith [show μ / c + -‖k‖ / c = (μ - ‖k‖) / c by ring]
  calc ‖k‖ ^ n * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / c)
      ≤ ‖k‖ ^ n * (exp (μ / c) * exp (-‖k‖ / c)) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg (norm_nonneg k) n)
    _ = exp (μ / c) * (‖k‖ ^ n * exp (-‖k‖ / c)) := by ring

/-- Radial integral formula for Gaussians in `ℝ³`. -/
lemma integral_norm_pow_gauss {a : ℝ} (n : ℕ) :
    ∫ k : V, ‖k‖ ^ n * exp (-a * ‖k‖ ^ 2) =
      area3 * ∫ r in Ioi (0 : ℝ), r ^ (n + 2) * exp (-a * r ^ 2) := by
  rw [integral_fun_norm_addHaar volume (fun r => r ^ n * exp (-a * r ^ 2))]
  simp only [V, area3, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hint : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) * (r ^ n * exp (-a * r ^ 2)) =
      ∫ r in Ioi (0 : ℝ), r ^ (n + 2) * exp (-a * r ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [hint, show (↑(3 : ℕ) : ℝ) = 3 by norm_num]; ring

/-- Radial integrability for Gaussians `‖k‖^n exp(-a ‖k‖²)` in `ℝ³`. -/
lemma integrable_norm_pow_gauss {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun k : V => ‖k‖ ^ n * exp (-a * ‖k‖ ^ 2)) volume := by
  apply (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r => r ^ n * exp (-a * r ^ 2))).mpr
  have h := gauss_moment_integrable ha (2 + n)
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [V, pow_add, mul_assoc]

/-- Key massive dispersion inequality: for `μ > 0`, `t ≥ 1`, and any `r ≥ 0`,
`t * (√(μ² + r² / t) - μ) ≥ √(μ² + r²) - μ` (and tends to `r² / (2 μ)` as `t → ∞`). -/
lemma massive_disp_lower {μ t r : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t) :
    √(μ ^ 2 + r ^ 2) - μ ≤ t * (√(μ ^ 2 + r ^ 2 / t) - μ) := by
  have ht0 : 0 < t := by linarith
  have h1 : √(μ ^ 2 + r ^ 2) - μ = r ^ 2 / (√(μ ^ 2 + r ^ 2) + μ) := by
    have hpos : 0 < √(μ ^ 2 + r ^ 2) + μ := by positivity
    rw [eq_div_iff hpos.ne']
    have hsq : √(μ ^ 2 + r ^ 2) ^ 2 = μ ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have h2 : t * (√(μ ^ 2 + r ^ 2 / t) - μ) = r ^ 2 / (√(μ ^ 2 + r ^ 2 / t) + μ) := by
    have hpos : 0 < √(μ ^ 2 + r ^ 2 / t) + μ := by positivity
    rw [eq_div_iff hpos.ne']
    have hsq : √(μ ^ 2 + r ^ 2 / t) ^ 2 = μ ^ 2 + r ^ 2 / t := Real.sq_sqrt (by positivity)
    have hmul : t * (r ^ 2 / t) = r ^ 2 := by field_simp [ht0.ne']
    nlinarith
  rw [h1, h2]
  have hdiv_le : r ^ 2 / t ≤ r ^ 2 := div_le_self (sq_nonneg r) ht
  have hden_le : √(μ ^ 2 + r ^ 2 / t) + μ ≤ √(μ ^ 2 + r ^ 2) + μ :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) (le_refl μ)
  exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) hden_le

lemma massive_disp_tendsto {μ r : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => t * (√(μ ^ 2 + r ^ 2 / t) - μ)) atTop (𝓝 (r ^ 2 / (2 * μ))) := by
  have hev : (fun t : ℝ => t * (√(μ ^ 2 + r ^ 2 / t) - μ)) =ᶠ[atTop]
      fun t : ℝ => r ^ 2 / (√(μ ^ 2 + r ^ 2 / t) + μ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < √(μ ^ 2 + r ^ 2 / t) + μ := by positivity
    rw [eq_div_iff hpos.ne']
    have hsq : √(μ ^ 2 + r ^ 2 / t) ^ 2 = μ ^ 2 + r ^ 2 / t := Real.sq_sqrt (by positivity)
    have hmul : t * (r ^ 2 / t) = r ^ 2 := by field_simp [ht.ne']
    nlinarith
  refine Tendsto.congr' hev.symm ?_
  have hdiv0 : Tendsto (fun t : ℝ => r ^ 2 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun t : ℝ => √(μ ^ 2 + r ^ 2 / t) + μ) atTop (𝓝 (2 * μ)) := by
    have h1 : Tendsto (fun t : ℝ => √(μ ^ 2 + r ^ 2 / t)) atTop (𝓝 μ) := by
      have hc : ContinuousAt Real.sqrt (μ ^ 2) := Real.continuous_sqrt.continuousAt
      have harg : Tendsto (fun t : ℝ => μ ^ 2 + r ^ 2 / t) atTop (𝓝 (μ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := μ ^ 2)).add hdiv0
      have hcomp := hc.tendsto.comp harg
      simpa [Function.comp_def, Real.sqrt_sq hμ.le] using hcomp
    simpa [two_mul] using h1.add tendsto_const_nhds
  exact tendsto_const_nhds.div hden (by positivity)

/-- Elementary trigonometric limit: `2 * s * sin (x / (2 * s)) → x` as `s → ∞`,
and `|2 * s * sin (x / (2 * s))| ≤ |x|` for `s > 0`. -/
lemma scaled_sin_bound {s x : ℝ} (hs : 0 < s) : |2 * s * Real.sin (x / (2 * s))| ≤ |x| := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * s)]
  have h1 := Real.abs_sin_le_abs (x := x / (2 * s))
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)] at h1
  calc 2 * s * |Real.sin (x / (2 * s))| ≤ 2 * s * (|x| / (2 * s)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |x| := by field_simp [hs.ne']

lemma scaled_sin_tendsto (x : ℝ) :
    Tendsto (fun s : ℝ => 2 * s * Real.sin (x / (2 * s))) atTop (𝓝 x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hder : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hder
    have harg : Tendsto (fun s : ℝ => x / (2 * s)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => (2 : ℝ) * s) atTop atTop :=
          tendsto_id.const_mul_atTop (by norm_num)
        exact tendsto_const_nhds.div_atTop this
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact div_ne_zero hx (by positivity)
    have hcomp := hder.comp harg
    have hmul : Tendsto (fun s : ℝ => x * ((x / (2 * s))⁻¹ • (Real.sin (0 + x / (2 * s)) - Real.sin 0)))
        atTop (𝓝 x) := by simpa using hcomp.const_mul x
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp [hx, hs.ne']

/-! ## §4. Massless and massive free-scalar controls (`stress-block.md` §3) -/

/-- Massless (`μ = 0`) asymptotics in `docs/ym/wightman/stress-block.md` §3:
1. `t⁸ * B₀(t) → (area3 / 6) * ∫_0^∞ r⁷ e^{-r} dr > 0` as `t → ∞`;
2. If `|fHat q| ≤ M` everywhere (`M ≥ 0`), then `|overlap_free 0 t fHat| ≤ C * t⁻⁵` for all `t > 0`;
3. Consequently `α₀(t) = (overlap_free 0 t fHat)² / (B₀(t) * ‖Z‖²(t)) = O(t^{-7/2})` as `t → ∞`. -/
theorem massless_block_asymptotics {M : ℝ} (hM : 0 ≤ M) (fHat : V → ℝ)
    (_hf_meas : AEStronglyMeasurable fHat volume) (hf_bd : ∀ q, |fHat q| ≤ M) :
    let L_B := (area3 / 6) * ∫ r in Ioi (0 : ℝ), r ^ 7 * exp (-r)
    0 < L_B ∧
    Tendsto (fun t : ℝ => t ^ 8 * B_free 0 t) atTop (𝓝 L_B) ∧
    (∀ t : ℝ, 0 < t →
      |overlap_free 0 t fHat| ≤ (M * 128 * area3 * ∫ r in Ioi (0 : ℝ), r ^ 6 * exp (-r)) * t ^ (-5 : ℤ)) ∧
    ∀ {cZ : ℝ}, 0 < cZ →
      ∃ Cα T : ℝ, 0 ≤ Cα ∧ ∀ t ≥ T,
        (overlap_free 0 t fHat) ^ 2 / (B_free 0 t * (cZ * t ^ (3 / 2 : ℝ))) ≤
          Cα * t ^ (-(7 / 2 : ℝ)) := by
  intro L_B
  have hfin : Module.finrank ℝ V = 3 := by simp [V]
  have hLB_pos : 0 < L_B := mul_pos (div_pos area3_pos (by norm_num)) (exp_moment_pos 7)
  -- Step 1: `t⁸ * B_free 0 t → ∫ k, (k 0)² ‖k‖³ exp(-‖k‖) / 2 = L_B`
  have hLB_eq : ∫ k : V, (k 0) ^ 2 * ‖k‖ ^ 3 * exp (-‖k‖) / 2 = L_B := by
    have hsym := (coord_moment_symmetries (h := fun r => r ^ 3 * exp (-r) / 2)
      (by fun_prop)
      (by
        have h := (integrable_norm_pow_exp 5).div_const 2
        refine h.congr (Eventually.of_forall fun k => ?_); ring)
      (by
        have h := (integrable_norm_pow_exp 7).div_const 2
        refine h.congr (Eventually.of_forall fun k => ?_); ring)).1
    have hrew1 : (fun k : V => (k 0) ^ 2 * ‖k‖ ^ 3 * exp (-‖k‖) / 2) =
        fun k => (k 0) ^ 2 * (‖k‖ ^ 3 * exp (-‖k‖) / 2) := by ext k; ring
    have hrew2 : (fun k : V => ‖k‖ ^ 2 * (‖k‖ ^ 3 * exp (-‖k‖) / 2)) =
        fun k => (1 / 2 : ℝ) * (‖k‖ ^ 5 * exp (-‖k‖)) := by ext k; ring
    rw [hrew1, hsym, hrew2, integral_const_mul, integral_norm_pow_exp 5]
    dsimp [L_B]; ring
  have hB_lim : Tendsto (fun t : ℝ => t ^ 8 * B_free 0 t) atTop (𝓝 L_B) := by
    rw [← hLB_eq]
    have hrew : (fun t : ℝ => t ^ 8 * B_free 0 t) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * ‖k‖ ^ 3 * exp (-‖k‖) / 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hB_sub : t ^ 8 * B_free 0 t =
          t ^ 5 * ∫ k : V, aSq (t⁻¹ • k) * exp (-t * omega 0 (t⁻¹ • k)) / (2 * omega 0 (t⁻¹ • k)) := by
        dsimp [B_free]
        rw [integral_eq_inv_pow_mul_comp_inv_smul _ ht]
        set I := ∫ k : V, aSq (t⁻¹ • k) * exp (-t * omega 0 (t⁻¹ • k)) / (2 * omega 0 (t⁻¹ • k))
        field_simp [ht.ne']
      rw [hB_sub, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      by_cases hk : k = 0
      · subst hk; simp [aSq, omega]
      · have hknorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
        have hnorm_sc : ‖t⁻¹ • k‖ = t⁻¹ * ‖k‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        have hom : omega 0 (t⁻¹ • k) = t⁻¹ * ‖k‖ := by
          dsimp [omega]; rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (norm_nonneg _), hnorm_sc]
        have hcoord : t⁻¹ * k 0 / 2 = k 0 / (2 * t) := by field_simp [ht.ne']
        dsimp [aSq]
        change t ^ 5 * (4 * Real.sin (t⁻¹ * k 0 / 2) ^ 2 * ‖t⁻¹ • k‖ ^ 4 *
          exp (-t * omega 0 (t⁻¹ • k)) / (2 * omega 0 (t⁻¹ • k))) = _
        rw [hom, hnorm_sc, hcoord]
        have hexp : -t * (t⁻¹ * ‖k‖) = -‖k‖ := by field_simp [ht.ne']
        rw [hexp]
        field_simp [ht.ne', hknorm.ne']
        ring
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => ‖k‖ ^ 5 * exp (-‖k‖) / 2) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      fun_prop
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsin := scaled_sin_bound (x := k 0) ht
      have hsq : (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 : |2 * t * Real.sin (k 0 / (2 * t))| ≤ ‖k‖ := hsin.trans (coord_le_norm k 0)
        nlinarith [sq_abs (2 * t * Real.sin (k 0 / (2 * t))), abs_nonneg (2 * t * Real.sin (k 0 / (2 * t)))]
      have hmul : (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * ‖k‖ ^ 3 * exp (-‖k‖) ≤
          ‖k‖ ^ 5 * exp (-‖k‖) := by
        have := mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (norm_nonneg k) 3) (exp_pos (-‖k‖)).le)
        linarith [show ‖k‖ ^ 2 * (‖k‖ ^ 3 * exp (-‖k‖)) = ‖k‖ ^ 5 * exp (-‖k‖) by ring,
          show (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * (‖k‖ ^ 3 * exp (-‖k‖)) =
            (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * ‖k‖ ^ 3 * exp (-‖k‖) by ring]
      exact div_le_div_of_nonneg_right hmul (by norm_num)
    · exact (integrable_norm_pow_exp 5).div_const 2
    · filter_upwards with k
      have hs := (scaled_sin_tendsto (k 0)).pow 2
      exact ((hs.mul tendsto_const_nhds).mul tendsto_const_nhds).div_const 2
  -- Step 2: `|overlap_free 0 t fHat| ≤ C * t⁻⁵`
  have hov_bd : ∀ t : ℝ, 0 < t →
      |overlap_free 0 t fHat| ≤
        (M * 128 * area3 * ∫ r in Ioi (0 : ℝ), r ^ 6 * exp (-r)) * t ^ (-5 : ℤ) := by
    intro t ht
    have hnorm_le : |overlap_free 0 t fHat| ≤
        ∫ p : V, M * t ^ 2 * ‖p‖ ^ 4 * exp (-t * ‖p‖ / 2) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ?_ ?_
      · have hscale := (integrable_norm_pow_exp 4).comp_smul (show (t / 2 : ℝ) ≠ 0 by positivity)
        have hdom_int : Integrable (fun p : V => M * t ^ 2 * ‖p‖ ^ 4 * exp (-t * ‖p‖ / 2)) volume := by
          have hrew : (fun p : V => M * t ^ 2 * ‖p‖ ^ 4 * exp (-t * ‖p‖ / 2)) =
              fun p => (M * t ^ 2 * (2 / t) ^ 4) * (‖(t / 2) • p‖ ^ 4 * exp (-‖(t / 2) • p‖)) := by
            ext p
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t / 2)]
            have h1 : -(t / 2 * ‖p‖) = -t * ‖p‖ / 2 := by ring
            rw [h1]; field_simp [ht.ne']
          rw [hrew]
          exact hscale.const_mul _
        exact hdom_int
      · filter_upwards with p
        have hom : omega 0 p = ‖p‖ := by
          dsimp [omega]; rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (norm_nonneg p)]
        rw [hom, Real.norm_eq_abs]
        have hsin : |Real.sin (p 0 / 2)| ≤ ‖p‖ / 2 := by
          calc |Real.sin (p 0 / 2)| ≤ |p 0 / 2| := Real.abs_sin_le_abs
            _ = |p 0| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ ‖p‖ / 2 := div_le_div_of_nonneg_right (coord_le_norm p 0) (by norm_num)
        have hp0 : |p 0| ≤ ‖p‖ := coord_le_norm p 0
        have hf : |fHat (√t • p)| ≤ M := hf_bd _
        have hexp_eq : -(t * ‖p‖) / 2 = -t * ‖p‖ / 2 := by ring
        rw [hexp_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos ht),
          abs_of_nonneg (sq_nonneg ‖p‖), abs_of_pos (exp_pos _)]
        have h1 : 2 * t ^ 2 * |p 0| * |fHat (√t • p)| * |Real.sin (p 0 / 2)| * ‖p‖ ^ 2 ≤
            M * t ^ 2 * ‖p‖ ^ 4 := by
          have ha : |p 0| * |fHat (√t • p)| ≤ ‖p‖ * M :=
            mul_le_mul hp0 hf (abs_nonneg _) (norm_nonneg p)
          have hb : 2 * t ^ 2 * (|p 0| * |fHat (√t • p)|) ≤ 2 * t ^ 2 * (‖p‖ * M) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
          have hc : 2 * t ^ 2 * (|p 0| * |fHat (√t • p)|) * |Real.sin (p 0 / 2)| ≤
              2 * t ^ 2 * (‖p‖ * M) * (‖p‖ / 2) :=
            mul_le_mul hb hsin (abs_nonneg _) (by positivity)
          nlinarith [sq_nonneg ‖p‖]
        exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    have hval : ∫ p : V, M * t ^ 2 * ‖p‖ ^ 4 * exp (-t * ‖p‖ / 2) =
        (M * 128 * area3 * ∫ r in Ioi (0 : ℝ), r ^ 6 * exp (-r)) * t ^ (-5 : ℤ) := by
      have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure V))
        (fun k : V => ‖k‖ ^ 4 * exp (-‖k‖)) (t / 2) (hR := by positivity)
      rw [hfin, smul_eq_mul] at hscale
      have hrew : (fun p : V => M * t ^ 2 * ‖p‖ ^ 4 * exp (-t * ‖p‖ / 2)) =
          fun p => (M * t ^ 2 * (2 / t) ^ 4) * (‖(t / 2) • p‖ ^ 4 * exp (-‖(t / 2) • p‖)) := by
        ext p
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t / 2)]
        have h1 : -(t / 2 * ‖p‖) = -t * ‖p‖ / 2 := by ring
        rw [h1]; field_simp [ht.ne']
      rw [hrew, integral_const_mul, hscale, integral_norm_pow_exp 4, zpow_neg]
      rw [show (4 + 2 : ℕ) = 6 by norm_num]
      set I6 := ∫ r in Ioi (0 : ℝ), r ^ 6 * exp (-r)
      field_simp [ht.ne']; ring
    linarith
  refine ⟨hLB_pos, hB_lim, hov_bd, fun {cZ} hcZ => ?_⟩
  -- Step 3: `α₀(t) = O(t^{-7/2})`
  have hB_ev := Filter.eventually_atTop.mp ((tendsto_order.mp hB_lim).1 (L_B / 2) (by linarith))
  obtain ⟨T0, hT0⟩ := hB_ev
  set C_ov := M * 128 * area3 * ∫ r in Ioi (0 : ℝ), r ^ 6 * exp (-r)
  have hCov_nn : 0 ≤ C_ov := mul_nonneg (mul_nonneg (mul_nonneg hM (by norm_num)) area3_pos.le)
    (exp_moment_pos 6).le
  refine ⟨C_ov ^ 2 / ((L_B / 2) * cZ), max T0 1, by positivity, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_right T0 1).trans ht
  have ht0 : 0 < t := by linarith
  have hBt : L_B / 2 < t ^ 8 * B_free 0 t := hT0 t ((le_max_left T0 1).trans ht)
  have hB_lo : (L_B / 2) * t ^ (-8 : ℝ) ≤ B_free 0 t := by
    have ht8 : t ^ (-8 : ℝ) = (t ^ 8)⁻¹ := by
      rw [Real.rpow_neg ht0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [ht8, mul_inv_le_iff₀ (pow_pos ht0 8)]
    linarith
  have hnum : (overlap_free 0 t fHat) ^ 2 ≤ C_ov ^ 2 * t ^ (-10 : ℝ) := by
    have h1 := hov_bd t ht0
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at hsq
    have hpow : (t ^ (-5 : ℤ)) ^ 2 = t ^ (-10 : ℝ) := by
      rw [← zpow_natCast (t ^ (-5 : ℤ)) 2, ← zpow_mul,
        show (-5 : ℤ) * ((2 : ℕ) : ℤ) = (-10 : ℤ) by norm_num,
        show (-10 : ℝ) = ((-10 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    rwa [hpow] at hsq
  have hden_pos : 0 < (L_B / 2) * t ^ (-8 : ℝ) * (cZ * t ^ (3 / 2 : ℝ)) := by positivity
  have hden_le : (L_B / 2) * t ^ (-8 : ℝ) * (cZ * t ^ (3 / 2 : ℝ)) ≤
      B_free 0 t * (cZ * t ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hB_lo (by positivity)
  calc (overlap_free 0 t fHat) ^ 2 / (B_free 0 t * (cZ * t ^ (3 / 2 : ℝ)))
      ≤ (C_ov ^ 2 * t ^ (-10 : ℝ)) / ((L_B / 2) * t ^ (-8 : ℝ) * (cZ * t ^ (3 / 2 : ℝ))) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_le
    _ = (C_ov ^ 2 / ((L_B / 2) * cZ)) * t ^ (-(7 / 2 : ℝ)) := by
        have hpow_comb : t ^ (-10 : ℝ) / (t ^ (-8 : ℝ) * t ^ (3 / 2 : ℝ)) = t ^ (-(7 / 2 : ℝ)) := by
          rw [← Real.rpow_add ht0, ← Real.rpow_sub ht0]; congr 1; norm_num
        rw [← hpow_comb]; ring

/-- Massive (`μ > 0`) asymptotics in `docs/ym/wightman/stress-block.md` §3:
1. `t^{9/2} e^{μ t} B_μ(t) → (area3 / (6 μ)) * ∫_0^∞ r⁸ e^{-r² / (2 μ)} dr > 0`;
2. for bounded continuous `fHat`,
   `t^{3/2} e^{μ t / 2} overlap_free μ t fHat → ∫ k : V, (k 0)² ‖k‖² fHat k e^{-‖k‖² / (4 μ)}`. -/
theorem massive_block_asymptotics {μ M : ℝ} (hμ : 0 < μ) (_hM : 0 ≤ M) (fHat : V → ℝ)
    (hf_cont : Continuous fHat) (hf_bd : ∀ q, |fHat q| ≤ M) :
    let L_B := (area3 / (6 * μ)) * ∫ r in Ioi (0 : ℝ), r ^ 8 * exp (-(1 / (2 * μ)) * r ^ 2)
    let L_ov := ∫ k : V, (k 0) ^ 2 * ‖k‖ ^ 2 * fHat k * exp (-‖k‖ ^ 2 / (4 * μ))
    0 < L_B ∧
    Tendsto (fun t : ℝ => t ^ (9 / 2 : ℝ) * exp (μ * t) * B_free μ t) atTop (𝓝 L_B) ∧
    Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ) * exp (μ * t / 2) * overlap_free μ t fHat) atTop (𝓝 L_ov) := by
  intro L_B L_ov
  have hfin : Module.finrank ℝ V = 3 := by simp [V]
  have hLB_pos : 0 < L_B :=
    mul_pos (div_pos area3_pos (by positivity)) (gauss_moment_pos (by positivity) 8)
  have hLB_eq : ∫ k : V, (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖ ^ 2 / (2 * μ)) / (2 * μ) = L_B := by
    have ha : 0 < 1 / (2 * μ) := by positivity
    have hsym := (coord_moment_symmetries (h := fun r => r ^ 4 * exp (-(1 / (2 * μ)) * r ^ 2) / (2 * μ))
      (by fun_prop)
      (by
        have h := (integrable_norm_pow_gauss ha 6).div_const (2 * μ)
        refine h.congr (Eventually.of_forall fun k => ?_); ring)
      (by
        have h := (integrable_norm_pow_gauss ha 8).div_const (2 * μ)
        refine h.congr (Eventually.of_forall fun k => ?_); ring)).1
    have hrew1 : (fun k : V => (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖ ^ 2 / (2 * μ)) / (2 * μ)) =
        fun k => (k 0) ^ 2 * (‖k‖ ^ 4 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2) / (2 * μ)) := by
      ext k; rw [show -‖k‖ ^ 2 / (2 * μ) = -(1 / (2 * μ)) * ‖k‖ ^ 2 by ring]; ring
    have hrew2 : (fun k : V => ‖k‖ ^ 2 * (‖k‖ ^ 4 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2) / (2 * μ))) =
        fun k => (1 / (2 * μ)) * (‖k‖ ^ 6 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2)) := by ext k; ring
    rw [hrew1, hsym, hrew2, integral_const_mul, integral_norm_pow_gauss (a := 1 / (2 * μ)) 6]
    dsimp [L_B]; ring
  -- Part 1: `t^{9/2} e^{μ t} B_free μ t → L_B`
  have hB_lim : Tendsto (fun t : ℝ => t ^ (9 / 2 : ℝ) * exp (μ * t) * B_free μ t) atTop (𝓝 L_B) := by
    rw [← hLB_eq]
    have hrew : (fun t : ℝ => t ^ (9 / 2 : ℝ) * exp (μ * t) * B_free μ t) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 * ‖k‖ ^ 4 *
            exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / (2 * √(μ ^ 2 + ‖k‖ ^ 2 / t)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr ht
      have hpow3 : (√t) ^ 3 = t ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht.le]
        congr 1; norm_num
      have hpow_fac : t ^ (9 / 2 : ℝ) * ((√t) ^ 3)⁻¹ = t ^ 3 := by
        rw [hpow3, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        rw [show (9 / 2 : ℝ) + -(3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hB_sub : t ^ (9 / 2 : ℝ) * exp (μ * t) * B_free μ t =
          (t ^ 3 * exp (μ * t)) *
            ∫ k : V, aSq ((√t)⁻¹ • k) * exp (-t * omega μ ((√t)⁻¹ • k)) /
              (2 * omega μ ((√t)⁻¹ • k)) := by
        dsimp [B_free]
        rw [integral_eq_inv_pow_mul_comp_inv_smul _ hsq_pos, ← hpow_fac]; ring
      rw [hB_sub, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      have hnorm_sc : ‖(√t)⁻¹ • k‖ = (√t)⁻¹ * ‖k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos)]
      have hnorm_sq : ‖(√t)⁻¹ • k‖ ^ 2 = ‖k‖ ^ 2 / t := by
        rw [hnorm_sc, mul_pow, inv_pow, Real.sq_sqrt ht.le]; ring
      have hom : omega μ ((√t)⁻¹ • k) = √(μ ^ 2 + ‖k‖ ^ 2 / t) := by
        dsimp [omega]; rw [hnorm_sq]
      have hcoord : (√t)⁻¹ * k 0 / 2 = k 0 / (2 * √t) := by field_simp [hsq_pos.ne']
      have hexp : exp (μ * t) * exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) =
          exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnorm4 : ‖(√t)⁻¹ • k‖ ^ 4 = ‖k‖ ^ 4 / t ^ 2 := by
        calc ‖(√t)⁻¹ • k‖ ^ 4 = (‖(√t)⁻¹ • k‖ ^ 2) ^ 2 := by ring
          _ = (‖k‖ ^ 2 / t) ^ 2 := by rw [hnorm_sq]
          _ = ‖k‖ ^ 4 / t ^ 2 := by ring
      dsimp [aSq]
      change t ^ 3 * exp (μ * t) * (4 * Real.sin ((√t)⁻¹ * k 0 / 2) ^ 2 * ‖(√t)⁻¹ • k‖ ^ 4 *
        exp (-t * omega μ ((√t)⁻¹ • k)) / (2 * omega μ ((√t)⁻¹ • k))) = _
      rw [hom, hnorm4, hcoord]
      have hsqt := Real.sq_sqrt ht.le
      calc t ^ 3 * exp (μ * t) *
            (4 * Real.sin (k 0 / (2 * √t)) ^ 2 * (‖k‖ ^ 4 / t ^ 2) *
              exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) / (2 * √(μ ^ 2 + ‖k‖ ^ 2 / t)))
          = (4 * t * Real.sin (k 0 / (2 * √t)) ^ 2) * ‖k‖ ^ 4 *
            (exp (μ * t) * exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t))) / (2 * √(μ ^ 2 + ‖k‖ ^ 2 / t)) := by
              field_simp [ht.ne']
        _ = (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 * ‖k‖ ^ 4 *
            exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / (2 * √(μ ^ 2 + ‖k‖ ^ 2 / t)) := by
              rw [hexp, mul_pow, mul_pow, hsqt]; ring
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => ‖k‖ ^ 6 * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1) / (2 * μ)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hc : Continuous (fun k : V =>
          (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 * ‖k‖ ^ 4 *
            exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / (2 * √(μ ^ 2 + ‖k‖ ^ 2 / t))) :=
        Continuous.div (by fun_prop) (by fun_prop) (fun k => by positivity)
      exact hc.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr ht0
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsin := scaled_sin_bound (x := k 0) hsq_pos
      have hsq_le : (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 : |2 * √t * Real.sin (k 0 / (2 * √t))| ≤ ‖k‖ := hsin.trans (coord_le_norm k 0)
        nlinarith [sq_abs (2 * √t * Real.sin (k 0 / (2 * √t))),
          abs_nonneg (2 * √t * Real.sin (k 0 / (2 * √t)))]
      have hexp_le : exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) ≤
          exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1) := by
        rw [div_one]
        refine exp_le_exp.mpr ?_
        have := massive_disp_lower (r := ‖k‖) hμ ht
        linarith
      have hden_ge : 2 * μ ≤ 2 * √(μ ^ 2 + ‖k‖ ^ 2 / t) := by
        have : μ ≤ √(μ ^ 2 + ‖k‖ ^ 2 / t) := by
          calc μ = √(μ ^ 2) := (Real.sqrt_sq hμ.le).symm
            _ ≤ √(μ ^ 2 + ‖k‖ ^ 2 / t) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
        linarith
      have hnum_le : (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 * ‖k‖ ^ 4 *
          exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) ≤
          ‖k‖ ^ 6 * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1) := by
        have h1 : (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 * ‖k‖ ^ 4 ≤ ‖k‖ ^ 6 := by
          have := mul_le_mul_of_nonneg_right hsq_le (pow_nonneg (norm_nonneg k) 4)
          linarith [show ‖k‖ ^ 2 * ‖k‖ ^ 4 = ‖k‖ ^ 6 by ring]
        exact mul_le_mul h1 hexp_le (exp_pos _).le (pow_nonneg (norm_nonneg k) 6)
      exact div_le_div₀ (mul_nonneg (pow_nonneg (norm_nonneg k) 6) (exp_pos _).le)
        hnum_le (mul_pos two_pos hμ) hden_ge
    · exact (integrable_norm_pow_exp_massive hμ zero_lt_one 6).div_const (2 * μ)
    · filter_upwards with k
      have hsq_top : Tendsto Real.sqrt atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b; refine ⟨(max b 0) ^ 2, fun t ht => ?_⟩
        calc b ≤ max b 0 := le_max_left b 0
          _ = √((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ √t := Real.sqrt_le_sqrt ht
      have h1 : Tendsto (fun t : ℝ => (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2) atTop (𝓝 ((k 0) ^ 2)) :=
        ((scaled_sin_tendsto (k 0)).comp hsq_top).pow 2
      have h2 : Tendsto (fun t : ℝ => exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)))
          atTop (𝓝 (exp (-‖k‖ ^ 2 / (2 * μ)))) := by
        have harg : Tendsto (fun t : ℝ => -t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ))
            atTop (𝓝 (-‖k‖ ^ 2 / (2 * μ))) := by
          have := (massive_disp_tendsto (r := ‖k‖) hμ).neg
          simpa [neg_div, neg_mul] using this
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have h3 : Tendsto (fun t : ℝ => 2 * √(μ ^ 2 + ‖k‖ ^ 2 / t)) atTop (𝓝 (2 * μ)) := by
        have hdiv0 : Tendsto (fun t : ℝ => ‖k‖ ^ 2 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have harg : Tendsto (fun t : ℝ => μ ^ 2 + ‖k‖ ^ 2 / t) atTop (𝓝 (μ ^ 2)) := by
          simpa using (tendsto_const_nhds (x := μ ^ 2)).add hdiv0
        have hsq : Tendsto (fun t : ℝ => √(μ ^ 2 + ‖k‖ ^ 2 / t)) atTop (𝓝 μ) := by
          have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp harg
          simpa [Function.comp_def, Real.sqrt_sq hμ.le] using hcomp
        exact hsq.const_mul 2
      exact ((h1.mul tendsto_const_nhds).mul h2).div h3 (by positivity)
  -- Part 2: `t^{3/2} e^{μ t / 2} overlap_free μ t fHat → L_ov`
  have hov_lim : Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ) * exp (μ * t / 2) * overlap_free μ t fHat)
      atTop (𝓝 L_ov) := by
    have hrew : (fun t : ℝ => t ^ (3 / 2 : ℝ) * exp (μ * t / 2) * overlap_free μ t fHat) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (2 * √t * Real.sin (k 0 / (2 * √t))) * k 0 * ‖k‖ ^ 2 * fHat k *
            exp (-(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr ht
      have hpow3 : (√t) ^ 3 = t ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht.le]
        congr 1; norm_num
      have hcancel : t ^ (3 / 2 : ℝ) * ((√t) ^ 3)⁻¹ = 1 := by
        rw [← hpow3, mul_inv_cancel₀ (pow_pos hsq_pos 3).ne']
      have hov_sub : t ^ (3 / 2 : ℝ) * exp (μ * t / 2) * overlap_free μ t fHat =
          exp (μ * t / 2) *
            ∫ k : V, 2 * t ^ 2 * ((√t)⁻¹ • k) 0 * fHat (√t • ((√t)⁻¹ • k)) *
              Real.sin (((√t)⁻¹ • k) 0 / 2) * ‖(√t)⁻¹ • k‖ ^ 2 *
              exp (-(t * omega μ ((√t)⁻¹ • k)) / 2) := by
        dsimp [overlap_free]
        rw [integral_eq_inv_pow_mul_comp_inv_smul _ hsq_pos]
        set I := ∫ k : V, 2 * t ^ 2 * ((√t)⁻¹ • k) 0 * fHat (√t • ((√t)⁻¹ • k)) *
          Real.sin (((√t)⁻¹ • k) 0 / 2) * ‖(√t)⁻¹ • k‖ ^ 2 *
          exp (-(t * omega μ ((√t)⁻¹ • k)) / 2)
        calc t ^ (3 / 2 : ℝ) * exp (μ * t / 2) * (((√t) ^ 3)⁻¹ * I)
            = (t ^ (3 / 2 : ℝ) * ((√t) ^ 3)⁻¹) * exp (μ * t / 2) * I := by ring
          _ = exp (μ * t / 2) * I := by rw [hcancel, one_mul]
      rw [hov_sub, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      have hsmul : √t • ((√t)⁻¹ • k) = k := by
        rw [smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
      have hnorm_sq : ‖(√t)⁻¹ • k‖ ^ 2 = ‖k‖ ^ 2 / t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, inv_pow,
          Real.sq_sqrt ht.le]; ring
      have hom : omega μ ((√t)⁻¹ • k) = √(μ ^ 2 + ‖k‖ ^ 2 / t) := by
        dsimp [omega]; rw [hnorm_sq]
      have hcoord : ((√t)⁻¹ • k) 0 = (√t)⁻¹ * k 0 := rfl
      have hcoord2 : ((√t)⁻¹ • k) 0 / 2 = k 0 / (2 * √t) := by
        rw [hcoord]; field_simp [hsq_pos.ne']
      have hexp : exp (μ * t / 2) * exp (-(t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) / 2) =
          exp (-(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsmul, hom, hnorm_sq, hcoord2, hcoord]
      have hsqt := Real.sq_sqrt ht.le
      calc exp (μ * t / 2) *
            (2 * t ^ 2 * ((√t)⁻¹ * k 0) * fHat k * Real.sin (k 0 / (2 * √t)) * (‖k‖ ^ 2 / t) *
              exp (-(t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) / 2))
          = (2 * (t * (√t)⁻¹) * Real.sin (k 0 / (2 * √t))) * k 0 * ‖k‖ ^ 2 * fHat k *
            (exp (μ * t / 2) * exp (-(t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) / 2)) := by
              field_simp [ht.ne', hsq_pos.ne']
        _ = (2 * √t * Real.sin (k 0 / (2 * √t))) * k 0 * ‖k‖ ^ 2 * fHat k *
            exp (-(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2) := by
              rw [hexp, show t * (√t)⁻¹ = √t by field_simp [hsq_pos.ne']; rw [hsqt]]
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => M * (‖k‖ ^ 4 * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 2))) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr (by linarith)
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg ‖k‖), abs_of_pos (exp_pos _)]
      have hsin : |2 * √t * Real.sin (k 0 / (2 * √t))| ≤ ‖k‖ :=
        (scaled_sin_bound hsq_pos).trans (coord_le_norm k 0)
      have hk0 : |k 0| ≤ ‖k‖ := coord_le_norm k 0
      have hf : |fHat k| ≤ M := hf_bd k
      have hexp_le : exp (-(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2) ≤
          exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 2) := by
        refine exp_le_exp.mpr ?_
        have := massive_disp_lower (r := ‖k‖) hμ ht
        linarith
      have hpoly : |2 * √t * Real.sin (k 0 / (2 * √t))| * |k 0| * ‖k‖ ^ 2 * |fHat k| ≤
          M * ‖k‖ ^ 4 := by
        have h1 : |2 * √t * Real.sin (k 0 / (2 * √t))| * |k 0| ≤ ‖k‖ * ‖k‖ :=
          mul_le_mul hsin hk0 (abs_nonneg _) (norm_nonneg k)
        have h2 : |2 * √t * Real.sin (k 0 / (2 * √t))| * |k 0| * ‖k‖ ^ 2 ≤ ‖k‖ ^ 4 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖k‖)
          linarith [show ‖k‖ * ‖k‖ * ‖k‖ ^ 2 = ‖k‖ ^ 4 by ring]
        calc |2 * √t * Real.sin (k 0 / (2 * √t))| * |k 0| * ‖k‖ ^ 2 * |fHat k|
            ≤ ‖k‖ ^ 4 * M := mul_le_mul h2 hf (abs_nonneg _) (pow_nonneg (norm_nonneg k) 4)
          _ = M * ‖k‖ ^ 4 := mul_comm ..
      rw [← mul_assoc]
      exact mul_le_mul hpoly hexp_le (exp_pos _).le (by positivity)
    · exact (integrable_norm_pow_exp_massive hμ (by norm_num) 4).const_mul M
    · filter_upwards with k
      have hsq_top : Tendsto Real.sqrt atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b; refine ⟨(max b 0) ^ 2, fun t ht => ?_⟩
        calc b ≤ max b 0 := le_max_left b 0
          _ = √((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ √t := Real.sqrt_le_sqrt ht
      have h1 : Tendsto (fun t : ℝ => 2 * √t * Real.sin (k 0 / (2 * √t))) atTop (𝓝 (k 0)) :=
        (scaled_sin_tendsto (k 0)).comp hsq_top
      have h2 : Tendsto (fun t : ℝ => exp (-(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2))
          atTop (𝓝 (exp (-‖k‖ ^ 2 / (4 * μ)))) := by
        have harg : Tendsto (fun t : ℝ => -(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2)
            atTop (𝓝 (-‖k‖ ^ 2 / (4 * μ))) := by
          have := ((massive_disp_tendsto (r := ‖k‖) hμ).neg).div_const 2
          simpa [show -(‖k‖ ^ 2 / (2 * μ)) / 2 = -‖k‖ ^ 2 / (4 * μ) by ring] using this
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have hlim : Tendsto (fun t : ℝ => 2 * √t * Real.sin (k 0 / (2 * √t)) * k 0 * ‖k‖ ^ 2 *
          fHat k * exp (-(t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) / 2))
          atTop (𝓝 (k 0 * k 0 * ‖k‖ ^ 2 * fHat k * exp (-‖k‖ ^ 2 / (4 * μ)))) :=
        (((h1.mul tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds).mul h2
      simpa [sq] using hlim
  exact ⟨hLB_pos, hB_lim, hov_lim⟩

/-! ## §5. Fixed-radius Fourier packing asymptotics (`stress-packing.md` §4) -/

/-- Fixed-radius Fourier packing asymptotics at positive mass `μ > 0`
(`docs/ym/wightman/stress-packing.md` §4):
for any bounded continuous `fHat : V → ℝ` with `|fHat p| ≤ M`:
1. Fixed scalar probe (`g = f`):
   `E_t[2 ω |fHat(p)|²] → 2 μ (fHat 0)²`;
2. Fixed derivative probe (`g = ∂₁ f`, `|ĝ(p)|² = p₀² |fHat(p)|²`):
   `t * E_t[2 ω p₀² |fHat(p)|²] → (54 μ² / 5) * (fHat 0)²`. -/
theorem fixed_radius_packing_massive {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (fHat : V → ℝ)
    (hf_cont : Continuous fHat) (hf_bd : ∀ p, |fHat p| ≤ M) :
    let E_scalar := fun t : ℝ =>
      (∫ p : V, (fHat p) ^ 2 * aSq p * exp (-t * omega μ p)) / B_free μ t
    let E_deriv := fun t : ℝ =>
      (∫ p : V, (p 0) ^ 2 * (fHat p) ^ 2 * aSq p * exp (-t * omega μ p)) / B_free μ t
    Tendsto E_scalar atTop (𝓝 (2 * μ * (fHat 0) ^ 2)) ∧
    Tendsto (fun t : ℝ => t * E_deriv t) atTop (𝓝 ((54 * μ ^ 2 / 5) * (fHat 0) ^ 2)) := by
  intro E_scalar E_deriv
  have hfin : Module.finrank ℝ V = 3 := by simp [V]
  have ha : 0 < 1 / (2 * μ) := by positivity
  have hB := massive_block_asymptotics hμ hM fHat hf_cont hf_bd
  set L_B := (area3 / (6 * μ)) * ∫ r in Ioi (0 : ℝ), r ^ 8 * exp (-(1 / (2 * μ)) * r ^ 2)
  have hLB_pos : 0 < L_B := hB.1
  have hB_lim : Tendsto (fun t : ℝ => t ^ (9 / 2 : ℝ) * exp (μ * t) * B_free μ t) atTop (𝓝 L_B) :=
    hB.2.1
  have hsq_top : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨(max b 0) ^ 2, fun t ht => ?_⟩
    calc b ≤ max b 0 := le_max_left b 0
      _ = √((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  -- Helper: `fHat ((√t)⁻¹ • k) → fHat 0`
  have hf_lim : ∀ k : V, Tendsto (fun t : ℝ => (fHat ((√t)⁻¹ • k)) ^ 2) atTop (𝓝 ((fHat 0) ^ 2)) := by
    intro k
    have hsm : Tendsto (fun t : ℝ => (√t)⁻¹ • k) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => (√t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq_top
      simpa using h0.smul_const k
    exact ((hf_cont.continuousAt.tendsto).comp hsm).pow 2
  -- Numerator 1: `t^{9/2} e^{μ t} * ∫ (fHat p)² aSq p e^{-t ω} → 2 μ (fHat 0)² L_B`
  have hN1_val : ∫ k : V, (fHat 0) ^ 2 * (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖ ^ 2 / (2 * μ)) =
      2 * μ * (fHat 0) ^ 2 * L_B := by
    have hsym := (coord_moment_symmetries (h := fun r => r ^ 4 * exp (-(1 / (2 * μ)) * r ^ 2))
      (by fun_prop)
      (by
        refine (integrable_norm_pow_gauss ha 6).congr (Eventually.of_forall fun k => ?_); ring)
      (by
        refine (integrable_norm_pow_gauss ha 8).congr (Eventually.of_forall fun k => ?_); ring)).1
    have hrew1 : (fun k : V => (fHat 0) ^ 2 * (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖ ^ 2 / (2 * μ))) =
        fun k => (fHat 0) ^ 2 * ((k 0) ^ 2 * (‖k‖ ^ 4 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2))) := by
      ext k; rw [show -‖k‖ ^ 2 / (2 * μ) = -(1 / (2 * μ)) * ‖k‖ ^ 2 by ring]; ring
    have hrew2 : (fun k : V => ‖k‖ ^ 2 * (‖k‖ ^ 4 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2))) =
        fun k => ‖k‖ ^ 6 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2) := by ext k; ring
    rw [hrew1, integral_const_mul, hsym, hrew2, integral_norm_pow_gauss (a := 1 / (2 * μ)) 6]
    dsimp [L_B]; field_simp [hμ.ne']; ring
  have hN1_lim : Tendsto (fun t : ℝ => t ^ (9 / 2 : ℝ) * exp (μ * t) *
      ∫ p : V, (fHat p) ^ 2 * aSq p * exp (-t * omega μ p))
      atTop (𝓝 (2 * μ * (fHat 0) ^ 2 * L_B)) := by
    rw [← hN1_val]
    have hrew : (fun t : ℝ => t ^ (9 / 2 : ℝ) * exp (μ * t) *
        ∫ p : V, (fHat p) ^ 2 * aSq p * exp (-t * omega μ p)) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (fHat ((√t)⁻¹ • k)) ^ 2 * (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr ht
      have hpow3 : (√t) ^ 3 = t ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht.le]
        congr 1; norm_num
      have hpow_fac : t ^ (9 / 2 : ℝ) * ((√t) ^ 3)⁻¹ = t ^ 3 := by
        rw [hpow3, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        rw [show (9 / 2 : ℝ) + -(3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [integral_eq_inv_pow_mul_comp_inv_smul _ hsq_pos,
        show t ^ (9 / 2 : ℝ) * exp (μ * t) * (((√t) ^ 3)⁻¹ *
          ∫ k : V, (fHat ((√t)⁻¹ • k)) ^ 2 * aSq ((√t)⁻¹ • k) * exp (-t * omega μ ((√t)⁻¹ • k))) =
          (t ^ 3 * exp (μ * t)) *
          ∫ k : V, (fHat ((√t)⁻¹ • k)) ^ 2 * aSq ((√t)⁻¹ • k) * exp (-t * omega μ ((√t)⁻¹ • k)) by
            rw [← hpow_fac]; ring, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      have hnorm_sq : ‖(√t)⁻¹ • k‖ ^ 2 = ‖k‖ ^ 2 / t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, inv_pow,
          Real.sq_sqrt ht.le]; ring
      have hnorm4 : ‖(√t)⁻¹ • k‖ ^ 4 = ‖k‖ ^ 4 / t ^ 2 := by
        calc ‖(√t)⁻¹ • k‖ ^ 4 = (‖(√t)⁻¹ • k‖ ^ 2) ^ 2 := by ring
          _ = ‖k‖ ^ 4 / t ^ 2 := by rw [hnorm_sq]; ring
      have hom : omega μ ((√t)⁻¹ • k) = √(μ ^ 2 + ‖k‖ ^ 2 / t) := by
        dsimp [omega]; rw [hnorm_sq]
      have hcoord : (√t)⁻¹ * k 0 / 2 = k 0 / (2 * √t) := by field_simp [hsq_pos.ne']
      have hexp : exp (μ * t) * exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) =
          exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by rw [← Real.exp_add]; congr 1; ring
      dsimp [aSq]
      change t ^ 3 * exp (μ * t) *
        ((fHat ((√t)⁻¹ • k)) ^ 2 * (4 * Real.sin ((√t)⁻¹ * k 0 / 2) ^ 2 * ‖(√t)⁻¹ • k‖ ^ 4) *
          exp (-t * omega μ ((√t)⁻¹ • k))) = _
      rw [hom, hnorm4, hcoord]
      have hsqt := Real.sq_sqrt ht.le
      calc t ^ 3 * exp (μ * t) *
            ((fHat ((√t)⁻¹ • k)) ^ 2 * (4 * Real.sin (k 0 / (2 * √t)) ^ 2 * (‖k‖ ^ 4 / t ^ 2)) *
              exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t)))
          = (fHat ((√t)⁻¹ • k)) ^ 2 * (4 * t * Real.sin (k 0 / (2 * √t)) ^ 2) * ‖k‖ ^ 4 *
            (exp (μ * t) * exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t))) := by field_simp [ht.ne']
        _ = (fHat ((√t)⁻¹ • k)) ^ 2 * (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by
              rw [hexp, mul_pow, mul_pow, hsqt]; ring
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => M ^ 2 * (‖k‖ ^ 6 * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1))) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr (by linarith)
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hf2 : (fHat ((√t)⁻¹ • k)) ^ 2 ≤ M ^ 2 := by
        have := hf_bd ((√t)⁻¹ • k); nlinarith [sq_abs (fHat ((√t)⁻¹ • k)), abs_nonneg (fHat ((√t)⁻¹ • k))]
      have hsin2 : (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 := (scaled_sin_bound (x := k 0) hsq_pos).trans (coord_le_norm k 0)
        nlinarith [sq_abs (2 * √t * Real.sin (k 0 / (2 * √t))),
          abs_nonneg (2 * √t * Real.sin (k 0 / (2 * √t)))]
      have hexp_le : exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) ≤
          exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1) := by
        rw [div_one]; exact exp_le_exp.mpr (by linarith [massive_disp_lower (r := ‖k‖) hμ ht])
      have h1 : (fHat ((√t)⁻¹ • k)) ^ 2 * (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 ≤ M ^ 2 * ‖k‖ ^ 2 :=
        mul_le_mul hf2 hsin2 (sq_nonneg _) (sq_nonneg M)
      have h2 : (fHat ((√t)⁻¹ • k)) ^ 2 * (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 * ‖k‖ ^ 4 ≤
          M ^ 2 * ‖k‖ ^ 6 := by
        have := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg k) 4)
        linarith [show M ^ 2 * ‖k‖ ^ 2 * ‖k‖ ^ 4 = M ^ 2 * ‖k‖ ^ 6 by ring]
      rw [← mul_assoc]
      exact mul_le_mul h2 hexp_le (exp_pos _).le (by positivity)
    · exact (integrable_norm_pow_exp_massive hμ zero_lt_one 6).const_mul (M ^ 2)
    · filter_upwards with k
      have h1 := hf_lim k
      have h2 := ((scaled_sin_tendsto (k 0)).comp hsq_top).pow 2
      have h3 : Tendsto (fun t : ℝ => exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)))
          atTop (𝓝 (exp (-‖k‖ ^ 2 / (2 * μ)))) := by
        have harg : Tendsto (fun t : ℝ => -t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ))
            atTop (𝓝 (-‖k‖ ^ 2 / (2 * μ))) := by
          simpa [neg_div, neg_mul] using (massive_disp_tendsto (r := ‖k‖) hμ).neg
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      exact ((h1.mul h2).mul tendsto_const_nhds).mul h3
  -- Numerator 2: `t^{11/2} e^{μ t} * ∫ (p 0)² (fHat p)² aSq p e^{-t ω} → (54 μ² / 5) (fHat 0)² L_B`
  have hN2_val : ∫ k : V, (fHat 0) ^ 2 * (k 0) ^ 4 * ‖k‖ ^ 4 * exp (-‖k‖ ^ 2 / (2 * μ)) =
      (54 * μ ^ 2 / 5) * (fHat 0) ^ 2 * L_B := by
    have hsym := (coord_moment_symmetries (h := fun r => r ^ 4 * exp (-(1 / (2 * μ)) * r ^ 2))
      (by fun_prop)
      (by
        refine (integrable_norm_pow_gauss ha 6).congr (Eventually.of_forall fun k => ?_); ring)
      (by
        refine (integrable_norm_pow_gauss ha 8).congr (Eventually.of_forall fun k => ?_); ring)).2.1
    have hrew1 : (fun k : V => (fHat 0) ^ 2 * (k 0) ^ 4 * ‖k‖ ^ 4 * exp (-‖k‖ ^ 2 / (2 * μ))) =
        fun k => (fHat 0) ^ 2 * ((k 0) ^ 4 * (‖k‖ ^ 4 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2))) := by
      ext k; rw [show -‖k‖ ^ 2 / (2 * μ) = -(1 / (2 * μ)) * ‖k‖ ^ 2 by ring]; ring
    have hrew2 : (fun k : V => ‖k‖ ^ 4 * (‖k‖ ^ 4 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2))) =
        fun k => ‖k‖ ^ 8 * exp (-(1 / (2 * μ)) * ‖k‖ ^ 2) := by ext k; ring
    rw [hrew1, integral_const_mul, hsym, hrew2, integral_norm_pow_gauss (a := 1 / (2 * μ)) 8,
      gauss_moment_step ha 8]
    push_cast
    dsimp [L_B]; field_simp [hμ.ne']; ring
  have hN2_lim : Tendsto (fun t : ℝ => t ^ (11 / 2 : ℝ) * exp (μ * t) *
      ∫ p : V, (p 0) ^ 2 * (fHat p) ^ 2 * aSq p * exp (-t * omega μ p))
      atTop (𝓝 ((54 * μ ^ 2 / 5) * (fHat 0) ^ 2 * L_B)) := by
    rw [← hN2_val]
    have hrew : (fun t : ℝ => t ^ (11 / 2 : ℝ) * exp (μ * t) *
        ∫ p : V, (p 0) ^ 2 * (fHat p) ^ 2 * aSq p * exp (-t * omega μ p)) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (fHat ((√t)⁻¹ • k)) ^ 2 * (k 0) ^ 2 *
            (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr ht
      have hpow3 : (√t) ^ 3 = t ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht.le]
        congr 1; norm_num
      have hpow_fac : t ^ (11 / 2 : ℝ) * ((√t) ^ 3)⁻¹ = t ^ 4 := by
        rw [hpow3, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        rw [show (11 / 2 : ℝ) + -(3 / 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [integral_eq_inv_pow_mul_comp_inv_smul _ hsq_pos,
        show t ^ (11 / 2 : ℝ) * exp (μ * t) * (((√t) ^ 3)⁻¹ *
          ∫ k : V, (((√t)⁻¹ • k) 0) ^ 2 * (fHat ((√t)⁻¹ • k)) ^ 2 * aSq ((√t)⁻¹ • k) *
            exp (-t * omega μ ((√t)⁻¹ • k))) =
          (t ^ 4 * exp (μ * t)) *
          ∫ k : V, (((√t)⁻¹ • k) 0) ^ 2 * (fHat ((√t)⁻¹ • k)) ^ 2 * aSq ((√t)⁻¹ • k) *
            exp (-t * omega μ ((√t)⁻¹ • k)) by rw [← hpow_fac]; ring, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      have hnorm_sq : ‖(√t)⁻¹ • k‖ ^ 2 = ‖k‖ ^ 2 / t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, inv_pow,
          Real.sq_sqrt ht.le]; ring
      have hnorm4 : ‖(√t)⁻¹ • k‖ ^ 4 = ‖k‖ ^ 4 / t ^ 2 := by
        calc ‖(√t)⁻¹ • k‖ ^ 4 = (‖(√t)⁻¹ • k‖ ^ 2) ^ 2 := by ring
          _ = ‖k‖ ^ 4 / t ^ 2 := by rw [hnorm_sq]; ring
      have hom : omega μ ((√t)⁻¹ • k) = √(μ ^ 2 + ‖k‖ ^ 2 / t) := by
        dsimp [omega]; rw [hnorm_sq]
      have hcoord2 : (√t)⁻¹ * k 0 / 2 = k 0 / (2 * √t) := by field_simp [hsq_pos.ne']
      have hexp : exp (μ * t) * exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t)) =
          exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by rw [← Real.exp_add]; congr 1; ring
      dsimp [aSq]
      change t ^ 4 * exp (μ * t) *
        (((√t)⁻¹ * k 0) ^ 2 * (fHat ((√t)⁻¹ • k)) ^ 2 *
          (4 * Real.sin ((√t)⁻¹ * k 0 / 2) ^ 2 * ‖(√t)⁻¹ • k‖ ^ 4) *
          exp (-t * omega μ ((√t)⁻¹ • k))) = _
      rw [hom, hnorm4, hcoord2]
      have hsqt := Real.sq_sqrt ht.le
      calc t ^ 4 * exp (μ * t) *
            (((√t)⁻¹ * k 0) ^ 2 * (fHat ((√t)⁻¹ • k)) ^ 2 *
              (4 * Real.sin (k 0 / (2 * √t)) ^ 2 * (‖k‖ ^ 4 / t ^ 2)) *
              exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t)))
          = (fHat ((√t)⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (4 * t * Real.sin (k 0 / (2 * √t)) ^ 2) * ‖k‖ ^ 4 *
            (exp (μ * t) * exp (-t * √(μ ^ 2 + ‖k‖ ^ 2 / t))) := by
              rw [mul_pow, inv_pow, hsqt]; field_simp [ht.ne']
        _ = (fHat ((√t)⁻¹ • k)) ^ 2 * (k 0) ^ 2 *
            (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) := by
              rw [hexp, mul_pow, mul_pow, hsqt]; ring
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => M ^ 2 * (‖k‖ ^ 8 * exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1))) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr (by linarith)
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hf2 : (fHat ((√t)⁻¹ • k)) ^ 2 ≤ M ^ 2 := by
        have := hf_bd ((√t)⁻¹ • k); nlinarith [sq_abs (fHat ((√t)⁻¹ • k)), abs_nonneg (fHat ((√t)⁻¹ • k))]
      have hk02 : (k 0) ^ 2 ≤ ‖k‖ ^ 2 := by
        have := coord_le_norm k 0; nlinarith [sq_abs (k 0), abs_nonneg (k 0)]
      have hsin2 : (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 := (scaled_sin_bound (x := k 0) hsq_pos).trans (coord_le_norm k 0)
        nlinarith [sq_abs (2 * √t * Real.sin (k 0 / (2 * √t))),
          abs_nonneg (2 * √t * Real.sin (k 0 / (2 * √t)))]
      have hexp_le : exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)) ≤
          exp (-(√(μ ^ 2 + ‖k‖ ^ 2) - μ) / 1) := by
        rw [div_one]; exact exp_le_exp.mpr (by linarith [massive_disp_lower (r := ‖k‖) hμ ht])
      have h1 : (fHat ((√t)⁻¹ • k)) ^ 2 * (k 0) ^ 2 ≤ M ^ 2 * ‖k‖ ^ 2 :=
        mul_le_mul hf2 hk02 (sq_nonneg _) (sq_nonneg M)
      have h2 : (fHat ((√t)⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 ≤
          M ^ 2 * ‖k‖ ^ 4 := by
        have := mul_le_mul h1 hsin2 (sq_nonneg _) (by positivity)
        linarith [show M ^ 2 * ‖k‖ ^ 2 * ‖k‖ ^ 2 = M ^ 2 * ‖k‖ ^ 4 by ring]
      have h3 : (fHat ((√t)⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (2 * √t * Real.sin (k 0 / (2 * √t))) ^ 2 *
          ‖k‖ ^ 4 ≤ M ^ 2 * ‖k‖ ^ 8 := by
        have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg k) 4)
        linarith [show M ^ 2 * ‖k‖ ^ 4 * ‖k‖ ^ 4 = M ^ 2 * ‖k‖ ^ 8 by ring]
      rw [← mul_assoc]
      exact mul_le_mul h3 hexp_le (exp_pos _).le (by positivity)
    · exact (integrable_norm_pow_exp_massive hμ zero_lt_one 8).const_mul (M ^ 2)
    · filter_upwards with k
      have h1 := hf_lim k
      have h2 := ((scaled_sin_tendsto (k 0)).comp hsq_top).pow 2
      have h3 : Tendsto (fun t : ℝ => exp (-t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ)))
          atTop (𝓝 (exp (-‖k‖ ^ 2 / (2 * μ)))) := by
        have harg : Tendsto (fun t : ℝ => -t * (√(μ ^ 2 + ‖k‖ ^ 2 / t) - μ))
            atTop (𝓝 (-‖k‖ ^ 2 / (2 * μ))) := by
          simpa [neg_div, neg_mul] using (massive_disp_tendsto (r := ‖k‖) hμ).neg
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have hlim := (((h1.mul (tendsto_const_nhds (x := (k 0) ^ 2))).mul h2).mul
        (tendsto_const_nhds (x := ‖k‖ ^ 4))).mul h3
      simpa [show (fHat 0) ^ 2 * (k 0) ^ 2 * (k 0) ^ 2 = (fHat 0) ^ 2 * (k 0) ^ 4 by ring] using hlim
  -- Quotients
  refine ⟨?_, ?_⟩
  · have hq := hN1_lim.div hB_lim hLB_pos.ne'
    have hsimp : 2 * μ * (fHat 0) ^ 2 * L_B / L_B = 2 * μ * (fHat 0) ^ 2 := by
      field_simp [hLB_pos.ne']
    rw [hsimp] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [E_scalar]
    have hfac_ne : t ^ (9 / 2 : ℝ) * exp (μ * t) ≠ 0 := by positivity
    field_simp [hfac_ne]
  · have hq := hN2_lim.div hB_lim hLB_pos.ne'
    have hsimp : (54 * μ ^ 2 / 5) * (fHat 0) ^ 2 * L_B / L_B = (54 * μ ^ 2 / 5) * (fHat 0) ^ 2 := by
      field_simp [hLB_pos.ne']
    rw [hsimp] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [E_deriv]
    have hpow : t ^ (11 / 2 : ℝ) = t * t ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' ht.le (by norm_num)]; congr 1; norm_num
    rw [hpow]
    have hfac_ne : t ^ (9 / 2 : ℝ) * exp (μ * t) ≠ 0 := by positivity
    field_simp [hfac_ne]

/-- Fixed-radius Fourier packing asymptotics at zero mass `μ = 0`
(`docs/ym/wightman/stress-packing.md` §4):
for any bounded continuous `fHat : V → ℝ` with `|fHat p| ≤ M`:
1. Fixed scalar probe (`g = f`):
   `t * E_t[2 ‖p‖ |fHat(p)|²] → 16 * (fHat 0)²`;
2. Fixed derivative probe (`g = ∂₁ f`, `|ĝ(p)|² = p₀² |fHat(p)|²`):
   `t³ * E_t[2 ‖p‖ p₀² |fHat(p)|²] → 864 * (fHat 0)²`. -/
theorem fixed_radius_packing_massless {M : ℝ} (hM : 0 ≤ M) (fHat : V → ℝ)
    (hf_cont : Continuous fHat) (hf_bd : ∀ p, |fHat p| ≤ M) :
    let E_scalar := fun t : ℝ =>
      (∫ p : V, (fHat p) ^ 2 * aSq p * exp (-t * omega 0 p)) / B_free 0 t
    let E_deriv := fun t : ℝ =>
      (∫ p : V, (p 0) ^ 2 * (fHat p) ^ 2 * aSq p * exp (-t * omega 0 p)) / B_free 0 t
    Tendsto (fun t : ℝ => t * E_scalar t) atTop (𝓝 (16 * (fHat 0) ^ 2)) ∧
    Tendsto (fun t : ℝ => t ^ 3 * E_deriv t) atTop (𝓝 (864 * (fHat 0) ^ 2)) := by
  intro E_scalar E_deriv
  have hfin : Module.finrank ℝ V = 3 := by simp [V]
  have hB := massless_block_asymptotics hM fHat hf_cont.aestronglyMeasurable hf_bd
  set L_B := (area3 / 6) * ∫ r in Ioi (0 : ℝ), r ^ 7 * exp (-r)
  have hLB_pos : 0 < L_B := hB.1
  have hB_lim : Tendsto (fun t : ℝ => t ^ 8 * B_free 0 t) atTop (𝓝 L_B) := hB.2.1
  have hf_lim : ∀ k : V, Tendsto (fun t : ℝ => (fHat (t⁻¹ • k)) ^ 2) atTop (𝓝 ((fHat 0) ^ 2)) := by
    intro k
    have hsm : Tendsto (fun t : ℝ => t⁻¹ • k) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
      simpa using h0.smul_const k
    exact ((hf_cont.continuousAt.tendsto).comp hsm).pow 2
  -- Numerator 1: `t^9 * ∫ (fHat p)² aSq p e^{-t ‖p‖} → 16 (fHat 0)² L_B`
  have hN1_val : ∫ k : V, (fHat 0) ^ 2 * (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖) =
      16 * (fHat 0) ^ 2 * L_B := by
    have hsym := (coord_moment_symmetries (h := fun r => r ^ 4 * exp (-r))
      (by fun_prop)
      (by refine (integrable_norm_pow_exp 6).congr (Eventually.of_forall fun k => ?_); ring)
      (by refine (integrable_norm_pow_exp 8).congr (Eventually.of_forall fun k => ?_); ring)).1
    have hrew1 : (fun k : V => (fHat 0) ^ 2 * (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖)) =
        fun k => (fHat 0) ^ 2 * ((k 0) ^ 2 * (‖k‖ ^ 4 * exp (-‖k‖))) := by ext k; ring
    have hrew2 : (fun k : V => ‖k‖ ^ 2 * (‖k‖ ^ 4 * exp (-‖k‖))) =
        fun k => ‖k‖ ^ 6 * exp (-‖k‖) := by ext k; ring
    rw [hrew1, integral_const_mul, hsym, hrew2, integral_norm_pow_exp 6, exp_moment_succ 7]
    push_cast; dsimp [L_B]; ring
  have hN1_lim : Tendsto (fun t : ℝ => t ^ 9 *
      ∫ p : V, (fHat p) ^ 2 * aSq p * exp (-t * omega 0 p))
      atTop (𝓝 (16 * (fHat 0) ^ 2 * L_B)) := by
    rw [← hN1_val]
    have hrew : (fun t : ℝ => t ^ 9 * ∫ p : V, (fHat p) ^ 2 * aSq p * exp (-t * omega 0 p)) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (fHat (t⁻¹ • k)) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-‖k‖) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [integral_eq_inv_pow_mul_comp_inv_smul _ ht,
        show t ^ 9 * ((t ^ 3)⁻¹ *
          ∫ k : V, (fHat (t⁻¹ • k)) ^ 2 * aSq (t⁻¹ • k) * exp (-t * omega 0 (t⁻¹ • k))) =
          t ^ 6 * ∫ k : V, (fHat (t⁻¹ • k)) ^ 2 * aSq (t⁻¹ • k) * exp (-t * omega 0 (t⁻¹ • k)) by
            field_simp [ht.ne'], ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      have hnorm_sc : ‖t⁻¹ • k‖ = t⁻¹ * ‖k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have hom : omega 0 (t⁻¹ • k) = t⁻¹ * ‖k‖ := by
        dsimp [omega]; rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (norm_nonneg _), hnorm_sc]
      have hcoord : t⁻¹ * k 0 / 2 = k 0 / (2 * t) := by field_simp [ht.ne']
      dsimp [aSq]
      change t ^ 6 * ((fHat (t⁻¹ • k)) ^ 2 * (4 * Real.sin (t⁻¹ * k 0 / 2) ^ 2 * ‖t⁻¹ • k‖ ^ 4) *
        exp (-t * omega 0 (t⁻¹ • k))) = _
      rw [hom, hnorm_sc, hcoord, show -t * (t⁻¹ * ‖k‖) = -‖k‖ by field_simp [ht.ne']]
      field_simp [ht.ne']; ring
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => M ^ 2 * (‖k‖ ^ 6 * exp (-‖k‖))) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hf2 : (fHat (t⁻¹ • k)) ^ 2 ≤ M ^ 2 := by
        have := hf_bd (t⁻¹ • k); nlinarith [sq_abs (fHat (t⁻¹ • k)), abs_nonneg (fHat (t⁻¹ • k))]
      have hsin2 : (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 := (scaled_sin_bound (x := k 0) ht).trans (coord_le_norm k 0)
        nlinarith [sq_abs (2 * t * Real.sin (k 0 / (2 * t))),
          abs_nonneg (2 * t * Real.sin (k 0 / (2 * t)))]
      have h1 : (fHat (t⁻¹ • k)) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 ≤ M ^ 2 * ‖k‖ ^ 2 :=
        mul_le_mul hf2 hsin2 (sq_nonneg _) (sq_nonneg M)
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (pow_nonneg (norm_nonneg k) 4) (exp_pos (-‖k‖)).le)
      linarith [show M ^ 2 * ‖k‖ ^ 2 * (‖k‖ ^ 4 * exp (-‖k‖)) = M ^ 2 * (‖k‖ ^ 6 * exp (-‖k‖)) by ring,
        show (fHat (t⁻¹ • k)) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * (‖k‖ ^ 4 * exp (-‖k‖)) =
          (fHat (t⁻¹ • k)) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖) by ring]
    · exact (integrable_norm_pow_exp 6).const_mul (M ^ 2)
    · filter_upwards with k
      exact (((hf_lim k).mul ((scaled_sin_tendsto (k 0)).pow 2)).mul tendsto_const_nhds).mul
        tendsto_const_nhds
  -- Numerator 2: `t^11 * ∫ (p 0)² (fHat p)² aSq p e^{-t ‖p‖} → 864 (fHat 0)² L_B`
  have hN2_val : ∫ k : V, (fHat 0) ^ 2 * (k 0) ^ 4 * ‖k‖ ^ 4 * exp (-‖k‖) =
      864 * (fHat 0) ^ 2 * L_B := by
    have hsym := (coord_moment_symmetries (h := fun r => r ^ 4 * exp (-r))
      (by fun_prop)
      (by refine (integrable_norm_pow_exp 6).congr (Eventually.of_forall fun k => ?_); ring)
      (by refine (integrable_norm_pow_exp 8).congr (Eventually.of_forall fun k => ?_); ring)).2.1
    have hrew1 : (fun k : V => (fHat 0) ^ 2 * (k 0) ^ 4 * ‖k‖ ^ 4 * exp (-‖k‖)) =
        fun k => (fHat 0) ^ 2 * ((k 0) ^ 4 * (‖k‖ ^ 4 * exp (-‖k‖))) := by ext k; ring
    have hrew2 : (fun k : V => ‖k‖ ^ 4 * (‖k‖ ^ 4 * exp (-‖k‖))) =
        fun k => ‖k‖ ^ 8 * exp (-‖k‖) := by ext k; ring
    rw [hrew1, integral_const_mul, hsym, hrew2, integral_norm_pow_exp 8,
      exp_moment_succ 9, exp_moment_succ 8, exp_moment_succ 7]
    push_cast; dsimp [L_B]; ring
  have hN2_lim : Tendsto (fun t : ℝ => t ^ 11 *
      ∫ p : V, (p 0) ^ 2 * (fHat p) ^ 2 * aSq p * exp (-t * omega 0 p))
      atTop (𝓝 (864 * (fHat 0) ^ 2 * L_B)) := by
    rw [← hN2_val]
    have hrew : (fun t : ℝ => t ^ 11 *
        ∫ p : V, (p 0) ^ 2 * (fHat p) ^ 2 * aSq p * exp (-t * omega 0 p)) =ᶠ[atTop]
        fun t : ℝ =>
          ∫ k : V, (fHat (t⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-‖k‖) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [integral_eq_inv_pow_mul_comp_inv_smul _ ht,
        show t ^ 11 * ((t ^ 3)⁻¹ *
          ∫ k : V, ((t⁻¹ • k) 0) ^ 2 * (fHat (t⁻¹ • k)) ^ 2 * aSq (t⁻¹ • k) *
            exp (-t * omega 0 (t⁻¹ • k))) =
          t ^ 8 * ∫ k : V, ((t⁻¹ • k) 0) ^ 2 * (fHat (t⁻¹ • k)) ^ 2 * aSq (t⁻¹ • k) *
            exp (-t * omega 0 (t⁻¹ • k)) by field_simp [ht.ne'], ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with k
      have hnorm_sc : ‖t⁻¹ • k‖ = t⁻¹ * ‖k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have hom : omega 0 (t⁻¹ • k) = t⁻¹ * ‖k‖ := by
        dsimp [omega]; rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (norm_nonneg _), hnorm_sc]
      have hcoord2 : t⁻¹ * k 0 / 2 = k 0 / (2 * t) := by field_simp [ht.ne']
      dsimp [aSq]
      change t ^ 8 * ((t⁻¹ * k 0) ^ 2 * (fHat (t⁻¹ • k)) ^ 2 *
        (4 * Real.sin (t⁻¹ * k 0 / 2) ^ 2 * ‖t⁻¹ • k‖ ^ 4) *
        exp (-t * omega 0 (t⁻¹ • k))) = _
      rw [hom, hnorm_sc, hcoord2, show -t * (t⁻¹ * ‖k‖) = -‖k‖ by field_simp [ht.ne']]
      field_simp [ht.ne']; ring
    refine Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : V => M ^ 2 * (‖k‖ ^ 8 * exp (-‖k‖))) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hf2 : (fHat (t⁻¹ • k)) ^ 2 ≤ M ^ 2 := by
        have := hf_bd (t⁻¹ • k); nlinarith [sq_abs (fHat (t⁻¹ • k)), abs_nonneg (fHat (t⁻¹ • k))]
      have hk02 : (k 0) ^ 2 ≤ ‖k‖ ^ 2 := by
        have := coord_le_norm k 0; nlinarith [sq_abs (k 0), abs_nonneg (k 0)]
      have hsin2 : (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 := (scaled_sin_bound (x := k 0) ht).trans (coord_le_norm k 0)
        nlinarith [sq_abs (2 * t * Real.sin (k 0 / (2 * t))),
          abs_nonneg (2 * t * Real.sin (k 0 / (2 * t)))]
      have h1 : (fHat (t⁻¹ • k)) ^ 2 * (k 0) ^ 2 ≤ M ^ 2 * ‖k‖ ^ 2 :=
        mul_le_mul hf2 hk02 (sq_nonneg _) (sq_nonneg M)
      have h2 : (fHat (t⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 ≤
          M ^ 2 * ‖k‖ ^ 4 := by
        have := mul_le_mul h1 hsin2 (sq_nonneg _) (by positivity)
        linarith [show M ^ 2 * ‖k‖ ^ 2 * ‖k‖ ^ 2 = M ^ 2 * ‖k‖ ^ 4 by ring]
      have h3 := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (pow_nonneg (norm_nonneg k) 4) (exp_pos (-‖k‖)).le)
      linarith [show M ^ 2 * ‖k‖ ^ 4 * (‖k‖ ^ 4 * exp (-‖k‖)) = M ^ 2 * (‖k‖ ^ 8 * exp (-‖k‖)) by ring,
        show (fHat (t⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 *
          (‖k‖ ^ 4 * exp (-‖k‖)) =
          (fHat (t⁻¹ • k)) ^ 2 * (k 0) ^ 2 * (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 *
            ‖k‖ ^ 4 * exp (-‖k‖) by ring]
    · exact (integrable_norm_pow_exp 8).const_mul (M ^ 2)
    · filter_upwards with k
      have hlim : Tendsto (fun t : ℝ => (fHat (t⁻¹ • k)) ^ 2 * (k 0) ^ 2 *
          (2 * t * Real.sin (k 0 / (2 * t))) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖))
          atTop (𝓝 ((fHat 0) ^ 2 * (k 0) ^ 2 * (k 0) ^ 2 * ‖k‖ ^ 4 * exp (-‖k‖))) :=
        ((((hf_lim k).mul tendsto_const_nhds).mul
          ((scaled_sin_tendsto (k 0)).pow 2)).mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa [show (fHat 0) ^ 2 * (k 0) ^ 2 * (k 0) ^ 2 = (fHat 0) ^ 2 * (k 0) ^ 4 by ring] using hlim
  refine ⟨?_, ?_⟩
  · have hq := hN1_lim.div hB_lim hLB_pos.ne'
    have hsimp : 16 * (fHat 0) ^ 2 * L_B / L_B = 16 * (fHat 0) ^ 2 := by field_simp [hLB_pos.ne']
    rw [hsimp] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [E_scalar]; field_simp [ht.ne']
  · have hq := hN2_lim.div hB_lim hLB_pos.ne'
    have hsimp : 864 * (fHat 0) ^ 2 * L_B / L_B = 864 * (fHat 0) ^ 2 := by field_simp [hLB_pos.ne']
    rw [hsimp] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [E_deriv]; field_simp [ht.ne']

end YMMassGap.StressFourierControls
