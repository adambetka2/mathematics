module

public import ym_mass_gap.shift.smear
public import ym_mass_gap.shift.newton

/-!
# A criterion on the ordered time tube

w is the common height, z is an extra gap across a cut. Both
variables are in the right half-plane. Only the gap is allowed
to reach the boundary before smearing the wave.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Complex Set Filter MeasureTheory Metric
open scoped Topology

namespace YMMassGap.Shift.Wave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Uniform power growth is in the inverse common height, with no
cost in the additional separation z. -/
structure Slices (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ) where
  W : ℂ → ℂ → E → ℂ
  h : E
  m : ℕ
  K : ℝ
  pos : 0 ≤ K
  measurable : ∀ w ∈ half, ∀ z ∈ closed, Continuous (W w z)
  analytic : ∀ z ∈ closed, ∀ x, DifferentiableOn ℂ (fun w => W w z x) half
  broad : ∀ w ∈ half, ∀ z ∈ closed, ∀ x,
    ‖W w z x‖ ≤ K * (min 1 w.re)⁻¹ ^ m
  rate : ∀ r : ℝ, 0 < r → ∀ x, Fast γ (fun z => W r z x)
  slide : ∀ r : ℝ, 0 < r → ∀ z ∈ closed, ∀ t : ℝ, ∀ x,
    W (r+t*I) z x = W r z (x-t • h)

namespace Slices

variable {γ : ℝ} (S : Slices E γ) (μ : Measure E) [μ.HasTemperateGrowth] [μ.IsAddRightInvariant]

def read (f : SchwartzMap E ℂ) (w z : ℂ) := ∫ x, S.W w z x * f x ∂μ

omit [μ.IsAddRightInvariant] in
theorem integrate {w : ℂ} (hw : w ∈ half) {z : ℂ} (hz : z ∈ closed) (f : SchwartzMap E ℂ) :
    Integrable (fun x => S.W w z x * f x) μ :=
  f.integrable.bdd_mul (S.measurable w hw z hz).aestronglyMeasurable
    (Eventually.of_forall (S.broad _ hw _ hz))

omit [μ.IsAddRightInvariant] in
theorem analytic_read (f : SchwartzMap E ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closed) :
    DifferentiableAt ℂ (fun w => S.read μ f w z) r := by
  let B := S.K * (min 1 (r/2))⁻¹ ^ S.m
  have sm (w) (hw : w ∈ ball (r:ℂ) (2*(r/4))) : r/2 < (w:ℂ).re := by
    have a := re_le_norm ((r:ℂ)-w)
    rw [sub_re,ofReal_re,← dist_eq_norm,dist_comm] at a
    linarith only [a,mem_ball.mp hw]
  have sub : ball (r:ℂ) (2*(r/4)) ⊆ half :=
    fun w hw => show 0 < w.re by linarith only [sm w hw,hr]
  refine differentiable_integral (F:=fun w x => S.W w z x * f x)
    (by positivity : 0 < r/4) (fun x => ((S.analytic z hz x).mono sub).mul_const _)
    (fun w hw => (S.integrate μ (sub hw) hz f).aestronglyMeasurable)
    ?_ (f.integrable.norm.const_mul B)
  intro x w hw
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((S.broad _ (sub hw) _ hz x).trans ?_) (norm_nonneg _)
  have he : 0 < min 1 (r/2) := by positivity
  apply mul_le_mul_of_nonneg_left _ S.pos
  have hh : min 1 (r/2) ≤ min 1 w.re := min_le_min le_rfl (sm w hw).le
  exact pow_le_pow_left₀ (inv_nonneg.mpr (he.le.trans hh)) (inv_anti₀ he hh) _

theorem derivative (f : SchwartzMap E ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closed) :
    HasDerivAt (fun s : ℝ => S.read μ f s z) (S.read μ (normal S.h f) r z) r := by
  have hr' : (r:ℂ) ∈ half := hr
  exact normal_deriv (W:=fun w => S.W w z) f S.h
    (S.measurable _ hr' _ hz).aestronglyMeasurable (S.broad _ hr' _ hz)
    (S.slide _ hr _ hz) (S.analytic_read μ f hr hz)

omit [μ.IsAddRightInvariant] in
theorem fast (hγ : 0 ≤ γ) (f : SchwartzMap E ℂ) {r : ℝ} (hr : 0 < r) :
    Fast γ (S.read μ f r) := by
  have hr' : (r:ℂ) ∈ half := hr
  apply fast_integral (F:=fun z x => S.W r z x * f x) hγ _
    (fun z hz => (S.integrate μ hr' hz f).aestronglyMeasurable) _
    (f.integrable.norm.const_mul (S.K * (min 1 (r:ℂ).re)⁻¹ ^ S.m))
  · intro x
    have e : (fun z => S.W r z x * f x) = f x • fun z => S.W r z x :=
      funext fun _ => mul_comm _ _
    rw [e]
    exact (S.rate r hr x).smul _
  · intro x z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (S.broad _ hr' z hz x) (norm_nonneg _)


omit [μ.IsAddRightInvariant] in
theorem growth (f : SchwartzMap E ℂ) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {z : ℂ} (hz : z ∈ closed) :
    r^S.m * ‖S.read μ f r z‖ ≤ S.K * ∫ x, ‖f x‖ ∂μ := by
  have hr' : (r:ℂ) ∈ half := hr.1
  have h (x) : ‖S.W r z x * f x‖ ≤ S.K * r⁻¹ ^ S.m * ‖f x‖ := by
    have b := S.broad _ hr' z hz x
    rw [ofReal_re,min_eq_right hr.2] at b
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have s := norm_integral_le_of_norm_le
    (f.integrable.norm.const_mul (μ:=μ) (S.K * r⁻¹^S.m)) (Eventually.of_forall h)
  rw [integral_const_mul] at s
  apply (mul_le_mul_of_nonneg_left s (pow_nonneg hr.1.le S.m)).trans_eq
  rw [inv_pow]
  have p := hr.1
  field_simp

/-- Sufficient data at the boundary. All joint tests have a
distributional limit. Only the test of interest needs its value
identified as a real-time spectral reading. -/
theorem exclusion (hγ : 0 ≤ γ) (f : SchwartzMap E ℂ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (he : ∀ᵐ u ∂ρ, 0 ≤ u)
    (boundary : ∀ x : ℝ, ∀ g : SchwartzMap E ℂ, ∃ v : ℂ,
      Tendsto (fun r : ℝ => S.read μ g r (x*I)) (𝓝[>] 0) (𝓝 v))
    (tensor : ∀ x : ℝ,
      Tendsto (fun r : ℝ => S.read μ f r (x*I)) (𝓝[>] 0) (𝓝 (transform ρ (x*I)))) :
    ρ (Iio γ) = 0 := by
  let tests := fun k : ℕ => (normal S.h)^[k] f
  let F : Jets := fun k r z => S.read μ (tests k) r z
  have d (k) (r) (hr : 0 < r) (z) (hz : z ∈ closed) :
      HasDerivAt (fun s => F k s z) (F (k+1) r z) r := by
    have q : tests (k+1) = normal S.h (tests k) := Function.iterate_succ_apply' ..
    unfold F
    rw [q]
    exact S.derivative μ _ hr hz
  apply transform_excludes he
  refine boundary_fast hγ d (m:=S.m) (C:=S.K * ∫ x, ‖tests (S.m+1) x‖ ∂μ)
    (fun _ hr _ hz => S.growth μ _ hr hz) (fun _ _ hr => S.fast μ hγ _ hr)
    (transform_bounded ρ) (fun x => ?_)
  choose a ha using boundary x
  exact ⟨fun k => a (tests k),tendsto_nhds_unique (ha f) (tensor x),fun k => ha _⟩

end Slices

end YMMassGap.Shift.Wave
