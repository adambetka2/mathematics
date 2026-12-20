module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Temporal and spatial competition in the momentum density curl

* `finite_reading` is the real Gram calculation on a pin pair.
  `competition` removes spatial momentum using the mass shell law.
* `log_budget` is a cumulative bound with a bounded error at either end.
  `curl_recurs` proves a strict inequality at arbitrarily late separations
  from the radial law, variance, smearing estimates and scaled tail.
* `integrated_tail` and `dominated_recursion` allow a mass-zero atom.
  `box_recurs` keeps the late placement outside the box limit.
* `finite_band` controls the band picked by the measured moment.
  `close_cost` and `ward_limit` use a quantitative spatial charge estimate
  as a hypothesis. The fourth moment input remains on paper.

The Wilson realization of these inputs and the transverse charge argument
are on paper in `ym/notes/wightman/gtg-curl-competition.md`. The lower
estimate 16/t² decays. No uniform positive lower bound is proved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace YMMassGap.QuantumRigidity.GTGCurl

/-! ## The finite and continuum readings -/

section
open Real MeasureTheory
open scoped InnerProductSpace

section Gram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At fixed spatial origin the spatial self norms coincide. The temporal
self norm is allowed to change under an outward shift. -/
theorem finite_reading (x y : E) (z : Fin 3 → E)
    (hz : ∀ i, ‖z i‖ = ‖x‖) :
    ‖x-y‖^2 - ∑ i, ‖x-z i‖^2 =
    ‖x‖^2 - 2*⟪x,y⟫_ℝ + ‖y‖^2 - 2*∑ i, (‖x‖^2-⟪x,z i⟫_ℝ) := by
  have he (i : Fin 3) : ‖x-z i‖^2 = 2*(‖x‖^2-⟪x,z i⟫_ℝ) := by
    rw [norm_sub_sq_real,hz]
    ring
  simp_rw [he,← Finset.mul_sum,norm_sub_sq_real]

end Gram

/-- On each shell, subtraction removes exactly the spatial momentum. -/
theorem competition {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E r m : X → ℝ) (h : ∀ x, (E x)^2 = (r x)^2+(m x)^2)
    (he : Integrable (fun x => (E x)^2) μ) (hr : Integrable (fun x => (r x)^2) μ) :
    (∫ x, (E x)^2 ∂μ) - (∫ x, (r x)^2 ∂μ) = ∫ x, (m x)^2 ∂μ := by
  rw [← integral_sub he hr]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [h,add_sub_cancel_left])

/-- The selected spectral lower edge bounds a positive quadratic moment. -/
theorem lower_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : ℝ} (m : X → ℝ) (hg : 0 ≤ g) (h : ∀ x, g ≤ m x)
    (hi : Integrable (fun x => (m x)^2) μ) :
    g^2 ≤ ∫ x, (m x)^2 ∂μ := by
  simpa using integral_mono (integrable_const (g^2)) hi
    (fun x => pow_le_pow_left₀ hg (h x) 2)

theorem filtered_ratio {p j P J δ : ℝ} (hp : 0 < p) (hP : 0 < P) (hJ : 0 ≤ j)
    (hu : p ≤ P) (hl : (1-δ)*J ≤ j) :
    (1-δ)*(J/P) ≤ j/p := by
  rw [← mul_div_assoc]
  exact le_trans (div_le_div_of_nonneg_right hl hP.le)
    (div_le_div_of_nonneg_left hJ hp hu)

theorem slope_id {t p l u j : ℝ} (hp : 0 < p)
    (hs : t^2*j = t^2*u - 7*t*l) :
    let h := t*l/p
    let d := h + h^2 - t^2*u/p
    t^2*(j/p) = h^2 - 6*h - d ∧ (l^2 ≤ p*u → d ≤ h) := by
  intro h d
  constructor
  · dsimp [d,h]
    field_simp
    linarith only [congrArg (fun z : ℝ => z*p) hs]
  · intro hm
    dsimp [d,h]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

/-- Time is parameterized by x = log t. -/
theorem log_derivatives {P L : ℝ → ℝ} {x u : ℝ}
    (hp : 0 < P x) (hP : HasDerivAt P (-(exp x)*L x) x)
    (hL : HasDerivAt L (-(exp x)*u) x) :
    let h := exp x*L x/P x
    HasDerivAt (fun y => -(8*y)-log (P y)) (h-8) x ∧
    HasDerivAt (fun y => exp y * L y / P y)
      (h + h^2 - (exp x)^2*u/P x) x := by
  intro h
  constructor
  · convert (((hasDerivAt_id' x).const_mul 8).neg.sub (hP.log hp.ne')) using 1
    dsimp [h]
    ring
  · convert (((hasDerivAt_exp x).mul hL).div hP hp.ne') using 1
    dsimp [h]
    field_simp
    ring

end

/-! ## A bounded endpoint correction -/

section
open Real Set

/-- Bounded substitute for the logarithmic slope in an endpoint term. -/
def cap (h : ℝ) := 5 * (π/2 + arctan ((h-8)/5))
def speed (h : ℝ) := 25 / (25 + (h-8)^2)

theorem cap_bounds (h : ℝ) : 0 ≤ cap h ∧ cap h ≤ 5*π := by
  unfold cap
  constructor <;> linarith only [neg_pi_div_two_lt_arctan ((h-8)/5), arctan_lt_pi_div_two ((h-8)/5)]

theorem cap_deriv (h : ℝ) : HasDerivAt cap (speed h) h := by
  have hh := (((((hasDerivAt_id' h).sub_const 8).div_const 5).arctan).const_add (π/2)).const_mul 5
  unfold cap speed
  convert hh using 1
  field_simp
  ring

/-- The nonpositive derivative of the tilted mean implies h' ≤ h.
This lets the bounded cap absorb h' with room for a smearing error. -/
theorem cap_cost {h d : ℝ} (hd : d ≤ h) :
    (1-speed h)*d ≤ (h-8)^2 / 2 := by
  have hp : 2*d ≤ 25 + (h-8)^2 := by nlinarith only [hd,sq_nonneg (h-9)]
  have he : 1-speed h = (h-8)^2 / (25+(h-8)^2) := by
    unfold speed
    field_simp
    ring
  rw [he]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (h-8))]

theorem local_gain {q δ h d : ℝ} (hd : d ≤ h) (hd₀ : 0 ≤ δ) (hd₁ : δ ≤ 1/2)
    (hq : (1-δ)*(h^2-6*h-d) ≤ q) :
    16 + 10*(h-8) - (δ*cap h + (1-δ)*speed h*d) - 16*δ - 100*δ^2 ≤ q := by
  have hh := mul_le_mul_of_nonneg_left (cap_cost hd) (by linarith : 0 ≤ 1-δ)
  have hu := mul_nonneg hd₀ (cap_bounds h).1
  have hv := mul_nonneg (by linarith : 0 ≤ 1/2-δ) (sq_nonneg (h-8))
  linarith only [hh,hu,hv,hq,sq_nonneg ((h-8)/2-10*δ)]

end

/-! ## Integrated gain and recurrence -/

section
open Real Set Filter

section Budget
variable {a : ℝ} {S q l h d δ : ℝ → ℝ}

def primitive (S l h δ : ℝ → ℝ) (x : ℝ) :=
  S x - 16*x - 10*l x + (1-δ x)*cap (h x) - 16*δ x - 50*(δ x)^2
def rate (q h d δ : ℝ → ℝ) (x : ℝ) :=
  q x - 16 - 10*(h x-8) + (δ x * cap (h x) + (1-δ x)*speed (h x)*d x)
  + 16*δ x + 100*(δ x)^2

/-- All functions use log time. S is a primitive of t² times the measured
squared mass. The other derivative assumptions are those of the unsmeared
stress reading and the relative error from fixed spatial smearing. -/
structure Estimates (a : ℝ) (S q l h d δ : ℝ → ℝ) : Prop where
  measured : ∀ x ≥ a, HasDerivAt S (q x) x
  imbalance : ∀ x ≥ a, HasDerivAt l (h x-8) x
  slope : ∀ x ≥ a, HasDerivAt h (d x) x
  variance : ∀ x ≥ a, d x ≤ h x
  error : ∀ x ≥ a, HasDerivAt δ (-δ x) x
  small : ∀ x ≥ a, 0 ≤ δ x ∧ δ x ≤ 1/2
  comparison : ∀ x ≥ a, (1-δ x)*((h x)^2-6*h x-d x) ≤ q x

lemma primitive_deriv (b : Estimates a S q l h d δ) {x : ℝ} (hx : a ≤ x) :
    HasDerivAt (primitive S l h δ) (rate q h d δ x) x := by
  have hc := (cap_deriv (h x)).comp x (b.slope x hx)
  have he := b.error x hx
  have hu := (((((b.measured x hx).sub ((hasDerivAt_id' x).const_mul 16)).sub
    ((b.imbalance x hx).const_mul 10)).add ((he.const_sub 1).mul hc)).sub
    (he.const_mul 16)).sub ((he.pow 2).const_mul 50)
  unfold primitive rate
  convert hu using 1
  · ext y
    simp
  · simp
    ring

theorem primitive_mono (b : Estimates a S q l h d δ) :
    MonotoneOn (primitive S l h δ) (Ici a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun x hx => (primitive_deriv b hx).continuousAt.continuousWithinAt)
    (f':=rate q h d δ)
    (fun x hx => (primitive_deriv b (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => ?_)
  have ha : a ≤ x := interior_subset hx
  unfold rate
  linarith only [local_gain (b.variance x ha) (b.small x ha).1 (b.small x ha).2
    (b.comparison x ha)]

lemma endpoint {δ h : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1/2) :
    -(41/2) ≤ (1-δ)*cap h - 16*δ - 50*δ^2 ∧
    (1-δ)*cap h - 16*δ - 50*δ^2 ≤ 5*π := by
  have hp := cap_bounds h
  constructor
  · linarith only [he, mul_nonneg (by linarith : 0 ≤ 1-δ) hp.1,
      mul_nonneg (by linarith : 0 ≤ 1/2-δ) (by linarith : 0 ≤ 1/2+δ)]
  · linarith only [hp.2,hd,mul_nonneg hd hp.1,sq_nonneg δ]

theorem log_budget (b : Estimates a S q l h d δ) {x y : ℝ} (hx : a ≤ x) (hy : x ≤ y) :
    16*(y-x) + 10*(l y-l x) - 5*π - 41/2 ≤ S y-S x := by
  have hm := primitive_mono b hx (hx.trans hy) hy
  unfold primitive at hm
  obtain ⟨hl,hu⟩ := b.small y (hx.trans hy)
  obtain ⟨hl',hu'⟩ := b.small x hx
  linarith only [hm, (endpoint (h:=h x) hl' hu').1,(endpoint (h:=h y) hl hu).2]

theorem recurring_sixteen (b : Estimates a S q l h d δ) (hl : Tendsto l atTop atTop)
    (x : ℝ) : ∃ y > x, 16 < q y := by
  let z := max a (x+1)
  have hz : a ≤ z := le_max_left _ _
  have hx : x < z := lt_of_lt_of_le (lt_add_one x) (le_max_right _ _)
  by_contra! hq
  have hs (r : ℝ) (hr : z ≤ r) :
      HasDerivAt (fun t => S t-16*t) (q r - 16) r := by
    convert (b.measured r (hz.trans hr)).sub ((hasDerivAt_id' r).const_mul 16) using 1
    simp
  have hm : AntitoneOn (fun t => S t-16*t) (Ici z) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici z)
      (fun r hr => (hs r hr).continuousAt.continuousWithinAt)
      (f':=fun r => q r - 16)
      (fun r hr => (hs r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => sub_nonpos.mpr (hq r (hx.trans_le (interior_subset hr))))
  obtain ⟨y,hy,hu⟩ := ((eventually_ge_atTop z).and
    (hl.eventually (eventually_gt_atTop (l z + π + 3)))).exists
  have hh := hm (mem_Ici.mpr (le_refl z)) (mem_Ici.mpr hy) hy
  linarith only [log_budget b hz hy,hu,hh,pi_pos]
end Budget

end

/-! ## The logarithmic slope of a spin-two reading -/

section
open Real Set Filter
open scoped Topology

def slope (P L : ℝ → ℝ) (x : ℝ) := exp x * L x / P x
def growth (P L U : ℝ → ℝ) (x : ℝ) :=
  slope P L x + (slope P L x)^2 - (exp x)^2 * U x / P x
def cost (P : ℝ → ℝ) (x : ℝ) := -(8*x) - log (P x)
def scaled (p j : ℝ → ℝ) (x : ℝ) := (exp x)^2 * (j x / p x)

/-- P and J are the unsmeared spin-two shell reading and its invariant
second moment. Lower-case p and j use the fixed spatial test instead.
All are evaluated at physical time exp(x). -/
structure Axis (a c : ℝ) (P L U J p j S : ℝ → ℝ) : Prop where
  positive : ∀ x ≥ a, 0 < P x
  deriv : ∀ x ≥ a, HasDerivAt P (-(exp x) * L x) x
  second : ∀ x ≥ a, HasDerivAt L (-(exp x) * U x) x
  cauchy : ∀ x ≥ a, (L x)^2 ≤ P x * U x
  radial : ∀ x ≥ a, (exp x)^2 * J x = (exp x)^2 * U x - 7 * exp x * L x
  loss : ∀ x ≥ a, 0 ≤ c * exp (-x) ∧ c * exp (-x) ≤ 1/2
  smearing : ∀ x ≥ a, 0 < p x ∧ p x ≤ P x ∧ 0 ≤ j x ∧
    (1-c*exp (-x)) * J x ≤ j x
  measured : ∀ x ≥ a, HasDerivAt S (scaled p j x) x

variable {a c : ℝ} {P L U J p j S : ℝ → ℝ}

theorem axis_estimates (b : Axis a c P L U J p j S) :
    Estimates a S (scaled p j) (cost P) (slope P L) (growth P L U)
      (fun x => c * exp (-x)) := by
  refine ⟨b.measured,?_,?_,?_,?_,b.loss,?_⟩
  · intro x hx
    exact (log_derivatives (b.positive x hx) (b.deriv x hx) (b.second x hx)).1
  · intro x hx
    exact (log_derivatives (b.positive x hx) (b.deriv x hx) (b.second x hx)).2
  · intro x hx
    exact (slope_id (b.positive x hx) (b.radial x hx)).2 (b.cauchy x hx)
  · intro x _
    simpa using (((hasDerivAt_id' x).neg.exp).const_mul c)
  · intro x hx
    obtain ⟨hp,hu,hj,hl⟩ := b.smearing x hx
    have hh := filtered_ratio hp (b.positive x hx) hj hu hl
    have hz : (exp x)^2 * (J x/P x) =
        (slope P L x)^2 - 6*slope P L x - growth P L U x :=
      (slope_id (b.positive x hx) (b.radial x hx)).1
    dsimp only [scaled]
    rw [← hz, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem cost_diverges (b : Axis a c P L U J p j S)
    (tail : Tendsto (fun x => exp (8*x) * P x) atTop (𝓝 0)) :
    Tendsto (cost P) atTop atTop := by
  have hp : Tendsto (fun x => exp (8*x) * P x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tail,?_⟩
    filter_upwards [eventually_ge_atTop a] with x hx
    exact mul_pos (exp_pos _) (b.positive x hx)
  refine (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hp)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  simp only [Function.comp_apply,cost,log_mul (exp_pos _).ne' (b.positive x hx).ne',log_exp]
  ring

/-- At arbitrarily late separations the measured excess times the
square of the separation exceeds 16. The right side in physical units
is therefore still allowed to tend to zero. -/
theorem curl_recurs (b : Axis a c P L U J p j S)
    (tail : Tendsto (fun x => exp (8*x) * P x) atTop (𝓝 0)) (x : ℝ) :
    ∃ y > x, 16 / (exp y)^2 < j y / p y := by
  obtain ⟨y,hy,hu⟩ := recurring_sixteen (axis_estimates b) (cost_diverges b tail) x
  exact ⟨y,hy,(div_lt_iff₀' (by positivity : 0 < (exp y)^2)).mpr hu⟩

end

/-! ## A finite reference measure -/

section
open Real MeasureTheory Filter Set
open scoped Topology

def tailWeight (y : ℝ) := y^2 * exp (-y)

theorem tail_bound {y : ℝ} (h : 0 ≤ y) : tailWeight y ≤ 4 := by
  have he : y ≤ 2*exp (y/2) := by linarith only [add_one_le_exp (y/2)]
  have hs := pow_le_pow_left₀ h he 2
  rw [mul_pow,sq (exp (y/2)),← exp_add,add_halves] at hs
  rw [tailWeight,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos y)]
  norm_num at hs
  exact hs

theorem single_tail {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun x => tailWeight (exp x * y)) atTop (𝓝 0) := by
  rcases hy.eq_or_lt with h|h
  · simp [← h,tailWeight]
  exact (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_exp_atTop.atTop_mul_const h)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {m : X → ℝ} {a c : ℝ} {P L U J p j S : ℝ → ℝ}

/-- The finite reference law can include an exponential damping in mass.
A possible mass-zero atom gives zero contribution. -/
theorem integrated_tail (hme : Measurable m) (hm : ∀ i, 0 ≤ m i) :
    Tendsto (fun x => ∫ i, tailWeight (exp x * m i) ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=atTop)
    (F:=fun (x : ℝ) i => tailWeight (exp x * m i)) (f:=fun i => (0:ℝ))
    (fun _ => (4:ℝ))
    (Filter.Eventually.of_forall (fun x => by unfold tailWeight; fun_prop))
    (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun i => by
      have hy := mul_nonneg (exp_pos x).le (hm i)
      rw [Real.norm_of_nonneg (show 0 ≤ tailWeight (exp x * m i) from
        mul_nonneg (sq_nonneg _) (exp_pos _).le)]
      exact tail_bound hy)
    (integrable_const _) (Filter.Eventually.of_forall (fun i => single_tail (hm i)))
  simpa using ht

theorem dominated_recursion (b : Axis a c P L U J p j S)
    (hme : Measurable m) (hm : ∀ i, 0 ≤ m i) {C : ℝ}
    (dom : ∀ᶠ x in atTop, exp (8*x) * P x ≤ C * ∫ i, tailWeight (exp x * m i) ∂μ)
    (x : ℝ) : ∃ y > x, 16 / (exp y)^2 < j y / p y := by
  have he : Tendsto (fun x => C * ∫ i, tailWeight (exp x * m i) ∂μ) atTop (𝓝 0) := by
    simpa using (integrated_tail (μ:=μ) hme hm).const_mul C
  apply curl_recurs b _ x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he _ dom
  filter_upwards [eventually_ge_atTop a] with t ht
  exact mul_nonneg (exp_pos _).le (b.positive _ ht).le

end

/-! ## Connection with the order of the box limits -/

section
open Real MeasureTheory Filter Set
open scoped Topology

theorem transverse (p q : ℝ) : p*(-q) + q*p = 0 := by ring

/-- Average over the three choices of polarization. The factor 3/4
comes from the ratio of two entries of the traceless tensor projector. -/
theorem angular (p q r : ℝ) :
    3/4 * (p^2+q^2+r^2) * ((p^2+q^2)+(q^2+r^2)+(r^2+p^2)) / 3 =
      (p^2+q^2+r^2)^2 / 2 := by ring

/-- The measured mass lies between the lower edge and the energy second
moment even when the lower edge is not attained. -/
theorem shell_interval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : ℝ} (m E : X → ℝ)
    (hg : 0 ≤ g) (h : ∀ i, g ≤ m i ∧ m i ≤ E i)
    (hi : Integrable (fun x => (m x)^2) μ) (he : Integrable (fun x => (E x)^2) μ) :
    g^2 ≤ (∫ x, (m x)^2 ∂μ) ∧ (∫ x, (m x)^2 ∂μ) ≤ ∫ x, (E x)^2 ∂μ :=
  ⟨lower_moment m hg (fun i => (h i).1) hi,
    integral_mono hi he (fun i => pow_le_pow_left₀ (hg.trans (h i).1) (h i).2 2)⟩

theorem edge_limit {I : Type*} {f : Filter I} {M E : I → ℝ} {g : ℝ}
    (hs : ∀ᶠ i in f, g^2 ≤ M i ∧ M i ≤ E i)
    (he : Tendsto E f (𝓝 (g^2))) : Tendsto M f (𝓝 (g^2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (hs.mono (fun _ h => h.1)) (hs.mono (fun _ h => h.2))

/-- Late placements must be chosen first. A strict comparison at the
limiting placement persists on the whole inner filter. -/
theorem box_recurs {I : Type*} {f : Filter I}
    {a c : ℝ} {P L U J p j S : ℝ → ℝ} {M : ℝ → I → ℝ}
    (b : Axis a c P L U J p j S)
    (tail : Tendsto (fun x => exp (8*x) * P x) atTop (𝓝 0))
    (lim : ∀ y > a, Tendsto (M (exp y)) f (𝓝 (j y / p y))) (T : ℝ) :
    ∃ t > T, ∀ᶠ i in f, 16 / t^2 < M t i := by
  obtain ⟨x,hx⟩ := (tendsto_exp_atTop.eventually (eventually_gt_atTop T)).exists
  obtain ⟨y,hy,hu⟩ := curl_recurs b tail (max a x)
  obtain ⟨ha,hxy⟩ := max_lt_iff.mp hy
  exact ⟨exp y,hx.trans (exp_lt_exp.mpr hxy),(lim y ha).eventually (lt_mem_nhds hu)⟩

end

/-! ## A frequency cutoff chosen from the measurement -/

section
open Real MeasureTheory Filter Set
open scoped Topology

/-- On the frequency band defined by the measured quotient, the small
fourth moment controls the mass even in the weak part of the window. -/
theorem inside_band {u k q C : ℝ} (hu : 0 ≤ u) (hq : 0 < q)
    (hk : 0 ≤ k) (hc : 0 ≤ C)
    (h : 2 * exp 1 * exp (-u) ≤ C * k * (1+u)) :
    q * (if u ≤ 1 - log q then u^2 else 0) ≤
      C * (q * (u^2*k) + u^4*k) := by
  by_cases hb : u ≤ 1 - log q
  · rw [ite_eq_left hb]
    have hi : q ≤ C*k*(q+u^2) := by
      by_cases hl : u ≤ 1
      · have ha : 1 ≤ exp 1 * exp (-u) := by
          rw [← exp_add]
          exact one_le_exp_iff.mpr (by linarith)
        have hck : 1 ≤ C*k := by nlinarith [mul_nonneg hc hk]
        nlinarith [mul_nonneg (mul_nonneg hc hk) (sq_nonneg u)]
      · have ha : q ≤ exp 1 * exp (-u) := by
          rw [← exp_add]
          exact (log_le_iff_le_exp hq).mp (by linarith)
        have hd : 1 + u ≤ 2*(q+u^2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hc hk)]
    nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg u)]
  · rw [ite_eq_right hb,mul_zero]
    positivity

/-- This is the low mass variance estimate before integration. -/
theorem pin_small {u k q D : ℝ} (hu : 0 ≤ u)
    (hs : q ≤ 1/32) (hk : 0 ≤ k) (hd : k ≤ D) :
    2*q*(u^2*k) ≤ u^4*k + q^2 * D * (if u ≤ 1/4 then (1:ℝ) else 0) := by
  by_cases hb : u ≤ 1/4
  · rw [ite_eq_left hb]
    nlinarith only [mul_nonneg (sq_nonneg (u^2-q)) hk,
      mul_le_mul_of_nonneg_left hd (sq_nonneg q)]
  · rw [ite_eq_right hb]
    have h : 0 ≤ u^2-2*q := by nlinarith
    nlinarith only [mul_nonneg (mul_nonneg h (sq_nonneg u)) hk]

/-- At time support radius 3t/2 and cutoff (1-log q)/t the squared
attenuation of the Chebyshev limit is at most four times q cubed. -/
theorem shifted_attenuation {q : ℝ} (hq : 0 < q) :
    1 / cosh (3/2*(1-log q)) ^ 2 ≤ 4*q^3 := by
  set z := 3/2*(1-log q)
  have he : exp z ≤ 2*cosh z := by
    rw [cosh_eq]
    linarith [exp_pos (-z)]
  have he' : exp (-(3*log q)) ≤ 4*(cosh z)^2 := by
    have hu : -(3*log q) ≤ z+z := by dsimp [z]; linarith
    have ht := exp_le_exp.mpr hu
    rw [exp_add] at ht
    nlinarith [exp_pos z]
  have hv : exp (3*log q) = q^3 := by
    simpa [exp_log hq] using exp_natCast_mul 3 (log q)
  rw [exp_neg,hv,← one_div] at he'
  rw [div_le_iff₀ (by positivity)]
  have hh := (div_le_iff₀ (by positivity : 0 < q^3)).mp he'
  linarith



/-- The measured second moment sets its own frequency cutoff.
After rescaling, S is t⁸P, U is the low spin-two mass, and r is the
transverse charge mass times t² up to the cutoff. -/
theorem finite_band {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u k : X → ℝ) {S U r q C D : ℝ} (hq : 0 < q) (hs : q ≤ 1/32) (hc : 0 ≤ C)
    (hu : ∀ x, 0 ≤ u x) (hk : ∀ x, 0 ≤ k x)
    (hup : ∀ x, k x ≤ D)
    (hlo : ∀ x, 2 * exp 1 * exp (-u x) ≤ C * k x * (1+u x))
    (iS : Integrable (fun x => u x ^ 2 * k x) μ)
    (iJ : Integrable (fun x => u x ^ 4 * k x) μ)
    (ir : Integrable (fun x => if u x ≤ 1 - log q then u x ^ 2 else 0) μ)
    (iU : Integrable (fun x => if u x ≤ 1/4 then (1:ℝ) else 0) μ)
    (eS : (∫ x, u x ^ 2 * k x ∂μ) = S)
    (eJ : (∫ x, u x ^ 4 * k x ∂μ) = q*S)
    (er : (∫ x, if u x ≤ 1 - log q then u x ^ 2 else 0 ∂μ) = r)
    (eU : (∫ x, if u x ≤ 1/4 then (1:ℝ) else 0 ∂μ) = U) :
    r ≤ 2*C*S ∧ S ≤ D*q*U := by
  constructor
  · have hh := integral_mono (ir.const_mul q) (((iS.const_mul q).add iJ).const_mul C)
      (fun x => inside_band (hu x) hq (hk x) hc (hlo x))
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul, er, integral_const_mul, integral_add (iS.const_mul q) iJ,
      integral_const_mul, eJ, eS] at hh
    apply le_of_mul_le_mul_left _ hq
    linarith
  · have hh := integral_mono (iS.const_mul (2*q)) (iJ.add (iU.const_mul (q^2*D)))
      (fun x => pin_small (hu x) hs (hk x) (hup x))
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul, integral_add iJ (iU.const_mul (q^2*D)),
      integral_const_mul, eJ, eS, eU] at hh
    apply le_of_mul_le_mul_left _ hq
    linarith



/-- The spatial Ward estimate at separation 4t, after integrating
the radial band, controls the *full* stress reading W by one curl
reading S. Only the numerical use of the Ward estimate is formalized. -/
theorem insert_cost {W t q r S C A : ℝ} (ha : 0 ≤ A)
    (hw : W^2 ≤ A*t^2*(r + t^2*q^3)) (hb : r ≤ 2*C*S) :
    W^2 ≤ A*t^2*(2*C*S + t^2*q^3) :=
  hw.trans (mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity))

/-- The full reading W contains the low spin-two mass. Closing the
quadratic inequality costs only a constant at every sufficiently late t.
K can absorb the bounds for the wave packet and the radial integrals. -/
theorem close_cost {W t q S K : ℝ} (hq : 0 < q) (hl : q ≤ 1) (hk : 0 ≤ K)
    (hw : W^2 ≤ K*t^2*(S+t^2*q^3)) (hs : S ≤ K*q*W) :
    W ≤ (K^2+K+1)*t^2*q ∧ S ≤ K*(K^2+K+1)*t^2*q^2 := by
  have ha : W^2 ≤ K^2*(t^2*q)*W + K*(t^2*q)^2 := by
    have hc := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K*t^2)
    have he := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K*t^4*q^2)
    linarith
  have hb : W ≤ (K^2+K+1)*t^2*q := by
    by_contra! h
    have ht : 0 ≤ t^2*q := by positivity
    have hu : t^2*q < W := by
      nlinarith only [h, mul_nonneg (show 0 ≤ K^2+K by positivity) ht]
    have hz := mul_lt_mul_of_pos_right h (lt_of_le_of_lt ht hu)
    have hh := mul_le_mul_of_nonneg_left hu.le (by positivity : 0 ≤ K*(t^2*q))
    nlinarith only [hz,hh,ha,mul_nonneg ht (le_trans ht hu.le)]
  have hqv := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ K*q)
  exact ⟨hb, hs.trans (by linarith only [hqv])⟩

theorem cost_tail {W t q S U K : ℝ} (ht : 0 < t) (hq : 0 < q) (hk : 0 ≤ K)
    (hw : W^2 ≤ K*t^2*(S+t^2*q^3)) (hs : S ≤ K*q*U) :
    let V := W^2/(t^2*q)
    V ≤ 2*K^2*U ∨ V^3 ≤ 2*K*W^4/t^2 := by
  intro V
  have hv : V ≤ K^2*U + K*t^2*q^2 := by
    apply (div_le_iff₀ (by positivity : 0 < t^2*q)).mpr
    linarith only [hw,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K*t^2)]
  by_cases hu : V ≤ 2*K^2*U
  · exact Or.inl hu
  right
  have hh : V ≤ 2*K*t^2*q^2 := by linarith
  calc V^3 = V * V^2 := by ring
       _ ≤ 2*K*t^2*q^2*V^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
       _ = 2*K*W^4/t^2 := by dsimp [V]; field_simp

end

/-! ## A late-time estimate for the full reading -/

section
open Real MeasureTheory Filter Set
open scoped Topology

/-- U counts just the positive masses below 1/(4t), so it tends to
zero even if the full stress reading W retains a null pole. -/
theorem ward_limit {W S U q : ℝ → ℝ} {K B : ℝ} (hk : 0 ≤ K)
    (hu : Tendsto U atTop (𝓝 0))
    (h : ∀ᶠ t : ℝ in atTop, 0 < q t ∧ (W t)^2 ≤ B ∧
      (q t ≤ 1/32 →
        (W t)^2 ≤ K*t^2*(S t+t^2*(q t)^3) ∧ S t ≤ K*q t*U t)) :
    Tendsto (fun t => (W t)^2/(t^2*q t)) atTop (𝓝 0) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hl : Tendsto (fun t : ℝ => 32*B/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht2
  have hr : Tendsto (fun t : ℝ => 2*K*B^2/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht2
  have he : Tendsto (fun t => 2*K^2*U t) atTop (𝓝 0) := by
    simpa using hu.const_mul (2*K^2)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t h0 ht
    have := h0.1
    exact ha.trans_le (by positivity)
  intro b hb
  filter_upwards [h,eventually_gt_atTop (0:ℝ),hl.eventually (gt_mem_nhds hb),
    he.eventually (gt_mem_nhds hb),hr.eventually (gt_mem_nhds (pow_pos hb 3))]
      with t h0 ht h1 h2 h3
  obtain ⟨hq,hw,hi⟩ := h0
  by_cases hs : q t ≤ 1/32
  · obtain ⟨ha,hb'⟩ := hi hs
    rcases cost_tail ht hq hk ha hb' with hV | hV
    · exact lt_of_le_of_lt hV h2
    have hh : (W t)^4 ≤ B^2 := by
      convert pow_le_pow_left₀ (sq_nonneg _) hw 2 using 1
      ring
    have hv := hV.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*K by positivity)) (sq_nonneg t))
    by_contra! hle
    exact (not_le_of_gt (hv.trans_lt h3)) (pow_le_pow_left₀ hb.le hle 3)
  · apply lt_of_le_of_lt _ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 0 ≤ B := (sq_nonneg _).trans hw
    have hf : (W t)^2 ≤ 32*B*q t := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg t)]

end

end YMMassGap.QuantumRigidity.GTGCurl
