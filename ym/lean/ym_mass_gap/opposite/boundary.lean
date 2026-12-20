module

public import ym_mass_gap.opposite.pair

/-! A microscopic estimate from the unmodified action. Spatial boundary
energies cancel against the normalization of each row. Only the vertical
plaquettes enter. No volume or coupling uniformity is asserted. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
section Rows
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [SecondCountableTopology X] [μ.IsOpenPosMeasure]
    {K : X → X → ℝ} {x x' : X} {d : ℝ}

omit [SecondCountableTopology X] in
theorem extend_row (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hk : ∀ a b, 0 < K a b)
    (h : ∀ z, K x z ≤ d * K x' z) (n : ℕ) (y : X) :
    iter μ K n x y ≤ d * iter μ K n x' y := by
  cases n with
  | zero => exact h y
  | succ n =>
    simp only [iter]
    rw [← integral_const_mul]
    have c : Continuous (fun z => iter μ K n z y) :=
      (iter_cont hc n).comp (continuous_id.prodMk continuous_const)
    apply integral_mono (ci ((row_cont hc x).mul c)) (ci (((row_cont hc x').mul c).const_mul d))
    intro z
    change K x z * iter μ K n z y ≤ d * (K x' z * iter μ K n z y)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h z) (iter_pos hc hk n z y).le

omit [SecondCountableTopology X] [μ.IsOpenPosMeasure] in
theorem root_le (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hk : ∀ a b, 0 < K a b)
    (hd : 0 ≤ d) (h : ∀ z, K x z ≤ d * K x' z) :
    root μ K x ≤ d * root μ K x' := by
  have b : dot μ (K x) (K x) ≤ d^2 * dot μ (K x') (K x') := by
    unfold dot
    rw [← integral_const_mul]
    have c := row_cont hc x
    have c' := row_cont hc x'
    apply integral_mono (ci (c.mul c)) (ci ((c'.mul c').const_mul _))
    intro z
    change K x z * K x z ≤ d^2 * (K x' z * K x' z)
    rw [← sq,← sq,← mul_pow]
    exact pow_le_pow_left₀ (hk x z).le (h z) 2
  unfold root
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg d)]
  exact Real.sqrt_le_sqrt b

omit [SecondCountableTopology X] in
theorem root_pos (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hk : ∀ a b, 0 < K a b) (x : X) :
    0 < root μ K x := by
  apply Real.sqrt_pos.mpr
  exact cp_pos (a := x) ((row_cont hc x).mul (row_cont hc x))
    (fun z => mul_self_nonneg _) (mul_pos (hk _ _) (hk _ _))

/-- The ratio of the two square root densities. -/
def ratio (μ : Measure X) (K : X → X → ℝ) (x y : X) :=
  K x y * √(hs μ K) / (root μ K x * root μ K y)

omit [SecondCountableTopology X] in
theorem ratio_mul (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hk : ∀ a b, 0 < K a b) (hp : 0 < hs μ K) (x y : X) :
    ratio μ K x y * independent μ K (x,y) = joint μ K (x,y) := by
  have rx := root_pos μ hc hk x
  have ry := root_pos μ hc hk y
  unfold ratio independent joint
  dsimp only
  field_simp
  rw [Real.sq_sqrt hp.le]

omit [SecondCountableTopology X] in
theorem ratio_left (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hk : ∀ a b, 0 < K a b)
    {u v : ℝ} (h : ∀ z, K x z ≤ exp u * K x' z) (h' : ∀ z, K x' z ≤ exp v * K x z)
    (y : X) :
    ratio μ K x y ≤ exp (u+v) * ratio μ K x' y := by
  have rx := root_pos μ hc hk x
  have rx' := root_pos μ hc hk x'
  have ry := root_pos μ hc hk y
  have a := mul_le_mul (h y) (root_le μ hc hk (exp_pos v).le h') rx'.le
    (mul_pos (exp_pos _) (hk _ _)).le
  unfold ratio
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),exp_add]
  linarith only [mul_le_mul_of_nonneg_right a
    (mul_nonneg (Real.sqrt_nonneg (hs μ K)) ry.le)]

end Rows

variable {G V : Type} [Group G] [TopologicalSpace G] [Fintype V]
variable (A : Action G) (s : Fin 3 → V → V)

/-- An endpoint cost. It is enough to sum the variations of just the
time-like plaquette meeting each changed spatial link. -/
def Close (x x' : Slice G V) (b : ℝ) :=
  ∀ y g, |vertical A s x y g - vertical A s x' y g| ≤ b

theorem close_of_links {x x' : Slice G V} {r : V → Fin 3 → ℝ} {b : ℝ}
    (h : ∀ p i u, |A.E (x (p,i) * u) - A.E (x' (p,i) * u)| ≤ r p i)
    (sum : ∑ p, ∑ i, r p i ≤ b) : Close A s x x' b := by
  intro y g
  unfold vertical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun p _ => ?_).trans sum)
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [mul_assoc] using h p i (g (s i p) * ((y (p,i))⁻¹ * (g p)⁻¹))

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  {x x' : Slice G V} {b : ℝ}

theorem one_row (h : Close A s x x' b) (y : Slice G V) :
    kern A s ν x y ≤ exp (b + (energy A s x' - energy A s x)/2) * kern A s ν x' y := by
  unfold kern
  rw [← integral_const_mul]
  have c (z : Slice G V) : Continuous (fun g => exp (-stepEnergy A s z y g)) :=
    (step_cont A s continuous_const continuous_const continuous_id).neg.rexp
  apply integral_mono (ci (c _)) (ci ((c _).const_mul _))
  intro g
  dsimp
  rw [← exp_add,exp_le_exp]
  unfold stepEnergy
  linarith only [(abs_le.mp (h y g)).1]

variable [ν.IsOpenPosMeasure] [ν.IsInvInvariant]

theorem slab_ratio (h : Close A s x x' b) {t : ℕ} (ht : 0 < t) (y : Slice G V) :
    ratio (links ν _) (slab A ν s t) x y ≤
      exp (2*b) * ratio (links ν _) (slab A ν s t) x' y := by
  have h' : Close A s x' x b := fun z g => by rw [abs_sub_comm]; exact h z g
  have c := slab_gluing (ν := ν) A s
  have u := extend_row (links ν _) (kern_cont A s) (kern_pos A s)
    (one_row A s ν h) (t-1)
  have v := extend_row (links ν _) (kern_cont A s) (kern_pos A s)
    (one_row A s ν h') (t-1)
  have z := ratio_left (links ν _) (c.cont t ht) (c.pos t ht) u v y
  rw [show b + (energy A s x' - energy A s x)/2 +
      (b + (energy A s x - energy A s x')/2) = 2*b by ring] at z
  exact z

end YMMassGap.Opposite
