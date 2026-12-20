module

public import ym_mass_gap.opposite.observations
public import ym_mass_gap.opposite.calibration

/-! The two densities and a finite measurement test for thermal calibration. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
variable {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype I]

/-- At every outcome the proposed square root likelihood ratio is within
a relative factor 1+e in either direction. -/
def Predicts (M : Observation X I) (f g : X → ℝ) (a : I → ℝ) (e : ℝ) :=
  ∀ i x, 0 < M.mask i x →
    f x ≤ (1+e)*(a i*g x) ∧ a i*g x ≤ (1+e)*f x

theorem residual {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u : x ≤ (1+e)*y) (v : y ≤ (1+e)*x) : (x-y)^2 ≤ e^2*(x*y) := by
  rcases le_total x y with h|h
  · have a := pow_le_pow_left₀ (sub_nonneg.mpr h) (show y-x ≤ e*x by linarith) 2
    rw [mul_pow] at a
    linarith only [a,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx) (sq_nonneg e)]
  · have a := pow_le_pow_left₀ (sub_nonneg.mpr h) (show x-y ≤ e*y by linarith) 2
    rw [mul_pow] at a
    linarith only [a,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hy) (sq_nonneg e)]

theorem prediction_bound (M : Observation X I) {f g : X → ℝ} (cf : Continuous f)
    (cg : Continuous g) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {a : I → ℝ} {e : ℝ} (ha : ∀ i, 0 < a i) (h : Predicts M f g a e) :
    1 - dot μ f g ≤ M.visible μ f g + e^2 / 2 * dot μ f g := by
  apply (M.budget cf cg a ha).trans
  refine add_le_add le_rfl ?_
  rw [← M.sum_mix μ cf cg, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Observation.error Observation.mix
  rw [div_le_iff₀ (by have := ha i; positivity),mul_assoc, ← integral_mul_const,
    ← integral_const_mul]
  have h1 : Continuous (fun x => M.mask i x * (f x - a i*g x)^2) := by
    exact (M.cont i).mul ((cf.sub (cg.const_mul (a i))).pow 2)
  have h2 : Continuous (fun x => e^2 / 2 * (M.mask i x * (f x * g x) * (2*a i))) :=
    (((M.cont i).mul (cf.mul cg)).mul_const _).const_mul _
  apply integral_mono (ci h1) (ci h2)
  intro x
  dsimp
  rcases (M.nn i x).eq_or_lt with hz | hp
  · rw [← hz]; ring_nf; exact le_rfl
  have b := h i x hp
  have r := residual (hf x) (mul_nonneg (ha i).le (hg x)) b.1 b.2
  linarith only [mul_le_mul_of_nonneg_left r hp.le]

variable {K : X → X → ℝ}

def joint (μ : Measure X) (K : X → X → ℝ) (z : X × X) :=
  K z.1 z.2 / √(hs μ K)

def independent (μ : Measure X) (K : X → X → ℝ) (z : X × X) :=
  root μ K z.1 * root μ K z.2 / hs μ K

omit [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem joint_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) :
    Continuous (joint μ K) := hc.div_const _

theorem independent_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) :
    Continuous (independent μ K) := by
  have c := root_cont (μ := μ) hc
  exact ((c.comp continuous_fst).mul (c.comp continuous_snd)).div_const _

variable [SecondCountableTopology X]

theorem joint_norm (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : 0 < hs μ K) :
    dot (μ.prod μ) (joint μ K) (joint μ K) = 1 := by
  unfold dot joint
  simp only [← sq,div_pow, Real.sq_sqrt hp.le]
  rw [integral_div,integral_prod _ (ci (show Continuous (fun p : X × X => K p.1 p.2 ^ 2)
    from hc.pow 2))]
  simp only [sq]
  exact div_self hp.ne'

omit [CompactSpace X] [OpensMeasurableSpace X] in
theorem independent_norm (hp : 0 < hs μ K) :
    dot (μ.prod μ) (independent μ K) (independent μ K) = 1 := by
  unfold dot independent
  simp only [← sq,div_pow,mul_pow]
  rw [integral_div,integral_prod_mul (fun x => root μ K x ^ 2) (fun x => root μ K x ^ 2)]
  have e : (∫ x, root μ K x ^ 2 ∂μ) = hs μ K := by
    simp only [sq]; exact root_norm
  rw [e,← sq,div_self (by positivity)]

theorem affinity_dot (hc : Continuous (fun p : X × X => K p.1 p.2)) :
    dot (μ.prod μ) (joint μ K) (independent μ K) = affinity μ K := by
  unfold dot joint independent
  have c := root_cont (μ := μ) hc
  simp only [div_mul_div_comm]
  have h : Continuous (fun z : X × X => K z.1 z.2 * (root μ K z.1 * root μ K z.2)) :=
    hc.mul ((c.comp continuous_fst).mul (c.comp continuous_snd))
  rw [integral_div, integral_prod _ (ci h), mul_comm (√(hs μ K))]
  unfold affinity dot act
  simp_rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ring


variable [μ.IsOpenPosMeasure]

theorem measured (M : Observation (X × X) I)
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hk : ∀ x y, 0 < K x y)
    (hp : 0 < hs μ K)
    {a : I → ℝ} {e : ℝ} (ha : ∀ i, 0 < a i)
    (pred : Predicts M (joint μ K) (independent μ K) a e) :
    1 - affinity μ K ≤ M.visible (μ.prod μ) (joint μ K) (independent μ K) + e^2/2 := by
  have cf := joint_cont (μ := μ) hc
  have cg := independent_cont (μ := μ) hc
  have h := schwarz (μ := μ.prod μ) cf cg
  rw [joint_norm hc hp,independent_norm hp] at h
  have b : dot (μ.prod μ) (joint μ K) (independent μ K) ≤ 1 := by nlinarith
  rw [← affinity_dot hc]
  have nn (x : X) : 0 ≤ root μ K x := Real.sqrt_nonneg _
  have f (z : X × X) : 0 ≤ joint μ K z := div_nonneg (hk _ _).le (by positivity)
  have g (z : X × X) : 0 ≤ independent μ K z :=
    div_nonneg (mul_nonneg (nn _) (nn _)) hp.le
  exact (prediction_bound (μ := μ.prod μ) M cf cg f g ha pred).trans
    (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) b))

end YMMassGap.Opposite
