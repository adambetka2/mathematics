module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.Linarith

/-!
# Recovering an unweighted level count from thermal traces

The n-th measure puts mass x_i / N_n at x_i in [0,1], where x_i is the
top-normalized transfer eigenvalue raised to a whole box length.
A power moment of order k thus uses the trace at k+1 box lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real Filter Set
open scoped Topology

namespace YMMassGap.Shift.Levels

abbrev Segment := Icc (0:ℝ) 1

variable {μ : ℕ → Measure Segment} {ν : Measure Segment}
  [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]

def Traces (μ : ℕ → Measure Segment) (ν : Measure Segment) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => ∫ x, (x:ℝ)^k ∂μ n) atTop (𝓝 (∫ x, (x:ℝ)^k ∂ν))

private lemma integr {f : Segment → ℝ} (h : Continuous f) {τ : Measure Segment}
    [IsFiniteMeasure τ] : Integrable f τ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Traces.polynomial (h : Traces μ ν) (p : Polynomial ℝ) :
    Tendsto (fun n => ∫ x : Segment, p.eval (x:ℝ) ∂μ n) atTop
      (𝓝 (∫ x : Segment, p.eval (x:ℝ) ∂ν)) := by
  induction p using Polynomial.induction_on' with
  | monomial k a =>
    simp only [Polynomial.eval_monomial, integral_const_mul]
    exact (h k).const_mul a
  | add p q hp hq =>
    have i (w : Polynomial ℝ) (τ : Measure Segment) [IsFiniteMeasure τ] :
        Integrable (fun x : Segment => w.eval (x:ℝ)) τ :=
      integr (w.continuous.comp continuous_subtypeVal)
    simp only [Polynomial.eval_add, integral_add (i p _) (i q _)]
    exact hp.add hq

theorem Traces.tests (h : Traces μ ν) {f : Segment → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have ht : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) := by
    simpa using h 0
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  let δ := ε / (4 * (ν.real univ + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 ⟨f,hf⟩ δ hd
  have bound (τ : Measure Segment) [IsFiniteMeasure τ] :
      |(∫ x : Segment, p.eval (x:ℝ) ∂τ) - ∫ x, f x ∂τ| ≤ δ * τ.real univ := by
    rw [← Real.norm_eq_abs, ← integral_sub (integr (f:=fun x : Segment => p.eval (x:ℝ)) (p.continuous.comp continuous_subtypeVal))
      (integr hf)]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun x => (ContinuousMap.norm_coe_le_norm
      (p.toContinuousMapOn Segment - (⟨f,hf⟩ : C(Segment,ℝ))) x).trans hp.le
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one (ν.real univ))),
    (Metric.tendsto_nhds.mp (h.polynomial p) (ε/4) (by positivity))] with n hn hm
  rw [Real.dist_eq] at hm ⊢
  have d : δ * (ν.real univ + 1) = ε/4 := by
    unfold δ
    have := show 0 < ν.real univ + 1 by linarith
    field_simp
  have h1 := (bound (μ n)).trans (mul_le_mul_of_nonneg_left hn.le hd.le)
  have h2 := (bound ν).trans (mul_le_mul_of_nonneg_left (lt_add_one _).le hd.le)
  rw [d] at h1 h2
  obtain ⟨u,v⟩ := abs_le.mp h1
  obtain ⟨s,t⟩ := abs_le.mp h2
  obtain ⟨i,j⟩ := abs_lt.mp hm
  exact abs_lt.mpr ⟨by linarith, by linarith⟩


/-- The factor 1/x removes the exponential weight in the measure. -/
def cutoff (a : ℝ) (x : Segment) := if a ≤ (x:ℝ) then (x:ℝ)⁻¹ else 0

private def ramp (a b : ℝ) (k : ℕ) (x : Segment) :=
  min 1 (max 0 ((x.val-a) * k + b)) * (max a x.val)⁻¹

private lemma ramp_con {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    Continuous (ramp a b k) := by
  unfold ramp
  refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) ?_)
  intro x
  exact ne_of_gt (ha.trans_le (le_max_left _ _))

private lemma bounded {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) (x : Segment) :
    ‖ramp a b k x‖ ≤ a⁻¹ := by
  have hm := ha.trans_le (le_max_left a x.val)
  rw [Real.norm_eq_abs]
  unfold ramp
  rw [abs_of_nonneg (mul_nonneg (le_min zero_le_one (le_max_left ..)) (inv_nonneg.mpr hm.le))]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr hm.le) (min_le_left ..)).trans
    (inv_anti₀ ha (le_max_left ..))

private lemma cutoff_int {a : ℝ} (ha : 0 < a) (τ : Measure Segment) [IsFiniteMeasure τ] :
    Integrable (cutoff a) τ := by
  apply (integrable_const a⁻¹).mono'
  · unfold cutoff
    exact (Measurable.ite (measurableSet_le measurable_const measurable_subtypeVal)
      measurable_subtypeVal.inv measurable_const).aestronglyMeasurable
  · filter_upwards with x
    unfold cutoff
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr x.property.1)]
      exact inv_anti₀ ha h
    · simp [ha.le]

private lemma bracket {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Segment) :
    ramp a 0 k x ≤ cutoff a x ∧ cutoff a x ≤ ramp a 1 k x := by
  unfold cutoff ramp
  have hk : 0 ≤ (k:ℝ) := by positivity
  split_ifs with hx
  · rw [max_eq_right hx]
    have hn := mul_nonneg (sub_nonneg.mpr hx) hk
    have hu : 1 ≤ max 0 ((x.val-a)*k+1) :=
      le_max_of_le_right (by simpa using add_le_add_left hn 1)
    rw [min_eq_left hu, one_mul]
    exact ⟨mul_le_of_le_one_left (inv_nonneg.mpr x.property.1) (min_le_left ..), le_rfl⟩
  · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hx).le) hk
    rw [add_zero, max_eq_left hn, min_eq_right zero_le_one, zero_mul]
    exact ⟨le_rfl, mul_nonneg (le_min zero_le_one (le_max_left ..))
      (inv_nonneg.mpr (ha.le.trans (le_max_left ..)))⟩

private lemma ramps {a : ℝ} (ha : 0 < a) (b : ℝ)
    (atom : ν {x | x.val = a} = 0) :
    Tendsto (fun k => ∫ x, ramp a b k x ∂ν) atTop (𝓝 (∫ x, cutoff a x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => a⁻¹)
    (fun k => (ramp_con ha b k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall (bounded ha b k)) ?_
  have h : ∀ᵐ x ∂ν, x.val ≠ a := by
    rw [ae_iff]
    simpa only [ne_eq, not_not]
  filter_upwards [h] with x hx
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx with lt|lt
  · have h' := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr lt)
    filter_upwards [h'.eventually_ge_atTop b] with k hk
    have hn : (x.val-a)*k+b ≤ 0 := by linarith
    simp [cutoff, not_le.mpr lt, ramp, max_eq_left hn]
  · have h' := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr lt)
    filter_upwards [h'.eventually_ge_atTop (1-b)] with k hk
    have hn : 1 ≤ max 0 ((x.val-a)*k+b) := le_max_of_le_right (by linarith)
    simp [cutoff, lt.le, ramp, min_eq_left hn]

theorem Traces.window (h : Traces μ ν) {a : ℝ} (ha : 0 < a)
    (atom : ν {x | x.val = a} = 0) :
    Tendsto (fun n => ∫ x, cutoff a x ∂μ n) atTop (𝓝 (∫ x, cutoff a x ∂ν)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨k,hk⟩ := ((ramps ha 0 atom).eventually (lt_mem_nhds hl)).exists
    filter_upwards [(h.tests (ramp_con ha 0 k)).eventually (lt_mem_nhds hk)] with n hn
    exact hn.trans_le (integral_mono (integr (ramp_con ha 0 k)) (cutoff_int ha _)
      (fun x => (bracket ha k x).1))
  · intro u hu
    obtain ⟨k,hk⟩ := ((ramps ha 1 atom).eventually (gt_mem_nhds hu)).exists
    filter_upwards [(h.tests (ramp_con ha 1 k)).eventually (gt_mem_nhds hk)] with n hn
    exact lt_of_le_of_lt (integral_mono (cutoff_int ha _) (integr (ramp_con ha 1 k))
      (fun x => (bracket ha k x).2)) hn


def spectrum (x : ℕ → Segment) (N : ℝ) : Measure Segment :=
  Measure.sum (fun i => ENNReal.ofReal ((x i).val / N) • Measure.dirac (x i))

variable {x : ℕ → Segment} {N : ℝ}

theorem finite (hx : Summable (fun i => (x i).val)) (hN : 0 < N) :
    IsFiniteMeasure (spectrum x N) := by
  apply (integrable_const_iff_isFiniteMeasure (c:=(1:ℝ)) one_ne_zero).mp
  refine integrable_sum_measure (fun i =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) ?_
  simpa only [integral_smul_measure, integral_dirac, norm_one, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (div_nonneg (x _).property.1 hN.le)] using hx.div_const N

theorem moment (hx : Summable (fun i => (x i).val)) (hN : 0 < N) (k : ℕ) :
    (∫ y : Segment, (y:ℝ)^k ∂spectrum x N) = (∑' i, (x i).val^(k+1)) / N := by
  let hfin := finite hx hN
  unfold spectrum at hfin
  rw [← tsum_div_const]
  unfold spectrum
  rw [integral_sum_measure (integr (f:=fun y : Segment => (y:ℝ)^k)
    (continuous_subtypeVal.pow k))]
  apply tsum_congr
  intro i
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (x i).property.1 hN.le), smul_eq_mul, pow_succ]
  ring

theorem count (hx : Summable (fun i => (x i).val)) (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    (∫ y, cutoff a y ∂spectrum x N) = ({i | a ≤ (x i).val}.ncard : ℝ) / N := by
  let hfin := finite hx hN
  unfold spectrum at hfin
  have hf : {i | a ≤ (x i).val}.Finite := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 <| hx.tendsto_atTop_zero.eventually (gt_mem_nhds ha)
    exact (finite_le_nat k).subset fun i hi => le_of_not_gt fun h => (hk i h.le).not_ge hi
  rw [Set.ncard_eq_toFinset_card _ hf, spectrum,
    integral_sum_measure (cutoff_int ha _), tsum_eq_sum (s:=hf.toFinset)]
  · trans (∑ _i ∈ hf.toFinset, (1:ℝ) / N)
    · apply Finset.sum_congr rfl
      intro i hi
      have hh : a ≤ (x i).val := hf.mem_toFinset.mp hi
      have hi' := ha.trans_le hh
      rw [integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (div_nonneg hi'.le hN.le), smul_eq_mul,
          cutoff, ite_eq_left hh]
      field_simp
    · simp [div_eq_mul_inv]
  · intro i hi
    have hh : ¬ a ≤ (x i).val := fun hl => hi (hf.mem_toFinset.mpr hl)
    rw [integral_smul_measure, integral_dirac, cutoff, ite_eq_right hh, smul_zero]

/-- Every length k+1 is fixed before the limit. No upper bound on the number of
nonzero eigenvalues is assumed, and the normalizer N is arbitrary and positive. -/
theorem recover (z : ℕ → ℕ → Segment) (M : ℕ → ℝ)
    (hz : ∀ n, Summable (fun i => (z n i).val)) (hM : ∀ n, 0 < M n)
    (htr : ∀ k : ℕ, Tendsto (fun n => (∑' i, (z n i).val^(k+1)) / M n)
      atTop (𝓝 (∫ y, (y:ℝ)^k ∂ν))) {a : ℝ} (ha : 0 < a)
    (atom : ν {y | y.val = a} = 0) :
    Tendsto (fun n => ({i | a ≤ (z n i).val}.ncard : ℝ) / M n)
      atTop (𝓝 (∫ y, cutoff a y ∂ν)) := by
  let hfin : ∀ n, IsFiniteMeasure (spectrum (z n) (M n)) := fun n => finite (hz n) (hM n)
  have ht : Traces (fun n => spectrum (z n) (M n)) ν := by
    intro k
    simp_rw [fun n => moment (hz n) (hM n) k]
    exact htr k
  have h := ht.window ha atom
  simp_rw [fun n => count (hz n) (hM n) ha] at h
  exact h

end YMMassGap.Shift.Levels

