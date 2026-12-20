module

public import ym_mass_gap.opposite.slice_sweep

/-! Sum the conditional estimate with an optimal bounded predictor chosen
separately for every outcome at the far end. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
section Generic
variable {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype I] [SecondCountableTopology X] {K : X → X → ℝ}
    (M : Observation X I)
def testFn (a : I → ℝ) (x : X) := ∑ i, a i * M.mask i x

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem test_cont (a : I → ℝ) : Continuous (testFn M a) :=
  continuous_finsetSum _ fun i _ => (M.cont i).const_mul _

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem test_bounded {a : I → ℝ} (ha : ∀ i, |a i| ≤ 1) (x : X) :
    |testFn M a x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← M.total x]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (M.nn _ _)]
  exact mul_le_of_le_one_left (M.nn _ _) (ha i)

omit [SecondCountableTopology X] in
theorem mean_test (hc : Continuous (fun p : X × X => K p.1 p.2)) (a : I → ℝ) :
    mean μ K (testFn M a) = ∑ i, a i * mean μ K (M.mask i) := by
  unfold mean testFn
  have hi (i : I) : Integrable (fun x => a i * (M.mask i x *
      (root μ K x ^ 2 / hs μ K))) μ :=
    ci (((M.cont i).mul (((root_cont (μ:=μ) hc).pow 2).div_const (hs μ K))).const_mul (a i))
  simp_rw [Finset.sum_mul,mul_assoc,integral_finsetSum _ (fun i _ => hi i),integral_const_mul]

theorem cov_test (hc : Continuous (fun p : X × X => K p.1 p.2)) (a : I → ℝ) (j : I) :
    cov μ K (testFn M a) (M.mask j) = ∑ i, a i * cov μ K (M.mask i) (M.mask j) := by
  have c := joint_cont (μ:=μ) hc
  have hi (i : I) : Integrable (fun p : X × X =>
      a i * (M.mask i p.1 * (M.mask j p.2 * (joint μ K p * joint μ K p)))) (μ.prod μ) :=
    ci ((((M.cont i).comp continuous_fst).mul
      (((M.cont j).comp continuous_snd).mul (c.mul c))).const_mul _)
  unfold cov
  rw [mean_test M hc a,Finset.sum_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc]
  congr 1
  unfold moment testFn
  simp_rw [Finset.sum_mul,mul_assoc,integral_finsetSum _ (fun i _ => hi i),integral_const_mul]

omit [SecondCountableTopology X] in
theorem total_mean (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : 0 < hs μ K) :
    ∑ i, mean μ K (M.mask i) = 1 := by
  have e := mean_test (μ:=μ) M hc (fun _ => 1)
  have f : testFn M (fun _ => 1) = fun _ => 1 := by funext x; simp [testFn,M.total]
  rw [f] at e
  simp only [one_mul] at e
  rw [← e,mean]
  simp only [one_mul,integral_div,sq]
  change dot μ (root μ K) (root μ K) / hs μ K = _
  rw [root_norm,div_self hp.ne']

theorem aggregate (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : 0 < hs μ K)
    {r : ℝ} (h : ∀ u v : X → ℝ, Continuous u → Continuous v →
      (∀ x, |u x| ≤ 1) → (∀ x, 0 ≤ v x) → cov μ K u v ≤ r * mean μ K v) :
    discrimination (twins M) (μ.prod μ) (joint μ K) (independent μ K) ≤ r := by
  unfold discrimination
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply le_trans _ (show r * (∑ j, mean μ K (M.mask j)) ≤ r by rw [total_mean M hc hp,mul_one])
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let p := fun i => (twins M).mix (μ.prod μ) (joint μ K) (joint μ K) (i,j)
  let q := fun i => (twins M).mix (μ.prod μ) (independent μ K) (independent μ K) (i,j)
  let a := fun i => (p i-q i)/(p i+q i)
  have ha (i : I) : |a i| ≤ 1 := by
    have u : 0 ≤ p i := (twins M).nn_mix _ _ _
    have v : 0 ≤ q i := (twins M).nn_mix _ _ _
    rcases (add_nonneg u v).eq_or_lt with hz|hh
    · simp [a,← hz]
    rw [show a i = _ from rfl,abs_div,abs_of_pos hh,div_le_iff₀ hh]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have z := h _ _ (test_cont M a) (M.cont j) (test_bounded M ha) (M.nn j)
  rw [cov_test M hc a j] at z
  apply le_trans _ z
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have eq : cov μ K (M.mask i) (M.mask j) = p i - q i := by
    dsimp only [q]
    rw [independent_mix M i j]
    rfl
  change score (p i) (q i) = _
  rw [eq,score]
  unfold a
  ring

end Generic

open Feedback
theorem uniform_score {b : ℝ} (hb : Good b) {t : ℕ} (ht : 0 < t) :
    AllScores (su2 b) su2Haar t (budget b (side t) t) := by
  have : NeZero (side t) := ⟨by unfold side;omega⟩
  have : NeZero (2*t) := ⟨by omega⟩
  have gl := slab_gluing (ν:=su2Haar) (su2 b) (shiftAt t)
  obtain ⟨_,l,hl,d⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (d t ht).lower
  intro I inst M
  exact aggregate M (gl.cont t ht) hp (fun _ _ => sweep_cov hb ht)

end YMMassGap.Opposite
