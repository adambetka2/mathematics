module

public import ym_mass_gap.opposite.mesh

/-! Macroscopic dependence. On a circle divisible into four slabs the
joint outcome probabilities form a Gram matrix. Only diagonal connected
correlations will be needed. -/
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

/-- Every coarse outcome contributes half the square of a difference
of amplitudes. -/
theorem visible_eq (M : Observation X I) {f g : X → ℝ} (cf : Continuous f)
    (cg : Continuous g) (hf : dot μ f f = 1) (hg : dot μ g g = 1) :
    2 * M.visible μ f g = ∑ i, (√(M.mix μ f f i) - √(M.mix μ g g i))^2 := by
  simp only [sub_sq, Real.sq_sqrt (M.nn_mix μ f _), Real.sq_sqrt (M.nn_mix μ g _),
    mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    M.sum_mix μ cf cf, M.sum_mix μ cg cg, hf, hg, Observation.visible]
  ring

/-- A relative bound that still works on outcomes of probability zero. -/
theorem coarse_bound (M : Observation X I) {f g : X → ℝ} (cf : Continuous f)
    (cg : Continuous g) (hf : dot μ f f = 1) (hg : dot μ g g = 1)
    (d : I → ℝ) (nn : ∀ i, 0 ≤ d i)
    (b : ∀ i, (M.mix μ f f i - M.mix μ g g i)^2 ≤ d i * M.mix μ g g i) :
    2 * M.visible μ f g ≤ ∑ i, d i := by
  rw [visible_eq M cf cg hf hg]
  refine Finset.sum_le_sum fun i _ => ?_
  have p := M.nn_mix μ f i
  have q := M.nn_mix μ g i
  have l := Real.sq_sqrt p
  have r := Real.sq_sqrt q
  have a : M.mix μ g g i ≤ (√(M.mix μ f f i) + √(M.mix μ g g i))^2 := by
    nlinarith [Real.sqrt_nonneg (M.mix μ f f i),Real.sqrt_nonneg (M.mix μ g g i)]
  rcases a.trans' q |>.eq_or_lt with h | h
  · have u : √(M.mix μ f f i) + √(M.mix μ g g i) = 0 := by nlinarith
    have v := Real.sqrt_nonneg (M.mix μ f f i)
    have w := Real.sqrt_nonneg (M.mix μ g g i)
    rw [show √(M.mix μ f f i) - √(M.mix μ g g i) = 0 by linarith]
    simpa using nn i
  apply le_of_mul_le_mul_right _ h
  rw [← mul_pow, mul_comm (_ - _), ← sq_sub_sq, l, r]
  exact (b i).trans (mul_le_mul_of_nonneg_left a (nn i))

variable [SecondCountableTopology X] {K : X → X → ℝ}

def moment (μ : Measure X) (K : X → X → ℝ) (u v : X → ℝ) :=
  ∫ p : X × X, (u p.1 * v p.2) * (joint μ K p * joint μ K p) ∂μ.prod μ

def mean (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) :=
  ∫ x, u x * (root μ K x ^ 2 / hs μ K) ∂μ

def cov (μ : Measure X) (K : X → X → ℝ) (u v : X → ℝ) :=
  moment μ K u v - mean μ K u * mean μ K v

def bridge (μ : Measure X) (L : X → X → ℝ) (u : X → ℝ) (z : X × X) :=
  (∫ x, u x * (L z.1 x * L z.2 x) ∂μ) / √(hs μ (block μ L))

variable {L : X → X → ℝ} {u v : X → ℝ}

omit [SecondCountableTopology X] in
theorem bridge_cont (h : Continuous (fun p : X × X => L p.1 p.2)) (cu : Continuous u) :
    Continuous (bridge μ L u) := by
  unfold bridge
  apply Continuous.div_const
  apply cp
  exact (cu.comp continuous_snd).mul
    ((h.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (h.comp (continuous_fst.snd.prodMk continuous_snd)))

theorem gram (μ : Measure X) [IsProbabilityMeasure μ]
    (h : Continuous (fun p : X × X => L p.1 p.2))
    (cu : Continuous u) (cv : Continuous v) :
    moment μ (block μ L) u v =
      dot (μ.prod μ) (bridge μ L u) (bridge μ L v) := by
  let F (z p : X × X) :=
    (u p.1 * (L z.1 p.1 * L z.2 p.1)) * (v p.2 * (L z.1 p.2 * L z.2 p.2))
  have cf : Continuous (fun q : (X × X) × (X × X) => F q.1 q.2) :=
    ((cu.comp continuous_snd.fst).mul
      ((h.comp (continuous_fst.fst.prodMk continuous_snd.fst)).mul
       (h.comp (continuous_fst.snd.prodMk continuous_snd.fst)))).mul
     ((cv.comp continuous_snd.snd).mul
      ((h.comp (continuous_fst.fst.prodMk continuous_snd.snd)).mul
       (h.comp (continuous_fst.snd.prodMk continuous_snd.snd))))
  have e := integral_integral_swap (μ := μ.prod μ) (ν := μ.prod μ) (f := F) (ci cf)
  have ex (p : X × X) : (∫ z, F z p ∂μ.prod μ) =
      (u p.1 * v p.2) * (block μ L p.1 p.2 * block μ L p.1 p.2) := by
    unfold block
    rw [← integral_prod_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold F
    ring
  have ey (z : X × X) : (∫ p, F z p ∂μ.prod μ) =
      (∫ x, u x * (L z.1 x * L z.2 x) ∂μ) * (∫ x, v x * (L z.1 x * L z.2 x) ∂μ) :=
    by rw [← integral_prod_mul]
  simp_rw [ex,ey] at e
  unfold moment joint dot bridge
  simp only [div_mul_div_comm]
  simp only [← mul_div_assoc, integral_div]
  rw [e]

theorem moment_one (h : Continuous (fun p : X × X => K p.1 p.2))
    (hp : 0 < hs μ K) (cu : Continuous u) :
    moment μ K u (fun _ => 1) = mean μ K u := by
  have c := joint_cont (μ := μ) h
  have g : Continuous (fun p : X × X =>
      u p.1 * (joint μ K p * joint μ K p)) :=
    (cu.comp continuous_fst).mul (c.mul c)
  unfold moment mean
  simp only [mul_one]
  rw [integral_prod _ (ci g)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [joint, ← sq, div_pow, Real.sq_sqrt hp.le, integral_const_mul, integral_div,
    root, Real.sq_sqrt (dot_nn _ _)]
  simp only [sq,dot]

theorem gram_centered (h : Continuous (fun p : X × X => L p.1 p.2))
    (hp : 0 < hs μ (block μ L)) (cu : Continuous u) (cv : Continuous v) :
    let a := bridge μ L (fun _ => 1)
    let r := fun f => mix a (bridge μ L f) (-mean μ (block μ L) f)
    cov μ (block μ L) u v = dot (μ.prod μ) (r u) (r v) := by
  let a := bridge μ L (fun _ => 1)
  have hc : Continuous a := bridge_cont h continuous_const
  have ec : dot (μ.prod μ) a a = 1 := by
    rw [show a = bridge μ L (fun _ => 1) from rfl, ← gram μ h continuous_const continuous_const]
    simpa only [moment,dot,one_mul] using joint_norm (block_cont h) hp
  have cross (f : X → ℝ) (cf : Continuous f) :
      dot (μ.prod μ) (bridge μ L f) a = mean μ (block μ L) f := by
    rw [show a = bridge μ L (fun _ => 1) from rfl, ← gram μ h cf continuous_const,
      moment_one (block_cont h) hp cf]
  dsimp only
  rw [dot_mix hc (bridge_cont h cv) (mix_cont hc (bridge_cont h cu) _),
    swap _ (bridge μ L v), dot_mix hc (bridge_cont h cu) (bridge_cont h cv),
    swap (bridge μ L v) (bridge μ L u), swap (mix a _ _) a, dot_mix hc (bridge_cont h cu) hc,
    swap a (bridge μ L u), cross u cu, cross v cv, ec, ← gram μ h cu cv]
  unfold cov
  ring

theorem cov_schwarz [μ.IsOpenPosMeasure]
    (h : Continuous (fun p : X × X => L p.1 p.2))
    (hp : 0 < hs μ (block μ L)) (cu : Continuous u) (cv : Continuous v) :
    cov μ (block μ L) u v ^ 2 ≤ cov μ (block μ L) u u * cov μ (block μ L) v v := by
  rw [gram_centered h hp cu cv, gram_centered h hp cu cu, gram_centered h hp cv cv]
  exact schwarz (mix_cont (bridge_cont h continuous_const) (bridge_cont h cu) _)
    (mix_cont (bridge_cont h continuous_const) (bridge_cont h cv) _)

omit [CompactSpace X] [OpensMeasurableSpace X] in
theorem independent_mix (M : Observation X I) (i j : I) :
    (twins M).mix (μ.prod μ) (independent μ K) (independent μ K) (i,j) =
    mean μ K (M.mask i) * mean μ K (M.mask j) := by
  unfold mean
  rw [← integral_prod_mul]
  unfold Observation.mix
  apply integral_congr_ae
  filter_upwards with p
  dsimp [twins,independent]
  ring

theorem diagonal_bound [μ.IsOpenPosMeasure] (M : Observation X I)
    (h : Continuous (fun p : X × X => L p.1 p.2))
    (hp : 0 < hs μ (block μ L))
    (d : I → ℝ) (nn : ∀ i, 0 ≤ d i)
    (b : ∀ i, cov μ (block μ L) (M.mask i) (M.mask i) ≤ d i * mean μ (block μ L) (M.mask i)) :
    2 * (twins M).visible (μ.prod μ) (joint μ (block μ L)) (independent μ (block μ L)) ≤
      (∑ i, d i)^2 := by
  have hc := block_cont (μ := μ) h
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have target : (∑ i, ∑ j, d i * d j) = ∑ p : I × I, d p.1 * d p.2 := by
    rw [Fintype.sum_prod_type]
  rw [target]
  refine coarse_bound (twins M) (joint_cont hc) (independent_cont hc)
    (joint_norm hc hp) (independent_norm hp) _ (fun i => mul_nonneg (nn _) (nn _)) ?_
  rintro ⟨i,j⟩
  rw [independent_mix M i j]
  have pos (k : I) : 0 ≤ cov μ (block μ L) (M.mask k) (M.mask k) := by
    rw [gram_centered h hp (M.cont k) (M.cont k)]
    exact dot_nn _ _
  apply (cov_schwarz h hp (M.cont i) (M.cont j)).trans
  rw [mul_mul_mul_comm (d i) (d j)]
  exact mul_le_mul (b i) (b j) (pos j) ((pos i).trans (b i))

end YMMassGap.Opposite
