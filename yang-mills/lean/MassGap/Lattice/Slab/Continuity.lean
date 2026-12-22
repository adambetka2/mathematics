module

public import MassGap.Lattice.Excitation

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

abbrev Window (b : ℝ) : Prop := 0 < b ∧ b < 1 / 72

def mean (F : ConfigZ4 → ℝ) (b : ℝ) : ℝ := by
  classical
  exact if h : Window b then wilson4DInfExpect b h F else 0

lemma mean_eq (F : ConfigZ4 → ℝ) {b : ℝ} (hb : Window b) :
    mean F b = wilson4DInfExpect b hb F := by
  unfold mean
  exact dite_eq_left hb

lemma action_mul (K : ℕ) (b : ℝ) (U : CubeLink K → SU2) :
    wilsonCubeAction K b U = b * wilsonCubeAction K 1 U := by
  unfold wilsonCubeAction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma continuous_weighted (K : ℕ) {F : (CubeLink K → SU2) → ℝ}
    (hm : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    ContinuousOn (fun b => ∫ U, F U * gibbsWeight (wilsonCubeAction K b) U
      ∂piHaar (CubeLink K)) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := bounded_wilsonCubeAction K 1
  refine continuousOn_of_dominated (bound := fun _ => M * Real.exp B)
    (fun b _ => (hm.mul (Real.continuous_exp.measurable.comp
      (measurable_wilsonCubeAction K b))).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · intro b hb
    refine ae_of_all _ fun U => ?_
    rw [Real.norm_eq_abs, abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hM _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      ((abs_nonneg (F U)).trans (hM U))
    rw [action_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (hB U))
  · refine ae_of_all _ fun U => ?_
    rw [show (fun b => F U * gibbsWeight (wilsonCubeAction K b) U) =
        fun b => F U * Real.exp (b * wilsonCubeAction K 1 U) by
          funext b; unfold gibbsWeight; rw [action_mul]]
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).continuousOn

lemma continuous_cube (K : ℕ) {F : ConfigZ4 → ℝ} (hf : IsLocalObs4 F) :
    ContinuousOn (fun b => wilsonCubeExpect K b F) (Icc 0 1) := by
  obtain ⟨_, M, hm, hM, _⟩ := hf
  have hz : ContinuousOn (fun b => gibbsPartition (wilsonCubeAction K b)) (Icc 0 1) := by
    simpa only [one_mul, gibbsPartition] using
      continuous_weighted K (F := fun _ => 1) measurable_const (M := 1) (fun _ => by norm_num)
  exact (hz.inv₀ (fun b _ => (gibbsPartition_pos (measurable_wilsonCubeAction K b)
      (bounded_wilsonCubeAction K b)).ne')).mul
    (continuous_weighted K (hm.comp (measurable_extendCubeConfig K)) (M := M) (fun U => hM _))

theorem finite_error {F : ConfigZ4 → ℝ} {M : ℝ} {R : ℕ}
    (fm : Measurable F) (fb : ∀ U, |F U| ≤ M)
    (fd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V)
    {b : ℝ} (hb : Window b) (n : ℕ) :
    |mean F b - wilsonCubeExpect (R + (n+1)) b F| ≤
      (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) * (72 * b)^(n+1) := by
  rw [mean_eq F hb]
  let K := R + (n+1)
  have hl := (wilson4D_infinite_volume_exists hb
    (show IsLocalObs4 F from ⟨R,M,fm,fb,fd⟩)).1
  refine le_of_tendsto (hl.sub (tendsto_const_nhds (x := wilsonCubeExpect K b F))).abs ?_
  refine eventually_atTop.2 ⟨K, fun N hN => ?_⟩
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have h := wilsonPeriodic_cube_comparison (2*N+3) (2*(N+2)) hb.1 hb.2 (K := K) (R := R)
    (by unfold K; omega) (by omega) (by omega) fm fb fd
  rw [show -(-Real.log (72*b)) * ((K : ℝ) - (R : ℝ)) =
    ((n+1 : ℕ) : ℝ) * Real.log (72*b) by unfold K; push_cast; ring,
    Real.exp_natCast_mul, Real.exp_log (mul_pos (by norm_num) hb.1)] at h
  exact h

theorem continuous_mean {F : ConfigZ4 → ℝ} (hf : IsLocalObs4 F)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1/72) (hab : a ≤ b) :
    ContinuousOn (mean F) (Icc a b) := by
  obtain ⟨R,M,fm,fb,fd⟩ := hf
  let C := 2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)
  have cp : 0 ≤ C := by unfold C; positivity
  have bp : 0 < 72*b := by linarith
  have bt : 72*b < 1 := by linarith
  have hg : Tendsto (fun n : ℕ => C * (72*b)^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one bp.le bt).mul_const (72*b)).const_mul C
  have uniform : TendstoUniformlyOn (fun n x => wilsonCubeExpect (R+(n+1)) x F)
      (mean F) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg.eventually (gt_mem_nhds hε)] with n hn
    intro x hx
    have h : Window x := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt ((finite_error fm fb fd h n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (by norm_num) h.1).le
        (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) _) cp)) hn
  refine uniform.continuousOn (Frequently.of_forall fun n => ?_)
  exact (continuous_cube _ (show IsLocalObs4 F from ⟨R,M,fm,fb,fd⟩)).mono
    (Icc_subset_Icc ha.le (by linarith))

end YMMassGap.Slab
end
