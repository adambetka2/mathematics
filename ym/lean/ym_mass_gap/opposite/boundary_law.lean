module

public import ym_mass_gap.opposite.hull

/-! Every fresh-link conditional prediction lies in the same angular
convex hull. Null histories are handled without dividing by their mass. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {I : Type} [Fintype I]

lemma barycenter {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (cf : Continuous F) (nn : ∀ u, 0 ≤ F u)
    {f : SU2 → I → ℝ} (c : Continuous f) {g : Ω → I → ℝ} (cg : Continuous g)
    (inside : ∀ u, g u ∈ convexHull ℝ (Set.range f)) :
    ∃ p ∈ convexHull ℝ (Set.range f), ∀ i,
      (∫ u, g u i * F u ∂μ) = (∫ u, F u ∂μ) * p i := by
  rcases (integral_nonneg (μ:=μ) (f:=F) nn).eq_or_lt with h|h
  · have z := (integral_eq_zero_iff_of_nonneg (f:=F) nn (ci cf)).mp h.symm
    refine ⟨f 1,subset_convexHull ℝ _ (Set.mem_range_self _),fun i => ?_⟩
    rw [← h,zero_mul,← integral_zero Ω ℝ]
    apply integral_congr_ae
    filter_upwards [z] with u hu
    simp [hu]
  let Z := ∫ u, F u ∂μ
  let ψ := fun u => F u • g u
  have int : Integrable ψ μ :=
    (cf.smul cg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let p := Z⁻¹ • (∫ u, ψ u ∂μ)
  refine ⟨p,?_,fun i => ?_⟩
  · by_contra disjoint
    obtain ⟨l,c',bound,gt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (hull_compact c).isClosed disjoint
    have q : (∫ u, l (ψ u) ∂μ) ≤ ∫ u, F u * c' ∂μ := by
      apply integral_mono (l.integrable_comp int) ((ci cf).mul_const _)
      intro u
      dsimp only [ψ]
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (bound _ (inside u)).le (nn u)
    rw [l.integral_comp_comm int,integral_mul_const] at q
    apply gt.not_ge
    unfold p
    rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ h]
    exact q
  · have hp := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i).integral_comp_comm int
    change (∫ u, F u * g u i ∂μ) = (∫ u, ψ u ∂μ) i at hp
    simp_rw [mul_comm (g _ i),hp]
    unfold p
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

variable {L T : ℕ} [NeZero L] [NeZero T]
  {F : Config4 L T → ℝ} (b : ℝ) (e : Link4 L T)

lemma radius (U : Config4 L T) : len (external b e U) ≤ 6*|b| := by
  have eq : qnormSq (external b e U) = b^2 * qnormSq (stapleSum4 U e) := by
    unfold external qnormSq qdot
    ring
  rw [len,eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (qnormSq_stapleSum4_le U e) (sq_nonneg b)]

theorem fresh_shell (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Observation SU2 I)
    (cf : Continuous F) (nn : ∀ U, 0 ≤ F U) (off : Blind e F) :
    ∃ p ∈ convexHull ℝ (Set.range (fun a => reading M (axis (6*|b|) a))), ∀ i,
      wilsonExpect4 L T b (fun U => M.mask i (U e)*F U) = wilsonExpect4 L T b F * p i := by
  have c : Continuous (fun a => reading M (axis (6*|b|) a)) :=
    continuous_pi fun i => (cont_reading M i).comp
      (cont_axis.comp (continuous_const.prodMk continuous_id'))
  have g : Continuous (fun U => reading M (external b e U)) :=
    continuous_pi fun i => (cont_reading M i).comp (cont_external _ _)
  have cw : Continuous (wilsonWeight4 (L:=L) (T:=T) b) :=
    continuous_exp.comp (continuous_wilsonAction4 b)
  obtain ⟨p,hp,eq⟩ := barycenter (configHaar4 L T)
    (F:=fun U => F U*wilsonWeight4 b U) (cf.mul cw)
    (fun U => mul_nonneg (nn U) (exp_pos _).le) c g (fun U => shell M (radius b e U))
  refine ⟨p,hp,fun i => ?_⟩
  rw [fresh b e hL hT M cf off]
  unfold wilsonExpect4
  simp_rw [mul_assoc,eq]

end YMMassGap.Opposite.Field
