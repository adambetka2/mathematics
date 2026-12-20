module
public import wave3.null_dust.beams
public import gromov.physics.einstein.flat_correction.solver
@[expose] public section
noncomputable section
namespace Wave3.Dust
open Gromov.Physics.Einstein.FlatCorrection MeasureTheory
open scoped ContDiff
variable {J : Type} [Fintype J] {A : Coeff}

abbrev Channels := Option I
abbrev Data := L2B ℝ × L2B EuclVec
abbrev Patch := H02 Sym2Tensor × H01 Sym2Tensor

def defect (A : Coeff) (m : J → Mode) (l : ℝ) (x : X) :=
  lap A (fun y => ∑ j, correction (m j) (first A (m j)) (second A (m j)) l y) x -
    ∑ j, forcing (m j) l x

lemma defect_cont (h : ∀ s, Smooth (A s)) {m : J → Mode} (hm : ∀ j, Regular A (m j))
    (l : ℝ) : Continuous (defect A m l) := by
  refine (smoothLap h (ContDiff.sum fun j _ => smoothCorrection (hm j).1
    (smoothFirst h (hm j)) (smoothSecond h (hm j)) l)).continuous.sub ?_
  exact continuous_finsetSum _ fun j _ => (hm j).2.1.continuous.mul (smoothC (hm j).1 l).continuous

lemma defect_bound (h : ∀ s, Smooth (A s)) {m : J → Mode} (hm : ∀ j, Regular A (m j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ x ∈ unitBall, |defect A m l x| ≤ l^2 * B := by
  have hc : Continuous (fun x => ∑ j, bound A (m j) x) :=
    continuous_finsetSum _ (fun j _ => continuousBound h (hm j))
  obtain ⟨B,hB⟩ := (closedBallE_isCompact 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro l hl hl' x hx
  let F (j : J) := correction (m j) (first A (m j)) (second A (m j)) l
  have hF (j) : Smooth (F j) :=
    smoothCorrection (hm j).1 (smoothFirst h (hm j)) (smoothSecond h (hm j)) l
  change |lap A (fun y => ∑ j, F j y) x - _| ≤ _
  have hb : ∑ j, bound A (m j) x ≤ |B| :=
    (le_abs_self _).trans ((hB x (unitBall_subset_closedBallE_one hx)).trans (le_abs_self _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg l))
  rw [lap_sum hF,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => one_bound h (hm j) hl hl' x)

def scalar (A : Coeff) (m : Channels → J → Mode) (l : ℝ) (x : X) :=
  8 * defect A (m none) l x

def vector (A : Coeff) (m : Channels → J → Mode) (l : ℝ) (x : X) :=
  toE3 (fun i => -defect A (m (some i)) l x)

private lemma liftL2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → X → E} (hc : ∀ l, Continuous (f l))
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ x ∈ unitBall, ‖f l x‖ ≤ l^2 * B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l → l ≤ 1 →
      ∃ g : L2B E, (g : X → E) =ᵐ[volume.restrict unitBall] f l ∧ ‖g‖ ≤ l^2 * C := by
  let μ := volume.restrict unitBall
  refine ⟨(measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * B,by positivity,?_⟩
  intro l hl hl'
  have he : ∀ᵐ x ∂μ, ‖f l x‖ ≤ l^2 * B :=
    (ae_restrict_mem unitBall_measurableSet).mono (h l hl hl')
  have hf : MemLp (f l) 2 μ := MemLp.of_bound (hc l).aestronglyMeasurable _ he
  refine ⟨hf.toLp _,hf.coeFn_toLp,?_⟩
  have hn : ∀ᵐ x ∂μ, ‖hf.toLp _ x‖ ≤ l^2 * B := by
    filter_upwards [he,hf.coeFn_toLp] with x hx ex
    rwa [ex]
  exact (Lp.norm_le_of_ae_bound (by positivity) hn).trans_eq (by ring)

/-- The signs undo the normalization in the scalar and vector equations. -/
def Represents (A : Coeff) (m : Channels → J → Mode) (l : ℝ) (d : Data) : Prop :=
  (d.1 : X → ℝ) =ᵐ[volume.restrict unitBall] scalar A m l ∧
  (d.2 : X → EuclVec) =ᵐ[volume.restrict unitBall] vector A m l

theorem data_bound (h : ∀ s, Smooth (A s)) {m : Channels → J → Mode}
    (hm : ∀ c j, Regular A (m c j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℝ, 0 < l → l ≤ 1 →
      ∃ d : Data, Represents A m l d ∧ ‖d‖ ≤ l^2 * B := by
  choose b hb hbound using fun c => defect_bound h (hm c)
  let B := ∑ c, b c
  have hB : 0 ≤ B := Finset.sum_nonneg fun c _ => hb c
  have hc : ∀ l, Continuous (scalar A m l) :=
    fun l => continuous_const.mul (defect_cont h (hm none) l)
  have hv : ∀ l, Continuous (vector A m l) :=
    fun l => toE3.continuous.comp (continuous_pi fun i => (defect_cont h (hm (some i)) l).neg)
  obtain ⟨C,hC,hc'⟩ := liftL2 hc (B := 8*b none) (by have := hb none; positivity)
    (fun l hl hl' x hx => by
      rw [Real.norm_eq_abs,scalar,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact (mul_le_mul_of_nonneg_left (hbound none l hl hl' x hx) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
        (by ring))
  obtain ⟨D,hD,hv'⟩ := liftL2 hv (B := ‖toE3.toContinuousLinearMap‖ * B) (by positivity)
    (fun l hl hl' x hx => by
      have hh : ‖fun i => -defect A (m (some i)) l x‖ ≤ l^2 * B := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        rw [norm_neg,Real.norm_eq_abs]
        exact (hbound (some i) l hl hl' x hx).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := b) (fun c _ => hb c) (Finset.mem_univ _)) (sq_nonneg _))
      exact (toE3.toContinuousLinearMap.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)))
  refine ⟨max C D,le_max_of_le_left hC,?_⟩
  intro l hl hl'
  obtain ⟨a,ha,ha'⟩ := hc' l hl hl'
  obtain ⟨v,hv,hv''⟩ := hv' l hl hl'
  refine ⟨(a,v),⟨ha,hv⟩,?_⟩
  rw [Prod.norm_def]
  exact max_le (ha'.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)))
    (hv''.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)))

end Wave3.Dust
