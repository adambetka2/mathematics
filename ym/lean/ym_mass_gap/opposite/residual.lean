module

public import ym_mass_gap.opposite.local_limit

/-! A signed trial function for each link away from the second slice.
No contraction assumption or restriction on the coupling. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus

section Abstract
variable {E : Type} [Fintype E] [DecidableEq E]
  {S F G : (E → SU2) → ℝ} {I : Type} [Fintype I]

def Regular (F : (E → SU2) → ℝ) :=
  Measurable F ∧ ∃ M : ℝ, ∀ U, |F U| ≤ M

omit [DecidableEq E] in
lemma regular_cont (cf : Continuous F) : Regular F := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image cf.abs.continuousOn
  exact ⟨cf.measurable,M,fun U => hM (Set.mem_image_of_mem _ (Set.mem_univ U))⟩

omit [Fintype E] [DecidableEq E] in
lemma Regular.mul (hf : Regular F) (hg : Regular G) : Regular (fun U => F U * G U) := by
  obtain ⟨a,m,hm⟩ := hf
  obtain ⟨b,n,hn⟩ := hg
  exact ⟨a.mul b,m*n,fun U => by rw [abs_mul]; exact mul_le_mul (hm U) (hn U) (abs_nonneg _) ((abs_nonneg _).trans (hm U))⟩

omit [Fintype E] [DecidableEq E] in
lemma Regular.sub (hf : Regular F) (hg : Regular G) : Regular (fun U => F U - G U) := by
  obtain ⟨a,m,hm⟩ := hf
  obtain ⟨b,n,hn⟩ := hg
  exact ⟨a.sub b,m+n,fun U => (abs_sub _ _).trans (add_le_add (hm U) (hn U))⟩

omit [Fintype E] in
lemma Regular.cond (hs : Regular S) (hf : Regular F) (e : E) :
    Regular (singleLinkCond S e F) := by
  obtain ⟨mf,m,h⟩ := hf
  exact ⟨measurable_singleLinkCond hs.1 mf e,m,abs_singleLinkCond_le hs.1 hs.2 mf h e⟩

omit [Fintype E] [DecidableEq E] in
lemma regular_sum {J : Type} (A : Finset J) {f : J → (E → SU2) → ℝ}
    (h : ∀ i, Regular (f i)) : Regular (fun U => ∑ i ∈ A, f i U) := by
  choose m hm using fun i => (h i).2
  exact ⟨Finset.measurable_fun_sum _ fun i _ => (h i).1,∑ i ∈ A, m i,
    fun U => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hm i U)⟩

omit [DecidableEq E] in
lemma expect_sum (hs : Regular S) {J : Type} (A : Finset J) {f : J → (E → SU2) → ℝ}
    (h : ∀ i, Regular (f i)) :
    gibbsExpect S (fun U => ∑ i ∈ A, f i U) = ∑ i ∈ A, gibbsExpect S (f i) := by
  unfold gibbsExpect
  simp_rw [Finset.sum_mul, integral_finsetSum A (fun i _ =>
    integrable_mul_gibbsWeight hs.1 hs.2 (h i).1 (h i).2),Finset.mul_sum]

def correction (S : (E → SU2) → ℝ) (A : Finset E) (f : E → (E → SU2) → ℝ)
    (U : E → SU2) := ∑ e ∈ A, (f e U - singleLinkCond S e (f e) U)

lemma annihilate (hs : Regular S) (hg : Regular G)
    {A : Finset E} {f : E → (E → SU2) → ℝ} (hf : ∀ e, Regular (f e))
    (off : ∀ e ∈ A, ∀ U u, G (Function.update U e u) = G U) :
    gibbsExpect S (fun U => correction S A f U * G U) = 0 := by
  have hc := fun e => hs.cond (hf e) e
  unfold correction
  simp_rw [Finset.sum_mul]
  rw [expect_sum hs A (fun e => ((hf e).sub (hc e)).mul hg)]
  refine Finset.sum_eq_zero fun e he => ?_
  simp_rw [sub_mul]
  have a := (hf e).mul hg
  have c := (hc e).mul hg
  rw [gibbsExpect_sub hs.1 hs.2 a.1 a.2 c.1 c.2,
    gibbsExpect_singleLinkCond_mul hs.1 hs.2 (hf e).1 (hf e).2 hg.1 hg.2 e (off e he),
    sub_self]

def remainder (S F : (E → SU2) → ℝ) (A : Finset E) (f : E → (E → SU2) → ℝ)
    (U : E → SU2) := F U - gibbsExpect S F - correction S A f U

lemma trial_cov (hs : Regular S) (hF : Regular F) (hG : Regular G)
    {A : Finset E} {f : E → (E → SU2) → ℝ} (hf : ∀ e, Regular (f e))
    (off : ∀ e ∈ A, ∀ U u, G (Function.update U e u) = G U) :
    gibbsExpect S (fun U => remainder S F A f U * G U) = gibbsCov S F G := by
    have hc : Regular (correction S A f) :=
      regular_sum A fun e => (hf e).sub (hs.cond (hf e) e)
    have c := hc.mul hG
    have a := hF.mul hG
    have b := (regular_cont (continuous_const (y := gibbsExpect S F))).mul hG
    unfold remainder gibbsCov
    simp_rw [sub_mul]
    rw [gibbsExpect_sub hs.1 hs.2 (a.sub b).1 (a.sub b).2 c.1 c.2,
      annihilate hs hG hf off,sub_zero,
      gibbsExpect_sub hs.1 hs.2 a.1 a.2 b.1 b.2,gibbsExpect_const_mul]

lemma trial_bound (hs : Regular S) (hF : Regular F)
    {A : Finset E} {f : E → (E → SU2) → ℝ} (hf : ∀ e, Regular (f e))
    {g : I → (E → SU2) → ℝ} (hg : ∀ j, Regular (g j))
    (nn : ∀ j U, 0 ≤ g j U) (total : ∀ U, ∑ j, g j U = 1)
    (off : ∀ j, ∀ e ∈ A, ∀ U u, g j (Function.update U e u) = g j U) :
    ∑ j, |gibbsCov S F (g j)| ≤ gibbsExpect S (fun U => |remainder S F A f U|) := by
  let R := remainder S F A f
  have hc : Regular (correction S A f) :=
    regular_sum A fun e => (hf e).sub (hs.cond (hf e) e)
  have ht : Regular (fun U => F U - gibbsExpect S F) :=
    hF.sub (regular_cont continuous_const)
  have hr : Regular R := ht.sub hc
  have ra : Regular (fun U => |R U|) := by
    obtain ⟨m,M,h⟩ := hr
    exact ⟨continuous_abs.measurable.comp m,M,fun U => by rw [abs_abs]; exact h U⟩
  have iden : (fun U => |remainder S F A f U|) = fun U => ∑ j, |R U| * g j U := by
    funext U
    rw [← Finset.mul_sum,total,mul_one]
  rw [iden,expect_sum hs Finset.univ (fun j => ra.mul (hg j))]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← trial_cov hs hF (hg j) hf (off j)]
  unfold gibbsExpect
  have hp := (inv_pos.mpr (gibbsPartition_pos hs.1 hs.2)).le
  rw [abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [abs_mul,abs_mul,abs_of_nonneg (nn j U),abs_of_nonneg (show 0 ≤ gibbsWeight S U from
    (exp_pos _).le)]

end Abstract

lemma score_abs {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    score p q ≤ |p-q| := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · simp [score,← h,abs_nonneg]
  rw [score,div_le_iff₀ h,← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

variable {L t : ℕ} [NeZero L] [NeZero (2*t)] {I : Type} [Fintype I]

/-- Bounded measurable trials may use the whole field. A correction at a
link outside the far slice is invisible to every far observable. -/
theorem wilson_trial (b : ℝ) (ht : 0 < t) (M : Observation (Spatial L) I)
    (A : Finset (Link4 L (2*t))) (away : ∀ e ∈ A, e ∉ sliceLinks L (middleAt t ht))
    (f : I → Link4 L (2*t) → Config4 L (2*t) → ℝ) (hf : ∀ i e, Regular (f i e)) :
    macroScore M su2Haar (fullSlab L t b) ≤
      ∑ i, wilsonExpect4 L (2*t) b (fun U =>
        |remainder (wilsonAction4 b) (fun W => M.mask i (readAt 0 W)) A (f i) U|) := by
  unfold macroScore discrimination
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  let F := fun U : Config4 L (2*t) => M.mask i (readAt 0 U)
  let g := fun j (U : Config4 L (2*t)) => M.mask j (readAt (middleAt t ht) U)
  have blind (j : I) (e) (he : e ∈ A) (U) (u) : g j (Function.update U e u) = g j U := by
    refine congrArg (M.mask j) (slice_support fun a ha => ?_)
    exact Function.update_of_ne (by rintro rfl; exact away a he ha) _ _
  have bound := trial_bound (regular_cont (continuous_wilsonAction4 b))
    (F:=F) (regular_cont ((M.cont i).comp (read_cont 0))) (hf i)
    (g:=g) (fun j => regular_cont ((M.cont j).comp (read_cont _)))
    (fun j _ => M.nn j _) (fun _ => M.total _) blind
  apply le_trans _ bound
  refine Finset.sum_le_sum fun j _ => ?_
  apply (score_abs ((twins M).nn_mix _ _ _) ((twins M).nn_mix _ _ _)).trans
  rw [independent_mix M i j,← wilsonCov4_eq_gibbsCov]
  unfold wilsonCov4 F g
  rw [marked_wilson b ht (M.cont i) (M.cont j),near_avg b ht (M.cont i),far_avg b ht (M.cont j)]
  exact le_rfl

end YMMassGap.Opposite
