module

public import ym_mass_gap.opposite.residual

/-! Trial corrections on both sides. -/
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

variable {A B : Finset E} {f g : E → (E → SU2) → ℝ}

lemma remainder_reg (hs : Regular S) (hF : Regular F) (A : Finset E)
    (hf : ∀ e, Regular (f e)) : Regular (remainder S F A f) :=
  (hF.sub (regular_cont continuous_const)).sub
    (regular_sum A fun e => (hf e).sub (hs.cond (hf e) e))

lemma remainder_zero (hs : Regular S) (hF : Regular F) (A : Finset E)
    (hf : ∀ e, Regular (f e)) : gibbsExpect S (remainder S F A f) = 0 := by
  have h := trial_cov hs hF (regular_cont (continuous_const (y := (1:ℝ)))) (A:=A) hf
    (fun _ _ _ _ => rfl)
  simpa only [gibbsCov,mul_one,gibbsExpect_const hs.1 hs.2,sub_self] using h

theorem bilateral (hs : Regular S) (hF : Regular F) (hG : Regular G)
    (hf : ∀ e, Regular (f e)) (hg : ∀ e, Regular (g e))
    (off : ∀ e ∈ A, ∀ U u, G (Function.update U e u) = G U)
    (sep : ∀ e ∈ B, ∀ U u, remainder S F A f (Function.update U e u) = remainder S F A f U) :
    gibbsCov S F G =
      gibbsExpect S (fun U => remainder S G B g U * remainder S F A f U) := by
  rw [trial_cov hs hG (remainder_reg hs hF A hf) hg sep,
    ← trial_cov hs hF hG hf off,gibbsCov,remainder_zero hs hF A hf,mul_zero,sub_zero]
  simp_rw [mul_comm (G _)]

omit [Fintype E] [DecidableEq E] in
lemma Regular.abs (h : Regular F) : Regular (fun U => |F U|) := by
  obtain ⟨m,M,h⟩ := h
  exact ⟨continuous_abs.measurable.comp m,M,fun U => by rw [abs_abs]; exact h U⟩

omit [DecidableEq E] in
lemma gibbs_abs (hs : Regular S) (F : (E → SU2) → ℝ) :
    |gibbsExpect S F| ≤ gibbsExpect S (fun U => |F U|) := by
  unfold gibbsExpect
  have hp := (inv_pos.mpr (gibbsPartition_pos hs.1 hs.2)).le
  rw [abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [abs_mul,abs_of_nonneg (show 0 ≤ gibbsWeight S U from (exp_pos _).le)]

omit [DecidableEq E] in
lemma young (hs : Regular S) (hF : Regular F) (hG : Regular G) :
    2 * gibbsExpect S (fun U => F U * G U) ≤
      gibbsExpect S (fun U => F U ^ 2) + gibbsExpect S (fun U => G U ^ 2) := by
  have a := hF.mul hF
  have b := hG.mul hG
  have c := hF.mul hG
  have hi {H} (h : Regular H) := integrable_mul_gibbsWeight hs.1 hs.2 h.1 h.2
  simp_rw [sq,gibbsExpect,← mul_add, mul_left_comm (2:ℝ) (gibbsPartition S)⁻¹,
    ← integral_add (hi a) (hi b)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (gibbsPartition_pos hs.1 hs.2)).le
  rw [← integral_const_mul]
  apply integral_mono ((hi c).const_mul _) ((hi a).add (hi b))
  intro U
  dsimp
  nlinarith only [mul_nonneg (sq_nonneg (F U - G U)) (show 0 ≤ gibbsWeight S U from
    (exp_pos _).le)]

omit [DecidableEq E] in
lemma total_error (hs : Regular S) {X Y : I → (E → SU2) → ℝ}
    (hx : ∀ i, Regular (X i)) (hy : ∀ j, Regular (Y j)) :
    2 * (∑ i, ∑ j, |gibbsExpect S (fun U => Y j U * X i U)|) ≤
      gibbsExpect S (fun U => (∑ i, |X i U|)^2) +
      gibbsExpect S (fun U => (∑ j, |Y j U|)^2) := by
  apply le_trans _ (young hs (regular_sum Finset.univ fun i => (hx i).abs)
    (regular_sum Finset.univ fun j => (hy j).abs))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [expect_sum hs Finset.univ (fun i => regular_sum Finset.univ fun j =>
    (hx i).abs.mul (hy j).abs)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expect_sum hs Finset.univ (fun j => (hx i).abs.mul (hy j).abs)]
  refine Finset.sum_le_sum fun j _ => ?_
  apply (gibbs_abs hs _).trans
  simp_rw [abs_mul,mul_comm |Y j _|]
  exact le_rfl

end Abstract

variable {L t : ℕ} [NeZero L] [NeZero (2*t)] {I : Type} [Fintype I]

def errors (b : ℝ) (M : Observation (Spatial L) I) (x : Fin (2*t))
    (A : Finset (Link4 L (2*t))) (f : I → Link4 L (2*t) → Config4 L (2*t) → ℝ)
    (i : I) := remainder (wilsonAction4 b) (fun U => M.mask i (readAt x U)) A (f i)

def energySq (b : ℝ) (r : I → Config4 L (2*t) → ℝ) :=
  wilsonExpect4 L (2*t) b (fun U => (∑ i, |r i U|)^2)

/-- The near remainder must ignore the far update sites. No independence
between the two remainders is required. -/
theorem wilson_bilateral (b : ℝ) (ht : 0 < t) (M : Observation (Spatial L) I)
    (A B : Finset (Link4 L (2*t))) (away : ∀ e ∈ A, e ∉ sliceLinks L (middleAt t ht))
    (f g : I → Link4 L (2*t) → Config4 L (2*t) → ℝ)
    (hf : ∀ i e, Regular (f i e)) (hg : ∀ j e, Regular (g j e))
    (sep : ∀ i, ∀ e ∈ B, ∀ U u,
      errors b M 0 A f i (Function.update U e u) = errors b M 0 A f i U) :
    2 * macroScore M su2Haar (fullSlab L t b) ≤
      energySq b (errors b M 0 A f) + energySq b (errors b M (middleAt t ht) B g) := by
  let F := fun i (U : Config4 L (2*t)) => M.mask i (readAt 0 U)
  let G := fun j (U : Config4 L (2*t)) => M.mask j (readAt (middleAt t ht) U)
  have hF (i) : Regular (F i) := regular_cont ((M.cont i).comp (read_cont 0))
  have hG (j) : Regular (G j) := regular_cont ((M.cont j).comp (read_cont _))
  have hs : Regular (wilsonAction4 (L:=L) (T:=2*t) b) :=
    regular_cont (continuous_wilsonAction4 b)
  have blind (j : I) (e) (he : e ∈ A) (U) (u) : G j (Function.update U e u) = G j U := by
    refine congrArg (M.mask j) (slice_support fun a ha => ?_)
    exact Function.update_of_ne (by rintro rfl; exact away a he ha) _ _
  apply le_trans _ (total_error hs (fun i => remainder_reg hs (hF i) A (hf i))
    (fun j => remainder_reg hs (hG j) B (hg j)))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold macroScore discrimination
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (score_abs ((twins M).nn_mix _ _ _) ((twins M).nn_mix _ _ _)).trans
  rw [independent_mix M i j,← bilateral hs (hF i) (hG j) (hf i) (hg j) (blind j) (sep i),
    ← wilsonCov4_eq_gibbsCov]
  unfold wilsonCov4 F G
  rw [marked_wilson b ht (M.cont i) (M.cont j),near_avg b ht (M.cont i),far_avg b ht (M.cont j)]
  exact le_rfl

section Abstract
variable {E : Type} [Fintype E] [DecidableEq E]
  {S F : (E → SU2) → ℝ}

omit [Fintype E] in
lemma cond_blind {e d : E} (ne : d ≠ e)
    {C : E → E → ℝ} (var : HasSingleLinkVarBound S C e) (far : C e d = 0)
    (blind : ∀ U u, F (Function.update U d u) = F U) (U) (u : SU2) :
    singleLinkCond S e F (Function.update U d u) = singleLinkCond S e F U := by
  obtain ⟨c,hc⟩ := var d ne (Function.update U d u) U
    (fun x hx => Function.update_of_ne hx _ _)
  have eq (z : SU2) : exp (S (Function.update (Function.update U d u) e z)) =
      exp c * exp (S (Function.update U e z)) := by
    have h := hc z
    rw [far,zero_div,abs_nonpos_iff] at h
    rw [← exp_add]
    congr 1
    linarith
  have inv (z : SU2) : F (Function.update (Function.update U d u) e z) =
      F (Function.update U e z) := by
    rw [Function.update_comm ne,blind]
  unfold singleLinkCond singleLinkZ
  simp_rw [eq,inv,mul_left_comm (F _) (exp c),integral_const_mul]
  rw [mul_inv]
  calc
    _ = (exp c)⁻¹ * exp c * ((∫ z, exp (S (Function.update U e z)) ∂su2Haar)⁻¹ *
        ∫ z, F (Function.update U e z) * exp (S (Function.update U e z)) ∂su2Haar) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (exp_pos c).ne',one_mul]

end Abstract

variable {L t : ℕ} [NeZero L] [NeZero (2*t)] {I : Type} [Fintype I]

lemma separated (b : ℝ) (M : Observation (Spatial L) I)
    (A B : Finset (Link4 L (2*t))) (away : ∀ d ∈ B, d ∉ sliceLinks L 0)
    (gap : ∀ e ∈ A, ∀ d ∈ B, d ≠ e ∧ wilson4DMatrix |b| e d = 0)
    (f : I → Link4 L (2*t) → Config4 L (2*t) → ℝ)
    (locality : ∀ i, ∀ e ∈ A, ∀ d ∈ B, ∀ U u, f i e (Function.update U d u) = f i e U)
    (i : I) (d) (hd : d ∈ B) (U) (u) :
    errors b M 0 A f i (Function.update U d u) = errors b M 0 A f i U := by
  have q : readAt 0 (Function.update U d u) = readAt 0 U :=
    slice_support fun a ha => Function.update_of_ne (by rintro rfl; exact away a hd ha) _ _
  unfold errors remainder correction
  dsimp only
  rw [q]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have h := gap e he d hd
  have hv : HasSingleLinkVarBound (wilsonAction4 b) (wilson4DMatrix |b|) e := by
    rw [wilsonAction4_eq_weighted]
    exact hasSingleLinkVarBound_wilsonWeightedAction4 (fun _ _ => le_rfl) e
  rw [locality i e he d hd,cond_blind h.1 hv h.2 (locality i e he d hd)]



/-- A sufficient criterion at one physical mesh. The two estimates are
mean squares of the total absolute error, summed over outcomes before squaring. -/
theorem resolve_trials {b : ℝ} (ht : 0 < t) [NeZero (side t)]
    (M : Fine (su2 b) t I)
    (A B : Finset (Link4 (side t) (2*t)))
    (ha : ∀ e ∈ A, e ∉ sliceLinks (side t) (middleAt t ht))
    (hb : ∀ d ∈ B, d ∉ sliceLinks (side t) 0)
    (gap : ∀ e ∈ A, ∀ d ∈ B, d ≠ e ∧ wilson4DMatrix |b| e d = 0)
    (f g : I → Link4 (side t) (2*t) → Config4 (side t) (2*t) → ℝ)
    (hf : ∀ i e, Regular (f i e)) (hg : ∀ j e, Regular (g j e))
    (locality : ∀ i, ∀ e ∈ A, ∀ d ∈ B, ∀ U u, f i e (Function.update U d u) = f i e U)
    (near : energySq b (errors b M.obs 0 A f) ≤ (1/64)^2)
    (far : energySq b (errors b M.obs (middleAt t ht) B g) ≤ (1/64)^2) :
    Resolved (su2 b) su2Haar t := by
  refine ⟨I,inferInstance,M,?_⟩
  have h := wilson_bilateral b ht M.obs A B ha f g hf hg
    (separated b M.obs A B hb gap f locality)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  exact h.trans ((add_le_add near far).trans (by norm_num))

end YMMassGap.Opposite
