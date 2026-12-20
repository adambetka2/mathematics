module

public import ym_mass_gap.path_loss.layers

/-! Exact exterior predictions by averaging the erased links against the
interacting Wilson density. No hypotheses about Markov convergence,
translation covariance, or continuum spectral positivity are used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {s r : Finset (Link4 L T)}

def move (s : Finset (Link4 L T)) (U V : Config4 L T) : Config4 L T :=
  fun e => if e ∈ s then V e * U e else U e

def average (s : Finset (Link4 L T)) (F : Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  ∫ V, F (move s U V) ∂configHaar4 L T

omit [NeZero L] [NeZero T] in
lemma move_meas (s : Finset (Link4 L T)) :
    Measurable (Function.uncurry (move s)) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ s
  · simp only [Function.uncurry,move,he,ite_true]
    exact ((measurable_pi_apply e).comp measurable_snd).mul
      ((measurable_pi_apply e).comp measurable_fst)
  · simp only [Function.uncurry,move,he,ite_false]
    exact (measurable_pi_apply e).comp measurable_fst

omit [NeZero L] [NeZero T] in
lemma mean_obs (s : Finset (Link4 L T)) (hf : Observable F) : Observable (average s F) := by
  obtain ⟨C,c⟩ := hf.2
  refine ⟨((hf.1.comp (move_meas s)).stronglyMeasurable.integral_prod_right'
    (ν:=configHaar4 L T)).measurable, C,fun U => ?_⟩
  have p := norm_integral_le_of_norm_le_const (μ:=configHaar4 L T)
    (f:=fun V => F (move s U V)) (C:=C)
    (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; apply c)
  simpa only [average,Real.norm_eq_abs,probReal_univ,mul_one] using p

omit [NeZero L] [NeZero T] in
lemma mean_blind (he : e ∈ s) (F : Config4 L T → ℝ) : Blind e (average s F) := by
  intro g U
  let v : Config4 L T := fun j => if j = e then g else 1
  have eq (V) : move s (singleLinkMul e g U) V = move s U (piMulEquiv 1 v V) := by
    funext j
    by_cases hj : j = e
    · subst j
      simp [move,singleLinkMul,he,piMulEquiv,v,mul_assoc]
    · simp [move,singleLinkMul,hj,piMulEquiv,v]
  unfold average
  simp_rw [eq]
  exact (measurePreserving_piHaar_mul 1 v).integral_comp' (fun V => F (move s U V))

omit [NeZero L] [NeZero T] in
lemma fixed (out : ∀ e ∈ s, Blind e F) (U V : Config4 L T) : F (move s U V) = F U := by
  induction s using Finset.induction_on with
  | empty => simp [show move ∅ U V = U from funext (fun e => by simp [move])]
  | @insert e s he ih =>
    have eq : move (insert e s) U V = singleLinkMul e (V e) (move s U V) := by
      funext j
      by_cases hj : j = e
      · subst j
        simp [move,singleLinkMul,he]
      · simp [move,singleLinkMul,hj]
    rw [eq,out e (mem_insert_self _ _)]
    exact ih fun i hi => out _ (mem_insert_of_mem hi)

omit [NeZero L] [NeZero T] in
lemma integral_mean (s : Finset (Link4 L T)) (hf : Observable F) :
    (∫ U, average s F U ∂configHaar4 L T) = ∫ U, F U ∂configHaar4 L T := by
  let μ := configHaar4 L T
  have int : Integrable (Function.uncurry (fun U V => F (move s U V))) (μ.prod μ) := by
    obtain ⟨C,c⟩ := hf.2
    exact Integrable.of_bound (hf.1.comp (move_meas s)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact c _)
  have inv (V : Config4 L T) :
      (∫ U, F (move s U V) ∂μ) = ∫ U, F U ∂μ := by
    let m : Config4 L T := fun e => if e ∈ s then V e else 1
    have eq (U) : move s U V = piMulEquiv m 1 U := by
      funext e
      by_cases he : e ∈ s <;> simp [move,m,piMulEquiv,he]
    simp_rw [eq]
    exact (measurePreserving_piHaar_mul m 1).integral_comp' F
  unfold average
  refine (integral_integral_swap int).trans ?_
  simp_rw [inv]
  simp [μ]

omit [NeZero L] [NeZero T] in
lemma pull (out : ∀ e ∈ s, Blind e G) (F : Config4 L T → ℝ) (U : Config4 L T) :
    average s (fun V => G V * F V) U = G U * average s F U := by
  simp only [average,fixed out,integral_const_mul]

lemma weight_observable (b : ℝ) : Observable (wilsonWeight4 (L:=L) (T:=T) b) := by
  refine ⟨(continuous_wilsonAction4 b).measurable.exp,
    exp (|b| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ):ℝ)),fun U => ?_⟩
  rw [wilsonWeight4,abs_of_pos (exp_pos _),exp_le_exp]
  exact (le_abs_self _).trans (wilsonAction4_abs_le b U)

def predict (b : ℝ) (s : Finset (Link4 L T)) (F : Config4 L T → ℝ) (U : Config4 L T) :=
  average s (fun V => F V * wilsonWeight4 b V) U / average s (wilsonWeight4 b) U

lemma predict_blind (b : ℝ) (F : Config4 L T → ℝ) (he : e ∈ s) :
    Blind e (predict b s F) := by
  intro g U
  rw [predict,predict,mean_blind he _ g U,mean_blind he _ g U]

lemma weight_floor (b : ℝ) (s : Finset (Link4 L T)) :
    ∃ c : ℝ, 0 < c ∧ ∀ U, c ≤ average s (wilsonWeight4 b) U := by
  let c := exp (-(|b| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ):ℝ)))
  refine ⟨c,exp_pos _,fun U => ?_⟩
  obtain ⟨M,hM⟩ := (weight_observable (L:=L) (T:=T) b).2
  have me : Measurable (move s U) :=
    (move_meas s).comp (measurable_const.prodMk measurable_id)
  have ok : Integrable (fun V => wilsonWeight4 b (move s U V)) (configHaar4 L T) :=
    Integrable.of_bound ((weight_observable b).1.comp me).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hM _)
  have bound (V : Config4 L T) : c ≤ wilsonWeight4 b (move s U V) :=
    exp_le_exp.mpr (neg_le.mpr ((neg_le_abs _).trans (wilsonAction4_abs_le b _)))
  simpa only [average,integral_const,probReal_univ,one_smul] using
    (integral_mono (integrable_const c) ok bound)

lemma pred_obs (b : ℝ) (s : Finset (Link4 L T)) (hf : Observable F) :
    Observable (predict b s F) := by
  have n := mean_obs s (hf.mul (weight_observable b))
  have w := mean_obs s (weight_observable b)
  obtain ⟨M,hM⟩ := n.2
  obtain ⟨c,cp,hc⟩ := weight_floor b s
  refine ⟨n.1.div w.1,M/c,fun U => ?_⟩
  rw [predict,abs_div,abs_of_pos (cp.trans_le (hc U))]
  exact div_le_div₀ ((abs_nonneg _).trans (hM U)) (hM U) cp (hc U)

end YMMassGap.PathLoss
