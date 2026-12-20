module

public import ym_mass_gap.path_loss.pairing

/-! Exact suppression through disjoint cuts in the interacting four-dimensional
Wilson measure. The paths in different terms need not make the same choices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {ι : Type*} {I : Finset ι} {S : ι → Finset (Link4 L T)}
variable {a : ι → Link4 L T → ℝ} {r : ι → ℝ} {t : ℝ}

lemma keep_nonneg {K : ℝ} (hk : 0 ≤ K) (x : ℝ) : 0 ≤ keep K x :=
  div_nonneg hk (add_nonneg hk (sq_nonneg _))

/-- Successively replace the exterior test, preserving the signal exactly
while reducing its squared norm. There is no independence hypothesis. -/
theorem layers (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (ht : 12*b*(1-cos t) ≤ 1) (hf : Observable F) (hg : Observable G)
    (sep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∀ e ∈ S i, ∀ j ∈ S k, Apart e j)
    (out : ∀ i ∈ I, ∀ e ∈ S i, Blind e G)
    (hr : ∀ i ∈ I, r i ≠ 0)
    (eq : ∀ i ∈ I, responseSum (S i) (a i) t F = fun U => r i * F U) :
    pair b G F ^ 2 ≤ (∏ i ∈ I, keep (budget (S i) (a i)) (r i)) * pair b G G * pair b F F := by
  classical
  induction I using Finset.induction_on generalizing G with
  | empty => simpa only [prod_empty,one_mul] using cauchy b hg hf
  | @insert j I hj ih =>
    let W := trial b (S j) (a j) t (r j) G
    have mem : j ∈ insert j I := mem_insert_self _ _
    have rest : ∀ i ∈ I, i ∈ insert j I := fun _ h => mem_insert_of_mem h
    have blind : ∀ i ∈ I, ∀ e ∈ S i, Blind e W := by
      intro i hi e he
      exact trial_blind hL hT b _ t _ (out i (rest i hi) e he)
        (sep i (rest i hi) j mem (fun eq => hj (eq ▸ hi)) e he)
    have p := ih (trial_obs b (S j) (a j) t (r j) hg)
      (fun i hi k hk => sep i (rest i hi) k (rest k hk))
      blind (fun i hi => hr i (rest i hi)) (fun i hi => eq i (rest i hi))
    have step := trial_bound hL hT hb (hr j mem) (a j) ht hg (out j mem)
    rw [trial_pair b (hr j mem) hf hg (out j mem) (eq j mem)] at p
    rw [prod_insert hj]
    refine p.trans (mul_le_mul_of_nonneg_right ?_ (pair_pos _ _))
    rw [mul_comm (keep _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left step
      (prod_nonneg fun i _ => keep_nonneg (budget_nonneg _ _) _)

def angleAt (b : ℝ) := arccos (1 - 1/(12*(1+b)))

def unitHit (b : ℝ) := 1/(6*(1+b))

lemma hit_pos (hb : 0 ≤ b) : 0 < unitHit b := by unfold unitHit; positivity

lemma angle_value (hb : 0 ≤ b) : 2*(1-cos (angleAt b)) = unitHit b := by
  have hp : 0 < 12*(1+b) := by positivity
  have w : 1/(12*(1+b)) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  rw [angleAt,cos_arccos (by linarith) (by linarith [one_div_pos.mpr hp])]
  unfold unitHit
  field_simp
  ring

lemma angle_budget (hb : 0 ≤ b) : 12*b*(1-cos (angleAt b)) ≤ 1 := by
  have p := angle_value hb
  have w : 6*b*unitHit b ≤ 1 := by
    unfold unitHit
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  linarith only [congrArg (fun z => 6*b*z) p,w]

/-- At each layer each summand uses one link linearly and is blind to all
the other links in that layer. Arbitrary coefficients outside are allowed. -/
def Crosses (s : Finset (Link4 L T)) (F : Config4 L T → ℝ) : Prop :=
  ∃ e ∈ s, (∃ C, linearAt e F C) ∧ ∀ j ∈ s, j ≠ e → Blind j F

omit [NeZero L] [NeZero T] in
lemma Crosses.hit_once {s : Finset (Link4 L T)} (h : Crosses s F) (hb : 0 ≤ b) :
    responseSum s (fun _ => 1) (angleAt b) F = fun U => unitHit b * F U := by
  obtain ⟨e,he,⟨C,hC⟩,out⟩ := h
  funext U
  rw [responseSum,sum_eq_single_of_mem e he]
  · rw [hit,hC.trig,hC.trig,cos_neg,sin_neg,← angle_value hb]
    ring
  · intro j hj ne
    rw [hit,out j hj ne,out j hj ne]
    ring

omit [NeZero L] [NeZero T] in
theorem superpose_once {κ : Type*} {J : Finset κ} {s : Finset (Link4 L T)}
    {V : κ → Config4 L T → ℝ} (h : ∀ j ∈ J, Crosses s (V j)) (hb : 0 ≤ b) :
    responseSum s (fun _ => 1) (angleAt b) (superpose J V) =
      fun U => unitHit b * superpose J V U := by
  funext U
  have eq (e : Link4 L T) : hit e (angleAt b) (superpose J V) U =
      ∑ j ∈ J, hit e (angleAt b) (V j) U := by
    simp only [hit,superpose,mul_sum,sum_sub_distrib]
  simp only [responseSum,eq,one_mul]
  rw [sum_comm]
  unfold superpose
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by
    simpa only [responseSum,one_mul] using congrFun ((h j hj).hit_once hb) U

def widthCost (b : ℝ) (w : ℕ) := 1 + 3456 * (1+b)^2 * w

omit [NeZero L] [NeZero T] in
lemma keep_width (hb : 0 ≤ b) (s : Finset (Link4 L T)) {w : ℕ} (hw : s.card ≤ w) :
    keep (budget s (fun _ => 1)) (unitHit b) ≤ 1 - 1 / widthCost b w := by
  have hs : (s.card:ℝ) ≤ w := by exact_mod_cast hw
  have eq : budget s (fun _ => 1) = 96*s.card := by simp [budget]
  rw [eq]
  unfold keep unitHit widthCost
  have h : 0 ≤ (s.card:ℝ) := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (1+b))]

omit [NeZero L] [NeZero T] in
lemma keep_exp (hb : 0 ≤ b) (s : Finset (Link4 L T)) {w : ℕ} (hw : s.card ≤ w) :
    keep (budget s (fun _ => 1)) (unitHit b) ≤ exp (-(1 / widthCost b w)) :=
  (keep_width hb s hw).trans (by linarith only [add_one_le_exp (-(1 / widthCost b w))])

/-- No factor counting the number of paths. Different layers may have
different sizes, with an explicit suppression proportional to inverse width. -/
theorem paths (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {κ : Type*} {J : Finset κ} {V : κ → Config4 L T → ℝ} {w : ι → ℕ}
    (obs : ∀ j ∈ J, Observable (V j)) (hg : Observable G)
    (sep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∀ e ∈ S i, ∀ j ∈ S k, Apart e j)
    (out : ∀ i ∈ I, ∀ e ∈ S i, Blind e G) (size : ∀ i ∈ I, (S i).card ≤ w i)
    (cross : ∀ i ∈ I, ∀ j ∈ J, Crosses (S i) (V j)) :
    pair b G (superpose J V) ^ 2 ≤ exp (-(∑ i ∈ I, 1 / widthCost b (w i))) *
      pair b G G * pair b (superpose J V) (superpose J V) := by
  have h := layers hL hT hb (angle_budget hb) (superpose_obs obs) hg sep out
    (a:=fun _ _ => 1) (r:=fun _ => unitHit b)
    (fun _ _ => (hit_pos hb).ne') (fun i hi => superpose_once (cross i hi) hb)
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (pair_pos _ _)) (pair_pos _ _))
  rw [← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => keep_nonneg (budget_nonneg _ _) _)
    (fun i hi => keep_exp hb (S i) (size i hi))

end YMMassGap.PathLoss
