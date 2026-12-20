module

public import ym_mass_gap.angular.profile

/-! Any one-link angular displacement of a prediction residual is controlled
by its original Wilson norm, with a price depending on angular degree. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {i : Fin 3} {m : ℕ}

omit [NeZero L] [NeZero T] in
lemma add_obs (hf : Observable F) (hg : Observable G) :
    Observable (fun U => F U + G U) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨c,hc⟩ := hg.2
  exact ⟨hf.1.add hg.1,a+c,fun U =>
    (abs_add_le _ _).trans (add_le_add (ha U) (hc U))⟩

omit [NeZero L] [NeZero T] in
lemma sq_obs (hf : Observable F) : Observable (fun U => (F U)^2) := by
  simp only [sq]
  exact hf.mul hf

lemma add_exp (b : ℝ) (hf : Observable F) (hg : Observable G) :
    wilsonExpect4 L T b (fun U => F U + G U) =
      wilsonExpect4 L T b F + wilsonExpect4 L T b G :=
  gibbsExpect_add (continuous_wilsonAction4 b).measurable ⟨_,wilsonAction4_abs_le b⟩
    hf.1 hf.2 hg.1 hg.2

lemma mono_exp (b : ℝ) (hf : Observable F) (hg : Observable G) (h : ∀ U, F U ≤ G U) :
    wilsonExpect4 L T b F ≤ wilsonExpect4 L T b G :=
  mul_le_mul_of_nonneg_left (integral_mono (hf.int b) (hg.int b) fun U =>
    mul_le_mul_of_nonneg_right (h U) (exp_pos _).le) (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)

lemma sum_exp (b : ℝ) (H : ℕ → Config4 L T → ℝ) (hH : ∀ j, Observable (H j)) (n : ℕ) :
    Observable (fun U => ∑ j ∈ range n, H j U) ∧
    wilsonExpect4 L T b (fun U => ∑ j ∈ range n, H j U) =
      ∑ j ∈ range n, wilsonExpect4 L T b (H j) := by
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact ⟨.const _,expect_const _ _⟩
  | succ n ih =>
    simp only [sum_range_succ]
    exact ⟨add_obs ih.1 (hH n), by rw [add_exp b ih.1 (hH n), ih.2]⟩

/-- A predictor independent of the chosen link may see every other link. -/
def Blind (e : Link4 L T) (G : Config4 L T → ℝ) : Prop :=
  ∀ (g : SU2) U, G (singleLinkMul e g U) = G U

omit [NeZero L] [NeZero T] in
theorem off_time (h : OffTime e.1.2.2.2 G) : Blind e G := by
  intro g U
  apply h
  intro j hj
  have ne : j ≠ e := fun a => hj (by rw [a])
  simp [singleLinkMul, ne]

/-- Mean square prediction error. -/
def error (b : ℝ) (F G : Config4 L T → ℝ) :=
  wilsonExpect4 L T b (fun U => (F U - G U)^2)

lemma error_nonneg (b : ℝ) (F G : Config4 L T → ℝ) : 0 ≤ error b F G :=
  mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
    (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le))

theorem small_loss (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (i : Fin 3)
    {t a : ℝ} (ha : 0 ≤ a) (hc : 2 * (1 - cos t) ≤ a^2)
    (hf : Observable F) (hg : Observable G) (h : Blind e G) :
    wilsonExpect4 L T b (loss e i F G t) ≤ exp (6*a*b) * error b F G := by
  have eq : SU2.normTrace (rotPath i t) = cos t := by simp [SU2.normTrace,rotPath]
  have r := local_change hL hT hb e (rotPath i t) ha (eq.symm ▸ hc : 2*(1-SU2.normTrace (rotPath i t)) ≤ a^2)
    (sq_obs (hf.sub hg)) (fun _ => sq_nonneg _)
  simp_rw [h _ _] at r
  exact r

def factor (m k : ℕ) (a b : ℝ) : ℝ :=
  3 ^ (2*(2*m+2)*k) * ((↑(2*m+2+1 : ℕ)) * (2 * exp (6*a*b)))

/-- The box and the number of links on which F and G depend do not enter.
The rotation can be far outside the original arc. -/
theorem Band.continue_loss (h : Band e i m F)
    (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (hg : Observable G) (out : Blind e G)
    {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2) (φ : ℝ) :
    wilsonExpect4 L T b (loss e i F G φ) ≤ factor m k a b * error b F G := by
  let d := 2*m+2
  let t := angle d k φ
  let H := fun j U => loss e i F G (t j) U + loss e i F G (-t j) U
  have obs (θ : ℝ) : Observable (loss e i F G θ) :=
    sq_obs ((rotated hf e _).sub hg)
  have both (j : ℕ) : Observable (H j) := add_obs (obs _) (obs _)
  obtain ⟨hS,sum⟩ := sum_exp b H both (d+1)
  have each (j : ℕ) (hj : j ∈ range (d+1)) :
      wilsonExpect4 L T b (H j) ≤ 2 * (exp (6*a*b) * error b F G) := by
    have hc : 2 * (1 - cos (t j)) ≤ a^2 :=
      (arc (d:=d) (by unfold d; omega) (Nat.le_of_lt_succ (mem_range.mp hj)) k φ).2.trans hk
    unfold H
    rw [add_exp b (obs _) (obs _), two_mul]
    exact add_le_add (small_loss hL hT hb i ha hc hf hg out)
      (small_loss hL hT hb i ha (by rw [cos_neg]; exact hc) hf hg out)
  refine (mono_exp b (obs φ) ((Observable.const (3 ^ (2*d*k))).mul hS)
    (fun U => h.loss_bound G U k φ)).trans ?_
  rw [Holonomy.expect_mul,sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum each) (by positivity : 0 ≤ (3:ℝ)^(2*d*k))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold factor d
  exact le_of_eq (by ring)

end YMMassGap.Angular
