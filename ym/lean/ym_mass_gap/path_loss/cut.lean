module

public import ym_mass_gap.path_loss.rotation

/-! The adjoint response of a cut costs the sum of the squared weights.
Neighboring links in the cut are allowed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {s : Finset (Link4 L T)} {a : Link4 L T → ℝ} {t : ℝ}

/-- Distinct links with no influence of the first on the second staple. -/
def Apart (e j : Link4 L T) : Prop :=
  e ≠ j ∧ ∀ g U, stapleSum4 (singleLinkMul e g U) j = stapleSum4 U j

lemma Apart.blind (hL : 2 ≤ L) (hT : 2 ≤ T) (h : Apart e j)
    (b t : ℝ) (out : Blind e G) : Blind e (score b j t G) := by
  intro g U
  have act (V : Config4 L T) : wilsonAction4 b V = b * wilsonAction4 1 V := by
    simp [wilsonAction4]
  have atj : singleLinkMul e g U j = U j := by simp [singleLinkMul,Ne.symm h.1]
  have p (v : SU2) : shiftRatio b j v (singleLinkMul e g U) = shiftRatio b j v U := by
    unfold shiftRatio
    simp only [act,wilsonAction4_singleLinkMul hL hT j v,linkPlaqSum4,atj,h.2 g U]
    congr 1
    ring
  simp only [score,weighted,out g U,p]

lemma score_null (b t : ℝ) (hg : Observable G) (hh : Observable H)
    (out : Blind e G) (ext : Blind e H) :
    pair b (score b e t G) H = 0 := by
  rw [score_pair b t hh hg out]
  have z : hit e t H = fun _ => 0 := by
    funext U
    rw [hit,ext,ext]
    ring
  rw [z]
  simp [pair,Holonomy.expect_const]

lemma score_orthogonal (hL : 2 ≤ L) (hT : 2 ≤ T) (h : Apart e j)
    (b t : ℝ) (hg : Observable G) (out : Blind e G) :
    pair b (score b e t G) (score b j t G) = 0 :=
  score_null b t hg (score_obs b j t hg) out (h.blind hL hT b t out)

def responseSum (s : Finset (Link4 L T)) (a : Link4 L T → ℝ) (t : ℝ)
    (F : Config4 L T → ℝ) (U : Config4 L T) :=
  ∑ e ∈ s, a e * hit e t F U

def scoreSum (b : ℝ) (s : Finset (Link4 L T)) (a : Link4 L T → ℝ) (t : ℝ)
    (G : Config4 L T → ℝ) (U : Config4 L T) :=
  ∑ e ∈ s, a e * score b e t G U

def budget (s : Finset (Link4 L T)) (a : Link4 L T → ℝ) := 96 * ∑ e ∈ s, (a e)^2

lemma sum_obs (b : ℝ) (s : Finset (Link4 L T)) (a : Link4 L T → ℝ) (t : ℝ)
    (hg : Observable G) : Observable (scoreSum b s a t G) :=
  superpose_obs (H:=fun e U => a e * score b e t G U) (I:=s) fun e _ =>
    (Observable.const _).mul (score_obs b e t hg)

lemma split_pair (b : ℝ) (s : Finset (Link4 L T)) (a : Link4 L T → ℝ) (t : ℝ)
    (hg : Observable G) (hh : Observable H) :
    pair b (scoreSum b s a t G) H = ∑ e ∈ s, a e * pair b (score b e t G) H := by
  unfold scoreSum
  rw [(Angular.sum_pair b s (fun e U => a e * score b e t G U)
    (fun e => (Observable.const _).mul (score_obs b e t hg)) hh).2]
  simp only [pair_scale]

theorem cut_pair (b : ℝ) (a : Link4 L T → ℝ) (t : ℝ)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G) :
    pair b (scoreSum b s a t G) F = pair b (responseSum s a t F) G := by
  rw [split_pair b s a t hg hf]
  unfold responseSum
  rw [(Angular.sum_pair b s (fun e U => a e * hit e t F U)
    (fun e => (Observable.const _).mul (hit_obs e t hf)) hg).2]
  exact sum_congr rfl fun e he => by rw [pair_scale,score_pair b t hf hg (out e he)]

lemma cut_null (b : ℝ) (a : Link4 L T → ℝ) (t : ℝ)
    (hg : Observable G) (hh : Observable H)
    (out : ∀ e ∈ s, Blind e G) (ext : ∀ e ∈ s, Blind e H) :
    pair b (scoreSum b s a t G) H = 0 := by
  rw [split_pair b s a t hg hh]
  exact sum_eq_zero fun e he => by rw [score_null b t hg hh (out e he) (ext e he),mul_zero]

lemma one_color (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (hs : Separate s)
    (a : Link4 L T → ℝ) (ht : 12*b*(1-cos t) ≤ 1) (hg : Observable G)
    (out : ∀ e ∈ s, Blind e G) :
    pair b (scoreSum b s a t G) (scoreSum b s a t G) ≤
      8 * (∑ e ∈ s, (a e)^2) * pair b G G := by
  rw [split_pair b s a t hg (sum_obs b s a t hg),mul_sum,sum_mul]
  refine sum_le_sum fun e he => ?_
  rw [pair_symm,split_pair b s a t hg (score_obs b e t hg),sum_eq_single_of_mem e he]
  · linarith only [mul_le_mul_of_nonneg_left (score_square hL hT hb ht hg (out e he))
      (sq_nonneg (a e))]
  · intro j hj ne
    rw [score_orthogonal hL hT ⟨ne,hs j hj e he ne⟩ b t hg (out j hj),mul_zero]

/-- Width is paid only once, regardless of spatial overlap and signs. -/
theorem cut_cost (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (a : Link4 L T → ℝ) (ht : 12*b*(1-cos t) ≤ 1) (hg : Observable G)
    (out : ∀ e ∈ s, Blind e G) :
    pair b (scoreSum b s a t G) (scoreSum b s a t G) ≤ budget s a * pair b G G := by
  let S := fun c => s.filter (fun e => color e = c)
  let Z := scoreSum b s a t G
  let V := fun c => scoreSum b (S c) a t G
  have hz : Observable Z := sum_obs b s a t hg
  have hv (c) : Observable (V c) := sum_obs b (S c) a t hg
  have split : (∑ c, pair b (V c) Z) = pair b Z Z := by
    rw [← (Angular.sum_pair b univ V hv hz).2]
    have eq : (fun U => ∑ c, V c U) = Z := by
      funext U
      exact Finset.sum_fiberwise s color (fun e => a e * score b e t G U)
    rw [eq]
  have count : (univ : Finset (Fin 4 × Fin 3)).card = 12 := by decide
  have each (c) : 2 * 12 * pair b (V c) Z ≤ 12^2 *
      (8 * (∑ e ∈ S c, (a e)^2) * pair b G G) + pair b Z Z := by
    have est := one_color hL hT hb (separate_color hL hT s c) a ht hg
      (fun e he => out e (mem_filter.mp he).1)
    exact (pair_square b 12 (hv c) hz).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ) ≤ 12^2)) _)
  have w := sum_le_sum (s:=univ) (fun c _ => each c)
  rw [← mul_sum,split,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,
      sum_const,count,nsmul_eq_mul] at w
  have sc : (∑ c, ∑ e ∈ S c, (a e)^2) = ∑ e ∈ s, (a e)^2 :=
    Finset.sum_fiberwise s color (fun e => (a e)^2)
  rw [sc] at w
  change pair b Z Z ≤ 96 * (∑ e ∈ s, (a e)^2) * pair b G G
  push_cast at w
  linarith only [w]

end YMMassGap.PathLoss
