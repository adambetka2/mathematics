module

public import ym_mass_gap.path_loss.cut

/-! Measure the part of an observable that can be predicted from other links.
In an exact rotation mode we can reduce the norm of the predictor without
changing its pairing. This allows successive cuts in the same Wilson law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {s : Finset (Link4 L T)} {a : Link4 L T → ℝ} {t r : ℝ}

lemma cauchy (b : ℝ) (hf : Observable F) (hg : Observable G) :
    pair b F G ^ 2 ≤ pair b F F * pair b G G := by
  have p := discrim_le_zero (a:=pair b F F) (b:=-2*pair b F G) (c:=pair b G G)
    (fun x => show pair b F F * (x*x) + -2*pair b F G*x + pair b G G ≥ 0 by
      linarith only [pair_square b x hf hg])
  unfold discrim at p
  linarith only [p]

/-- A direct prediction obstruction for an arbitrary bounded observable.
The comparison function H and the measuring function G can be different. -/
theorem resistance (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (a : Link4 L T → ℝ) (ht : 12*b*(1-cos t) ≤ 1) (hf : Observable F)
    (hg : Observable G) (hh : Observable H)
    (out : ∀ e ∈ s, Blind e G) (ext : ∀ e ∈ s, Blind e H) :
    pair b (responseSum s a t F) G ^ 2 ≤ budget s a * pair b G G * error b F H := by
  let Z := scoreSum b s a t G
  have hz : Observable Z := sum_obs b s a t hg
  have p := cauchy b hz (hf.sub hh)
  have w := p.trans (mul_le_mul_of_nonneg_right (cut_cost hL hT hb a ht hg out)
    (pair_pos _ _))
  have eq : pair b Z (fun U => F U - H U) = pair b (responseSum s a t F) G := by
    rw [pair_symm,pair_sub b hf hh hz,pair_symm b H Z,pair_symm b F Z,
      cut_null b a t hg hh out ext,sub_zero,cut_pair b a t hf hg out]
  rw [eq] at w
  simpa only [pair,error,sq] using w

def keep (K r : ℝ) := K / (K + r^2)

def trial (b : ℝ) (s : Finset (Link4 L T)) (a : Link4 L T → ℝ)
    (t r : ℝ) (G : Config4 L T → ℝ) (U : Config4 L T) :=
  keep (budget s a) r * G U - (-r / (budget s a + r^2)) * scoreSum b s a t G U

lemma trial_obs (b : ℝ) (s : Finset (Link4 L T)) (a : Link4 L T → ℝ)
    (t r : ℝ) (hg : Observable G) : Observable (trial b s a t r G) :=
  ((Observable.const _).mul hg).sub ((Observable.const _).mul (sum_obs b s a t hg))

lemma trial_blind (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ) (a : Link4 L T → ℝ)
    (t r : ℝ) (hj : Blind j G) (h : ∀ e ∈ s, Apart j e) : Blind j (trial b s a t r G) := by
  intro g U
  have eq : scoreSum b s a t G (singleLinkMul j g U) = scoreSum b s a t G U :=
    sum_congr rfl fun e he => congrArg (fun z => a e * z) ((h e he).blind hL hT b t hj g U)
  rw [trial,trial,hj g U,eq]

omit [NeZero L] [NeZero T] in
lemma budget_nonneg (s : Finset (Link4 L T)) (a : Link4 L T → ℝ) :
    0 ≤ budget s a := by unfold budget; positivity

theorem trial_pair (b : ℝ) (hr : r ≠ 0) (hf : Observable F) (hg : Observable G)
    (out : ∀ e ∈ s, Blind e G) (eq : responseSum s a t F = fun U => r * F U) :
    pair b (trial b s a t r G) F = pair b G F := by
  have hz := sum_obs b s a t hg
  unfold trial
  rw [pair_sub b ((Observable.const _).mul hg) ((Observable.const _).mul hz) hf,
    pair_scale,pair_scale,cut_pair b a t hf hg out,eq,pair_scale,pair_symm b F G]
  have p := add_pos_of_nonneg_of_pos (budget_nonneg s a) (sq_pos_of_ne_zero hr)
  unfold keep
  field_simp
  ring

lemma trial_algebra {K V W r : ℝ} (hk : 0 ≤ K) (hr : r ≠ 0) (hw : W ≤ K*V) :
    keep K r * (keep K r * V - (-r/(K+r^2)) * 0) -
      (-r/(K+r^2)) * (keep K r * 0 - (-r/(K+r^2)) * W) ≤ keep K r * V := by
  have p := add_pos_of_nonneg_of_pos hk (sq_pos_of_ne_zero hr)
  unfold keep
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg r)]

theorem trial_bound (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (hr : r ≠ 0)
    (a : Link4 L T → ℝ) (ht : 12*b*(1-cos t) ≤ 1) (hg : Observable G)
    (out : ∀ e ∈ s, Blind e G) :
    pair b (trial b s a t r G) (trial b s a t r G) ≤ keep (budget s a) r * pair b G G := by
  let Z := scoreSum b s a t G
  have hz : Observable Z := sum_obs b s a t hg
  have z : pair b Z G = 0 := cut_null b a t hg hg out out
  let u := keep (budget s a) r
  let v := -r / (budget s a + r^2)
  have x := (Observable.const u).mul hg
  have y := (Observable.const v).mul hz
  change pair b (fun U => u * G U - v * Z U) (fun U => u * G U - v * Z U) ≤ _
  rw [pair_sub b x y (x.sub y),pair_scale,pair_scale,pair_symm b G (fun U => _ - _),
    pair_symm b Z (fun U => _ - _),pair_sub b x y hg,pair_sub b x y hz,
    pair_scale,pair_scale,pair_scale,pair_scale,pair_symm b G Z,z]
  exact trial_algebra (budget_nonneg s a) hr (cut_cost hL hT hb a ht hg out)

end YMMassGap.PathLoss
