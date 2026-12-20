module

public import ym_mass_gap.angular.continuation

/-! Prediction from the other links and the normalized variance deficit. -/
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

def response (b : ℝ) (e : Link4 L T) (g : SU2) (F : Config4 L T → ℝ) :=
  error b (fun U => F (singleLinkMul e g U)) F

lemma response_from_loss (b : ℝ) (e : Link4 L T) (g : SU2)
    (hf : Observable F) (hg : Observable G) :
    response b e g F ≤
      2 * error b (fun U => F (singleLinkMul e g U)) G + 2 * error b F G := by
  let R := fun U => F (singleLinkMul e g U)
  have hr : Observable R := rotated hf e g
  have h := (Observable.const 2).mul (sq_obs (hr.sub hg))
  have j := (Observable.const 2).mul (sq_obs (hf.sub hg))
  have ineq (U : Config4 L T) :
      (R U - F U)^2 ≤ 2 * (R U - G U)^2 + 2 * (F U - G U)^2 := by
    nlinarith only [sq_nonneg (R U + F U - 2*G U)]
  have t := mono_exp b (sq_obs (hr.sub hf)) (add_obs h j) ineq
  rw [add_exp b h j,Holonomy.expect_mul,Holonomy.expect_mul] at t
  exact t

/-- No degree restriction is needed for displacements of sufficiently
small action cost. The observable may even be discontinuous. -/
theorem local_response (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (g : SU2) {a : ℝ} (ha : 0 ≤ a) (hc : 2 * (1 - SU2.normTrace g) ≤ a^2)
    (hf : Observable F) (hg : Observable G) (out : Blind e G) :
    response b e g F ≤ (2 * exp (6*a*b) + 2) * error b F G := by
  have change := local_change hL hT hb e g ha hc (sq_obs (hf.sub hg)) (fun _ => sq_nonneg _)
  simp_rw [out _ _] at change
  refine (response_from_loss b e g hf hg).trans ?_
  unfold error
  linarith only [change]

theorem Band.response_bound (h : Band e i m F)
    (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (hg : Observable G) (out : Blind e G)
    {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2) (φ : ℝ) :
    response b e (rotPath i φ) F ≤ (2 * factor m k a b + 2) * error b F G := by
  have c := h.continue_loss hL hT hb hf hg out ha hk φ
  change error b (fun U => F (singleLinkMul e (rotPath i φ) U)) G ≤ _ at c
  refine (response_from_loss b e (rotPath i φ) hf hg).trans ?_
  linarith only [c]

lemma error_expand (b : ℝ) (hf : Observable F) (hg : Observable G) :
    error b F G = wilsonExpect4 L T b (fun U => F U * F U) -
      2 * wilsonExpect4 L T b (fun U => F U * G U) +
      wilsonExpect4 L T b (fun U => G U * G U) := by
  have eq : (fun U => (F U - G U)^2) =
      fun U => F U * F U - 2 * (F U * G U) + G U * G U := by funext U; ring
  have hx := (Observable.const 2).mul (hf.mul hg)
  unfold error
  rw [eq, add_exp b ((hf.mul hf).sub hx) (hg.mul hg), expect_sub b (hf.mul hf) hx,
    Holonomy.expect_mul]

/-- Minimize over affine rescalings of the predictor. There are no
nondegeneracy or centering assumptions on either signal. -/
theorem covariance (b : ℝ) (hf : Observable F) (hg : Observable G)
    (out : Blind e G) {c : ℝ}
    (floor : ∀ H, Observable H → Blind e H → c ≤ error b F H) :
    wilsonCov4 L T b F G ^ 2 ≤
      (wilsonCov4 L T b F F - c) * wilsonCov4 L T b G G := by
  let x := wilsonExpect4 L T b F
  let y := wilsonExpect4 L T b G
  have quad (a : ℝ) : wilsonCov4 L T b G G * (a*a) +
      (-2 * wilsonCov4 L T b F G) * a + (wilsonCov4 L T b F F - c) ≥ 0 := by
    let H := fun U => a * (G U - y) - (-x)
    have hh : Observable H := ((Observable.const a).mul (hg.sub (.const y))).sub (.const (-x))
    have ext : Blind e H := fun g U => by simp only [H,out g U]
    have w := floor H hh ext
    rw [error_expand b hf hh] at w
    unfold H y at w
    rw [shifted b hf hg,second b hg] at w
    have v : wilsonCov4 L T b F F = wilsonExpect4 L T b (fun U => F U * F U) - x*x := rfl
    have v' : wilsonExpect4 L T b F = x := rfl
    rw [v'] at w
    linarith only [w,v]
  have hd := discrim_le_zero quad
  unfold discrim at hd
  linarith only [hd]

theorem Band.correlation (h : Band e i m F)
    (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (hg : Observable G) (out : Blind e G)
    {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2) (φ : ℝ) :
    wilsonCov4 L T b F G ^ 2 ≤
      (wilsonCov4 L T b F F - response b e (rotPath i φ) F / (2 * factor m k a b + 2)) *
        wilsonCov4 L T b G G := by
  refine covariance b hf hg out (fun H hh ext => ?_)
  rw [div_le_iff₀ (by unfold factor; positivity),mul_comm]
  exact h.response_bound hL hT hb hf hh ext ha hk φ

end YMMassGap.Angular
