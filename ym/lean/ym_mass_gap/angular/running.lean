module

public import ym_mass_gap.angular.prediction

/-! Running coupling and an explicit range of growing angular degrees.
Constants are conservative. The bounds are on the Wilson path space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Filter Topology
variable {i : Fin 3} {m : ℕ}

theorem factor_bound (m k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * factor m k a b + 2 ≤ exp ((8*k+9) * (m+1) + 6*a*b) := by
  let n := 2*(2*m+2)*k
  let z := 6*a*b
  have p : 0 ≤ z := by unfold z; positivity
  have h1 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ (↑(2*m+2+1 : ℕ)) * (2 * exp z) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ 2*m+2+1 by omega))
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp p))
  have h3 : 1 ≤ factor m k a b := one_le_mul_of_one_le_of_one_le h1 h2
  have h4 : (3:ℝ)^n ≤ exp (n*2) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (2:ℝ)]) _
  have h5 : (↑(2*m+2+1 : ℕ):ℝ)*2 ≤ exp (6*(m+1:ℝ)) := by
    push_cast
    linarith [add_one_le_exp (6*(m+1:ℝ)),show (0:ℝ) ≤ m by positivity]
  have h6 : (4:ℝ) ≤ exp (3*(m+1:ℝ)) := by
    linarith [add_one_le_exp (3*(m+1:ℝ)),show (0:ℝ) ≤ m by positivity]
  refine (show 2 * factor m k a b + 2 ≤ 4 * factor m k a b by linarith only [h3]).trans ?_
  have step := mul_le_mul h6 (mul_le_mul h4
    (mul_le_mul_of_nonneg_right h5 (exp_pos z).le) (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add,← exp_add] at step
  unfold factor
  unfold n z at step
  push_cast at step ⊢
  convert step using 1
  · ring
  · congr 1; ring

/-- At a given cutoff, a near-perfect prediction forces insensitivity to
an arbitrary rotation, provided the indicated budget holds. -/
theorem Band.budget (h : Band e i m F)
    (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (hg : Observable G) (out : Blind e G)
    {k : ℕ} {a r : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2)
    (cost : (8*k+9) * (m+1) + 6*a*b ≤ r) (φ : ℝ) :
    response b e (rotPath i φ) F ≤ exp r * error b F G :=
  (h.response_bound hL hT hb hf hg out ha hk φ).trans
    (mul_le_mul_of_nonneg_right
      ((factor_bound m k ha hb).trans (exp_le_exp.mpr cost)) (error_nonneg b F G))

theorem rates {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope)) :
    ∀ᶠ n in atTop, 0 ≤ β n ∧ 0 < log (D n:ℝ) ∧ β n ≤ (3/8)*log (D n:ℝ) := by
  have den : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  have ps : 0 < slope := lt_trans (by norm_num) slope_bounds.1
  have small : slope < 3/8 := by linarith [slope_bounds.2]
  filter_upwards [den.eventually (eventually_gt_atTop 1),run.eventually (lt_mem_nhds ps),
    run.eventually (gt_mem_nhds small)] with n hn lo hi
  have hl := log_pos hn
  exact ⟨le_of_lt (by simpa using (lt_div_iff₀ hl).mp lo),hl,((div_lt_iff₀ hl).mp hi).le⟩

/-- One step of prediction with mean square error O(1/D) forces the
response to *every* rotation on this circle to be O(1/√D).
The bandwidth may increase with the cutoff. -/
theorem physical_response {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope)) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
      ∀ (e : Link4 L T) (i : Fin 3) (m : ℕ) (F G : Config4 L T → ℝ),
      256*((m:ℝ)+1) ≤ log (D n:ℝ) → Band e i m F → Observable F → Observable G →
      Blind e G → ∀ φ : ℝ, response (β n) e (rotPath i φ) F ≤
        exp (log (D n:ℝ) / 2) * error (β n) F G := by
  filter_upwards [rates mono run] with n hn
  intro L T _ _ hL hT e i m F G deg band hf hg out φ
  apply band.budget hL hT hn.1 hf hg out (k:=10) (a:=1/16) (by norm_num) (by norm_num) _ φ
  push_cast
  linarith only [hn.2.1,hn.2.2,deg]

end YMMassGap.Angular
