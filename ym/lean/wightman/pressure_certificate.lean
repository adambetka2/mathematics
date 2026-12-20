import PressureDescent
import PressureGrid

/-! A finite certificate on any fixed window, using mean energies at
finitely many couplings per mesh. The sampled inequalities remain open. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson Filter MeasureTheory
open YMMassGap.Torus YMMassGap.PressureGrid
open YMMassGap.Shift.OpenAI YMMassGap.Shift.OpenAI.TubeWave

namespace YMMassGap.PressureDescent
variable {g : GaugeGroup} {C : WilsonFamily g}

def Q (C : WilsonFamily g) (p N J k : ℕ) :=
  estimate (action g (C.beta N p)) C.haar (3^k * den C N) J

/-- A common grid works on every scale in the window. Its size may grow
with N and the actual trajectory coupling. -/
def Fine (C : WilsonFamily g) (p N K J : ℕ) (ε : ℝ) : Prop :=
  0 < J ∧ ∃ M : ℝ, 1 ≤ M ∧ (action g (C.beta N p)).Bound M ∧
    162 * load M (3^K * den C N) ≤ ε * J

theorem fine_exists (C : WilsonFamily g) (p N K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ J, Fine C p N K J ε := by
  obtain ⟨M,hm,hb⟩ := (action g (C.beta N p)).bounded
  obtain ⟨i,hi⟩ := exists_nat_gt (162 * load M (3^K * den C N) / ε)
  refine ⟨i+1, Nat.succ_pos _, M, hm, hb, ?_⟩
  have h := (div_lt_iff₀ he).mp hi
  rw [Nat.cast_succ]
  linarith

theorem grid_control {p N K J k : ℕ} {ε : ℝ} (fine : Fine C p N K J ε) (hk : k ≤ K) :
    |Q C p N J k - P C p N k| ≤ ε := by
  obtain ⟨hj,M,hm,hb,bd⟩ := fine
  apply accuracy _ _ hb _ _ hj
  apply le_trans _ bd
  have s : 3^k * den C N ≤ 3^K * den C N :=
    Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) hk)
  unfold load
  have : 0 ≤ M := by linarith
  gcongr

/-- The same approximation enters adjacent differences with opposite
signs. Its cumulative error is at most twice ε, regardless of K. -/
theorem grid_window {p N K J : ℕ} {ε M δ : ℝ} (fine : Fine C p N K J ε)
    (base : Q C p N J 0 ≤ M)
    (drop : ∀ k < K, 3/100 - ε < Q C p N J k →
      δ ≤ Q C p N J k - Q C p N J (k+1)) :
    Window C p N K (M+ε) δ (2*ε) := by
  let r := fun k => Q C p N J k - P C p N k
  have low := (abs_le.mp (grid_control fine (Nat.zero_le K))).1
  refine ⟨by linarith, fun k => r k - r (k+1),?_,?_⟩
  · rw [Finset.sum_range_sub']
    unfold r
    linarith only [(abs_le.mp (grid_control fine (Nat.zero_le K))).2,
      (abs_le.mp (grid_control fine le_rfl)).1]
  · intro k hk hot
    have d := drop k hk (by linarith only [hot,(abs_le.mp (grid_control fine hk.le)).1])
    rw [loss_eq]
    unfold r
    linarith only [d]

theorem grid_finish {K : ℕ} {M δ ε : ℝ} (budget : M + 3*ε ≤ K * δ + 3/100)
    (cert : ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ J, Fine C p N K J ε ∧ Q C p N J 0 ≤ M ∧
      ∀ k < K, 3/100 - ε < Q C p N J k → δ ≤ Q C p N J k - Q C p N J (k+1)) :
    Descent C := by
  refine ⟨K,M+ε,δ,2*ε,by linarith only [budget],?_⟩
  refine cert.mono fun p hp => hp.mono ?_
  rintro N ⟨J,f,b,d⟩
  exact grid_window f b d


/-- The proposed affine recursion only has to hold on the warm side.
The mesh and period tails may depend on the requested finite horizon. -/
theorem affine {M q ε : ℝ} (hq : q ≤ 1) (margin : ε < (1-q)*(3/100))
    (window : ∀ K : ℕ, ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      P C p N 0 ≤ M ∧ ∀ k < K, 3/100 < P C p N k →
        P C p N (k+1) ≤ q * P C p N k + ε) :
    Descent C := by
  let δ := (1-q)*(3/100) - ε
  have hd : 0 < δ := sub_pos.mpr margin
  obtain ⟨K,hK⟩ := exists_nat_gt ((M-3/100)/δ)
  refine ⟨K,M,δ,0,by linarith only [(div_lt_iff₀ hd).mp hK],?_⟩
  refine (window K).mono fun p hp => hp.mono ?_
  rintro N ⟨base,h⟩
  refine ⟨base, fun _ => 0, by simp, ?_⟩
  intro k hk hot
  rw [loss_eq]
  unfold δ
  linarith only [h k hk hot, mul_le_mul_of_nonneg_left hot.le (sub_nonneg.mpr hq)]

end YMMassGap.PressureDescent

#print axioms YMMassGap.PressureDescent.fine_exists
#print axioms YMMassGap.PressureDescent.grid_control
#print axioms YMMassGap.PressureDescent.grid_window
#print axioms YMMassGap.PressureDescent.grid_finish
#print axioms YMMassGap.PressureDescent.affine
