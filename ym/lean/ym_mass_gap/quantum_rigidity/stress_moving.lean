module

public import ym_mass_gap.quantum_rigidity.stress_box

/-!
# The moving trial with K = 256 from stress-block.md §1

No convergence at the moving index or its distant translate is used.
The comparison with the remote reading is a finite-box hypothesis.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter
open YMMassGap.StressLimit
namespace YMMassGap.StressMoving

theorem numerical {a b c : ℝ} (ha : 0 < a) (near : 0.97*a ≤ b) (remote : c ≤ 2*a) :
    rhs 256 65536 a b c < 0.237 * √a := by
  have r := Real.sq_sqrt ha.le
  have h₁ : √((1+256/65536)*(a-b+c/65536)) ≤ 0.174 * √a := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, r]
    exact ⟨by positivity,by linarith only [near,remote,ha]⟩
  have h₂ : √(a/256) ≤ 0.0625 * √a := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,r]
    exact ⟨by positivity,by linarith⟩
  have h₃ : √(256*c)/65536 ≤ 0.00035 * √a := by
    rw [div_le_iff₀ (by norm_num),Real.sqrt_le_iff,mul_pow,mul_pow,r]
    exact ⟨by positivity,by linarith only [remote,ha]⟩
  unfold rhs
  linarith only [h₁,h₂,h₃,Real.sqrt_pos.mpr ha]

theorem finite_drop {a b c s : ℝ} (ha : 0 < a) (remote : c ≤ 2*a)
    (win : a/16 ≤ s) (box : StressBox.Witness 256 65536 a b c s) :
    100/97 * b < a := by
  by_contra! h
  have score := StressBox.score (by decide : 0 < 256) (by decide : 0 < 65536) (Or.inr box)
  norm_num only [Nat.cast_ofNat] at score
  have h' := numerical ha (show 0.97*a ≤ b by linarith) remote
  have pos : 0 ≤ rhs 256 65536 a b c := by unfold rhs; positivity
  have e := pow_lt_pow_left₀ h' pos (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt ha.le] at e
  linarith only [score,e,win,ha]

/-- Supply the moving witness needed by the register argument, on the
same box as every earlier tilted square. -/
theorem moving {ι : Type*} {l : Filter ι} (B : ℕ → ι → ℝ)
    (success : ∀ K : ℕ, ∃ᶠ i in l, ∃ m : ℕ, K ≤ m ∧
      let u := fun j => B (2*j) i
      let w : ℝ := 100/97
      (∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2)) ∧
      0 < u m ∧ u (m+65536) ≤ 2*u m ∧
      ∃ s : ℝ, u m/16 ≤ s ∧ StressBox.Witness 256 65536 (u m) (u (m+1)) (u (m+65536)) s) :
    ∀ K : ℕ, ∃ᶠ i in l, ∃ m : ℕ, K ≤ m ∧
      let u := fun j => B (2*j) i
      let w := exp (2*(log (100/97)/2))
      (∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2)) ∧ w*u (m+1) ≤ u m := by
  intro K
  apply (success K).mono
  rintro i ⟨m,hm,sq,h,remote,s,win,box⟩
  refine ⟨m,hm,?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (by norm_num : (0:ℝ) < 100/97)]
  exact ⟨sq,(finite_drop h remote win box).le⟩

end YMMassGap.StressMoving
