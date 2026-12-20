module

public import ym_mass_gap.twoway.squares

/-! From square suppression to repeated loss over one physical unit
of time, with the finite readings inside the outer quantifier. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Polynomial Finset Filter Topology
namespace YMMassGap.TwoWay
open Windows
variable {n D j : ℕ} {h z : ℝ} {P : ℝ[X]}

variable {f : ℕ → ℝ} {γ : ℝ} {α : Type*} {l : Filter α}

theorem strict_drops (pos : ∀ j, 0 < f j)
    (bound : ∀ j, f j ≤ 2 * exp (-(j:ℝ)/4) * f 0) (hg : γ < 1/4) :
    ∃ᶠ j in atTop, exp γ * f (j+1) < f j := by
  by_contra! no
  obtain ⟨N,hN⟩ := eventually_atTop.1 no
  have lower (j : ℕ) (hj : N ≤ j) :
      exp (γ*N) * f N ≤ exp (γ*j) * f j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply ih.trans
      rw [Nat.cast_succ,mul_add,mul_one,exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hN j hj) (exp_pos _).le
  have top := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (show 0 < 1/4-γ by linarith)
  have lim : Tendsto (fun j : ℕ => 2 * exp (-((1/4-γ)*j)) * f 0) atTop (𝓝 0) := by
    have e := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp top)).const_mul 2).mul_const (f 0)
    simpa only [Function.comp_def,mul_zero,zero_mul] using! e
  have u : exp (γ*N) * f N ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop N] with j hj
    refine (lower j hj).trans ?_
    have a := mul_le_mul_of_nonneg_left (bound j) (exp_pos (γ*j)).le
    rw [← mul_assoc,mul_left_comm (exp (γ*j)),← exp_add,
      show γ*(j:ℝ) + -(j:ℝ)/4 = -((1/4-γ)*j) by ring] at a
    exact a
  exact (mul_pos (exp_pos _) (pos N)).not_ge u

theorem finite_drops [l.NeBot] {M : α → ℕ → ℝ}
    (readings : ∀ j, Tendsto (fun i => M i j) l (𝓝 (f j)))
    (pos : ∀ j, 0 < f j) (bound : ∀ j, f j ≤ 2 * exp (-(j:ℝ)/4) * f 0)
    (hg : γ < 1/4) :
    ∃ᶠ j in atTop, ∃ᶠ i in l, exp γ * M i (j+1) ≤ M i j := by
  apply (strict_drops pos bound hg).mono
  intro j hj
  exact ((((readings (j+1)).const_mul (exp γ)).eventually_lt (readings j) hj).mono
    fun _ e => e.le).frequently

/-- This limit passage uses only three ordinary physical readings per j
and the single small early-time score, in the same filter. -/
theorem physical_bound [l.NeBot] {M : α → ℕ → ℝ} {S : α → ℝ}
    (readings : ∀ j, Tendsto (fun i => M i j) l (𝓝 (f j)))
    (nn : 0 ≤ f 0) (decr : ∀ j, f (2*j+1) ≤ f 0)
    (small : Tendsto S l (𝓝 0))
    (step : ∀ j : ℕ, ∀ᶠ i in l, M i j ≤ exp (-(j:ℝ)/4) * M i 0 +
      exp (((j:ℝ)+1)/4) * S i + exp (-((j:ℝ)+1)/4) * M i (2*j+1)) :
    ∀ j, f j ≤ 2 * exp (-(j:ℝ)/4) * f 0 := by
  intro j
  have y := le_of_tendsto_of_tendsto (readings j)
    ((((readings 0).const_mul (exp (-(j:ℝ)/4))).add
      (small.const_mul (exp (((j:ℝ)+1)/4)))).add
        ((readings (2*j+1)).const_mul (exp (-((j:ℝ)+1)/4)))) (step j)
  have a := mul_le_mul_of_nonneg_left (decr j) (exp_pos (-((j:ℝ)+1)/4)).le
  have b := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (show -((j:ℝ)+1)/4 ≤ -(j:ℝ)/4 by linarith)) nn
  linarith only [a,b,y]

end YMMassGap.TwoWay
