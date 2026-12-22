module

public import Gromov.Quantum.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped RealInnerProductSpace
namespace Gromov.Quantum.Interactions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A B : H →L[ℝ] H}

def moment (A : H →L[ℝ] H) (x : H) (k : ℕ) := ⟪x,A^[k] x⟫

private theorem move (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (x y : H) (k : ℕ) :
    ⟪A^[k] x,y⟫ = ⟪x,A^[k] y⟫ := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', sym, ih, Function.iterate_succ_apply]

theorem positive_power (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ x, 0 ≤ ⟪x,A x⟫) (x : H) (k : ℕ) : 0 ≤ moment A x k := by
  unfold moment
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show k = r+r by omega, Function.iterate_add_apply, ← move sym,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · rw [show k = r+(r+1) by omega, Function.iterate_add_apply, ← move sym,
      Function.iterate_succ_apply']
    exact pos _

theorem log_convex (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ x, 0 ≤ ⟪x,A x⟫) (x : H) (k : ℕ) :
    (moment A x (k+1))^2 ≤ moment A x k * moment A x (k+2) := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u,A^[k] v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => by rw [← move sym, real_inner_comm]) (fun u => positive_power sym pos u k)
    x (A x)
  rw [sym] at hc
  unfold moment
  rw [Function.iterate_succ_apply A k x, Function.iterate_succ_apply' A (k+1) x,
      Function.iterate_succ_apply A k x]
  exact hc

theorem geometric (c : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (pos : ∀ k, 0 ≤ c k)
    (lc : ∀ k, c (k+1)^2 ≤ c k * c (k+2)) (start : a*c 0 ≤ c 1) (n : ℕ) :
    a^n*c 1 ≤ c (n+1) := by
  have step (k : ℕ) : a*c k ≤ c (k+1) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      by_cases hz : 0 < c k
      · apply le_of_mul_le_mul_left _ hz
        linarith only [mul_le_mul_of_nonneg_right ih (pos (k+1)), lc k]
      · have hk := lc k
        rw [le_antisymm (not_lt.mp hz) (pos k), zero_mul] at hk
        have h : c (k+1) = 0 := by nlinarith
        rw [h, mul_zero]
        exact pos _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih ha).trans (step _)

private theorem norm_power {q : ℝ} (h : ‖B‖ ≤ q) (y : H) (n : ℕ) :
    |moment B y n| ≤ q^n * ‖y‖^2 := by
  have hq := (norm_nonneg _).trans h
  have hi (k : ℕ) : ‖B^[k] y‖ ≤ q^k * ‖y‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (B.le_of_opNorm_le h _).trans (mul_le_mul_of_nonneg_left ih hq)
  exact (abs_real_inner_le_norm y (B^[n] y)).trans
    ((mul_le_mul_of_nonneg_left (hi n) (norm_nonneg _)).trans (by ring_nf; exact le_rfl))

theorem attenuation (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ x, 0 ≤ ⟪x,A x⟫) (symB : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫)
    (x : H) (two : 2 * moment A x 1 = 4909/315394560)
    (three : 2 * moment A x 2 = 41237423/430021558886400)
    (pinned : 2 * moment B x 2 = 117397127/3870194029977600)
    (hs : ‖B‖^2 ≤ 19589/1103880960) (n : ℕ) :
    |moment B x (n+2)| ≤ (1/3) * (7/10)^n * moment A x (n+2) := by
  let a : ℝ := 61/10000
  have ha : 0 < a := by unfold a; norm_num
  have hq : ‖B‖ ≤ 7/10 * a := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact hs.trans (by unfold a; norm_num)
  have hc : a * moment A x 1 ≤ moment A x 2 := by unfold a; linarith only [two, three]
  have hl : a^n * moment A x 2 ≤ moment A x (n+2) :=
    geometric (fun i => moment A x (i+1)) ha.le (fun _ => positive_power sym pos _ _)
      (fun i => log_convex sym pos x (i+1)) hc n
  have shift (k : ℕ) : moment B x (k+2) = moment B (B x) k := by
    unfold moment
    rw [Function.iterate_succ_apply' B (k+1) x, Function.iterate_succ_apply B k x, symB]
  rw [shift, moment, Function.iterate_zero_apply, real_inner_self_eq_norm_sq] at pinned
  have h₃ : ‖B x‖^2 ≤ (1/3) * moment A x 2 := by linarith only [three, pinned]
  rw [shift]
  calc
    _ ≤ (7/10*a)^n * ‖B x‖^2 := norm_power hq _ _
    _ ≤ (7/10*a)^n * ((1/3)*moment A x 2) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = (1/3)*(7/10)^n * (a^n * moment A x 2) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Gromov.Quantum.Interactions
