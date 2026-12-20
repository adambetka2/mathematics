module

public import ym_mass_gap.angular.extrapolate
public import ym_mass_gap.angular.action

/-! Continuation of the squared prediction error along one circle in SU(2). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Polynomial

/-- Both coefficients may depend arbitrarily on the other links and on the
starting point. No bounds on their size are required. -/
def Band (e : Link4 L T) (i : Fin 3) (m : ℕ) (F : Config4 L T → ℝ) : Prop :=
  ∀ U, ∃ P Q : ℝ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    ∀ t : ℝ, F (singleLinkMul e (rotPath i t) U) =
      P.eval (cos t) + sin t * Q.eval (cos t)

/-- Test angles for continuation from an arc near the identity to angle φ. -/
def angle (d k : ℕ) (φ : ℝ) (j : ℕ) : ℝ :=
  arccos (1 - (1 - cos φ) / (2 ^ k * d) * j)

lemma arc {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) (k : ℕ) (φ : ℝ) :
    cos (angle d k φ j) = 1 - (1 - cos φ) / (2 ^ k * d) * j ∧
    2 * (1 - cos (angle d k φ j)) ≤ 4 / 2^k := by
  let z := (1 - cos φ) / (2 ^ k * d) * j
  have h0 : 0 ≤ z := mul_nonneg (div_nonneg (sub_nonneg.mpr (cos_le_one _))
    (by positivity)) (by positivity)
  have h2 : z ≤ 2 / 2^k := by
    unfold z
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have a : (1 - cos φ) * j ≤ 2 * (d:ℝ) :=
      mul_le_mul (by linarith [neg_one_le_cos φ]) (by exact_mod_cast hj)
        (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2^k by positivity)]
  have l : z ≤ 2 := h2.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have he : cos (angle d k φ j) = 1 - z := cos_arccos (by linarith) (by linarith)
  refine ⟨he,?_⟩
  rw [he, sub_sub_cancel]
  nth_rw 1 [show (4:ℝ) = 2*2 by norm_num]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

private lemma large_angle {d : ℕ} (hd : 0 < d) (k : ℕ) {f : ℝ → ℝ}
    (h0 : ∀ t, 0 ≤ f t) (p : ℝ[X]) (hp : p.natDegree ≤ d)
    (hs : ∀ t, p.eval (cos t) = f t + f (-t)) (φ : ℝ) :
    f φ ≤ 3 ^ (2*d*k) * ∑ j ∈ range (d+1),
      (f (angle d k φ j) + f (-(angle d k φ j))) := by
  let a := (1 - cos φ) / (2 ^ k * d)
  let q := p.comp (1 - C a * X)
  have hq : q.natDegree ≤ d := by
    unfold q
    rw [natDegree_comp]
    have h : (1 - C a * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact (Nat.mul_le_mul hp h).trans (by simp)
  have sample (j : ℕ) (hj : j ≤ d) :
      q.eval (j:ℝ) = f (angle d k φ j) + f (-(angle d k φ j)) := by
    rw [← hs,(arc hd hj k φ).1]
    simp [q,a,eval_comp]
  have last : q.eval ((2:ℝ)^k * d) = f φ + f (-φ) := by
    have ne : (2:ℝ)^k * d ≠ 0 := by positivity
    rw [← hs]
    simp only [q,eval_comp,eval_sub,eval_one,eval_mul,eval_C,eval_X,a,div_mul_cancel₀ _ ne,
      sub_sub_cancel]
  apply le_trans (b := |q.eval ((2:ℝ)^k * d)|)
  · rw [last]
    exact (le_add_of_nonneg_right (h0 _)).trans (le_abs_self _)
  apply dyadic hq _ k d le_rfl
  intro j hj
  rw [sample j hj, abs_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact single_le_sum (f:=fun r => f (angle d k φ r) + f (-angle d k φ r))
    (fun _ _ => add_nonneg (h0 _) (h0 _)) (mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The measured loss for a single configuration after changing one link.
The predictor is deliberately held fixed. -/
def loss (e : Link4 L T) (i : Fin 3) (F G : Config4 L T → ℝ) (t : ℝ)
    (U : Config4 L T) : ℝ :=
  (F (singleLinkMul e (rotPath i t) U) - G U)^2

variable {i : Fin 3} {m : ℕ}

omit [NeZero L] [NeZero T] in
theorem Band.loss_bound (h : Band e i m F) (G : Config4 L T → ℝ)
    (U : Config4 L T) (k : ℕ) (φ : ℝ) :
    loss e i F G φ U ≤ 3 ^ (2*(2*m+2)*k) * ∑ j ∈ range (2*m+2+1),
      (loss e i F G (angle (2*m+2) k φ j) U + loss e i F G (-angle (2*m+2) k φ j) U) := by
  obtain ⟨P,Q,hp,hq,repr⟩ := h U
  let p := C 2 * ((P - C (G U))^2 + (1 - X^2)*Q^2)
  have deg : p.natDegree ≤ 2*m+2 := by
    have r : (P - C (G U)).natDegree ≤ m :=
      (natDegree_sub_le _ _).trans (max_le hp (by simp))
    have s : (1 - (X:ℝ[X])^2).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    unfold p
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · rw [natDegree_pow]; omega
    · rw [natDegree_pow]; omega
  apply large_angle (d:=2*m+2) (by omega) k (f:=fun t => loss e i F G t U)
    (fun t => sq_nonneg _) p deg _ φ
  intro t
  simp only [p,eval_mul,eval_C,eval_add,eval_pow,eval_sub,eval_one,eval_X,loss,repr,
    cos_neg,sin_neg]
  linear_combination -2 * (Q.eval (cos t))^2 * sin_sq_add_cos_sq t

end YMMassGap.Angular
