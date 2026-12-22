module

public import Gromov.Physics.Projected.Consequences
public import Gromov.Physics.Projected.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Bridge

open Gromov.Physics.Einstein.SharpCost
open Transfer MomentTable Measurements Module

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L : ℝ → ℝ → X →L[ℝ] Y} {E : ℝ → ℝ → Y →L[ℝ] State}
  {μ : Y →ₗ[ℝ] Source} {ε C : ℝ}

def Leading (t r C : ℝ) (E : Y →L[ℝ] State) (M : Y →L[ℝ] (Fin 2 → ℝ)) : Prop :=
  ‖M‖ ≤ C ∧ ∀ f i, |E f i| ≤ (|Channels.weights t i| + r) * (C * ‖f‖) +
    if i = 6 ∨ i = 7 then ‖M f‖ else 0

variable {t r : ℝ} {M : Y →L[ℝ] (Fin 2 → ℝ)} {F : Y →L[ℝ] State}
  {A : X →L[ℝ] Y} {R : Y →L[ℝ] X}

theorem Leading.moments (h : Leading t r C F M) (hc : 1 ≤ C) (hr : 0 < r)
    (f : Y) : r^3 * ‖normalized r (Channels.weights t) F f‖ ≤
      C * ‖f‖ + ‖M f‖ / (|t|+r) := by
  have hc' : 0 < C := by linarith
  rw [mul_comm]
  apply (le_div_iff₀ (pow_pos hr 3)).mp
  apply (normalized_bound hr _ _ _ (by positivity)).mpr
  intro i
  apply (h.2 f i).trans
  unfold scale
  rw [mul_assoc, mul_left_comm (r^3), mul_div_cancel₀ _ (pow_pos hr 3).ne', mul_add]
  apply add_le_add le_rfl
  split
  · rename_i he
    have hw : Channels.weights t i = t := by rcases he with rfl|rfl <;> rfl
    rw [hw,mul_div_cancel₀ _ (by positivity : |t|+r ≠ 0)]
  · positivity

def budget (C : ℝ) := 70 * C^4

theorem budget_one (hc : 1 ≤ C) : 1 ≤ budget C := by
  unfold budget
  have := one_le_pow₀ (n := 4) hc
  linarith

theorem Leading.solver (h : Leading t r C F M) (hc : 1 ≤ C) (ht : |t| ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hR : Solves A (normalized r (Channels.weights t) F) R C) :
    rate t r * ‖R‖ ≤ budget C ∧
    ∀ f, M f = 0 → r^3 * ‖R f‖ ≤ budget C * ‖f‖ := by
  have hc' : 0 < C := by linarith
  have hb (f : Y) : r^3 * ‖R f‖ ≤
      14*C^3*(2*C*‖f‖ + ‖M f‖ / (|t|+r)) := by
    have hi : r^3 * ‖f‖ ≤ C * ‖f‖ :=
      mul_le_mul_of_nonneg_right ((pow_le_one₀ hr.le hr').trans hc) (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (hR.upper f) (pow_pos hr 3).le).trans
    rw [mul_left_comm, mul_add (r^3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hi,h.moments hc hr f]
  constructor
  · rw [mul_comm]
    apply (le_div_iff₀ (rate_pos t hr)).mp
    apply R.opNorm_le_bound (div_nonneg (by unfold budget; positivity) (rate_pos t hr).le)
    intro f
    rw [div_mul_eq_mul_div, le_div_iff₀ (rate_pos t hr), rate, ← mul_assoc, mul_comm ‖R f‖]
    apply (mul_le_mul_of_nonneg_right (hb f) (by positivity : 0 ≤ |t|+r)).trans
    have hm := (M.le_opNorm f).trans (mul_le_mul_of_nonneg_right h.1 (norm_nonneg f))
    have hu : |t| + r ≤ 2 := by linarith
    calc
      _ = 14*C^3*(2*C*‖f‖*(|t|+r)+‖M f‖) := by
        rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity : |t|+r ≠ 0)]
      _ ≤ 14*C^3*(2*C*‖f‖*2+C*‖f‖) := by gcongr
      _ = _ := by unfold budget; ring
  · intro f hf
    apply (hb f).trans
    rw [hf,norm_zero,zero_div,add_zero]
    unfold budget
    linarith only [show 0 ≤ C^4*‖f‖ by positivity]

theorem Leading.exact_nonlinear [CompleteSpace X] (h : Leading t r C F M) (hc : 1 ≤ C)
    (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hR : Solves A (normalized r (Channels.weights t) F) R C)
    (f : Y) (hf : M f = 0) (N : X → Y) {D : ℝ} (hd : 1 ≤ D)
    (hn : Quadratic N D (Real.sqrt r))
    (hsmall : 8 * D * Real.sqrt r * (budget C)^2 * ‖f‖ ≤ r^6 * (|t|+r)) :
    (∃ x, A x + N x = f ∧ r^3 * ‖x‖ ≤ 2 * budget C * ‖f‖ ∧
      Real.sqrt r * ‖x‖ ≤ 1) ∧
    (∀ x, A x + N x = f → ‖R f‖ ≤ (28*C^4 + 1) * ‖x‖) := by
  obtain ⟨hl,hh⟩ := h.solver hc ht hr hr' hR
  have hs : 8 * D * Real.sqrt r * (budget C)^2 * ‖f‖ ≤ rate t r * r^3 :=
    hsmall.trans (le_of_eq (by unfold rate; ring))
  obtain ⟨⟨x,hx,hb,hm,_⟩,hu⟩ := mixed_scales A R (ContinuousLinearMap.id ℝ Y) N f
    hd (Real.sqrt_nonneg _) (budget_one hc) (rate_pos t hr) (rate_le_two ht hr hr')
    (pow_pos hr 3) hR.right hn hl (hh f hf) hs
  exact ⟨⟨x,hx,hb,hm⟩,fun y hy => (hu y hy).trans
    (mul_le_mul_of_nonneg_right (add_le_add hR.retract le_rfl) (norm_nonneg _))⟩

theorem Leading.adjustable [CompleteSpace X] (h : Leading t r C F M) (hc : 1 ≤ C)
    (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hR : Solves A (normalized r (Channels.weights t) F) R C)
    (B : (Fin 2 → ℝ) →L[ℝ] Y) (hB : ∀ z, M (B z) = z)
    (f : Y) (hf : M f = 0) (N : X → Y) {D G : ℝ} (hd : 1 ≤ D)
    (hn : Quadratic N D (Real.sqrt r)) (hg : 1 ≤ G)
    (hP : ‖ContinuousLinearMap.id ℝ Y - B.comp M‖ ≤ G)
    (hsmall : 8 * D * Real.sqrt r * (budget C * G)^2 * ‖f‖ ≤ r^6) :
    ∃ (x : X) (z : Fin 2 → ℝ), A x + N x = f + B z ∧ M (A x) = 0 ∧
      r^3 * ‖x‖ ≤ 2 * (budget C * G) * ‖f‖ ∧ Real.sqrt r * ‖x‖ ≤ 1 ∧
      r^6 * ‖z‖ ≤ ‖M‖ * (4 * D * Real.sqrt r * (budget C*G)^2 * ‖f‖^2) := by
  let P := ContinuousLinearMap.id ℝ Y - B.comp M
  have hp (y : Y) : M (P y) = 0 := by
    change M (y - B (M y)) = 0
    rw [map_sub,hB,sub_self]
  have hb := (h.solver hc ht hr hr' hR).2
  have he := budget_one hc
  have hd0 : 0 < budget C := by linarith
  have hg0 : 0 < G := by linarith
  have hl : r^3 * ‖R.comp P‖ ≤ budget C * G := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hr 3)).mp
    apply (R.comp P).opNorm_le_bound (by positivity)
    intro y
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr 3), mul_comm ‖R.comp P y‖, mul_assoc (budget C)]
    exact (hb _ (hp y)).trans (mul_le_mul_of_nonneg_left ((P.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg y))) hd0.le)
  have hc' : r^3 * ‖R f‖ ≤ budget C * G * ‖f‖ := (hb _ hf).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd0.le hg) (norm_nonneg f))
  have hr3 : r^3 ≤ 2 := (pow_le_one₀ hr.le hr').trans (by norm_num)
  rw [show r^6 = r^3*r^3 by ring] at hsmall
  obtain ⟨⟨x,hx,hb',hs',hn'⟩,_⟩ := mixed_scales A R P N f hd (Real.sqrt_nonneg _)
    (one_le_mul_of_one_le_of_one_le he hg) (pow_pos hr 3) hr3 (pow_pos hr 3) hR.right hn hl hc' hsmall
  obtain ⟨hw,hm,hz⟩ := discarded_charge B M hB A N x f hf hx
  refine ⟨x,M (N x),hw,hm,hb',hs',?_⟩
  apply (mul_le_mul_of_nonneg_left hz (pow_pos hr 6).le).trans
  rw [mul_left_comm, show r^6 = (r^3)^2 by ring]
  exact mul_le_mul_of_nonneg_left hn' (norm_nonneg _)

end Gromov.Physics.Projected.Bridge
