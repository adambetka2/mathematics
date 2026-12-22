module

public import MassGap.Descent.Blocks

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Descent

structure Budget (N : ℕ) (B M : ℝ) : Prop where
  low : 0 ≤ B
  high : 0 ≤ M
  leakage : M^2 ≤ 2^N * B^2
  small : 2097152 * (2 * cost N) * B ≤ 1

variable {N : ℕ} {B M : ℝ}

theorem scaled_step (h : Budget N B M) {r x y : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) (hi : r^2*x ≤ 4*B)
    (hstep : (64*r)^2*y ≤ 4*B + 2*(64*r)^3*
      (2*cost N*r*(x^2 + 16*M^2/(2^N*r^4)))) :
    (r*32)^2*y ≤ 4*B := by
  have hp := h.low
  have hk := cost_pos N
  have h₁ : r^4*x^2 ≤ 16*B^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hi 2]
  have h₂ : r^4*(16*M^2/(2^N*r^4)) ≤ 16*B^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.leakage (show 0 ≤ r^4 by positivity)]
  have h₃ : r^4*(x^2 + 16*M^2/(2^N*r^4)) ≤ 32*B^2 := by linarith only [h₁,h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hk.le
  have h₅ := mul_le_mul_of_nonneg_right h.small hp
  linarith only [hstep,h₄,h₅,hp]

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A]

structure Run (N : ℕ) (B M : ℝ) (F : ℕ → ℕ → A) : Prop where
  start : Budget N B M
  outer : ∀ i, ‖F 0 i‖ ≤ B
  nested : ∀ j i, ‖F j i‖ ≤ ‖F 0 i‖
  translate : ∀ j i, ∃ z : A, ‖diff (bend (F (j+1))) i‖ = ‖z‖ ∧ Ward N j ‖bend (F j) 0‖ M z

namespace Run
variable {F : ℕ → ℕ → A} (h : Run N B M F)
include h

theorem decay (j : ℕ) : ((32:ℝ)^j)^2 * ‖bend (F j) 0‖ ≤ 4*B := by
  induction j with
  | zero => simpa using bend_le h.outer
  | succ j ih =>
    have hstep := interpolate (fun i => (h.nested (j+1) i).trans (h.outer i))
      (fun i => by
        obtain ⟨z,hz,hw⟩ := h.translate j i
        rw [hz]
        exact hw.bound) (64*32^j)
    push_cast at hstep
    rw [pow_succ (32:ℝ) j]
    exact scaled_step h.start (by positivity) (norm_nonneg _) ih hstep

theorem vanish {x : ℝ} (hx : 0 ≤ x) (hcomp : ∀ j, x ≤ ‖bend (F j) 0‖) : x = 0 := by
  by_contra hn
  have hxp := hx.lt_of_ne (Ne.symm hn)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*B/x)
  have he : (j:ℝ)+1 ≤ ((32:ℝ)^j)^2 := by
    clear hj
    induction j with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ (32:ℝ) i]
      push_cast
      linarith only [ih,Nat.cast_nonneg (α:=ℝ) i]
  have hh := (mul_le_mul_of_nonneg_left (hcomp j) (by positivity)).trans (h.decay j)
  linarith only [hh,(div_lt_iff₀ hxp).mp hj,mul_le_mul_of_nonneg_right he hx,hxp]

theorem compression {W : Type*} [NormedAddCommGroup W] (x : W)
    (hcomp : ∀ j, ‖x‖ ≤ ‖bend (F j) 0‖) : x = 0 :=
  norm_eq_zero.mp (h.vanish (norm_nonneg _) hcomp)

end Run

theorem admissible (N : ℕ) :
    ∃ B M : ℝ, 0 < B ∧ 0 < M ∧ Budget N B M := by
  have hc := cost_pos N
  let B := 1/(2097152*(2*cost N))
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,B,hb,hb,hb.le,hb.le,?_,?_⟩
  · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  · unfold B
    apply le_of_eq
    field_simp

end YMMassGap.Descent
