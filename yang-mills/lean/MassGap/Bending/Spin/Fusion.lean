module

public import MassGap.Bending.Spin.Casimir

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Bending.YM.Spin

variable {J E X : Type*} [Fintype J] [Fintype E] [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Split (J : Type*) [Fintype J] (a x : ℕ) (p : J → ℝ) where
  tag : J → ℕ
  allowed : ∀ j, tag j ≤ a
  marginal : ∀ i ∈ range (a+1), ∑ j, (if tag j = i then p j else 0) = dim x i/mass a x

theorem expectation {a x : ℕ} {p : J → ℝ} (s : Split J a x p) (h : ℕ → ℝ) :
    ∑ j, h (s.tag j)*p j = ∑ i ∈ range (a+1), h i*(dim x i/mass a x) := by
  have he (j) : h (s.tag j)*p j =
      ∑ i ∈ range (a+1), h i*(if s.tag j = i then p j else 0) := by
    have hh := s.allowed j
    simp [mul_ite,mem_range,Nat.lt_succ_of_le hh]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [← mul_sum,s.marginal i hi]

theorem one_edge {a x : ℕ} {p : J → ℝ} (s : Split J a x p) :
    ∑ j, |drift a x (s.tag j)| * p j ≤ cas a*cas (a+x)/3 := by
  rw [expectation s (fun i => |drift a x i|)]
  refine le_trans (le_of_eq ?_) (gradient a x)
  exact sum_congr rfl fun i _ => by ring

structure Law (E J : Type*) [Fintype J] where
  a : E → ℕ
  x : E → ℕ
  p : J → ℝ
  q : J → ℝ
  w : J → ℝ
  left : ∀ e, Split J (a e) (x e) p
  right : ∀ e, Split J (a e) (x e) q
  agree : ∀ e j, (left e).tag j = (right e).tag j
  nonneg : ∀ j, 0 ≤ w j
  means : ∀ j, 2*w j ≤ p j+q j

def Law.symbol (s : Law E J) (e : E) (j : J) :=
  drift (s.a e) (s.x e) ((s.left e).tag j)

omit [Fintype E] in
theorem estimate (s : Law E J) (e : E) :
    ∑ j, |s.symbol e j| * s.w j ≤ cas (s.a e)*cas (s.a e+s.x e)/3 := by
  have h : ∑ j, 2*(|s.symbol e j| * s.w j) ≤
      ∑ j, (|s.symbol e j| * s.p j+|s.symbol e j| * s.q j) :=
    sum_le_sum fun j _ => by
      linarith only [mul_le_mul_of_nonneg_left (s.means j) (abs_nonneg (s.symbol e j))]
  have hh : ∑ j, |s.symbol e j| * s.q j ≤ cas (s.a e)*cas (s.a e+s.x e)/3 := by
    simp_rw [Law.symbol,s.agree]
    exact one_edge (s.right e)
  rw [← mul_sum,sum_add_distrib] at h
  have hl : ∑ j, |s.symbol e j| * s.p j ≤ cas (s.a e)*cas (s.a e+s.x e)/3 :=
    one_edge (s.left e)
  linarith only [h,hh,hl]

theorem pair (s : Law E J) (z : J → X) (hz : ∀ j, ‖z j‖ ≤ s.w j) :
    ‖∑ j, (∑ e, s.symbol e j) • z j‖ ≤
      ∑ e, cas (s.a e)*cas (s.a e+s.x e)/3 := by
  simp_rw [sum_smul]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  refine (norm_sum_le _ _).trans (le_trans ?_ (estimate s e))
  exact sum_le_sum fun j _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)

end YMMassGap.Bending.YM.Spin
