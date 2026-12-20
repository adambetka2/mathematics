module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A spatial translation in the periodic transfer trace

Work directly in the thermal state. No Perron vector, simple vacuum or
bound on the number of translation-invariant states is needed. The spectral
sums are truncated to any finite set of positive eigenvalues. All estimates
are independent of this truncation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real

namespace YMMassGap.Shift

/-- Cost of one character of a spatial translation. -/
def cost (z : ℂ) : ℝ := ‖z - 1‖ ^ 2

theorem cost_nonneg (z : ℂ) : 0 ≤ cost z := sq_nonneg _

theorem cost_le {z : ℂ} (hz : ‖z‖ ≤ 1) : cost z ≤ 4 := by
  have h : ‖z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

theorem cost_split (z u : ℂ) :
    ‖z - u‖ ^ 2 ≤ 2 * (cost z + cost u) := by
  have h := norm_sub_le (z - 1) (u - 1)
  rw [sub_sub_sub_cancel_right] at h
  unfold cost
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith only [sq_nonneg (‖z-1‖ - ‖u-1‖)])

/-- A tilted exponential takes its maximum at an endpoint. -/
theorem ends {a s T : ℝ} (hs : 0 ≤ s) (ht : s ≤ T) :
    exp (s*a) ≤ 1 + exp (T*a) := by
  rcases le_total a 0 with ha|ha
  · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs ha)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · exact (exp_monotone (mul_le_mul_of_nonneg_right ht ha)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The duration T is the period minus the widths of both insertions.
In a transfer eigenbasis the entries are
  a i j = exp(-T Eᵢ) |Bⱼᵢ|² / Z,   p i = exp(-R Eᵢ) / Z.
The row and column majorants include the discarded modes. -/
structure Table (ι : Type*) where
  T : ℝ
  E : ι → ℝ
  a : ι → ι → ℝ
  p : ι → ℝ
  z : ι → ℂ
  f : ι → ℝ
  g : ι → ℝ
  a_nn : ∀ i j, 0 ≤ a i j
  p_nn : ∀ i, 0 ≤ p i
  unit : ∀ i, ‖z i‖ ≤ 1
  f_nn : ∀ i, 0 ≤ f i
  g_nn : ∀ i, 0 ≤ g i

variable {ι : Type*}

namespace Table
variable (D : Table ι)

def wt (s : ℝ) (i j : ι) := D.a i j * exp (s * (D.E i - D.E j))

theorem wt_nonneg (s : ℝ) (i j : ι) : 0 ≤ D.wt s i j :=
  mul_nonneg (D.a_nn i j) (exp_pos _).le

theorem tilt {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ D.T) (d : ℝ) (i j : ι) :
    exp (d*s) * D.wt s i j ≤ D.a i j + exp (d*D.T) * D.wt D.T i j := by
  have h := mul_le_mul_of_nonneg_left (ends (a := d + (D.E i - D.E j)) hs ht)
    (D.a_nn i j)
  rw [mul_add s, mul_add D.T, exp_add, exp_add] at h
  unfold wt
  rw [mul_comm d s, mul_comm d D.T]
  linarith only [h]

/-- An estimate at each pair of thermal levels. One endpoint pays for
the incoming translation character and the other for the outgoing one. -/
theorem pair {s d : ℝ} (hs : 0 ≤ s) (ht : 2*s ≤ D.T) (hd : 0 ≤ d) (i j : ι) :
    exp (d*s) * (D.wt s i j * ‖D.z i - D.z j‖ ^ 2) ≤
      2 * (4 * D.a i j + 4 * D.wt D.T i j +
        exp (d*D.T) * (D.a i j * cost (D.z i) + D.wt D.T i j * cost (D.z j))) := by
  have hs' : s ≤ D.T := by linarith
  have h₁ : exp (d*s) * D.wt s i j ≤ exp (d*D.T) * D.a i j + D.wt D.T i j := by
    have h := mul_le_mul_of_nonneg_left (D.tilt hs hs' (-d) i j) (exp_pos (d*D.T)).le
    rw [mul_add, ← mul_assoc, ← mul_assoc (exp _) (exp _), ← exp_add, ← exp_add,
      show d*D.T + -d * D.T = 0 by ring, exp_zero, one_mul] at h
    exact (mul_le_mul_of_nonneg_right (exp_monotone (by
      nlinarith only [mul_le_mul_of_nonneg_left ht hd] :
        d*s ≤ d*D.T + -d*s)) (D.wt_nonneg s i j)).trans h
  have h₂ := D.tilt hs hs' d i j
  have u := mul_le_mul_of_nonneg_right h₁ (cost_nonneg (D.z i))
  have v := mul_le_mul_of_nonneg_right h₂ (cost_nonneg (D.z j))
  have w := mul_le_mul_of_nonneg_left (cost_split (D.z i) (D.z j))
    (mul_nonneg (exp_pos (d*s)).le (D.wt_nonneg s i j))
  linarith only [u,v,w,
    mul_le_mul_of_nonneg_left (cost_le (D.unit i)) (D.wt_nonneg D.T i j),
    mul_le_mul_of_nonneg_left (cost_le (D.unit j)) (D.a_nn i j)]

end Table

/-- Truncate the density at exp(bT) and pay for the rest with the
(k+1)-st moment. This keeps the decay exponent as k increases. -/
theorem truncate {k : ℕ} {u d b γ T : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hd' : d ≤ 4)
    (hγ : γ = (k+1 : ℝ)*b) :
    exp ((k:ℝ)*b*T) * (u*d) ≤ exp (γ*T) * d + 4 * u^(k+1) := by
  by_cases h : u ≤ exp (b*T)
  · have c := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (exp_pos ((k:ℝ)*b*T)).le) hd
    rw [← exp_add, show (k:ℝ)*b*T + b*T = γ*T by rw [hγ]; ring] at c
    rw [← mul_assoc]
    exact c.trans (le_add_of_nonneg_right (by positivity))
  · have c := pow_le_pow_left₀ (exp_pos (b*T)).le (le_of_not_ge h) k
    rw [← exp_natCast_mul, ← mul_assoc] at c
    have q := mul_le_mul (mul_le_mul_of_nonneg_right c hu) hd' hd (by positivity)
    rw [pow_succ]
    linarith only [q, mul_nonneg (exp_pos (γ*T)).le hd]


namespace Table
variable [Fintype ι] (D : Table ι)

/-- Thermal contrast and the translated slab correlation. -/
def contrast : ℝ := ∑ i, D.p i * cost (D.z i)

def reading (s : ℝ) : ℝ :=
  ∑ i, ∑ j, D.wt s i j * ‖D.z i - D.z j‖ ^ 2

def total (f : ι → ℝ) := ∑ i, D.p i * f i

def payment (f : ι → ℝ) := ∑ i, D.p i * (f i * cost (D.z i))

/-- Uniform moment bounds on the two ends of the same slab. -/
structure Bounds (k : ℕ) (C : ℝ) : Prop where
  row : ∀ i, ∑ j, D.a i j ≤ D.p i * D.f i
  col : ∀ j, ∑ i, D.wt D.T i j ≤ D.p j * D.g j
  left : D.total D.f ≤ C
  right : D.total D.g ≤ C
  forward : D.total (fun i => (D.f i)^(k+1)) ≤ C
  backward : D.total (fun i => (D.g i)^(k+1)) ≤ C

theorem weighted {k : ℕ} {C b γ A : ℝ} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hγ : γ = (k+1 : ℝ)*b)
    (test : exp (γ*D.T) * D.contrast ≤ A)
    (moment : D.total (fun i => (f i)^(k+1)) ≤ C) :
    exp ((k:ℝ)*b*D.T) * D.payment f ≤ A + 4*C := by
  refine le_trans ?_ (add_le_add test (mul_le_mul_of_nonneg_left moment (by norm_num : (0:ℝ) ≤ 4)))
  unfold contrast payment total
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_le_mul_of_nonneg_left
      (truncate (T:=D.T) (hf i) (cost_nonneg (D.z i)) (cost_le (D.unit i)) hγ)
      (D.p_nn i)]

theorem estimate {k : ℕ} {C b γ A s : ℝ}
    (hs : 0 ≤ s) (ht : 2*s ≤ D.T) (hb : 0 ≤ b)
    (hγ : γ = (k+1 : ℝ)*b)
    (test : exp (γ*D.T) * D.contrast ≤ A) (mom : D.Bounds k C) :
    exp ((k:ℝ)*b*s) * D.reading s ≤ 4*A + 32*C := by
  let d := (k:ℝ)*b
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      D.pair hs ht (show 0 ≤ d by unfold d; positivity) i j
  have a : ∑ i, ∑ j, D.a i j ≤ C :=
    (Finset.sum_le_sum fun i _ => mom.row i).trans mom.left
  have w : ∑ i, ∑ j, D.wt D.T i j ≤ C := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ => mom.col j).trans mom.right
  have l : ∑ i, ∑ j, D.a i j * cost (D.z i) ≤ D.payment D.f := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mom.row i) (cost_nonneg _)
  have r : ∑ i, ∑ j, D.wt D.T i j * cost (D.z j) ≤ D.payment D.g := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mom.col j) (cost_nonneg _)
  have u := (mul_le_mul_of_nonneg_left l (exp_pos (d*D.T)).le).trans
    (D.weighted D.f_nn hγ test mom.forward)
  have v := (mul_le_mul_of_nonneg_left r (exp_pos (d*D.T)).le).trans
    (D.weighted D.g_nn hγ test mom.backward)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change exp (d*s) * (∑ i, ∑ j, D.wt s i j * ‖D.z i - D.z j‖^2) ≤ _
  linarith only [h, a, w, u, v]

end Table

end YMMassGap.Shift
