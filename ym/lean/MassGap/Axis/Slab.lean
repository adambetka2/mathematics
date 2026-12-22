module

public import MassGap.Axis.Charge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Axis

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A]

def Unpad (K : A) (i : ℕ) (d : ℝ) (x : A) : Prop :=
  ∃ (L R : A) (f : A →ₗ[ℝ] A), ‖L‖ * ‖R‖ ≤ d ∧ (∀ y, ‖f y‖ ≤ ‖y‖) ∧
    x = ((16:ℝ)^i) • f (L*K*R)

theorem Unpad.bound {K x : A} {i : ℕ} {d : ℝ} (h : Unpad K i d x) :
    ‖x‖ ≤ 16^i * (d * ‖K‖) := by
  obtain ⟨L,R,f,hc,hf,rfl⟩ := h
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (hf _).trans ((norm_mul_le _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

def ShortBox (i : ℕ) (x y : A) : Prop :=
  ∃ H R z : A, ‖H‖ ≤ 1 ∧ 2^i * ‖R‖ ≤ 1 ∧ ‖z‖ ≤ 6*‖x‖ ∧ y = R*(y*H+z)

omit [NormedSpace ℝ A] in
theorem ShortBox.bound {i : ℕ} (hi : 0 < i) {x y : A} (h : ShortBox i x y) :
    2^i * ‖y‖ ≤ 12 * ‖x‖ := by
  obtain ⟨H,R,z,hh,hr,hz,he⟩ := h
  have hf : ‖y‖ ≤ ‖R‖ * (‖y‖ + 6*‖x‖) := calc
    ‖y‖ = ‖R*(y*H+z)‖ := congrArg norm he
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (Descent.right_contract hh y) hz)) (norm_nonneg _))
  have hd : (2:ℝ) ≤ 2^i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ (2:ℝ)^i by positivity),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ ‖y‖ + 6*‖x‖ by positivity),
    mul_le_mul_of_nonneg_right hd (norm_nonneg y)]

omit [NormedSpace ℝ A] in
theorem ShortBox.chain {i n : ℕ} (hi : 0 < i) (q : ℕ → A)
    (hbox : ∀ l < n, ShortBox i (q l) (q (l+1))) (l : ℕ) (hl : l ≤ n) :
    ((2:ℝ)^i)^l * ‖q l‖ ≤ 12^l * ‖q 0‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((hbox l hl).bound hi) (by positivity)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

def Shell (K : A) (i : ℕ) (x : A) : Prop :=
  ∃ q : ℕ → A, Unpad K i 8 (q 0) ∧ q 5 = x ∧ ∀ l < 5, ShortBox i (q l) (q (l+1))

theorem Shell.bound {i : ℕ} (hi : 0 < i) {K x : A} (h : Shell K i x) :
    ‖x‖ ≤ 8*12^5 * (‖K‖ / 2^i) := by
  obtain ⟨q,hq,rfl,hbox⟩ := h
  have he := (ShortBox.chain hi q hbox 5 le_rfl).trans
    (mul_le_mul_of_nonneg_left hq.bound (by norm_num))
  rw [← pow_mul,Nat.mul_comm i 5,pow_mul] at he
  have hpow : ((2:ℝ)^5)^i = 16^i * 2^i := by rw [← mul_pow]; norm_num
  rw [hpow] at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (16:ℝ)^i by positivity)
  linarith only [he]

def history (u : ℕ → ℝ) (j : ℕ) := ∑ r ∈ range j, u r / 2^(j-r)

variable [StarRing A] {N : ℕ}

structure Slabs (U : Descent.Channel A N) (K : ℕ → A) (j : ℕ) where
  outer : Unpad (K j) 0 3 (U.F 0 0)
  base : A
  part : ℕ → A
  tail : A
  split : U.raw 0 = base + (∑ r ∈ range j, part r) + tail
  throughTwo : Unpad (K j) 0 8 base
  shells : ∀ r < j, Shell (K r) (j-r) (part r)

variable {U : Descent.Channel A N} {K : ℕ → A} {j : ℕ} (D : Slabs U K j)
include D

theorem Slabs.low : ‖U.F 0 0‖ ≤ 3 * ‖K j‖ := by simpa using D.outer.bound

theorem Slabs.total : ‖U.raw 0‖ ≤ 8 * ‖K j‖ +
    8 * 12^5 * history (fun r => ‖K r‖) j + ‖D.tail‖ := by
  rw [D.split]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans (add_le_add (by simpa using D.throughTwo.bound) ?_)
  unfold history
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
    (D.shells r (mem_range.mp hr)).bound (Nat.sub_pos_of_lt (mem_range.mp hr)))

end YMMassGap.Axis
