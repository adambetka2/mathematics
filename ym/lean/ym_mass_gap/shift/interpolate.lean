module

public import ym_mass_gap.shift.reflection
public import ym_mass_gap.shift.phases

/-! # Interpolation from one translated periodic gluing -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real
open YMMassGap.Shift.Sheet

namespace YMMassGap.Shift

/-- On each line of constant i+j, consecutive slopes are ordered. -/
def Midpoint (u : ℕ → ℕ → ℝ) :=
  ∀ i j, 2 * u (i+1) (j+1) ≤ u (i+2) j + u i (j+2)

theorem Midpoint.forward {u : ℕ → ℕ → ℝ} (h : Midpoint u) {i j : ℕ}
    (b : u i (j+1) ≤ u (i+1) j) : u (i+1) j ≤ u (i+j+1) 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    have c : u (i+1) (j+1) ≤ u (i+2) j := by linarith only [h i j,b]
    simpa only [Nat.succ_add, Nat.add_succ] using c.trans (ih c)

theorem Midpoint.maximum {u : ℕ → ℕ → ℝ} (h : Midpoint u) {i j : ℕ} {M : ℝ}
    (a : u (i+j) 0 ≤ M) (b : u 0 (i+j) ≤ M) : u i j ≤ M := by
  cases i with
  | zero => simpa only [zero_add] using b
  | succ i =>
    cases j with
    | zero => exact a
    | succ j =>
      by_cases c : u i (j+2) ≤ u (i+1) (j+1)
      · exact (h.forward c).trans (by simpa only [Nat.succ_add,Nat.add_succ] using a)
      have hh : Midpoint (fun i j => u j i) := fun i j => by
        dsimp only
        rw [add_comm (u _ _)]; exact h j i
      have d := (not_le.mp c).le
      refine d.trans ((hh.forward (i:=j+1) (j:=i) d).trans ?_)
      rwa [show j+1+i+1 = i+1+(j+1) by omega]

/-- Multiplication by a geometric progression preserves log convexity. -/
theorem midpoint_tilt {u : ℕ → ℕ → ℝ} (nn : ∀ i j, 0 ≤ u i j)
    (logcv : ∀ i j, u (i+1) (j+1) ^ 2 ≤ u (i+2) j * u i (j+2)) (a : ℝ) :
    Midpoint (fun i j => exp (a*i) * u i j) := by
  intro i j
  dsimp only
  have he : exp (a*(↑(i+1:ℕ))) ^ 2 = exp (a*(↑(i+2:ℕ))) * exp (a*i) := by
    rw [sq, ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  have h : (exp (a*(↑(i+1:ℕ))) * u (i+1) (j+1)) ^ 2 ≤
      (exp (a*(↑(i+2:ℕ))) * u (i+2) j) * (exp (a*i)*u i (j+2)) := by
    rw [mul_pow, he, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (logcv i j) (by positivity)
  have f {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hh : x^2 ≤ y*z) : 2*x ≤ y+z := by
    apply le_of_sq_le_sq _ (add_nonneg hy hz)
    nlinarith only [hh,sq_nonneg (y-z)]
  exact f (mul_nonneg (exp_pos _).le (nn _ _)) (mul_nonneg (exp_pos _).le (nn _ _)) h

theorem rate_nonneg {γ : ℝ} (h : 0 ≤ γ) (k : ℕ) : 0 ≤ rate γ k := by
  unfold rate
  positivity

theorem rate_step {γ : ℝ} (hp : 0 ≤ γ) (k : ℕ) :
    2 * rate γ (k+1) ≤ γ + rate γ k := by
  unfold rate
  push_cast
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hp]

namespace Stack

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] (Q : Stack μ)

/-- These are unshifted, ordinary periodic local moments. k=1 uses
only the reflected two- and four-copy readings. -/
def Copies (t : ℕ) (C : ℝ) : ℕ → ℕ → Sheet X → Prop
  | 0, w, B => w < t ∧ size μ (Q.endSheet t w B) ≤ C * Q.Z t
  | k+1, w, B => (w < t ∧ size μ (Q.endSheet t w B) ≤ C * Q.Z t) ∧
      Copies t C k (2*w) (repeatWord (μ:=μ) B)

variable {Q} {k t w : ℕ} {C γ R M : ℝ} {B : Sheet X}

omit [SecondCountableTopology X] in
theorem Copies.first (h : Q.Copies t C k w B) :
    w < t ∧ size μ (Q.endSheet t w B) ≤ C * Q.Z t := by
  cases k <;> simp only [Copies] at h
  · exact h
  · exact h.1

variable [μ.IsOpenPosMeasure]

theorem Copies.paid (h : Q.Copies t C k w B)
    (hw : 0 < w) (hg : 0 ≤ γ) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hm' : 4*C ≤ M) (test : exp (γ*R) * Q.loss t ≤ M * Q.Z t) :
    exp (rate γ k * R) * Q.costEnd t w B ≤ M * Q.Z t := by
  have he : 0 ≤ Q.Z t := size_nonneg _ _
  induction k generalizing w B with
  | zero =>
    simp only [rate, Nat.cast_zero, zero_mul, exp_zero, one_mul]
    exact (row_bound Q.s _).trans (by linarith only [h.first.2,mul_le_mul_of_nonneg_right hm' he])
  | succ k ih =>
    rw [Copies] at h
    have d := ih h.2 (by omega)
    have c := Q.square_end hw h.2.first.1 B
    apply le_of_sq_le_sq _ (mul_nonneg hm he)
    rw [mul_pow, sq (exp _), ← exp_add]
    have a := exp_monotone (show rate γ (k+1)*R + rate γ (k+1)*R ≤ γ*R + rate γ k*R by
      linarith only [mul_le_mul_of_nonneg_right (rate_step hg k) hr])
    refine (mul_le_mul a c (sq_nonneg _) (exp_pos _).le).trans ?_
    rw [exp_add, mul_mul_mul_comm, sq]
    exact mul_le_mul test d (mul_nonneg (exp_pos _).le (size_nonneg _ _)) (mul_nonneg hm he)

/-- The extra adjacent empty link is absorbed into the word on the
short side. The two orientations test both ends with original data. -/
def Local (Q : Stack μ) (t w k : ℕ) (C : ℝ) (B : Sheet X) :=
  Q.Copies t C k (w+1) (glue μ B (Q.P 1)) ∧
  Q.Copies t C k (w+1) (glue μ (flip B) (Q.P 1))

theorem Local.row {a : ℝ} {i j : ℕ} (h : Q.Local t w k C B)
    (len : i+j+w+2 = t) (ha : 0 ≤ a) (hr : a*↑(i+j) ≤ R)
    (hg : 0 ≤ γ) (hm : 0 ≤ M) (hm' : 4*C ≤ M)
    (test : exp (γ*R) * Q.loss t ≤ M * Q.Z t) :
    exp (rate γ k * a * i) * size μ (Q.row B i j) ≤ M * Q.Z t := by
  have he : 0 ≤ Q.Z t := size_nonneg _ _
  have hx : 0 ≤ R := (mul_nonneg ha (Nat.cast_nonneg _)).trans hr
  have mid := midpoint_tilt (u:=fun i j => size μ (Q.row B i j))
    (fun _ _ => size_nonneg _ _) (Q.log_convex B) (rate γ k * a)
  have f (D : Sheet X) : Q.line D (i+j) 0 =
      Q.endSheet t (w+1) (glue μ D (Q.P 1)) := by
    unfold line endSheet
    rw [show t-(w+1) = i+j+1 by omega]
  apply mid.maximum
  · have g := h.1.paid (by omega) hg hx hm hm' test
    unfold Stack.row
    rw [f]
    refine le_trans ?_ g
    apply mul_le_mul_of_nonneg_right _ (size_nonneg _ _)
    rw [mul_assoc]
    exact exp_monotone (mul_le_mul_of_nonneg_left hr (rate_nonneg hg k))
  · rw [Nat.cast_zero, mul_zero, exp_zero, one_mul]
    have b := h.2.first.2
    rw [← f, ← Q.line_flip, flip_size] at b
    exact (row_bound Q.s _).trans (by linarith only [b, mul_le_mul_of_nonneg_right hm' he])

/-- The directly measurable translated difference, divided by the
ordinary, unshifted partition function. -/
def reading (Q : Stack μ) (t : ℕ) (B : Sheet X) (i j : ℕ) :=
  size μ (changeBoth Q.s (Q.line B i j)) / Q.Z t

theorem Local.estimate {a n : ℝ} {i j : ℕ} (h : Q.Local t w k C B)
    (len : i+j+w+2 = t) (ha : 0 ≤ a) (hr : a*↑(i+j) ≤ R)
    (hi : n ≤ a*i) (hj : n ≤ a*j) (hz : 0 < Q.Z t)
    (hg : 0 ≤ γ) (hm : 0 ≤ M) (hm' : 4*C ≤ M)
    (test : exp (γ*R) * Q.loss t ≤ M * Q.Z t) :
    exp (rate γ k * n) * Q.reading t B i j ≤ 4*M := by
  have f : Q.Local t w k C (flip B) := ⟨h.2,h.1⟩
  have u := h.row len ha hr hg hm hm' test
  have v := f.row (i:=j) (j:=i) (by omega) ha (by rwa [Nat.add_comm j]) hg hm hm' test
  have g (x : ℕ) (hx : n ≤ a*x) :
      exp (rate γ k * n) ≤ exp (rate γ k * a * x) := by
    rw [mul_assoc]
    exact exp_monotone (mul_le_mul_of_nonneg_left hx (rate_nonneg hg k))
  have p := (mul_le_mul_of_nonneg_right (g i hi) (size_nonneg _ _)).trans u
  have q := (mul_le_mul_of_nonneg_right (g j hj) (size_nonneg _ _)).trans v
  have b := both_bound Q.s (Q.line B i j)
  rw [line_flip] at b
  unfold reading
  rw [← mul_div_assoc, div_le_iff₀ hz]
  unfold Stack.row at p q
  exact (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans (by linarith only [p,q])

end Stack

end YMMassGap.Shift
