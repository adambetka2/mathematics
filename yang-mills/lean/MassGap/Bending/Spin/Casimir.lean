module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Bending.YM.Spin

def cas (a : ℝ) := a*(a+2)/2
def mass (a x : ℝ) := (a+1)*(a+x+1)
def dim (x i : ℝ) := x+2*i+1
def drift (a x i : ℝ) := (cas a+cas (a+x)-cas (x+2*i))/2

theorem dimension (a : ℕ) (x : ℝ) :
    ∑ i ∈ range (a+1), dim x i = mass a x := by
  induction a with
  | zero => simp [dim,mass]
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    unfold mass dim
    ring

theorem first (a : ℕ) (x : ℝ) :
    ∑ i ∈ range (a+1), dim x i*cas (x+2*i) = mass a x*(cas a+cas (a+x)) := by
  induction a with
  | zero => simp [dim,mass,cas]
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    unfold mass dim cas
    ring

set_option maxHeartbeats 800000 in
theorem second (a : ℕ) (x : ℝ) :
    ∑ i ∈ range (a+1), dim x i*(cas (x+2*i))^2 =
      mass a x*((cas a+cas (a+x))^2 + 4/3*cas a*cas (a+x)) := by
  induction a with
  | zero => simp [dim,mass,cas]
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    unfold mass dim cas
    ring

theorem centered (a : ℕ) (x : ℝ) :
    ∑ i ∈ range (a+1), dim x i*drift a x i = 0 := by
  have he (i : ℕ) : dim x i*drift a x i =
      (dim x i*(cas a+cas (a+x))-dim x i*cas (x+2*i))/2 := by unfold drift; ring
  simp_rw [he,← sum_div,sum_sub_distrib,← sum_mul,dimension,first]
  ring

theorem moment (a : ℕ) (x : ℝ) :
    ∑ i ∈ range (a+1), dim x i*(drift a x i)^2 =
      mass a x*(cas a*cas (a+x)/3) := by
  have he (i : ℕ) : dim x i*(drift a x i)^2 =
      (dim x i*(cas a+cas (a+x))^2-(dim x i*cas (x+2*i))*(2*(cas a+cas (a+x)))+
      dim x i*(cas (x+2*i))^2)/4 := by unfold drift; ring
  simp_rw [he,← sum_div,sum_add_distrib,sum_sub_distrib,← sum_mul,dimension,first,second]
  ring

theorem fundamental :
    ∑ i ∈ range (1+1), dim 0 i*|drift 1 0 i| = mass 1 0*(cas 1*cas 1/3) := by
  norm_num [sum_range_succ,dim,drift,cas,mass]

theorem high {a x : ℝ} (ha : 1 ≤ a) (hx : 2 ≤ a+x) :
    1 ≤ cas a*cas (a+x)/3 := by
  have h : 3/2 ≤ cas a := by unfold cas; nlinarith
  have h' : 4 ≤ cas (a+x) := by unfold cas; nlinarith
  linarith only [mul_le_mul h h' (by norm_num) (by linarith : 0 ≤ cas a)]

theorem absolute (a x : ℕ) :
    ∑ i ∈ range (a+1), dim x i*|drift a x i| ≤
      mass a x*(cas a*cas (a+x)/3) := by
  by_cases ha : a = 0
  · subst a
    simp [dim,drift,cas,mass]
  by_cases h : a=1 ∧ x=0
  · obtain ⟨rfl,rfl⟩ := h
    simpa using fundamental.le
  have hh : 1 ≤ cas a*cas (a+x)/3 :=
    high (by exact_mod_cast (show 1 ≤ a by omega))
      (by exact_mod_cast (show 2 ≤ a+x by omega))
  have hb (i : ℕ) : 2*(dim x i*|drift a x i|) ≤ dim x i*(drift a x i)^2 + dim x i := by
    have hc := mul_nonneg (show 0 ≤ dim x i by unfold dim; positivity)
      (sq_nonneg (|drift a x i|-1))
    rw [sub_sq,sq_abs] at hc
    linarith only [hc]
  have hs := sum_le_sum (s:=range (a+1)) fun i _ => hb i
  rw [← mul_sum,sum_add_distrib,moment,dimension] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hh (show 0 ≤ mass a x by unfold mass; positivity)]

theorem gradient (a x : ℕ) :
    ∑ i ∈ range (a+1), dim x i*|drift a x i|/mass a x ≤ cas a*cas (a+x)/3 := by
  rw [← sum_div,div_le_iff₀ (by unfold mass; positivity),mul_comm]
  exact absolute a x

end YMMassGap.Bending.YM.Spin
