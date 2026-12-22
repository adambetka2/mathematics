module

public import Gromov.Quantum.Thermal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology Set
namespace Gromov.Quantum.ThermalScale.Multiplicity
open Real Finset

def ratio (s : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n+1, i => if i < 2^n then ratio s n i else s * ratio s n (i-2^n)

theorem top (s : ℝ) (n : ℕ) : ratio s n 0 = 1 := by
  induction n with
  | zero => simp [ratio]
  | succ n ih => simp [ratio, ih, show (0:ℕ) < 2^n by positivity]

theorem pad (s : ℝ) (n i : ℕ) (hi : 2^n ≤ i) : ratio s n i = 0 := by
  induction n generalizing i with
  | zero => simp [ratio,show i ≠ 0 by simp at hi; omega]
  | succ n ih =>
    rw [pow_succ] at hi
    rw [ratio,ite_eq_right (by omega),ih _ (by omega),mul_zero]

theorem bounds {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (n i : ℕ) :
    0 ≤ ratio s n i ∧ ratio s n i ≤ 1 ∧ (i ≠ 0 → ratio s n i ≤ s) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = 0
    · simp [ratio,h]
    · simp [ratio,h,hs]
  | succ n ih =>
    rw [ratio]
    split
    · exact ih i
    · have h := ih (i-2^n)
      have u := mul_le_of_le_one_right hs h.2.1
      exact ⟨mul_nonneg hs h.1,u.trans hu,fun _ => u⟩

theorem total (s : ℝ) (n t : ℕ) :
    ∑ i ∈ range (2^n), (ratio s n i)^t = (1+s^t)^n := by
  induction n with
  | zero => simp [ratio]
  | succ n ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have left : ∑ i ∈ range (2^n), ratio s (n+1) i ^ t = (1+s^t)^n :=
      (sum_congr rfl fun i hi => by rw [ratio,ite_eq_left (mem_range.mp hi)]).trans ih
    have right : ∑ i ∈ range (2^n), ratio s (n+1) (2^n+i) ^ t = s^t * (1+s^t)^n := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [ratio, ite_eq_right (by omega), Nat.add_sub_cancel_left, mul_pow]
    rw [left,right,pow_succ]
    ring

theorem trace (s : ℝ) (n t : ℕ) (ht : 0 < t) :
    HasSum (fun i => (ratio s n (i+1))^t) ((1+s^t)^n - 1) := by
  have full : HasSum (fun i => (ratio s n i)^t) ((1+s^t)^n) := by
    rw [← total]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [pad s n i (Nat.le_of_not_gt (by simpa using hi)), zero_pow ht.ne']
  simpa [top] using (hasSum_nat_add_iff' 1).mpr full

def c (s : ℝ) (a b d : ℕ) : ℝ :=
  b * (d:ℝ) * log (1+s^a) + a * (d:ℝ) * log (1+s^b) + a * (b:ℝ) * log (1+s^d)

def partition (s : ℝ) (a b d t : ℕ) : ℝ :=
  t * c s a b d + (↑(a*b*d) : ℝ) * log (1+s^t)

def model {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) : Thermal.Tori (partition s) where
  c := c s
  r a b d i := ratio s (a*b*d) (i+1)
  ratios := fun a b d _ _ _ i =>
    ⟨(bounds hs hu _ _).1,(bounds hs hu _ _).2.1⟩
  trace := by
    intro a b d t _ _ _ ht
    rw [partition, add_sub_cancel_left, exp_natCast_mul, exp_log (by positivity)]
    exact trace _ _ _ (by omega)
  axes := by
    intro a b d t _ _ _ _
    unfold partition c
    push_cast
    constructor
    · ring
    constructor <;> ring

def psi (n t : ℕ) (s : ℝ) :=
  2*partition s n n n t - partition s n n n (2*t)

theorem expression (n t : ℕ) (s : ℝ) :
    psi n t s = (n:ℝ)^3 * (2*log (1+s^t) - log (1+(s^t)^2)) := by
  unfold psi partition
  rw [Nat.mul_comm 2 t, pow_mul]
  push_cast
  ring

theorem tune {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, psi n t s = 1/1000 := by
  have hc : ContinuousOn (psi n t) (Set.Icc 0 1) := by
    rw [show psi n t = fun s => (n:ℝ)^3 * (2*log (1+s^t) - log (1+(s^t)^2))
      from funext (expression n t)]
    apply continuousOn_const.mul
    apply ContinuousOn.sub
    · apply continuousOn_const.mul
      apply ContinuousOn.log (by fun_prop)
      intro s hs
      exact ne_of_gt (by have := hs.1; positivity)
    · apply ContinuousOn.log (by fun_prop)
      intro s _
      exact ne_of_gt (by positivity)
  have he : psi n t 1 = (n:ℝ)^3*log 2 := by
    rw [expression,one_pow,one_pow,show (1:ℝ)+1=2 by norm_num]
    ring
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  apply intermediate_value_Icc zero_le_one hc
  constructor
  · rw [expression]; simp [zero_pow ht.ne']
  · rw [he]
    have hh := mul_le_mul (one_le_pow₀ hx (n:=3)) hl (by norm_num) (by positivity)
    linarith

theorem small {s : ℝ} {n t : ℕ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (h : psi n t s = 1/1000) : (n:ℝ)^3 * s^t ≤ 1/500 := by
  have hv : s^t ≤ 1 := pow_le_one₀ hs hu
  have h₀ : 0 ≤ s^t := by positivity
  have a : log (1+(s^t)^2) ≤ log (1+s^t) := log_le_log (by positivity)
    (by nlinarith only [hv,h₀])
  have b := one_sub_inv_le_log_of_pos (show 0 < 1+s^t by positivity)
  have c : s^t/2 ≤ 1 - (1+s^t)⁻¹ := by
    field_simp
    nlinarith only [hv,h₀]
  rw [expression] at h
  have d : s^t / 2 ≤ 2*log (1+s^t) - log (1+(s^t)^2) := by linarith
  linarith only [h, mul_le_mul_of_nonneg_left d (show 0 ≤ (n:ℝ)^3 by positivity)]

theorem escape {t : ℕ} (ht : 3 ≤ t) :
    ∃ (A : ℕ → ℕ → ℕ → ℕ → ℝ) (H : Thermal.Tori A),
      2*A (3*t) (3*t) (3*t) t - A (3*t) (3*t) (3*t) (2*t) = 1/1000 ∧
      ∀ n i, (↑(3*t) : ℝ)^3 * H.r n n n i ^ t ≤ 1/500 := by
  obtain ⟨s,⟨hs,hu⟩,eq⟩ := tune (n := 3*t) (t := t) (by omega) (by omega)
  refine ⟨partition s,model hs hu,eq,fun n i => ?_⟩
  have v := bounds hs hu (n*n*n) (i+1)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.1 (v.2.2 (by omega)) t)
    (show 0 ≤ (↑(3*t) : ℝ)^3 by positivity)).trans (small hs hu eq)

end Gromov.Quantum.ThermalScale.Multiplicity
