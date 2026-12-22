module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Topology Finset Real

namespace Gromov.Quantum.Translate

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : H} {w : D → H} {p δ : ℝ} {m g : D → ℝ}

theorem midpoint {y : H} {a s : ℝ} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1)
    (hm : ⟪v,y⟫ = exp (a-p)) (hs : p+s/2 ≤ a) : ‖v-y‖^2 ≤ -s := by
  rw [norm_sub_sq_real, hv, hy, hm]
  linarith only [add_one_le_exp (a-p),hs]

section Directions

variable [Fintype D]
  (hv : ‖v‖ = 1) (hw : ∀ d, ‖w d‖ = 1)
  (hm : ∀ d, ⟪v,w d⟫ = exp (m d-p)) (hg : ∀ d, p+g d/2 ≤ m d)
  (hδ : -(∑ d, g d) ≤ δ)

include hv hw hm hg hδ

theorem sum_le : ∑ d, ‖v-w d‖^2 ≤ δ := by
  refine le_trans (sum_le_sum (fun d _ => midpoint hv (hw d) (hm d) (hg d))) ?_
  rwa [sum_neg_distrib]

theorem step_le (d : D) : ‖v-w d‖^2 ≤ δ :=
  (single_le_sum (s := univ) (f := fun i => ‖v-w i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ d)).trans (sum_le hv hw hm hg hδ)

theorem overlap (d : D) : 1 - δ/2 ≤ ⟪v,w d⟫ ∧ ⟪v,w d⟫ ≤ 1 := by
  have hh := step_le hv hw hm hg hδ d
  have hn := sq_nonneg ‖v-w d‖
  rw [norm_sub_sq_real, hv, hw] at hh hn
  constructor <;> linarith only [hh,hn]

theorem word (U : D → H → H) (hu : ∀ d, Isometry (U d))
    (he : ∀ d, U d v = w d) (L : List D) :
    ‖v - L.foldr U v‖ ≤ L.length * √δ := by
  induction L with
  | nil => simp
  | cons d l ih =>
    rw [List.foldr_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    have hi : ‖w d - U d (l.foldr U v)‖ = ‖v - l.foldr U v‖ := by
      rw [← he, ← dist_eq_norm, (hu d).dist_eq, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub v (w d) _).trans
      (add_le_add (le_sqrt_of_sq_le (step_le hv hw hm hg hδ d)) (hi.le.trans ih))

end Directions

theorem expectation {y : H} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (A : H →L[ℝ] H) :
    |⟪v,A v⟫ - ⟪y,A y⟫| ≤ 2*‖A‖*‖v-y‖ := by
  rw [show ⟪v,A v⟫ - ⟪y,A y⟫ = ⟪v-y,A v⟫ + ⟪y,A (v-y)⟫ by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring]
  have h₁ := (abs_real_inner_le_norm (v-y) (A v)).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm y (A (v-y))).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
  rw [hv, mul_one] at h₁
  rw [hy, one_mul] at h₂
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

section Limit

variable {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, InnerProductSpace ℝ (X n)]
  {v y : ∀ n, X n} {δ : ℕ → ℝ}

theorem overlap_limit (hv : ∀ n, ‖v n‖ = 1) (hy : ∀ n, ‖y n‖ = 1)
    (hs : ∀ᶠ n in atTop, ‖v n - y n‖^2 ≤ δ n) (hz : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⟪v n,y n⟫) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => 1 - δ n/2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hz.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hs] with n hn
    rw [norm_sub_sq_real, hv, hy] at hn
    linarith only [hn]
  · refine .of_forall fun n => ?_
    have hh := sq_nonneg ‖v n - y n‖
    rw [norm_sub_sq_real, hv, hy] at hh
    linarith only [hh]

theorem expectation_limit (hv : ∀ n, ‖v n‖ = 1) (hy : ∀ n, ‖y n‖ = 1)
    (hs : ∀ᶠ n in atTop, ‖v n - y n‖^2 ≤ δ n) (hz : Tendsto δ atTop (𝓝 0))
    {A : ∀ n, X n →L[ℝ] X n} {C : ℝ} (ha : ∀ᶠ n in atTop, ‖A n‖ ≤ C) :
    Tendsto (fun n => |⟪v n,A n (v n)⟫ - ⟪y n,A n (y n)⟫|) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => 2*C*√(δ n)) atTop (𝓝 0) := by
    simpa using hz.sqrt.const_mul (2*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun n => abs_nonneg _) ?_
  filter_upwards [hs,ha] with n hn hA
  exact (expectation (hv n) (hy n) (A n)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) (le_sqrt_of_sq_le hn)
      (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hA)))

end Limit

def radialSum (N : ℕ) : ℝ := ∑ r ∈ range N, 1 / ((r:ℝ)+1)

def profile (N r : ℕ) : ℝ := 1 - radialSum (min r N) / radialSum N

def energy (N : ℕ) : ℝ :=
  ∑ r ∈ range N, ((r:ℝ)+1) * (profile N (r+1) - profile N r)^2

theorem log_lower (N : ℕ) : log ((N:ℝ)+1) ≤ radialSum N := by
  induction N with
  | zero => simp [radialSum]
  | succ N ih =>
    have h₀ : 0 < (N:ℝ)+1 := by positivity
    have hh := log_le_sub_one_of_pos
      (div_pos (show 0 < (N:ℝ)+1+1 by positivity) h₀)
    rw [log_div (by positivity) h₀.ne',
      show ((N:ℝ)+1+1)/(N+1)-1 = 1/(N+1) by field_simp; ring] at hh
    rw [show radialSum (N+1) = radialSum N + 1/((N:ℝ)+1) from sum_range_succ _ _,
      Nat.cast_succ]
    linarith only [ih,hh]

theorem radialSum_atTop : Tendsto radialSum atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono log_lower (tendsto_log_atTop.comp ht)

theorem profile_zero (N : ℕ) : profile N 0 = 1 := by simp [profile, radialSum]

theorem profile_end {N r : ℕ} (hN : 0 < N) (hr : N ≤ r) : profile N r = 0 := by
  have hp := (log_pos (by simp [hN] : (1:ℝ) < (N:ℝ)+1)).trans_le (log_lower N)
  rw [profile, min_eq_right hr, div_self hp.ne', sub_self]

theorem profile_limit (r : ℕ) : Tendsto (fun N => profile N r) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_inv_atTop_zero.comp radialSum_atTop).const_mul (radialSum r))
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop r] with N hN
  simp [profile, min_eq_left hN, div_eq_mul_inv]

theorem energy_eq (N : ℕ) : energy N = (radialSum N)⁻¹ := by
  have hs : energy N = radialSum N / radialSum N ^ 2 := by
    conv_rhs => lhs; rw [radialSum]
    rw [energy, sum_div]
    refine sum_congr rfl fun r hr => ?_
    have h := mem_range.mp hr
    rw [profile, profile, min_eq_left (show r+1 ≤ N from h), min_eq_left h.le,
      show radialSum (r+1) = radialSum r + 1/((r:ℝ)+1) from sum_range_succ _ _]
    rw [add_div, show 1 - (radialSum r / radialSum N + 1/((r:ℝ)+1) / radialSum N) -
      (1 - radialSum r / radialSum N) = -(1/((r:ℝ)+1) / radialSum N) by ring,
      neg_sq, div_pow, ← mul_div_assoc]
    congr 1
    field_simp
  rw [hs]
  by_cases h : radialSum N = 0
  · simp [h]
  field_simp

theorem energy_limit : Tendsto energy atTop (𝓝 0) := by
  simpa only [funext energy_eq, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp radialSum_atTop)

theorem budget_limit {δ : ℕ → ℝ} {C : ℝ}
    (hn : ∀ᶠ n in atTop, 0 ≤ δ n) (hu : ∀ᶠ n in atTop, δ n ≤ C * energy n) :
    Tendsto δ atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using energy_limit.const_mul C) hn hu

end Gromov.Quantum.Translate
