module

public import Gromov.Physics.Projected.Codimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Example

abbrev Plane := ℝ × ℝ

def L (r : ℝ) : Plane →L[ℝ] Plane :=
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  p.prod (r • p + r^2 • q)

def A : ℕ → Plane →L[ℝ] Plane
  | 0 => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  | 1 => (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  | 2 => (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  | _ => 0

def B : ℝ →L[ℝ] Plane := (0 : ℝ →L[ℝ] ℝ).prod 1

theorem apply_L (r : ℝ) (x : Plane) : L r x = (x.1, r*x.1 + r^2*x.2) := rfl
theorem apply_zero (x : Plane) : A 0 x = (x.1, 0) := rfl
theorem apply_one (x : Plane) : A 1 x = (0, x.1) := rfl
theorem apply_two (x : Plane) : A 2 x = (0, x.2) := rfl

theorem flat : Completes (A 0) B := by
  rintro ⟨a,b⟩
  refine ⟨(a,0),b,?_⟩
  change (a, (0:ℝ)) + (0,b) = (a,b)
  simp

private theorem abs_fst (x : Plane) : |x.1| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_fst_le x

private theorem abs_snd (x : Plane) : |x.2| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_snd_le x

theorem expansion : Expansion 2 L A 2 := by
  intro r hr hr' n hn x
  have he : |r*x.1| ≤ r * ‖x‖ := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (abs_fst x) hr.le
  have hf : |r^2*x.2| ≤ r^2 * ‖x‖ := by
    rw [abs_mul, abs_of_pos (pow_pos hr _)]
    exact mul_le_mul_of_nonneg_left (abs_snd x) (by positivity)
  have he' : r^2 * ‖x‖ ≤ r * ‖x‖ := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [apply_L, partialSum, norm_prod_le_iff]
    simp [apply_zero, Real.norm_eq_abs]
    exact ⟨by positivity, by linarith only [he, hf, he', abs_add_le (r*x.1) (r^2*x.2)]⟩
  · rw [apply_L, partialSum, norm_prod_le_iff]
    simp [Finset.sum_range_succ, apply_zero, apply_one, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (pow_pos hr _)] at hf
    exact ⟨by positivity, by linarith [mul_nonneg (sq_nonneg r) (norm_nonneg x)]⟩
  · rw [apply_L, partialSum, norm_prod_le_iff]
    simp [Finset.sum_range_succ, apply_zero, apply_one, apply_two]
    positivity

theorem equations (u : Jet 2 Plane) :
    block 2 A u = ![((u 0).1,0), ((u 1).1,(u 0).1), ((u 2).1,(u 1).1+(u 0).2)] := by
  funext i
  fin_cases i <;> norm_num [block_apply, Fin.sum_univ_succ, apply_zero, apply_one, apply_two,
    Prod.mk_add_mk]
  ring

theorem complete : obstacles A (Fin.last 2) = ⊥ := by
  apply eq_bot_iff.mpr
  intro ℓ hℓ
  change ℓ = 0
  apply LinearMap.ext
  intro x
  have h : x ∈ (obstacles A (Fin.last 2)).dualCoannihilator := by
    refine (neutral_iff _ _ _).mpr ⟨![(0,x.2), (0,0), (x.1,0)], ?_⟩
    rw [equations]
    funext j
    fin_cases j <;> norm_num [slot_apply, Fin.last]
  exact (Submodule.mem_dualCoannihilator x).mp h _ hℓ

theorem bounded_iff (y : Plane) : HasOrder L 0 y ↔ y = 0 := by
  refine (order_iff_jet expansion (by norm_num) flat complete (0 : Fin 3) y).trans ?_
  constructor
  · rintro ⟨u, h⟩
    rw [equations] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num [slot_apply] at h0 h1
    rw [← h0, h1.2]
    rfl
  · rintro rfl
    exact ⟨0, by simp⟩

theorem linear_loss_iff (y : Plane) : HasOrder L 1 y ↔ y.2 = 0 := by
  refine (order_iff_jet expansion (by norm_num) flat complete (1 : Fin 3) y).trans ?_
  constructor
  · rintro ⟨u, h⟩
    rw [equations] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num [slot_apply] at h0 h1
    rw [← h1, h0]
  · intro hy
    refine ⟨![(0,-y.1), (y.1,0), (0,0)], ?_⟩
    rw [equations]
    funext j
    fin_cases j <;> norm_num [slot_apply]
    exact Prod.ext rfl hy.symm

theorem rotation_counterexample :
    (1,0) ∈ Set.range (A 0) ∧ ¬ HasOrder L 0 (1,0) ∧
      HasOrder L 1 (1,0) ∧ NeedsOrder L 1 (1,0) ∧ NeedsOrder L 2 (0,1) := by
  have h0 : ¬ HasOrder L 0 (1,0) := by rw [bounded_iff]; simp
  have h1 : ¬ HasOrder L 1 (0,1) := by rw [linear_loss_iff]; simp
  exact ⟨⟨(1,0),rfl⟩, h0, (linear_loss_iff _).mpr rfl,
    (fixed_source expansion (by norm_num) flat complete (0 : Fin 3) _).2 h0,
    (fixed_source expansion (by norm_num) flat complete (1 : Fin 3) _).2 h1⟩

end Gromov.Physics.Projected.Example
