module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Weight
open Finset
variable {n m : ℕ}

def node (i : Fin n) : ℝ := ((i.val : ℝ) + 1) / ((n : ℝ) + 1)

theorem node_pos (i : Fin n) : 0 < node i := by unfold node; positivity

theorem node_le (i : Fin n) : node i ≤ 1 := by
  unfold node
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
  rw [one_mul]
  gcongr
  exact i.isLt.le

theorem node_injective : Function.Injective (node (n := n)) := by
  intro i j h
  unfold node at h
  have hh := (div_left_inj₀ (show (n : ℝ)+1 ≠ 0 by positivity)).mp h
  exact Fin.ext (by exact_mod_cast add_right_cancel hh)

def sample (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun a i := ∑ j : Fin n, a j * node i ^ j.val
  map_add' a b := by funext i; simp [add_mul, sum_add_distrib]
  map_smul' c a := by funext i; simp [mul_sum, mul_assoc]

theorem sample_injective : Function.Injective (sample n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero node_injective (congrFun ha)

theorem interpolate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin n → ℝ) (M : ℝ), 0 ≤ M →
      (∀ i : Fin n, |∑ j, a j * node i ^ j.val| ≤ M) → ∀ j, |a j| ≤ C * M := by
  let V := (LinearEquiv.ofBijective (sample n)
    ⟨sample_injective, LinearMap.injective_iff_surjective.mp sample_injective⟩).toContinuousLinearEquiv
  let W := V.symm.toContinuousLinearMap
  refine ⟨‖W‖ + 1, by positivity, ?_⟩
  intro a M hM h i
  have hb : ‖V a‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).mpr (fun j => ?_)
    rw [Real.norm_eq_abs]
    exact h j
  calc
    |a i| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _
    _ = ‖W (V a)‖ := by change _ = ‖V.symm (V a)‖; rw [V.symm_apply_apply]
    _ ≤ ‖W‖ * ‖V a‖ := W.le_opNorm _
    _ ≤ _ := by gcongr; linarith

def evaluate (a : Fin n → Fin m → ℝ) (s t : ℝ) : ℝ :=
  ∑ i : Fin n, (∑ j : Fin m, a i j * t^j.val) * s^i.val

theorem interpolate_box (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin n → Fin m → ℝ) (u v M : ℝ),
      0 ≤ u → 0 ≤ v → 0 ≤ M →
      (∀ i j, |evaluate a (u * node (n := n) i) (v * node (n := m) j)| ≤ M) →
      ∀ i j, |a i j| * u^i.val * v^j.val ≤ C * M := by
  obtain ⟨C,hC,h⟩ := interpolate n
  obtain ⟨D,hD,g⟩ := interpolate m
  refine ⟨D*C, by positivity, ?_⟩
  intro a u v M hu hv hM he i j
  let z : Fin n → Fin m → ℝ := fun k l => a k l * u^k.val * v^l.val
  have hh (l : Fin m) : |∑ q : Fin m, z i q * node l^q.val| ≤ C*M := by
    apply h (fun k => ∑ q, z k q * node l^q.val) M hM _ i
    intro k
    convert he k l using 2
    unfold evaluate
    apply sum_congr rfl
    intro b _
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro d _
    unfold z
    rw [mul_pow, mul_pow]
    ring
  have hd := g (z i) (C*M) (by positivity) hh j
  rw [mul_assoc D, ← abs_of_nonneg (pow_nonneg hu i.val),
    ← abs_of_nonneg (pow_nonneg hv j.val), ← abs_mul, ← abs_mul]
  exact hd

theorem exponent_le {a C δ : ℝ} {i j : ℕ} (ha : 0 < a) (hc : 0 < C) (hδ : 0 < δ)
    (h : ∀ s : ℝ, 0 < s → s ≤ δ → a * s^i ≤ C * s^j) : j ≤ i := by
  by_contra! hji
  let s := min (min δ 1) (a / (2*C))
  have hs : 0 < s := by unfold s; positivity
  have h1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have he := h s hs ((min_le_left _ _).trans (min_le_left _ _))
  have hh : C * s^j ≤ C * s^(i+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h1 hji) hc.le
  rw [pow_succ, mul_comm (s^i), ← mul_assoc] at hh
  have hsmall : s * (2*C) ≤ a := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (min_le_right _ _)
  have := le_of_mul_le_mul_right (he.trans hh) (pow_pos hs i)
  linarith

end Gromov.Physics.Projected.Weight
