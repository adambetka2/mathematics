module

public import ym_mass_gap.quantum_rigidity.spin_heat
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniqueness for the finite spin equation in shift-bits.md §5

Only integer displacements are sampled. The time variable is real.
The sum of squared errors is nonincreasing by periodic telescoping.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.SpinHeat

theorem dissipation (N : ℕ) (u : ℝ → ℝ) (p : ∀ x, u (x+N) = u x) :
    ∑ i ∈ Finset.range N, 2*u i*(u (i+1) + u (i-1) - 2*u i) ≤ 0 := by
  let g (i : ℕ) := u i ^ 2 - u (i-1)^2
  have last : g N = g 0 := by
    have a := p 0
    have b := p (-1)
    rw [zero_add] at a
    rw [add_comm,← sub_eq_add_neg] at b
    simp [g,a,b]
  have h (i : ℕ) : 2*u i*(u (i+1) + u (i-1) - 2*u i) ≤ g (i+1) - g i := by
    simp only [g,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    nlinarith only [sq_nonneg (u (i+1) - u i),sq_nonneg (u (i-1) - u i)]
  apply (Finset.sum_le_sum (s := Finset.range N) fun i _ => h i).trans
  rw [Finset.sum_range_sub,last,sub_self]

theorem zero_solution (N : ℕ) (u : ℝ → ℝ → ℝ)
    (period : ∀ x t, u (x+N) t = u x t)
    (init : ∀ i : ℕ, i < N → u i 0 = 0)
    (diff : ∀ (i : ℕ) (t : ℝ), HasDerivAt (u i)
      (u (i+1) t + u (i-1) t - 2*u i t) t)
    (i : ℕ) (hi : i < N) (t : ℝ) (ht : 0 ≤ t) : u i t = 0 := by
  let E (s : ℝ) := ∑ j ∈ Finset.range N, u j s ^ 2
  have d (s : ℝ) : HasDerivAt E
      (∑ j ∈ Finset.range N, 2*u j s*(u (j+1) s + u (j-1) s - 2*u j s)) s := by
    simpa [E] using HasDerivAt.fun_sum (u := Finset.range N)
      (fun j _ => (diff j s).pow 2)
  have a : Antitone E := by
    apply antitone_of_deriv_nonpos (fun s => (d s).differentiableAt)
    intro s
    rw [(d s).deriv]
    exact dissipation N (fun x => u x s) (fun x => period x s)
  have z : E 0 = 0 := Finset.sum_eq_zero fun j hj => by
    rw [init j (Finset.mem_range.mp hj)]
    norm_num
  have h : u i t ^ 2 ≤ E t := Finset.single_le_sum (f := fun j : ℕ => u j t ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hi)
  nlinarith only [h,a ht,z]

theorem unique {N : ℕ} (he : Even N) (hn : 0 < N) (c : ℝ → ℝ → ℝ)
    (period : ∀ x t, c (x+N) t = c x t)
    (init : ∀ i : ℕ, i < N → c i 0 = if i = 0 then 1 else 0)
    (diff : ∀ (i : ℕ) (t : ℝ), HasDerivAt (c i)
      (c (i+1) t + c (i-1) t - 2*c i t) t)
    (i : ℕ) (hi : i < N) (t : ℝ) (ht : 0 ≤ t) : c i t = heat N i t := by
  apply sub_eq_zero.mp
  refine zero_solution N (fun x s => c x s - heat N x s) ?_ ?_ ?_ i hi t ht
  · intro x s
    rw [period,periodic he hn]
  · intro j hj
    rw [init j hj,initial hj,sub_self]
  · intro j s
    convert (diff j s).sub (heat_equation N j s) using 1
    ring

end YMMassGap.SpinHeat
