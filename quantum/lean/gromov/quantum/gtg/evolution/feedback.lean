module

public import gromov.quantum.gtg.evolution.chaos

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

/-- Subtract the measured error along each probe direction. -/
def correct (j : J → H) (α : ℝ) (x : H) := x - α • mix j (response j x)

theorem feedback {j : J → H} {L α : ℝ} (hw : Overlap j L) (x : H) :
    ‖correct j α x‖^2 + α*(2-α*L)*power (response j x) ≤ ‖x‖^2 := by
  rw [correct,norm_sub_sq_real,real_inner_comm,real_inner_smul_left,matched,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (hw (response j x)) (sq_nonneg α)]

/-- Nonlinear forecast errors, with a possibly changing family of sensors.
Only the errors actually reached by the two trajectories need coverage. -/
theorem synchronize (e d : ℕ → H) (j : ℕ → J → H) {L α a G : ℝ}
    (hw : ∀ n, Overlap (j n) L) (ha : 0 ≤ α) (hl : α*L ≤ 2)
    (hc : 0 ≤ 1-α*(2-α*L)*a) (hg : 0 ≤ G)
    (forecast : ∀ n, ‖d n‖^2 ≤ G * ‖e n‖^2)
    (cover : ∀ n, a * ‖d n‖^2 ≤ power (response (j n) (d n)))
    (law : ∀ n, e (n+1) = correct (j n) α (d n)) (n : ℕ) :
    ‖e n‖^2 ≤ ((1-α*(2-α*L)*a)*G)^n * ‖e 0‖^2 := by
  let q := (1-α*(2-α*L)*a)*G
  apply Step.iterate (E := fun i => ‖e i‖^2)
    (D := fun i => q*‖e i‖^2 - ‖e (i+1)‖^2) (mul_nonneg hc hg)
    (fun _ => add_sub_cancel _ _)
  intro i
  rw [law i]
  apply sub_nonneg.mpr
  unfold q
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (forecast i) hc)
  linarith only [feedback (α := α) (hw i) (d i),
    mul_le_mul_of_nonneg_left (cover i) (mul_nonneg ha (sub_nonneg.mpr hl))]

/-- Coupling to the driving tent map with strength 3/4 synchronizes even
though the uncoupled system is sensitive on every relative neighborhood. -/
theorem tent_sync (x y : ℕ → ℝ) (drive : ∀ n, x (n+1) = tent (x n))
    (slave : ∀ n, y (n+1) = (tent (y n) + 3*tent (x n))/4) (n : ℕ) :
    (y n-x n)^2 ≤ (1/4:ℝ)^n * (y 0-x 0)^2 := by
  apply Step.iterate (E := fun i => (y i-x i)^2)
    (D := fun i => foldLoss (y i) (x i)/16) (by norm_num) _
    (fun i => div_nonneg (fold _ _).2 (by norm_num))
  intro i
  have h := (fold (y i) (x i)).1
  unfold Step at *
  rw [drive, slave]
  linarith only [h]

end Gromov.Quantum.GTG.Evolution
