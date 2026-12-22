import Gromov.Physics.Antipodal
set_option autoImplicit false
noncomputable section

open Gromov.Physics.Antipodal

example {m : ℕ} (f : (Fin (m+1) → ℝ) → Fin m → ℝ)
    (h : ContinuousOn f (Metric.sphere 0 1)) :
    ∃ x ∈ Metric.sphere (0:Fin (m+1) → ℝ) 1, f x = f (-x) := by
  have he : Metric.sphere (0:Fin (m+1) → ℝ) 1 = {x | ‖x‖ = 1} := by
    ext x; simp
  rw [he] at h ⊢
  exact borsuk_ulam one_pos (Pi.basisFun ℝ (Fin (m+1))).linearIndependent h

example {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hi : ¬FiniteDimensional ℝ V) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (f : V → Fin m → ℝ) (hf : ContinuousOn f {x | ‖x‖ = ρ}) :
    ∃ x : V, ‖x‖ = ρ ∧ f x = f (-x) := finite_outputs hρ hi hf
