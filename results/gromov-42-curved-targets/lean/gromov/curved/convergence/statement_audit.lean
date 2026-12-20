import gromov.curved.convergence

open Filter Topology Gromov.Curved.Convergence

variable (n : ℕ) (x : Fin n → ℝ)

example (f : (Fin n → ℝ) → ℝ) :
    (↑f : Filter.Germ (𝓝 x) ℝ) ∈ analyticRing x ↔ AnalyticAt ℝ f x :=
  analytic_iff.symm

example : ∃ A : Subring (Filter.Germ (𝓝 x) ℝ), IsNoetherianRing A ∧
    ∀ u : Filter.Germ (𝓝 x) ℝ, u ∈ A ↔
      ∃ f : (Fin n → ℝ) → ℝ, AnalyticAt ℝ f x ∧ ↑f = u :=
  ⟨analyticRing x,analytic_noetherian x,fun _ => mem_analyticRing⟩

example (f : MvPowerSeries (Fin n) ℝ) (hf : Converges f) :
    AnalyticAt ℝ (fun y : Fin n → ℝ => ∑' a : Fin n →₀ ℕ,
      MvPowerSeries.coeff a f * ∏ i, (y i - x i) ^ a i) x := analytic_read hf x
