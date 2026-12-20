import ym_mass_gap.sparse_pressure

open MeasureTheory Real Set
open YMMassGap YMMassGap.Opposite YMMassGap.Opposite.Moments
open YMMassGap.QuantumRigidity.StrippedContinuumCore

example {A : ℕ} {D : ℕ → ℕ} {Z : ℕ → ℕ → ThermalBridge.Table}
    (a : 0 < A)
    (cal : ∀ p₀, ∃ p ≥ p₀, ∀ k₀, ∃ k ≥ k₀, 2000 ≤ A*D k ∧
      ThermalBridge.pressure (Z p k) (A*D k) ≤ 151/100000)
    (S : StrippedSpectralCore)
    (link : ∀ u ∈ S.cyclicSet, SparseRead (S.diagMeasure u) A D Z) :
    S.proj (Ioo 0 (log (1900/96) / (2*(A:ℝ)))) = 0 :=
  sparse_pressure_transfer a cal S link

example {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} [ν.IsOpenPosMeasure] (ρ : X → Measure ℝ)
    [∀ x, IsFiniteMeasure (ρ x)] (hn : ∀ x, ∀ᵐ E ∂ρ x, 0 ≤ E)
    {τ δ : ℝ} (ht : 0 < τ)
    (hc : ∀ i : ℕ, Continuous (fun x => drop (ρ x) τ (i+1)))
    (hi : ∀ i : ℕ, Integrable (fun x => drop (ρ x) τ (i+1)) ν)
    (avg : ∀ j : ℕ, (∫ x, drop (ρ x) τ (j+2) ∂ν) ≤
      exp (-τ*δ) * ∫ x, drop (ρ x) τ (j+1) ∂ν)
    (x : X) : ρ x (Ioo 0 δ) = 0 :=
  phase_exclusion ρ hn ht rfl hc hi avg x
