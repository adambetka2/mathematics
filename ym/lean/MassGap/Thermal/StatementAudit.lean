import MassGap.Thermal

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open Gromov.Quantum.Thermal YMMassGap YMMassGap.ContinuumTarget
open YMMassGap.ThermalBridge YMMassGap.Final

example (D : ℕ → ℕ) (Z : Run) : thermalSteps D Z = thermal D Z := rfl

example (Z : Table) (H : Tori Z) {t : ℕ} (ht : 3 ≤ t) :
    3 * defect Z t ≤ 2 * (81 * Z t t t t - Z (3*t) (3*t) (3*t) (3*t)) :=
  pressure_controls H ht

example (Z : Table) (H : Tori Z) {t : ℕ} (ht : 3 ≤ t)
    (test : pressure Z t ≤ 3/2000) : pressure Z (3*t) ≤ 1/2000 :=
  reserve H ht test

example (Z : Table) (H : Tori Z) {t : ℕ} (ht : 2000 ≤ t)
    (test : pressure Z t ≤ 3/100) : defect Z (148*t) ≤ 1/1000 :=
  symmetric_standard H ht test

example (L : ℕ) (b : ℝ) :
    HasDerivAt (Wilson.P L)
      (486 * (L:ℝ)^4 * (Wilson.mean L b - Wilson.mean (3*L) b)) b :=
  Wilson.P_deriv L b

example (L : ℕ) (b : ℝ) :
    486 * (L:ℝ)^4 * (∫ x in (0:ℝ)..b, Wilson.mean L x - Wilson.mean (3*L) x) =
      81 * Wilson.free L b - Wilson.free (3*L) b := Wilson.identity L b

example {D : ℕ → ℕ} {Z : Run} {k : ℕ} {β : ℕ → ℕ → ℝ}
    (law : Transfer Z) (hz : ∀ᶠ p in atTop, ∀ᶠ N in atTop, Wilson.Matches (Z p N) k (β p N)) :
    (thermalSteps D Z).Nonempty ↔ (Wilson.measured D k β).Nonempty :=
  Wilson.measured_iff law hz

example {D : ℕ → ℕ} {Z : Run} {k A : ℕ} {β : ℕ → ℕ → ℝ}
    {Φ v : ℝ → ℝ} {B C : ℝ} (h : Wilson.Calibrated D Z k A β Φ v B C) :
    0 < (A:ℝ) ∧ ∀ᶠ p in atTop, ∃ᶠ N in atTop, ∃ t : ℕ, 3 ≤ t ∧ (t:ℝ) ≤ A*D N ∧
      defect (Z p N) t ≤ 1/1000 := Wilson.calibrated h

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) {P : Set H} (hd : Dense P) {s h m : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hm_pos : 0 < m) (hm : IsLUB {a | S.OpenGap a} m) :
    IsLUB {r : ℝ | ∃ y ∈ P, 0 < Periods.loss S y h s ∧
      r = Periods.loss S y h (s + h) / Periods.loss S y h s} (Real.exp (-m * h)) :=
  Periods.variational_mass S hd hs hh hm_pos hm

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) {P : Set H} (hd : Dense P) {s h η : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hη0 : 0 ≤ η) (hη : η < 27 / 223)
    (test : ∀ y ∈ P, ∃ A₀ A₁ : ℝ,
      A₁ ≤ 98 / 125 * A₀ ∧
      A₀ ≤ (1 + η) * Periods.loss S y h s ∧
      Periods.loss S y h (s + h) ≤ A₁ + η * Periods.loss S y h s) :
    S.OpenGap (-Real.log (98 / 125 * (1 + η) + η) / h) :=
  Periods.fixed_relative_tolerance_standard S hd hs hh hη0 hη test

example : ∃ (S : Sector Periods.C3) (P : Set Periods.C3),
    Dense (Submodule.span ℂ P : Set Periods.C3) ∧
    (∀ y ∈ P, Periods.loss S y 1 2 ≤ Real.exp (-Real.log 2 * 1) * Periods.loss S y 1 1) ∧
    ¬ S.OpenGap (Real.log 2) :=
  Periods.span_dense_fixed_three_times_false

example {ε q s h δ : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hs : 0 ≤ s) (hh : 0 < h) (hδ : 0 < δ) :
    ∃ (S : Sector Periods.C3) (A₀ A₁ : Periods.C3 → ℝ),
      (∀ y : Periods.C3, ‖y‖ ≤ 1 →
        |A₀ y - Periods.loss S y h s| ≤ ε ∧
        |A₁ y - Periods.loss S y h (s + h)| ≤ ε ∧
        A₁ y ≤ q * A₀ y) ∧
      ¬ S.OpenGap δ :=
  Periods.uniform_absolute_error_insufficient hε hq0 hs hh hδ
