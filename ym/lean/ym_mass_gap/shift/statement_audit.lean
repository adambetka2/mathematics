import ym_mass_gap.shift

open MeasureTheory Real Set Filter
open scoped Topology
open YMMassGap YMMassGap.Shift YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

example (A : Action G) {t : ℕ} (ht : 0 < t) (h : ℕ) :
    defect A ν t h = 2 * (1 - shiftedZ A ν t h / torus A ν (2*t) (2*t) (2*t) (2*t)) :=
  defect_ratio A ht h

example {b : Run G} {γ : ℝ} (hg : 0 < γ)
    (test : ∃ M : ℝ, ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      exp (γ*b.R p) * defect (b.action p N) ν (b.t p N) (b.shift p N) ≤ M)
    {A : Type} [TopologicalSpace A] [MeasurableSpace A] (α : Measure A)
    [α.IsOpenPosMeasure] (ρ : A → Measure ℝ) (fam : Family α ρ)
    (samples : b.Samples ν 1 (mix α ρ)) (a : A) :
    ρ a (Iio (γ / 2)) = 0 := by
  have h := samples.exclusion fam hg.le test a
  norm_num [rate] at h
  exact h

example {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop, 2000 ≤ L*D N ∧
      3*(L*D N) ≤ b.t p N ∧ 2*(b.t p N:ℝ) = b.R p * D N ∧
      ThermalBridge.pressure (table (b.action p N) ν) (L*D N) ≤ 151/100000) :
    Pass b.R (b.cost ν) (log (1900/96)/(2*L)) :=
  pressure_pass hl D b test

variable [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

example (A : Action G) (pure : ∀ g, A.link g = 0) {t : ℕ} (ht : 2 ≤ t) (h : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℝ in 𝓝 0,
      defect (A.at b) ν t h ≤ 4 * (B * |b|)^(4*(2*t)) := Tube.origin ν A pure ht h

example {δ D R : ℝ} {t h : ℕ} (A : Action G) (pure : ∀ g, A.link g = 0)
    (ht : 2 ≤ t) (hd : 0 < δ) (dd : 0 < D) (size : 2*(t:ℝ) = R*D)
    (u : Aligned (fun b => defect (A.at b) ν t h) (exp (-δ/D))) :
    exp (4*δ*R) * defect A ν t h ≤ 4 := Tube.aligned_defect pure ht hd dd size u
