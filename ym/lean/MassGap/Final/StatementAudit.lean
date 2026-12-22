import MassGap.Final

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R) (tables : (g : Gauge) → Reference g)
  {m : ℝ}

example : Problem tables ↔ Nonempty Gauge ∧ ∀ a : Gauge, ∃ V : Theory (tables a),
    ∃! b : ℝ, 0 < b ∧
      (∀ x : V.H, V.sector.law x {p | 0 < p 0 ∧ p 0 < b} = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ x : V.H,
        0 < V.sector.law x {p | b ≤ p 0 ∧ p 0 < b + ε} := Iff.rfl

example : Problem tables ↔ AllGroups tables := exact_target tables

example (hm : 0 < m) (hs : IsLUB {a | Q.sector.OpenGap a} m) :
    0 < m ∧ ∀ x : Q.H, Q.sector.law x {p | 0 < p 0 ∧ p 0 < m} = 0 :=
  at_supremum Q hm hs

example : AtMass Q m ↔ 0 < m ∧ IsLUB {a | Q.sector.OpenGap a} m := sharp_iff Q

example : Q.Massive ↔ ∃! m : ℝ, AtMass Q m := unique_mass Q

example (h : Q.sector.OpenGap m) : ∃ δ, AtMass Q δ ∧ m ≤ δ := lower_bound Q h

example : (∃! b : ℝ, AtMass Q b) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ n B f (k : ℕ),
    Q.sector.law (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)
      {p | (k+1:ℝ)⁻¹ ≤ p 0 ∧ p 0 ≤ δ-(k+1:ℝ)⁻¹} = 0 := word_test Q

example (h : AtMass Q m) (ε : ℝ) (he : 0 < ε) :
    ∃ n B f, 0 < Q.sector.law (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)
      {p | m ≤ p 0 ∧ p 0 < m + ε} := word_near Q h he

example : Problem tables ↔ Nonempty Gauge ∧ ∀ a : Gauge, ∃ V : Theory (tables a),
    ∃ δ : ℝ, 0 < δ ∧ ∀ n B f, ∃ C : ℝ, ∀ s : ℝ, ∃ t : ℝ, s ≤ t ∧
      let x := V.sector.center (word V.fields.Φ n B f V.fields.vacuum : V.H)
      (inner ℂ x (V.sector.T t x)).re ≤ Real.exp (-δ*t)*C :=
  problem_iff_correlations tables

example (F : Vacuum.Family Q.sector) (δ : ℝ) :
    Q.sector.OpenGap δ ↔ 0 < δ ∧
      ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0, ∀ r : ℝ, r < δ →
        ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
          r * ((F.read x hx h).cutoff n).M t ≤ (F.read x hx h).net n t :=
  vacuum_iff Q F

example (F : Vacuum.Family Q.sector) {δ : ℝ} (hd : 0 < δ) (h : F.Survives δ) :
    ∃ b : ℝ, AtMass Q b ∧ δ ≤ b := from_vacuum Q F hd h

example (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {s : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (clock : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (test : ∀ x hx h, ∃ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ᶠ n in atTop,
      0 ≤ (F.read x hx h).split.bend n t + (F.read x hx h).split.vacuum n t +
        (F.κ n / 2 - δ) * (p x hx h n t ht).rate (s n)) :
    ∃ b : ℝ, AtMass Q b ∧ δ ≤ b :=
  from_flexibility Q F p hd (spacing:=s) ⟨clock,test⟩

example (F : Vacuum.Family Q.sector) (G : F.Blocks) {δ : ℝ}
    (hd : 0 < δ) (h : ∀ x hx h, (G x hx h).Test δ) :
    ∃ b : ℝ, AtMass Q b ∧ δ ≤ b := from_gauss Q F G hd h

example (hg : Nonempty Gauge) (build : ∀ a : Gauge, ∃ V : Theory (tables a),
    ∃ F : Vacuum.Family V.sector, ∃ δ > 0, F.Survives δ) :
    Nonempty Gauge ∧ ∀ a : Gauge, ∃ V : Theory (tables a), ∃! b : ℝ, AtMass V b :=
  problem_of_vacuum tables hg build

open scoped YMMassGap.AxisContinuum RealInnerProductSpace
example (F : AxisContinuum.Family Q) {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (test : ∀ j, ∀ x y : Q.H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y,F.K j x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d j)
    (mean : ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, d j ≤ (n:ℝ)/10^25) :
    ∃ᶠ j : ℕ in atTop, ∃ m : ℝ, AtMass Q m ∧ F.s₀ / 2^j / 2 ≤ m :=
  from_shear Q F hd test mean

example {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0, SelfRotor.Matches (K u t)
      (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hr : ∀ u ∈ U, ∃ d > 0, SelfRotor.Drops (K u) d) :
    ∃! m : ℝ, AtMass Q m := from_returns Q hc ht hu hm hr

example {C : ℕ → RigidityStep.Cutoff} {τ : ℝ} (scale : RigidityStep.Scaling Q C τ) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  from_refinement Q scale

example {n : ℕ} (B : Fin (n+1) → g.Label) (f : Fin (n+1) → Test)
    (hf : ∀ i, HasCompactSupport (f i))
    (h : ¬(R.correlation (n+1) B f).Matches g (fun _ => 0)) :
    ∃ (t : Test) (v : Q.fields.D), Q.fields.Φ (B 0) t v ≠ 0 := detected Q B f hf h

example : ¬ Problem (fun g => (tables g).badNormalization) := impossible_tables tables

example {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) :
    AtMass Q m ↔ 0 < m ∧
      (∀ y ∈ (Submodule.span ℂ (AxisContinuum.compactStates Q.fields) : Set Q.H),
        Periods.loss Q.sector y h (s+h) ≤ Real.exp (-m*h) * Periods.loss Q.sector y h s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ (Submodule.span ℂ (AxisContinuum.compactStates Q.fields) : Set Q.H),
        Real.exp (-(m+ε)*h) * Periods.loss Q.sector y h s <
        Periods.loss Q.sector y h (s+h) :=
  sharp_three_times Q hs hh

example (x : Q.H) (s h : ℝ) :
    Periods.loss Q.sector x h s =
      (inner ℂ x (Q.sector.T s x)).re - (inner ℂ x (Q.sector.T (s+h) x)).re := rfl

example {P : Set Q.H} (hd : Dense P) {s h δ : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hd₀ : 0 < δ) :
    Q.sector.OpenGap δ ↔ ∀ y ∈ P,
      Periods.loss Q.sector y h (s+h) ≤ Real.exp (-δ*h)*Periods.loss Q.sector y h s :=
  Periods.fixed_iff Q.sector hd hs hh hd₀

example (P : Periods.Sample) : P.A 1 - P.A 2 ≤ 98/125 * (P.A 0 - P.A 1) :=
  P.compare

example {a b : ℝ} (h : Periods.Linked a b) : b ≤ 98/125 * a := h.bound

example (C : RigidityStep.Cutoff) (B : C.Probe) :
    B.read 1 - B.read 2 ≤ (98/125)^2 * (B.read 0 - B.read 1) :=
  B.compare

example {C : ℕ → RigidityStep.Cutoff} {s τ : ℝ}
    {B : ∀ i, Q.H → (C i).Probe}
    (scale : RigidityStep.ThreeTimes Q.sector C s τ (probes Q) B) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  from_three_times Q scale

example {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (test : ∀ y ∈ probes Q, Periods.Linked (Periods.loss Q.sector y h s)
      (Periods.loss Q.sector y h (s+h))) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / h ≤ m :=
  from_periods Q hs hh test

example {τ : ℝ} (ht : 0 < τ) (h : Periodic.Words Q τ) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  from_periodic Q ht h

example {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H)) {h : ℝ} (hh : 0 < h)
    (test : ∀ y ∈ P, Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / h ≤ m :=
  from_mixture Q hd hh test

example {D : ℕ → ℕ} (hd : ∀ i, 0 < D i)
    (ht : Tendsto D atTop atTop) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun i => (⌈h*D i⌉₊:ℝ)/D i) atTop (𝓝 h) := Periods.rounded_limit hd ht hh

example (D : ℕ → ℕ) (Z : ℕ → ℕ → RigidityStep.Table) (h : ℝ) :
    h ∈ thermalSteps D Z ↔
      0 < h ∧ ∀ᶠ p in atTop, ∃ᶠ N in atTop, ∃ t : ℕ, 3 ≤ t ∧ (t:ℝ) ≤ h*D N ∧
        2 * Z p N (3*t) (3*t) (3*t) t - Z p N (3*t) (3*t) (3*t) (2*t) ≤ 1/1000 :=
  Iff.rfl

example {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (good : (thermalSteps D Z).Nonempty)
    (link : ∀ h ∈ thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    0 < sInf (thermalSteps D Z) ∧
      ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / sInf (thermalSteps D Z) ≤ m :=
  thermal_floor Q hd good link

example {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run} {k A : ℕ} {β : ℕ → ℕ → ℝ}
    {Φ v : ℝ → ℝ} {B C : ℝ}
    (bounds : ThermalBridge.Wilson.Calibrated D Z k A β Φ v B C)
    (link : ∀ h ∈ ThermalBridge.thermal D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ b : ℝ, AtMass Q b ∧ Real.log (125/98) / (A:ℝ) ≤ b :=
  from_thermal Q hd bounds link

section Boxes
attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  borelGauge borelSpace

example {C : ℕ → Torus.Cutoff (Torus.haar g.G)} {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (clock : Tendsto (fun i => (C i).a * (2*(C i).t)) atTop (𝓝 τ))
    (probe : Q.H → ∀ i, (C i).Probe)
    (first : ∀ x ∈ tests Q, Tendsto (fun i => (probe x i).read 0 - (probe x i).read 1) atTop
      (𝓝 (Periods.loss Q.sector x (2*τ) s)))
    (second : ∀ x ∈ tests Q, Tendsto (fun i => (probe x i).read 1 - (probe x i).read 2) atTop
      (𝓝 (Periods.loss Q.sector x (2*τ) (s+2*τ)))) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  from_boxes Q ⟨hs,hτ,clock,probe,first,second⟩

example {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (data : ∀ y ∈ (Submodule.span ℂ (AxisContinuum.compactStates Q.fields) : Set Q.H),
      Nonempty (Torus.Cubes (Torus.haar g.G)
        (Periods.loss Q.sector y h s) (Periods.loss Q.sector y h (s+h)))) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / h ≤ m := from_cubes Q hs hh data

end Boxes
