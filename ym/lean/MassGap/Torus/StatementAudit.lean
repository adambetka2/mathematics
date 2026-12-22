import MassGap.Torus

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open Gromov.Quantum.ThermalScale
open YMMassGap YMMassGap.RigidityStep YMMassGap.Torus

section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A D : Action G)

example (a b c t : ℕ) : torus A ν a b c t =
    ∫ U, Real.exp (-((∑ p, ∑ i, ∑ j, A.E (U (p,i) * U (shift a b c t i p,j) *
      (U (shift a b c t j p,i))⁻¹ * (U (p,j))⁻¹)) / 2 + ∑ p, ∑ i, A.link (U (p,i))))
      ∂Measure.pi fun _ : (Fin a × Fin b × Fin c × Fin t) × Fin 4 => ν := rfl

example (t : ℕ) : Test (table A ν) t ↔
    2 * Real.log (torus A ν (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*t)) -
      Real.log (torus A ν (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*(2*t))) ≤ 1/1000 := Iff.rfl

example {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (h : Test (table A ν) t) :
    ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
      ∀ u, Continuous u → dot (links ν _) w u = 0 →
        ∀ j k : ℕ, ((125/98:ℝ)^k)^2 *
          signal (links ν _) (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u (j+k) ≤
          signal (links ν _) (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u j :=
  one_box A ht hn h

example : (∃ t : ℕ, 3 ≤ t ∧ Test (table A ν) t) ↔
    ∃ f : ℝ, Tendsto (fun n : ℕ =>
      Real.log (torus A ν (2*n) (2*n) (2*n) (2*n)) - f * (n:ℝ)^4) atTop (𝓝 0) := rigid_iff A

example {f : ℝ} (h : Tendsto (fun n : ℕ =>
      Real.log (torus A ν (2*n) (2*n) (2*n) (2*n)) - f * (n:ℝ)^4) atTop (𝓝 0)) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      |Real.log (torus A ν (2*n) (2*n) (2*n) (2*n)) - f * (n:ℝ)^4| ≤
        27/2 * Real.exp (-(Real.log (125/98)) * n / (6*t)) := remainder_fast A h

example {c : ℝ} (hc : 0 ≤ c)
    (soft : ∀ k, 3/2000 < ThermalBridge.pressure (table (A.at c) ν) (3*3^k)) :
    ∃ b : ℕ → ℝ, 0 < b 0 ∧ (∀ k, b k < b (k+1)) ∧ (∀ k, b k < c) ∧
      (∀ k, ThermalBridge.pressure (table (A.at (b k)) ν) (3*3^k) = 3/2000) ∧
      ∀ k, Test (table (A.at (b k)) ν) (3*3^k) := ladder A hc soft

example (n : ℕ) (z : ℂ) : partition A D ν n z =
    ∫ U, Complex.exp (-((energy A (shift (2*n) (2*n) (2*n) (2*n)) U : ℂ) +
      z * (energy D (shift (2*n) (2*n) (2*n) (2*n)) U : ℂ))) ∂links ν _ := rfl

example (B r : ℝ) (n : ℕ) : ZeroFree A D ν B r n ↔
    ∀ c : ℝ, 0 ≤ c → c ≤ B → ∀ z ∈ ball (c:ℂ) r, partition A D ν n z ≠ 0 := Iff.rfl

example {B c : ℝ} (hc : c ∈ Icc 0 B) {t : ℕ} (ht : 3 ≤ t)
    (pass : Test (table (A.along D c) ν) t) {r : ℝ} (hr : 0 < r) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ZeroFree A D ν B r (3*3^k) → ZeroFree A D ν B r (3*3^(k+1)) →
      ∀ s ∈ Icc 0 B, Test (table (A.along D s) ν) (3*3^k) := no_transition A D hc ht pass hr

example {r : ℝ} (hr : 0 < r) (free : ∀ᶠ k in atTop, ZeroFree A D ν 1 r (rung k)) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : ∃ t : ℕ, 3 ≤ t ∧ Test (table (A.along D x) ν) t) :
    ∃ t : ℕ, 3 ≤ t ∧ Test (table (A.along D y) ν) t :=
  Clear.rigid (ν := ν) A D ⟨r,hr,free⟩ hx hy h

example (H : Mass G) : ∀ᶠ n : ℕ in atTop, Test (table (A.along H.action n) ν) 3 :=
  higgs_passes A H

example (S : Family ν) {B r C : ℝ} {d : ℕ} (hr : 0 < r)
    (h : ∀ᶠ k in atTop, ∀ c : ℝ, 0 ≤ c → c ≤ B → DifferentiableOn ℂ (S.F k) (ball (c:ℂ) r) ∧
      ∀ z ∈ ball (c:ℂ) r, ‖S.F k z‖ ≤ C * ((3*3^k : ℕ):ℝ)^d) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ x ∈ Icc 0 B, Test (table (S.A x) ν) t ∧ Tendsto (fun n : ℕ =>
      Real.log (torus (S.A x) ν (2*n) (2*n) (2*n) (2*n)) - S.φ x * (n:ℝ)^4) atTop (𝓝 0) :=
  S.rigid ⟨r,hr,C,d,h⟩

example (S : Family ν) (k : ℕ) (x : ℝ) : S.F k x = (Real.exp
    (Real.log (torus (S.A x) ν (2*(3*3^k)) (2*(3*3^k)) (2*(3*3^k)) (2*(3*3^k))) -
      S.φ x * ((3*3^k : ℕ):ℝ)^4) - 1 : ℝ) := S.value k x

example (S : Family ν) {r K C : ℝ} {m : ℕ} (hr : 0 < r) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (h : ∀ᶠ k in atTop, ∀ x : ℂ, -r < x.re → |x.im| < Real.pi/2 →
      C * Real.log (2 + (3*3^k : ℕ) * Real.exp (-x.re)) ≤
        (3*3^k : ℕ) * Real.exp (-x.re) * Real.cos x.im →
      DifferentiableAt ℂ (S.F k) x ∧ ‖S.F k x‖ ≤ K * (1 + (3*3^k : ℕ) * Real.exp (-x.re))^m) :
    ∃ R₀ > 0, ∀ᶠ k in atTop, ∀ x : ℝ, 0 ≤ x → R₀ * Real.exp x ≤ (3*3^k : ℕ) →
      Test (table (S.A x) ν) (3*3^k) :=
  Family.Stable.rate ⟨r,hr,K,C,m,hK,hC,h⟩

example {w r a K C : ℝ} {m : ℕ} (f : ℂ → ℂ) (φ : ℝ → ℝ) (hw : 0 < w) (hr : 0 < r)
    (ha : 0 < a) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hol : DifferentiableOn ℂ f {b | -r < b.re ∧ |b.im| < w}) (real : ∀ x : ℝ, f x = φ x)
    (start : ∀ x, 0 ≤ x → x ≤ a → Tendsto (fun n : ℕ =>
      Real.log (torus (A.along D x) ν (2*n) (2*n) (2*n) (2*n)) - φ x * (n:ℝ)^4) atTop (𝓝 0))
    (upper : ∀ᶠ k in atTop, ∀ b : ℂ, -r < b.re → |b.im| < w →
      C * Real.log (2 + (3*3^k : ℕ) * Real.exp (-(Real.pi*b.re/(2*w)))) ≤
        (3*3^k : ℕ) * Real.exp (-(Real.pi*b.re/(2*w))) * Real.cos (Real.pi*b.im/(2*w)) →
      ‖partition A D ν (3*3^k) b * Complex.exp (-(f b * ((3*3^k : ℕ):ℂ)^4)) - 1‖ ≤
        K * (1 + (3*3^k : ℕ) * Real.exp (-(Real.pi*b.re/(2*w))))^m) :
    ∃ R₀ > 0, ∀ᶠ k in atTop, ∀ b : ℝ, 0 ≤ b →
      R₀ * Real.exp (Real.pi*b/(2*w)) ≤ (3*3^k : ℕ) → Test (table (A.along D b) ν) (3*3^k) :=
  strip_rate A D hw hr ha hK hC hol real start upper

example {K C c η : ℝ} {m : ℕ} (hK : 1 ≤ K) (hc : 0 < c) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (U : Set ℂ) (X : ℝ) (F : ℂ → ℂ), 0 < X → Bornology.IsBounded U →
      DiffContOnCl ℂ F U → (∀ z ∈ frontier U, 0 ≤ z.re) →
      (∀ z ∈ frontier U, ‖F z‖ ≤ K * (1+‖z‖)^m) →
      (∀ z ∈ frontier U, (z + z^3/(X:ℂ)^2).re ≤ C * Real.log (2+‖z‖) ∨
        (‖z‖ = X ∧ ‖F z‖ ≤ Real.exp (-c*X))) →
      ∀ R : ℝ, R₀ ≤ R → (R:ℂ) ∈ U → ‖F R‖ ≤ η := by
  obtain ⟨R₀,h₀,h⟩ := sector_small (C := C) (m := m) hK hc hη
  exact ⟨R₀,h₀,fun U X F hX hU hF r p e R hR hm => h ⟨U,X,hX,F,hU,hF,r,p,e⟩ R hR hm⟩

end General

open ThermalBridge.Wilson in
example {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, P (2*(3*3^k)) z ≤ 3/2000 →
      486 * ((2*(3*3^k) : ℕ):ℝ)^4 * (mean (2*(3*3^k)) z - mean (3*(2*(3*3^k))) z) ≤ C*(k+1))
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      ∃ w L, Level (links su2Haar (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links su2Haar _) w u = 0 →
          Growth (signal (links su2Haar _)
            (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain :=
  su2_no_soft hC marginal hb

example (b : ℝ) : WilsonData b (table (su2 b) su2Haar) := wilson_data b
