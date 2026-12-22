import MassGap.PeriodicPhase

noncomputable section
set_option autoImplicit false
open Filter Topology Real YMMassGap.ContinuumTarget YMMassGap.Periodic
variable {j : ℕ} {C G A τ : ℝ} (D : Pair j C G)

example : D.F.re ≤ D.excess*C + (98/125)^j*((1+D.excess)*C) + √(D.excess*G) :=
  D.estimate

example (P : ℕ → Pair j C G)
    (hl : Tendsto (fun i => ((P i).n : ℝ) / (6 * (P i).t)) atTop atTop)
    (hf : Tendsto (fun i => (P i).F.re) atTop (𝓝 A)) :
    A ≤ (98/125)^j * C := Pair.limit P hl hf

variable {g : Gauge} {R : Reference g} (Q : Theory R)

example : Words Q τ ↔ ∀ n B f, ∃ E : ℝ, ∀ k : ℕ, ∃ (H : ℝ) (P : ℕ → Pair k E H),
    Tendsto (fun i => ((P i).n : ℝ) / (6 * (P i).t)) atTop atTop ∧
    let x := Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)
    Tendsto (fun i => (P i).F.re) atTop (𝓝 (inner ℂ x (Q.sector.T (τ*(1+k)) x)).re) :=
  Iff.rfl

example (ht : 0 < τ) (h : Words Q τ) :
    0 < log (125/98) / τ ∧ ∀ x : Q.H,
      Q.sector.law x {p | 0 < p 0 ∧ p 0 < log (125/98) / τ} = 0 := gap Q ht h

example : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → Words Q t → c ≤ t := lower_scale Q

open YMMassGap.Periods

example {P : Sample} {k : ℕ} (u : Square P k) (h : u.Fourth G) :
    P.ratio 0 * u.F - P.A k ≤ √((P.ratio 0 - 1) * G) := u.fourth_bound h

example {P : Sample} {k : ℕ} (u : Square P k) (h : 0 ≤ C)
    (hd : ∀ i, u.d i ≤ C) (hL : P.N ≤ 3*u.L) :
    P.ratio 0 * u.F - P.A k ≤ exp (-log (125/98) * P.size) * C := u.bounded h hd hL

example {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    (u : ∀ n, Square (P n) 0) (v : ∀ n, Square (P n) 1) (w : ∀ n, Square (P n) 2)
    (hu : ∃ M, ∀ n, (u n).Control M) (hv : ∃ M, ∀ n, (v n).Control M)
    (hw : ∃ M, ∀ n, (w n).Control M) {a b : ℝ}
    (ha : Tendsto (fun n => (u n).F - (v n).F) atTop (𝓝 a))
    (hb : Tendsto (fun n => (v n).F - (w n).F) atTop (𝓝 b)) :
    b ≤ 98/125 * a := (Square.linked hs u v w hu hv hw ha hb).bound

open MeasureTheory

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
  {μ : Measure A} [μ.IsOpenPosMeasure]

example {u : ℕ → A → ℝ} (hi : ∀ n, Integrable (u n) μ) (hc : ∀ n, Continuous (u n))
    (hv : ∀ a, (∀ n, 0 ≤ u n a) ∧ Monotone (fun n => u (n+1) a - u n a))
    (hl : ∃ᶠ n in atTop, (∫ a, u (n+1) a ∂μ) ≤ ∫ a, u n a ∂μ) :
    ∀ a m, u (m+1) a ≤ u m a := mixture_convex hi hc hv hl

example {f : ℕ → A → ℝ} (h : Mixed μ f) (a : A) (n : ℕ) :
    f (n+1) a ≤ 98/125 * f n a := h.drop a n

example {a : A} {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    (ht : 0 < τ) (h : ∀ y ∈ P, Selected Q.sector μ a (Q.sector.center y) τ) :
    0 < log (125/98) / τ ∧ ∀ x : Q.H,
      Q.sector.law x {p | 0 < p 0 ∧ p 0 < log (125/98) / τ} = 0 :=
  selected_gap Q.sector hd ht h
