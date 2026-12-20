import ym_mass_gap.twoway

noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology Polynomial
open YMMassGap.Windows YMMassGap.TwoWay
namespace TraceAudit

/-- B includes all normalization factors. Either eigenvalue may vanish.
No bound on v/u appears, and the score is a sum of squares. -/
example {ι : Type*} {B u v : ι → ℝ} {m : ℕ → ℝ} {L k : ℕ} {R : ℝ[X]}
    (deg : R.natDegree ≤ k) (fit : 2*k < L)
    (data : ∀ l ≤ 2*k, HasSum (fun i => B i * u i ^ (L-l) * v i ^ l) (m l)) :
    HasSum (fun i => B i * u i^(L-2*k) *
      (∑ l ∈ Finset.range (k+1), R.coeff l * (u i^(k-l)*v i^l))^2)
      (∑ l ∈ Finset.range (2*k+1), (R^2).coeff l * m l) :=
  positive_sum deg fit data

example {ι : Type*} {B u v : ι → ℝ} {m : ℕ → ℝ} {L n D j : ℕ} {h : ℝ} {R : ℝ[X]}
    (hh : 0 < h) (scale : h*D = 1) (deg : R.natDegree ≤ 10*n)
    (band : ∀ z ∈ Set.Icc (exp (-(h/4))) (exp (h/4)), (1+cosh (n*√h))^2 ≤ (R.eval z)^2)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i, 0 ≤ B i)
    (fit : max (20*n) (D-1+D*(2*j+1)) < L)
    (data : ∀ l ≤ max (20*n) (D-1+D*(2*j+1)),
      HasSum (fun i => B i * u i ^ (L-l) * v i ^ l) (m l)) :
    m (D-1+D*j) ≤ exp (-(j:ℝ)/4) * m (D-1+D*0) +
      (exp (((j:ℝ)+1)/4) / (1 + cosh (n*√h))^2) *
        (∑ l ∈ Finset.range (20*n+1), (R^2).coeff l * m l) +
      exp (-((j:ℝ)+1)/4) * m (D-1+D*(2*j+1)) :=
  (trace_bound (j:=j) (m:=m) (P:=R) (n:=n) hh scale deg band hu hv hB fit data).2

/-- The order of quantifiers is physical time, then the given filter. -/
example {α : Type*} {l : Filter α} [l.NeBot] {M : α → ℕ → ℝ} {f : ℕ → ℝ}
    (readings : ∀ j, Tendsto (fun i => M i j) l (𝓝 (f j)))
    (pos : ∀ j, 0 < f j) (bound : ∀ j, f j ≤ 2 * exp (-(j:ℝ)/4) * f 0) :
    ∃ᶠ j in atTop, ∃ᶠ i in l, exp (1/8) * M i (j+1) ≤ M i j :=
  finite_drops readings pos bound (by norm_num)

end TraceAudit
