module

public import ym_mass_gap.windows.stress

/-!
# Resolving an energy threshold with early Euclidean measurements

For the positive one-sided spectral problem, the critical number of
exact early lags at spacing h is of order h^(-1/2). See `radial_match`,
`visible`, `distinct_limits`, and the converse `stress_separation`.
The damped polynomial handles measures with t⁻⁸ growth. No assumption
of spectral positivity for a raw periodic trace is made here.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

open MeasureTheory
variable {D : ℕ}

/-- The same polynomial controls the long-time tail for every finite
positive law on [0,1] and is bounded on gapped laws of controlled growth.
The signed sum is taken before the division by the amplification factor. -/
theorem physical_test (hh : 0 < h) (hs : h ≤ 1/2) (scale : h*D = 1)
    (gain : 2 ≤ cosh (n * √h)) :
    ∃ P : ℝ[X], P.natDegree ≤ 10*n ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) →
        ∀ j : ℕ, moment μ (D-1+D*j) ≤ scan (10*n) P (moment μ) / (1 + cosh (n * √h)) +
          exp (-(j:ℝ)/2) * moment μ (D-1)) ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) (exp (-h))) →
        ∀ B : ℝ, (∀ j < D, ((j:ℝ)+1)^8 * h^8 * moment ν j ≤ B) →
        scan (10*n) P (moment ν) ≤ 4 * 48^9 * B) := by
  obtain ⟨P,deg,l,r⟩ := stress_test hh hs scale gain
  refine ⟨P,deg,?_,r⟩
  intro μ _ supp j
  have v := tail h supp (D-1) (D*j)
  have e : -(h/2) * (↑(D*j:ℕ):ℝ) = -(j:ℝ)/2 := by
    rw [Nat.cast_mul]
    linarith only [congrArg (fun z : ℝ => z*j) scale]
  rw [e] at v
  exact v.trans (add_le_add_left ((le_div_iff₀ (by linarith [one_le_cosh (n*√h)])).mpr
    (l μ supp)) _)

/-- The physical-time conclusion still holds for a sequence of different
measures. The unexplained input is smallness of the signed measurement.
There is no uniform bound on the total spectral mass. -/
private theorem envelope {M : ℕ → Measure ℝ} [∀ l, IsFiniteMeasure (M l)]
    {d k : ℕ → ℕ} {a : ℕ → ℝ} {P : ℕ → ℝ[X]} {f : ℕ → ℝ}
    (match_time : ∀ j : ℕ, Tendsto (fun l => moment (M l) (d l-1+d l*j)) atTop (𝓝 (f j)))
    (test : ∀ᶠ l in atTop, ∀ j : ℕ, moment (M l) (d l-1+d l*j) ≤
      scan (10*k l) (P l) (moment (M l)) / (1+cosh (k l*√(a l))) +
        exp (-(j:ℝ)/2) * moment (M l) (d l-1))
    (small : Tendsto (fun l => scan (10*k l) (P l) (moment (M l)) /
      (1+cosh (k l*√(a l)))) atTop (𝓝 0)) (j : ℕ) :
    f j ≤ exp (-(j:ℝ)/2) * f 0 := by
  have base : Tendsto (fun l => moment (M l) (d l-1)) atTop (𝓝 (f 0)) := by simpa using match_time 0
  have b := le_of_tendsto_of_tendsto (match_time j)
    (small.add (base.const_mul (exp (-(j:ℝ)/2)))) (test.mono fun _ h => h j)
  rwa [zero_add] at b

/-- Pick one sequence of tests, before choosing the measures. The only
estimate in the implication for general spectra is on the signed sum of
early readings. The other clause bounds this sum on the reference class. -/
theorem resolution {d k : ℕ → ℕ} {a : ℕ → ℝ}
    (mesh : ∀ l, 0 < a l ∧ a l ≤ 1/2 ∧ a l * d l = 1 ∧ 2 ≤ cosh (k l*√(a l))) :
    ∃ P : ℕ → ℝ[X], (∀ l, (P l).natDegree ≤ 10*k l) ∧
      (∀ l (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) (exp (-a l))) →
        ∀ B : ℝ, (∀ j < d l, ((j:ℝ)+1)^8 * (a l)^8 * moment ν j ≤ B) →
        scan (10*k l) (P l) (moment ν) ≤ 4 * 48^9 * B) ∧
      ∀ (M : ℕ → Measure ℝ) [∀ l, IsFiniteMeasure (M l)] (f : ℕ → ℝ),
        (∀ l, ∀ᵐ z ∂M l, z ∈ Set.Icc (0:ℝ) 1) →
        (∀ j : ℕ, Tendsto (fun l => moment (M l) (d l-1+d l*j)) atTop (𝓝 (f j))) →
        Tendsto (fun l => scan (10*k l) (P l) (moment (M l)) /
          (1+cosh (k l*√(a l)))) atTop (𝓝 0) →
        ∀ j : ℕ, f j ≤ exp (-(j:ℝ)/2) * f 0 := by
  choose P deg t r using fun l => physical_test (mesh l).1 (mesh l).2.1
    (mesh l).2.2.1 (mesh l).2.2.2
  exact ⟨P,deg,r,fun M _ _ supp lim small =>
    envelope lim (Eventually.of_forall fun l => t l (M l) (supp l)) small⟩

end YMMassGap.Windows
