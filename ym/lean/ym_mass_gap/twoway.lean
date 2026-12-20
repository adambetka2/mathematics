module

public import ym_mass_gap.twoway.drops

/-!
# The square measurement for periodic autocorrelations

The sum in `positive_sum` uses nonnegative powers of both eigenvalues.
The `periodic` theorem proves the physical decay and repeated-drop
implications, conditional on the trace expansion, convergence and the
smallness of this particular square. No gap or trace excess bound is an input.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Polynomial Finset Filter Topology
namespace YMMassGap.TwoWay
open Windows
variable {n D j : ℕ} {h z : ℝ} {P : ℝ[X]}

variable {α ι : Type*} {l : Filter α} [l.NeBot]
variable {m : α → ℕ → ℝ} {d k L : α → ℕ} {a : α → ℝ}
variable {u v B : α → ι → ℝ} {f : ℕ → ℝ}

/-- Select the polynomial using the mesh alone. The extra upper bound
controls its response in a one-sided gapped comparison channel. -/
theorem select (mesh : ∀ i, 0 < a i ∧ a i ≤ 1/2 ∧ a i*d i=1 ∧ 2 ≤ cosh (k i*√(a i))) :
    ∃ R : α → ℝ[X], ∀ i, (R i).natDegree ≤ 10*k i ∧
      (∀ z ∈ Set.Icc (exp (-(a i/4))) (exp (a i/4)),
        gain (k i) (a i) ≤ ((R i).eval z)^2) ∧
      (∀ z ∈ Set.Icc (0:ℝ) (exp (-a i)),
        ((R i).eval z)^2 ≤ (4 * 48^9)^2 * majorant (d i) (a i) z) :=
  Classical.axiomOfChoice fun i =>
    square_test (mesh i).1 (mesh i).2.1 (mesh i).2.2.1 (mesh i).2.2.2

/-- The selected polynomial gives the required fractional drops if the
score divided by its amplification tends to zero. At each fixed physical
time only eventual fit and finitely many exact trace expansions are used.
The filter may be an ordered volume and refinement limit. -/
theorem periodic {R : α → ℝ[X]}
    (mesh : ∀ i, 0 < a i ∧ a i*d i=1)
    (test : ∀ i, (R i).natDegree ≤ 10*k i ∧
      ∀ z ∈ Set.Icc (exp (-(a i/4))) (exp (a i/4)),
        gain (k i) (a i) ≤ ((R i).eval z)^2)
    (hu : ∀ i r, 0 ≤ u i r) (hv : ∀ i r, 0 ≤ v i r) (hB : ∀ i r, 0 ≤ B i r)
    (fit : ∀ j, ∀ᶠ i in l, max (20*k i) (atTime (d i) (2*j+1)) < L i)
    (data : ∀ i, ∀ q < L i,
      HasSum (fun r => B i r * u i r ^ (L i-q) * v i r ^ q) (m i q))
    (lim : ∀ j, Tendsto (fun i => m i (atTime (d i) j)) l (𝓝 (f j)))
    (pos : ∀ j, 0 < f j) (decr : ∀ j, f (2*j+1) ≤ f 0)
    (small : Tendsto (fun i => scan (20*k i) ((R i)^2) (m i) / gain (k i) (a i)) l (𝓝 0)) :
    (∀ j, f j ≤ 2 * exp (-(j:ℝ)/4) * f 0) ∧
    ∀ γ : ℝ, γ < 1/4 → ∃ᶠ j in atTop, ∃ᶠ i in l,
      exp γ * m i (atTime (d i) (j+1)) ≤ m i (atTime (d i) j) := by
  have bound : ∀ j, f j ≤ 2 * exp (-(j:ℝ)/4) * f 0 := by
    refine physical_bound (M:=fun i j => m i (atTime (d i) j))
      lim (pos 0).le decr small ?_
    intro j
    filter_upwards [fit j] with i hi
    have e := (trace_bound (mesh i).1 (mesh i).2 (test i).1 (test i).2
      (hu i) (hv i) (hB i) hi (fun q hq => data i q (lt_of_le_of_lt hq hi))).2
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using e
  exact ⟨bound,fun _ hg =>
    finite_drops (M:=fun i j => m i (atTime (d i) j)) lim pos bound hg⟩

end YMMassGap.TwoWay
