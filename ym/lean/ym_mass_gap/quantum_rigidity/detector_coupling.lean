import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A detector-weighted exceptional set criterion. The model-dependent
input is the nonsummable mass of the events, in the ordered Wilson limit.
No gap, Markov kernel, or bound on a bare field is assumed here. -/
noncomputable section
namespace YMMassGap.DetectorCoupling
open Filter MeasureTheory
open scoped Topology BigOperators

/-- Only the size-biased mass of the success set matters. -/
theorem event_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (F G : Ω → E) (s : Set Ω)
    {q r : ℝ} (h : q ≤ r) (hr : 0 ≤ r)
    (win : ∀ x ∈ s, ‖G x‖ ≤ q * ‖F x‖)
    (hi : Integrable (s.indicator fun x => ‖F x‖ ^ 2) μ)
    (hj : Integrable (fun x => ‖G x - r • F x‖ ^ 2) μ) :
    (r-q)^2 * (∫ x, s.indicator (fun y => ‖F y‖ ^ 2) x ∂μ) ≤
      ∫ x, ‖G x - r • F x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul _) hj
  intro x
  dsimp
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, ← mul_pow]
    have b := norm_sub_norm_le (r • F x) (G x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_sub_rev] at b
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h) (norm_nonneg _))
      (by linarith [win x hx]) 2
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact sq_nonneg _

def ratio (D : ℕ → ℝ) (n : ℕ) := D (n+1) / D n

/-- The expected squared residual on the same pair of pins, expanded
before taking limits. Its positivity also gives monotonicity of ratios. -/
def error (D : ℕ → ℝ) (n : ℕ) :=
  D (n+2) - 2 * ratio D n * D (n+1) + (ratio D n)^2 * D n

theorem identity {D : ℕ → ℝ} (pos : ∀ n, 0 < D n) (n : ℕ) :
    error D n = D n * (ratio D n * (ratio D (n+1) - ratio D n)) := by
  have a := pos n
  have b := pos (n+1)
  unfold error ratio
  field_simp
  ring

/-- Arbitrarily large tail sums. They may diverge as slowly as desired. -/
def Abundant (p : ℕ → ℝ) :=
  ∀ k : ℕ, ∀ B : ℝ, ∃ N : ℕ, B < ∑ j ∈ Finset.range N, p (k+j)

/-- A success set can shrink to zero mass. A divergent sum forces the
sharp ratio bound at every time. -/
theorem all_steps {D p : ℕ → ℝ} {q : ℝ}
    (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (conv : ∀ n, 0 ≤ error D n)
    (supply : ∀ n, q ≤ ratio D n →
      (ratio D n - q)^2 * (p n * D n) ≤ error D n)
    (many : Abundant p) : ∀ k, D (k+1) ≤ q * D k := by
  have rp (n) : 0 < ratio D n := div_pos (pos _) (pos _)
  have ru (n) : ratio D n ≤ 1 := (div_le_one (pos n)).mpr (dec (Nat.le_succ n))
  have mono : Monotone (ratio D) := by
    apply monotone_nat_of_le_succ
    intro n
    have e := conv n
    rw [identity pos, ← mul_assoc] at e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e (mul_pos (pos n) (rp n)))
  intro k
  by_contra! h
  have hk : q < ratio D k := (lt_div_iff₀ (pos k)).mpr h
  have a : 0 < (ratio D k - q)^2 := pow_pos (sub_pos.mpr hk) _
  have one (j : ℕ) :
      (ratio D k - q)^2 * p (k+j) ≤ ratio D (k+j+1) - ratio D (k+j) := by
    let n := k+j
    have hn : ratio D k ≤ ratio D n := mono (Nat.le_add_right k j)
    have b := supply n (hk.le.trans hn)
    rw [identity pos] at b
    have t : (ratio D n - q)^2 * p n ≤ ratio D n * (ratio D (n+1) - ratio D n) := by
      apply le_of_mul_le_mul_left _ (pos n)
      linarith only [b]
    have d := sub_nonneg.mpr (mono (Nat.le_succ n))
    by_cases hp : 0 ≤ p n
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hk.le)
        (sub_le_sub_right hn q) 2) hp).trans
          (t.trans (mul_le_of_le_one_left d (ru n)))
    · exact (mul_nonpos_of_nonneg_of_nonpos a.le (le_of_not_ge hp)).trans d
  obtain ⟨N,hN⟩ := many k (1 / (ratio D k - q)^2)
  have b := Finset.sum_le_sum (s := Finset.range N) fun j _ => one j
  rw [← Finset.mul_sum] at b
  have tel := Finset.sum_range_sub (fun j => ratio D (k+j)) N
  simp only [← Nat.add_assoc, Nat.add_zero] at tel
  rw [tel] at b
  linarith only [b, ru (k+N), rp k, (div_lt_iff₀ a).mp hN]

/-- No convergence of the events is needed. Their lower bounds need
only recur on the same filter as the three reflected moments. -/
theorem ordered {ι : Type*} {l : Filter ι} [l.NeBot]
    {D p : ℕ → ℝ} {γ : ℝ} (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (B C : ℕ → ι → ℝ)
    (diag : ∀ n, Tendsto (B n) l (𝓝 (D n)))
    (cross : ∀ n, Tendsto (C n) l (𝓝 (D (n+1))))
    (square : ∀ n, ∀ᶠ i in l,
      0 ≤ B (n+2) i - 2 * ratio D n * C n i + (ratio D n)^2 * B n i)
    (win : ∀ n, Real.exp (-γ) ≤ ratio D n → ∃ᶠ i in l,
      (ratio D n - Real.exp (-γ))^2 * (p n * B n i) ≤
        B (n+2) i - 2 * ratio D n * C n i + (ratio D n)^2 * B n i)
    (many : Abundant p) :
    ∀ k, Real.exp γ * D (k+1) ≤ D k := by
  have lim (n) : Tendsto (fun i => B (n+2) i - 2 * ratio D n * C n i +
      (ratio D n)^2 * B n i) l (𝓝 (error D n)) :=
    ((diag (n+2)).sub ((cross n).const_mul _)).add ((diag n).const_mul _)
  have convex (n) : 0 ≤ error D n := ge_of_tendsto (lim n) (square n)
  intro k
  have hk := all_steps (q := Real.exp (-γ)) pos dec convex
    (fun n hn => le_of_tendsto_of_tendsto_of_frequently
      (((diag n).const_mul (p n)).const_mul _) (lim n) (win n hn)) many k
  rw [Real.exp_neg, inv_mul_eq_div] at hk
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (Real.exp_pos γ)).mp hk)

/-- A weighted cross moment can replace the pointwise success test. -/
theorem weighted_bound {r q A L B p U V : ℝ} (hr : q ≤ r) (mass : p*B ≤ A)
    (win : L ≤ q*A) (pos : 0 ≤ V-2*q*L+q^2*A)
    (dom : V-2*r*L+r^2*A ≤ U) : (r-q)^2 * (p*B) ≤ U := by
  calc
    _ ≤ (r-q)^2*A := mul_le_mul_of_nonneg_left mass (sq_nonneg _)
    _ ≤ V-2*r*L+r^2*A := by
      linarith only [pos, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr win)]
    _ ≤ U := dom

/-- The conclusion has the shape required by Ward.Drops. The three
weighted moments may vary with the cutoff and the separation. -/
theorem weighted_drops {ι : Type*} {l : Filter ι} [l.NeBot]
    {D p : ℕ → ℝ} {γ : ℝ} (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (B C : ℕ → ι → ℝ)
    (diag : ∀ n, Tendsto (B n) l (𝓝 (D n)))
    (cross : ∀ n, Tendsto (C n) l (𝓝 (D (n+1))))
    (square : ∀ n, ∀ᶠ i in l,
      0 ≤ B (n+2) i - 2 * ratio D n * C n i + (ratio D n)^2 * B n i)
    (pins : ∀ n, ∃ᶠ i in l, ∃ A L V : ℝ, p n * B n i ≤ A ∧ L ≤ Real.exp (-γ)*A ∧
      ∀ t : ℝ, 0 ≤ V-2*t*L+t^2*A ∧ V-2*t*L+t^2*A ≤ B (n+2) i-2*t*C n i+t^2*B n i)
    (many : Abundant p) :
    ∃ᶠ k in atTop, Real.exp γ * D (k+1) ≤ D k := by
  refine (Eventually.of_forall (ordered pos dec B C diag cross square ?_ many)).frequently
  intro n hn
  apply (pins n).mono
  rintro i ⟨A,L,V,ha,hl,h⟩
  exact weighted_bound hn ha hl (h _).1 (h _).2

end YMMassGap.DetectorCoupling
#print axioms YMMassGap.DetectorCoupling.event_bound
#print axioms YMMassGap.DetectorCoupling.all_steps
#print axioms YMMassGap.DetectorCoupling.ordered
#print axioms YMMassGap.DetectorCoupling.weighted_drops
