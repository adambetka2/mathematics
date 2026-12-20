module

public import ym_mass_gap.strand.band
public import ym_mass_gap.strand.cross
public import ym_mass_gap.strand.thermal
public import ym_mass_gap.strand.cost
public import ym_mass_gap.strand.walk
public import ym_mass_gap.strand.frequency

/-! Conditional screening for selected links. The Gibbs disintegration,
single-site calculus and marked Wilson operator bounds are on paper. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Strand

/-- Radial derivative in the one-link comparison. The hypotheses are
the two moment bounds for U = 1 - cos θ and covariance Cauchy-Schwarz. -/
theorem radial {k m s c : ℝ} (hk : 300 ≤ k) (hm : k*m ≤ 3/2)
    (hs : k^2*s ≤ 15/4) (ns : 0 ≤ s) (hc : c^2 ≤ 2*m*s) :
    |c| ≤ 1/(5*k) := by
  have hp : 0 < k := by linarith
  have a : k^3*c^2 ≤ 45/4 := by
    calc
      _ ≤ k^3*(2*m*s) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2*(k*m)*(k^2*s) := by ring
      _ ≤ 2*(3/2)*(15/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
      _ = _ := by norm_num
  have b : (|c| *(5*k))^2 ≤ 1^2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_pow, sq_abs]
    linarith only [hk,a]
  rw [le_div_iff₀ (by positivity : 0 < 5*k)]
  nlinarith

/-- Restricting the spectator window costs a vanishing fraction of
any band with r times the one-step loss tending to zero. -/
theorem recovery {c : ℕ → ℕ → ℝ} {a b v δ ε : ℕ → ℝ} {r : ℕ → ℕ}
    (unit : ∀ i, c i 0 = 1) (pos : ∀ i, 0 ≤ v i)
    (convex : ∀ i j, 2*c i (j+1) ≤ c i j + c i (j+2))
    (pins : ∀ i, v i ≤ 2*(c i 0 - c i (r i)) + a i + b i)
    (past : ∀ i, a i ≤ 2*(c i 0 - c i (r i)) + 2*(δ i*c i 0))
    (future : ∀ i, b i ≤ 2*(c i 0 - c i (r i)) + 2*(δ i*c i 0))
    (slow : ∀ i, c i 0 - c i 1 ≤ ε i*c i 0)
    (thin : Filter.Tendsto (fun i => (r i : ℝ)*ε i) Filter.atTop (nhds 0))
    (small : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto v Filter.atTop (nhds 0) := by
  have h (i : ℕ) : v i ≤ 6*((r i : ℝ)*ε i)+4*δ i := by
    have e := band (convex i) (pins i) (past i) (future i) (slow i)
    simpa only [unit,mul_one,mul_assoc] using e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ pos h
  simpa using (thin.const_mul 6).add (small.const_mul 4)

end YMMassGap.Strand
