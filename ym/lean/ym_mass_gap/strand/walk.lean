module

public import ym_mass_gap.strand.cost

/-! A summable error independent of the number of sites in the column. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Strand

private theorem powers {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (k : ℕ) :
    1-x^k ≤ k*(1-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := pow_le_one₀ hx hu (n := k)
    rw [pow_succ]
    push_cast
    linarith only [ih,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

def tail (n : ℕ) : ℝ := ((n:ℝ)^2/12+n/3+3/8)*(1/3:ℝ)^n

/-- All 2^n walks in a row. The additional exponent 2n allows a walk
to return arbitrarily often to the same vertex. -/
theorem walk_charge (n : ℕ) {b : ℝ} (hb : 0 < b) :
    b*((1/3:ℝ)^n/6)*(1-(6*b/(6*b+4+2*n))^(n+1)) ≤ tail n - tail (n+1) := by
  let x := 6*b/(6*b+4+2*n)
  have h : 0 ≤ x := by unfold x; positivity
  have g : x ≤ 1 := by unfold x; rw [div_le_iff₀ (by positivity)]; linarith
  have e : b*(1-x) ≤ (4+2*(n:ℝ))/6 := by
    unfold x
    have d : 0 < 6*b+4+2*(n:ℝ) := by positivity
    field_simp
    nlinarith
  have l := mul_le_mul_of_nonneg_left (powers h g (n+1)) hb.le
  push_cast at l
  have m := mul_le_mul_of_nonneg_left e (show 0 ≤ (n:ℝ)+1 by positivity)
  have p : b*(1-x^(n+1)) ≤ ((n:ℝ)+1)*(4+2*n)/6 := by linarith only [l,m]
  have z := mul_le_mul_of_nonneg_left p (show 0 ≤ (1/3:ℝ)^n/6 by positivity)
  unfold tail
  push_cast
  rw [pow_succ (1/3:ℝ)]
  unfold x at z
  linarith only [z]

theorem walk_sum (N : ℕ) {b : ℝ} (hb : 0 < b) :
    (∑ n ∈ range N, b*((1/3:ℝ)^n/6)*(1-(6*b/(6*b+4+2*n))^(n+1))) ≤ 3/8 := by
  refine le_trans (sum_le_sum (fun n _ => walk_charge n hb)) ?_
  rw [sum_range_sub']
  have h : 0 ≤ tail N := by unfold tail; positivity
  simpa [tail] using sub_le_self (tail 0) h

/-- Saturation of the rotation sum rule controls absolute errors even
when the path calculation initially gave only lower bounds. -/
theorem row_error {ι : Type*} [Fintype ι] {U G L : ι → ℝ} {a : ℝ}
    (ul : ∀ i, L i ≤ U i) (gl : ∀ i, L i ≤ G i)
    (mass : ∑ i, U i ≤ ∑ i, G i)
    (err : (∑ i, G i) - (∑ i, L i) ≤ a) :
    (∑ i, |U i-G i|) ≤ 2*a := by
  have h (i : ι) : |U i-G i| ≤ U i+G i-2*L i := by
    apply abs_le.mpr
    constructor <;> linarith [ul i,gl i]
  refine le_trans (sum_le_sum (fun i _ => h i)) ?_
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith

end YMMassGap.Strand
