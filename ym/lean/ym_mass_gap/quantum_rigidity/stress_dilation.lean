module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar algebra for the positive stress dilation. The integral representatives
and the passage from stress to the mass measure are paper arguments. -/
@[expose] public section
namespace YMMassGap.StressDilation
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- After normalization the omitted kernel has first two moments b,d
and total mass a. Its distance from the identity gives positive curvature. -/
theorem shell_curvature {a b d : K} (ha : a < 1)
    (h : 0 ≤ d - 2*b + a) :
    0 ≤ ((1-b)/(1-a))^2 - (1-d)/(1-a) ∧
    ((1-b)/(1-a))^2 - (1-d)/(1-a) =
      (d-2*b+a)/(1-a) + ((b-a)/(1-a))^2 := by
  have hp : 0 < 1-a := sub_pos.mpr ha
  have eq : ((1-b)/(1-a))^2 - (1-d)/(1-a) =
      (d-2*b+a)/(1-a) + ((b-a)/(1-a))^2 := by
    field_simp
    ring
  exact ⟨eq.symm ▸ add_nonneg (div_nonneg h hp.le) (sq_nonneg _), eq⟩

/-- A multiplicative sequence of residual bounds, with no decay of the
underlying physical signal required. -/
theorem remainder (r : ℕ → K) {ρ : K} (hρ : 0 ≤ ρ)
    (step : ∀ n, r (n+1) ≤ ρ*r n) (n : ℕ) :
    r n ≤ ρ^n*r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (step n).trans ((mul_le_mul_of_nonneg_left ih hρ).trans_eq ?_)
    rw [pow_succ]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The loss from mixing shells is exactly the variance of the shell ratios.
This is the two-component step of the law of total variance. -/
theorem mix (p x y a b : K) :
    (p*x+(1-p)*y)^2 - (p*a+(1-p)*b) =
    p*(x^2-a)+(1-p)*(y^2-b)-p*(1-p)*(x-y)^2 := by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Finite shell mixtures. The signed change equals mean shell curvature
minus the variance of shell slopes, with no division by individual weights. -/
theorem finite_mix {ι : Type*} (I : Finset ι) (p x a : ι → K)
    (mass : ∑ i ∈ I, p i = 1) :
    let m := ∑ i ∈ I, p i * x i
    m^2 - ∑ i ∈ I, p i * a i =
      (∑ i ∈ I, p i * (x i ^ 2 - a i)) - ∑ i ∈ I, p i * (x i - m)^2 := by
  intro m
  have mean : ∑ i ∈ I, p i * x i = m := rfl
  rw [← Finset.sum_sub_distrib]
  have term (i : ι) : p i * (x i ^ 2 - a i) - p i * (x i - m)^2 =
      p i * x i * (2*m) - p i * m^2 - p i * a i := by ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, mean, mass]
  ring

end YMMassGap.StressDilation
