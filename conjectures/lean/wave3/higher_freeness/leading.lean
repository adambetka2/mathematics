module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Filter Topology
variable {X I : Type} [Fintype I]

/-- At sufficiently large integer dilations, a uniformly separated leading
coefficient dominates every lower term simultaneously, even if all the
coefficients oscillate with the dilation and the point. -/
theorem leading (d : ℕ) (e : I → ℕ) (he : ∀ i, e i < d)
    (A : ℕ → X → ℝ) (B : I → ℕ → X → ℝ)
    {a : ℝ} (ha : 0 < a) (hA : ∀ N x, a ≤ |A N x|)
    (b : I → ℝ) (hB : ∀ i N x, |B i N x| ≤ b i) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X,
      (N : ℝ)^d * A N x + ∑ i, (N : ℝ)^(e i) * B i N x ≠ 0 := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((∑ i, b i) / a)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with N hN h1
  intro x
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hp : (0:ℝ) < N := zero_lt_one.trans_le hn
  have hsum : ∑ i, b i < (N:ℝ) * a :=
    (div_lt_iff₀ ha).mp (hK.trans_le (Nat.cast_le.mpr hN))
  have hl : |∑ i, (N:ℝ)^(e i) * B i N x| * N < |(N:ℝ)^d * A N x| * N := by
    calc
      _ ≤ (∑ i, |(N:ℝ)^(e i) * B i N x|) * N :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp.le
      _ ≤ ∑ i, (N:ℝ)^d * b i := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_pos (pow_pos hp _),mul_right_comm,← pow_succ]
        exact mul_le_mul (pow_le_pow_right₀ hn (he i)) (hB i N x)
          (abs_nonneg _) (pow_nonneg hp.le _)
      _ = (N:ℝ)^d * ∑ i, b i := (Finset.mul_sum _ _ _).symm
      _ < (N:ℝ)^d * ((N:ℝ) * a) := mul_lt_mul_of_pos_left hsum (pow_pos hp _)
      _ ≤ _ := by
        rw [abs_mul,abs_of_pos (pow_pos hp _),mul_comm (N:ℝ) a,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hA N x) (pow_nonneg hp.le _)) hp.le
  intro h
  rw [eq_neg_of_add_eq_zero_left h,abs_neg] at hl
  exact (lt_irrefl _ hl)

/-- The compact phase space can contain both the original and the rapidly
oscillating phases. No convergence or continuity in N is required. -/
theorem leading_compact {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (d : ℕ) (e : I → ℕ) (he : ∀ i, e i < d)
    (A : Y → ℝ) (B : I → Y → ℝ)
    (hA : Continuous A) (hn : ∀ y, A y ≠ 0) (hB : ∀ i, Continuous (B i))
    (phase : ℕ → X → Y) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X,
      (N : ℝ)^d * A (phase N x) + ∑ i, (N : ℝ)^(e i) * B i (phase N x) ≠ 0 := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hA.abs.continuousOn
  choose z _ hz using fun i =>
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hB i).abs.continuousOn
  exact leading d e he (fun N x => A (phase N x)) (fun i N x => B i (phase N x))
    (abs_pos.mpr (hn y)) (fun N x => hy (Set.mem_univ (phase N x)))
    (fun i => |B i (z i)|) (fun i N x => hz i (Set.mem_univ (phase N x)))
end Wave3.HigherFreeness
