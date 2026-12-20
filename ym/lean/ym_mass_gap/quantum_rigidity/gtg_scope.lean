import ym_mass_gap.quantum_rigidity.gtg_rigidity_flexibility

open YMMassGap.Bending
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.GTGRigidityFlexibility
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic

namespace YMMassGap.QuantumRigidity.GTGScope

/-- Linear closure and three nonzero legs alone cannot give a positive
commutator obstruction, even for a non-Abelian metric Lie algebra. -/
theorem parallel_triple {d : ℕ} (L : MetricLieAlg d) (x : Vec d) (hx : x ≠ 0) :
    ∃ Z : Fin 3 → Vec d, (∀ i, Z i ≠ 0) ∧ Z 0 + Z 1 + Z 2 = 0 ∧
        bianchiObstruction L Z = 0 := by
  let Z : Fin 3 → Vec d := ![x,x,-(x+x)]
  have h : Z 0 + Z 1 + Z 2 = 0 := add_neg_cancel (x+x)
  refine ⟨Z, ?_, h, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hx
    · change -(x+x) ≠ 0
      rw [neg_ne_zero, ← two_smul ℝ x]
      exact smul_ne_zero two_ne_zero hx
  · rw [bianchiObstruction_three_leg_eq_bracket L Z h]
    change L.bracket x x = 0
    ext i
    have hi := congrFun (L.bracket_antisymm x x) i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith

/-- At each positive threshold, the full cooled-detector premise is equivalent
to the spectral conclusion on that detector. No GTG dynamics enter this equivalence. -/
theorem cooled_iff {S : Spectrum} (h : S.Excited) {δ : ℝ} (hd : 0 < δ) :
    (∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
      (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧
      δ ≤ (1 / S.M T + I)⁻¹) ↔ δ ≤ S.edge := by
  constructor
  · rintro ⟨T,I,ht,hi,hb,hl⟩
    exact hl.trans (reciprocal_gap_lower h ht hi hb).2
  · intro he
    have hp := hd.trans_le he
    obtain ⟨T,ht⟩ := exists_gt S.cut
    refine ⟨T,1/S.edge - 1/S.M T,ht,
      sub_nonneg.mpr (one_div_le_one_div_of_le hp (S.le_mean ht)),?_,?_⟩
    · intro u hu
      rw [← reciprocal_conservation_law h ht hu]
      exact sub_le_sub (one_div_le_one_div_of_le hp (S.le_mean (ht.trans_le hu))) le_rfl
    · rw [show 1 / S.M T + (1 / S.edge - 1 / S.M T) = 1 / S.edge by ring, one_div, inv_inv]
      exact he

/-- Conditional angular mean 2/3 for independent isotropic axes.
The local normalized ratio can exceed the Gaussian value. -/
theorem activity_ratio (p d : ℝ) (hp : 0 < p) (hd : 0 < d) :
    (p * 2 * (2/3) * (d*(2-d))^2) / (p*d)^2 = 4*(2-d)^2 / (3*p) := by
  field_simp
  ring

theorem above_gaussian :
    4*(2-(1/40:ℝ))^2 / (3*(3/4)) > 16/3 := by norm_num

/-- Autocorrelation of a centered refresh observable mixed over a uniform
one-step persistence. There is no uniform late one-step attenuation. -/
theorem mixture_moment (n : ℕ) :
    (∫ x : ℝ in (0:ℝ)..1, x^n) = 1/((n:ℝ)+1) := by
  rw [integral_pow]
  simp

theorem no_late_attenuation (r : ℝ) (hr : r < 1) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ r * (1/((n:ℝ)+1)) < 1/((n:ℝ)+2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-r))
  refine ⟨N+k, by omega, ?_⟩
  have hd : 0 < 1-r := by linarith
  have h := (div_lt_iff₀ hd).mp hk
  rw [← mul_div_assoc, mul_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hd.le]

#print axioms activity_ratio
#print axioms above_gaussian
#print axioms mixture_moment
#print axioms no_late_attenuation
#print axioms parallel_triple
#print axioms cooled_iff
end YMMassGap.QuantumRigidity.GTGScope
