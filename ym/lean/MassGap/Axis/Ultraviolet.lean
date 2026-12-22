module

public import MassGap.Axis.Slab

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
namespace YMMassGap.Axis

variable {A : Type*} [NormedRing A]

structure Ultraviolet (tail : ℕ → A) where
  p : ℕ
  C : ℝ
  nonneg : 0 ≤ C
  block : ℕ → ℕ → A
  recover : ∀ j, Tendsto (fun n => ∑ r ∈ range n, block j r) atTop (𝓝 (tail j))
  regular : ∀ j r, ∃ q : ℕ → A, ‖q 0‖ ≤ C * ((2:ℝ)^(j+1+r))^p ∧
    q (p+1) = block j r ∧ ∀ l < p+1, ShortBox (j+1+r) (q l) (q (l+1))

namespace Ultraviolet
variable {tail : ℕ → A} (D : Ultraviolet tail)
include D

theorem block_bound (j r : ℕ) :
    ‖D.block j r‖ ≤ (12^(D.p+1) * D.C) * (1/2:ℝ)^(j+1+r) := by
  obtain ⟨q,hq,he,hs⟩ := D.regular j r
  let a := (2:ℝ)^(j+1+r)
  have ha : 0 < a := by unfold a; positivity
  have h := (ShortBox.chain (i := j+1+r) (by omega) q hs _ le_rfl).trans
    (mul_le_mul_of_nonneg_left hq (by positivity))
  change a^(D.p+1) * ‖q (D.p+1)‖ ≤ 12^(D.p+1) * (D.C * a^D.p) at h
  rw [he,pow_succ a] at h
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ (pow_pos ha D.p)
  change a^D.p * (‖D.block j r‖ * a) ≤ _
  linarith only [h]

theorem tail_bound (j : ℕ) : ‖tail j‖ ≤ (12^(D.p+1)*D.C) * (1/2:ℝ)^j := by
  apply le_of_tendsto (D.recover j).norm
  refine Eventually.of_forall fun n => (norm_sum_le _ _).trans
    ((sum_le_sum fun r _ => D.block_bound j r).trans ?_)
  simp only [pow_add (1/2:ℝ) (j+1), ← Finset.mul_sum]
  have hg : (∑ r ∈ range n, (1/2:ℝ)^r) ≤ 2 := by
    linarith only [geom_sum_mul (1/2:ℝ) n, show 0 ≤ (1/2:ℝ)^n by positivity]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) D.nonneg)
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans (by rw [pow_succ]; linarith)

theorem vanish : Tendsto (fun j => ‖tail j‖) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (12^(D.p+1)*D.C)
  rw [mul_zero] at ht
  exact squeeze_zero (fun j => norm_nonneg _) D.tail_bound ht

end Ultraviolet
end YMMassGap.Axis
