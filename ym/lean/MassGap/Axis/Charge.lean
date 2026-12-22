module

public import MassGap.Descent.Channel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Descent.Channel

variable {A : Type*} [NormedRing A] [StarRing A] [NormedSpace ℝ A]
  {N : ℕ} (U : Channel A N) {B M : ℝ}

structure BandTest (B M : ℝ) : Prop where
  budget : Budget N B M
  outer : ‖U.F 0 0‖ ≤ B
  allOutputs : ‖U.raw 0‖ ≤ M
  generate : U.Translation

theorem heat_test (h : Budget N B M) (hy : 3 * ‖U.Y‖ ≤ M) (hz : 9 * ‖U.Z‖ ≤ B)
    (hw : U.Translation) : U.BandTest B M :=
  ⟨h, (U.two 0).trans hz, (U.one 0).trans hy, hw⟩

def charge (j : ℕ) := (U.smear j).Q U.d

variable {U} (h : U.BandTest B M)
include h

theorem BandTest.bend_bound : ‖U.d‖ ≤ 4*M := by
  apply bend_le
  intro i
  simpa only [raw, LinearIsometry.norm_map] using h.allOutputs

variable [NormedStarGroup A]

theorem BandTest.run : Run N B M U.F := by
  refine ⟨h.budget, ?_, fun j i => U.cut.nested (Nat.zero_le j) (U.raw i), ?_⟩
  · intro i
    simpa only [F,raw,U.equiv,LinearIsometry.norm_map] using h.outer
  · intro j i
    rw [U.bend_eq]
    refine ⟨_, ?_, (U.smear j).ward U.d h.bend_bound⟩
    rw [U.uniform, h.generate, LinearIsometry.norm_map]

theorem BandTest.charge_bound (j : ℕ) :
    ‖U.charge j‖ ≤ (cost N * (4*B + 4*M)) * ((1:ℝ)/32)^j := by
  have hc := cost_pos N
  have hd := h.run.decay j
  rw [U.bend_eq] at hd
  have lo : ‖U.cut.P j * U.charge j‖ ≤ cost N * 32^j * ‖U.cut.low j U.d‖ :=
    (Maps.low_right _).trans ((U.smear j).stage_low U.d _)
  have hi : (2:ℝ)^N * ((32:ℝ)^j)^4 * ‖(1-U.cut.P j) * U.charge j‖ ≤
      cost N * 32^j * (4*M) := by
    rw [← factors]
    exact ((U.smear j).filtered U.d h.bend_bound).bound
  have hl : (32:ℝ)^j * ‖U.cut.P j * U.charge j‖ ≤ cost N * (4*B) := by
    linarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ (32:ℝ)^j by positivity),
      mul_le_mul_of_nonneg_left hd hc.le]
  have hh : (32:ℝ)^j * ‖(1-U.cut.P j) * U.charge j‖ ≤ cost N * (4*M) := by
    have hp : ((32:ℝ)^j)^2 ≤ (2:ℝ)^N * ((32:ℝ)^j)^4 :=
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≤ 4)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    have hh := (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hi
    apply le_of_mul_le_mul_left _ (show 0 < (32:ℝ)^j by positivity)
    linarith only [hh]
  have hs : ‖U.charge j‖ ≤ ‖U.cut.P j * U.charge j‖ + ‖(1-U.cut.P j) * U.charge j‖ :=
    (le_of_eq (by rw [← add_mul,add_sub_cancel,one_mul])).trans (norm_add_le _ _)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hl,hh,mul_le_mul_of_nonneg_left hs (show 0 ≤ (32:ℝ)^j by positivity)]

theorem BandTest.charge_zero : Tendsto U.charge atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)).const_mul (cost N * (4*B + 4*M))
  rw [mul_zero] at ht
  exact squeeze_zero (fun j => norm_nonneg _) h.charge_bound ht

end YMMassGap.Descent.Channel
