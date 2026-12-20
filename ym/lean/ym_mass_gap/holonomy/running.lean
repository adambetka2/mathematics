module

public import ym_mass_gap.holonomy.product
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Running of the sign factor at the fundamental SU(2) Wilson slope. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open YMMassGap.Torus YMMassGap.ThermalBridge
open MeasureTheory Real Filter Topology
namespace YMMassGap.Holonomy

def slope : ℝ := 11/(3*π^2)

theorem slope_bounds : 5/24 < slope ∧ 8*slope < 3 := by
  have p := Real.pi_gt_d2
  have q := Real.pi_lt_four
  unfold slope
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith

/-- Scalar trace identity for diag(U, ε I₂₄). -/
theorem block_action (β tr : ℝ) (ε : Bit) :
    13*β * (1-(tr + 24*(if ε = 1 then 1 else -1))/26) =
      β*(1-tr/2) + (bitAction (24*β)).E ε := by
  simp only [bitAction]
  split <;> ring

theorem suppressed {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope)) :
    Tendsto (fun n => (D n:ℝ)^4 * exp (-(24*β n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ h.inv_tendsto_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1),
    run.eventually (lt_mem_nhds slope_bounds.1)] with n he hr
  have hd : 0 < (D n:ℝ) := by exact lt_trans zero_lt_one he
  have hb : 5/24 * log (D n:ℝ) < β n := (lt_div_iff₀ (log_pos he)).mp hr
  calc
    _ = exp ((4:ℕ)*log (D n:ℝ) + -(24*β n)) := by
      rw [exp_add,exp_natCast_mul,exp_log hd]
    _ ≤ exp (-log (D n:ℝ)) := by rw [exp_le_exp]; norm_num; linarith
    _ = _ := by rw [exp_neg,exp_log hd]; rfl

theorem no_wilson_thermal {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [BorelSpace G] [T2Space G] (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] [ν.IsOpenPosMeasure] {D : ℕ → ℕ} (mono : StrictMono D)
    (a : ℕ → ℕ → Action G) (β : ℕ → ℕ → ℝ)
    (run : ∀ p, Tendsto (fun n => β p n / log (D n:ℝ)) atTop (𝓝 slope)) :
    thermal D (fun p n => table (product (a p n) (bitAction (24*β p n))) (ν.prod fair)) = ∅ :=
  no_product_thermal ν a _ (fun p => suppressed mono (run p))

end YMMassGap.Holonomy
