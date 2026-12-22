module

public import Gromov.Physics.Modes.Collapse
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

theorem off_center (x : E) (hx : x ≠ 0) :
    ∀ᶠ n in atTop, (copy (a_ge n) (a n ^ 3) signalTest).1 x = 0 := by
  have hp : 0 < euclNorm x := by
    rw [← norm_toE3]
    exact norm_pos_iff.mpr (toE3.map_ne_zero_iff.mpr hx)
  filter_upwards [grow.eventually (eventually_ge_atTop (1/euclNorm x))] with n hn
  have hs : signalTest.1 ((a n)^2 • x) = 0 := by
    by_contra hb
    have hu := (mem_unitBall_iff_euclNorm _).mp
      (CcInfB.tsupport_subset signalTest (subset_tsupport _ hb))
    rw [norm_scale] at hu
    exact hu.not_ge ((div_le_iff₀ hp).mp (hn.trans (by
      rw [sq]; exact le_mul_of_one_le_right (a_pos n).le (a_ge n))))
  rw [copy_apply,hs,smul_zero]

theorem ae_signal {h : Test} (hh : field h = curl potential) :
    ∀ᵐ x ∂μB, ∀ᶠ n in atTop, (tensor (sequence h n)) x = 0 := by
  have he : ∀ᵐ x ∂μB, ∀ n : ℕ, (tensor (sequence h n)) x =
      (copy (a_ge n) (a n ^ 3) signalTest).1 x := by
    apply ae_all_iff.mpr
    intro n
    rw [sequence,tensor_packet _ hh]
    exact embedL2B_coeFn _
  filter_upwards [he,Measure.ae_ne μB 0] with x hex hx
  filter_upwards [off_center x hx] with n hn
  exact (hex n).trans hn

theorem escapes {h : Test} (hh : field h = curl potential)
    {φ : ℕ → ℕ} (hm : StrictMono φ) (z : Out) :
    ¬ Tendsto (fun n => tensor (sequence h (φ n))) atTop (𝓝 z) := by
  intro hc
  obtain ⟨θ,hθ,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  have hz : z = 0 := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μB).symm
    filter_upwards [ae_signal hh,hl] with x hx hx'
    have h₀ : Tendsto (fun n => (tensor (sequence h (φ (θ n)))) x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (((hm.comp hθ).tendsto_atTop.eventually hx).mono
        fun _ h => h.symm)
    exact tendsto_nhds_unique hx' h₀
  have ht := hc.norm
  simp_rw [sequence,size_packet _ hh,hz,norm_zero] at ht
  exact signal_unit.ne' (tendsto_nhds_unique tendsto_const_nhds ht)

end Gromov.Physics.Modes
