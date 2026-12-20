module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

open MeasureTheory Filter

abbrev Field := ℝ → ℝ → ℝ

def total (e : Field) (t : ℝ) := ∫ x in (0:ℝ)..1, e t x

def Joint (u : Field) := Continuous (fun p : ℝ × ℝ => u p.1 p.2)

theorem Joint.slice {u : Field} (h : Joint u) (t : ℝ) : Continuous (u t) :=
  (show Continuous (fun p : ℝ × ℝ => u p.1 p.2) from h).comp
    (show Continuous (fun x : ℝ => (t,x)) from continuous_const.prodMk continuous_id)

/-- Integrated local conservation law on a unit cell. Only flux matching
at the endpoints is needed. The time derivative is derived under the integral. -/
theorem integrate {e d b : Field} {g t : ℝ} (f : ℝ → ℝ)
    (ce : Joint e) (cd : Continuous (d t)) (cb : Joint b)
    (time : ∀ s x, HasDerivAt (fun r => e r x) (b s x) s)
    (space : ∀ x, HasDerivAt f (b t x - (g*e t x - d t x)) x)
    (period : f 1 = f 0) : Flow (total e) (total d) g t := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (t-1) (t+1) ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    (show Continuous (fun p : ℝ × ℝ => b p.1 p.2) from cb).continuousOn
  have ht : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have ih := (ce.slice t).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have bh := (cb.slice t).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have dh := cd.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := e) (F' := b) (bound := fun _ => M) ht
    (Eventually.of_forall fun s => (ce.slice s).aestronglyMeasurable) ih
    (cb.slice t).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => hM (s,x)
      ⟨hs, by rw [uIoc_of_le zero_le_one] at hx; exact Ioc_subset_Icc_self hx⟩)
    intervalIntegrable_const (Eventually.of_forall fun x _ s _ => time s x)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => space x) (bh.sub ((ih.const_mul g).sub dh))
  erw [intervalIntegral.integral_sub bh ((ih.const_mul g).sub dh),
    intervalIntegral.integral_sub (ih.const_mul g) dh, intervalIntegral.integral_const_mul,
    period, sub_self] at eq
  unfold Flow total
  rw [← sub_eq_zero.mp eq]
  exact deriv.2

theorem total_nonneg {d : Field} {t : ℝ} (h : ∀ x, 0 ≤ d t x) : 0 ≤ total d t :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ => h x

end Gromov.Quantum.GTG.Evolution
