module

public import Gromov.Physics.WeakConstraint.Completion
public import Gromov.Physics.Projected.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

open Filter

theorem dense : DenseRange Dilation.insert :=
  (denseRange_embedH02 (V := Sym2Tensor)).prodMap (denseRange_embedH01 (V := Sym2Tensor))

def remainder (t r : ℝ) : X → Y := extend Dilation.insert (Sobolev.error t r)
def constraint (t r : ℝ) (x : X) : Y := L t r x + remainder t r x

structure Regular (t r δ A : ℝ) : Prop where
  pos : 0 < δ
  coeff : 0 < A
  radius : |r| ≤ 1/2
  valid : ∀ v, ‖Dilation.insert v‖ ≤ δ → Valid t r v
  bound : Estimate Dilation.insert (Sobolev.error t r) δ A

theorem uniform :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 → Regular t r δ A := by
  obtain ⟨δ,A,hδ,hA,h⟩ := Sobolev.difference
  exact ⟨δ,A,hδ,hA,fun t r ht hr =>
    ⟨hδ,hA,hr,(h t r ht hr).1,(h t r ht hr).2⟩⟩

namespace Regular

variable {t r δ A : ℝ} (h : Regular t r δ A) {x z : X}
include h

theorem limit (hx : ‖x‖ < δ) :
    Graph Dilation.insert (Sobolev.error t r) x (remainder t r x) :=
  graph h.coeff dense h.bound x hx

theorem diff (hx : ‖x‖ < δ) (hz : ‖z‖ < δ) :
    ‖remainder t r x - remainder t r z‖ ≤ A * max ‖x‖ ‖z‖ * ‖x-z‖ :=
  Graph.compare h.bound hx hz (h.limit hx) (h.limit hz)

theorem test_error {v : Tests} (hv : ‖Dilation.insert v‖ < δ) :
    remainder t r (Dilation.insert v) = Sobolev.error t r v :=
  Graph.unique h.bound hv (h.limit hv) (Graph.test v)

theorem zero : remainder t r 0 = 0 := by
  have he := h.test_error (v := 0) (by rw [insert_zero,norm_zero]; exact h.pos)
  rwa [insert_zero,error_zero] at he

theorem size (hx : ‖x‖ < δ) : ‖remainder t r x‖ ≤ A * ‖x‖^2 := by
  have he := h.diff hx (z := 0) (by simpa using h.pos)
  simpa only [h.zero,sub_zero,norm_zero,max_eq_left (norm_nonneg _),mul_assoc,sq] using he

theorem test {v : Tests} (hv : ‖Dilation.insert v‖ < δ) :
    (∀ y ∈ ball, IsMetricAt (flatMetric + field v.1) y) ∧
    Represents (constraint t r (Dilation.insert v)) (geometric t r v) := by
  rw [constraint,h.test_error hv]
  exact ⟨fun y hy => Sobolev.metric h.radius (h.valid v hv.le) hy,
    Sobolev.classical h.radius (h.valid v hv.le)⟩

theorem continuous (hx : ‖x‖ < δ) : ContinuousAt (constraint t r) x := by
  apply (L t r).continuous.continuousAt.add
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z => A * max ‖z‖ ‖x‖ * ‖z-x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z => A * max ‖z‖ ‖x‖ * ‖z-x‖) := by fun_prop
    simpa using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  exact h.diff hz hx

theorem identifies (hx : ‖x‖ < δ) (u : ℕ → Tests)
    (hu : Tendsto (fun n => Dilation.insert (u n)) atTop (𝓝 x)) (y : ℕ → Y)
    (hy : ∀ᶠ n in atTop, Represents (y n) (geometric t r (u n))) :
    Tendsto y atTop (𝓝 (constraint t r x)) := by
  refine ((h.continuous hx).tendsto.comp hu).congr' ?_
  filter_upwards [hu.norm.eventually (gt_mem_nhds hx),hy] with n hn hm
  obtain ⟨h1,h2⟩ := (h.test (v := u n) hn).2
  exact Prod.ext (Lp.ext (h1.trans hm.1.symm)) (Lp.ext (h2.trans hm.2.symm))

end Regular

end Gromov.Physics.WeakConstraint
