module

public import ym_mass_gap.opposite.bilateral

/-! Exact two-boundary criterion. Work with unnormalized insertions, so
a small separator density never occurs in a denominator. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
section Generic
variable {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype I] [SecondCountableTopology X] {L : X → X → ℝ}
    (M : Observation X I)

def deviation (μ : Measure X) (L : X → X → ℝ) (u : X → ℝ) :=
  mix (bridge μ L (fun _ => 1)) (bridge μ L u) (-mean μ (block μ L) u)

def cost (μ : Measure X) (L : X → X → ℝ) (M : Observation X I) :=
  ∫ z, (∑ i, |deviation μ L (M.mask i) z|)^2 ∂μ.prod μ

omit [SecondCountableTopology X] in
lemma dev_cont (h : Continuous (fun p : X × X => L p.1 p.2)) {u : X → ℝ}
    (cu : Continuous u) : Continuous (deviation μ L u) :=
  mix_cont (bridge_cont h continuous_const) (bridge_cont h cu) _

theorem cost_bound (h : Continuous (fun p : X × X => L p.1 p.2))
    (hp : 0 < hs μ (block μ L)) :
    discrimination (twins M) (μ.prod μ) (joint μ (block μ L)) (independent μ (block μ L)) ≤
      cost μ L M := by
  let R := fun i => deviation μ L (M.mask i)
  have hc (i) : Continuous (R i) := dev_cont h (M.cont i)
  have c (i j) : Continuous (fun z => |R i z| * |R j z|) := (hc i).abs.mul (hc j).abs
  unfold discrimination cost
  rw [Fintype.sum_prod_type]
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => ci (continuous_finsetSum _ fun j _ => c i j))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ci (c i j))]
  refine Finset.sum_le_sum fun j _ => ?_
  apply (score_abs ((twins M).nn_mix _ _ _) ((twins M).nn_mix _ _ _)).trans
  rw [independent_mix M i j]
  change |cov μ (block μ L) (M.mask i) (M.mask j)| ≤ _
  rw [gram_centered h hp (M.cont i) (M.cont j)]
  change |∫ z, R i z * R j z ∂μ.prod μ| ≤ _
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact le_rfl

end Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {h : ℕ}

theorem resolve_cost (hh : 0 < h) {I : Type} [Fintype I] (M : Fine A (2*h) I)
    (small : cost (links ν _) (slab A ν (shiftAt (2*h)) h) M.obs ≤ 1/4096) :
    Resolved A ν (2*h) := by
  have gl := slab_gluing (ν := ν) A (shiftAt (2*h))
  obtain ⟨_,l,hl,d⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl (2*h)) 2).trans_le (d (2*h) (by omega)).lower
  refine ⟨I,inferInstance,M,?_⟩
  rw [gl.double hh] at hp ⊢
  exact (cost_bound M.obs (gl.cont h hh) hp).trans small

end YMMassGap.Opposite
