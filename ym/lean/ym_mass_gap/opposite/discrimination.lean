module

public import ym_mass_gap.opposite.product

/-! A macroscopic test using triangular discrimination. Its size differs
from the Hellinger loss by a bounded factor independent of the number and
probabilities of outcomes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite

def score (p q : ℝ) := (p-q)^2/(p+q)

theorem score_bounds {p q : ℝ} (a : 0 ≤ p) (b : 0 ≤ q) :
    (√p-√q)^2 ≤ score p q ∧ score p q ≤ 2*(√p-√q)^2 := by
  rcases (add_nonneg a b).eq_or_lt with h|h
  · simp [show p = 0 by linarith,show q = 0 by linarith,score]
  have e : (p-q)^2 = (√p-√q)^2 * (√p+√q)^2 := by
    rw [← mul_pow,mul_comm (√p-√q),← sq_sub_sq,Real.sq_sqrt a,Real.sq_sqrt b]
  unfold score
  rw [le_div_iff₀ h,div_le_iff₀ h,e]
  have l := Real.sq_sqrt a
  have r := Real.sq_sqrt b
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [l,r,mul_nonneg (sqrt_nonneg p) (sqrt_nonneg q)]
  · rw [mul_comm 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [l,r,sq_nonneg (√p-√q)]

theorem predictor_gain {p q : ℝ} (a : 0 ≤ p) (b : 0 ≤ q) (u : ℝ) :
    score p q = 2*u*(p-q) - u^2*(p+q) + (p+q)*(u-(p-q)/(p+q))^2 := by
  rcases (add_nonneg a b).eq_or_lt with h|h
  · simp [show p = 0 by linarith,show q = 0 by linarith,score]
  unfold score
  field_simp
  ring

section Measurements
variable {X I : Type} [TopologicalSpace X] [Fintype I] [MeasurableSpace X]
  (M : Observation X I)

def discrimination (μ : Measure X) (f g : X → ℝ) :=
  ∑ i, score (M.mix μ f f i) (M.mix μ g g i)

variable [CompactSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}

theorem discrimination_bounds (cf : Continuous f) (cg : Continuous g)
    (hf : dot μ f f = 1) (hg : dot μ g g = 1) :
    2 * M.visible μ f g ≤ discrimination M μ f g ∧
    discrimination M μ f g ≤ 4 * M.visible μ f g := by
  rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc,visible_eq M cf cg hf hg,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ =>
    (score_bounds (M.nn_mix μ f i) (M.nn_mix μ g i)).1,
    Finset.sum_le_sum fun i _ =>
    (score_bounds (M.nn_mix μ f i) (M.nn_mix μ g i)).2⟩

theorem necessary [μ.IsOpenPosMeasure] (cf : Continuous f) (cg : Continuous g)
    (hf : dot μ f f = 1) (hg : dot μ g g = 1) :
    discrimination M μ f g ≤ 4 * (1 - dot μ f g) := by
  apply (discrimination_bounds M cf cg hf hg).2.trans
  rw [M.split cf cg]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => M.hidden_nn cf cg i)) (by norm_num)

end Measurements

open Torus
variable {G V I : Type} [Group G] [TopologicalSpace G] [Fintype V] [Fintype I]
  {A : Action G} {s : Fin 3 → V → V} {t : ℕ}
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsOpenPosMeasure] [ν.IsInvInvariant] [ν.IsMulLeftInvariant] {d : V × Fin 3 → ℝ}

def macroScore (M : Observation (Slice G V) I) (ν : Measure G)
    (K : Slice G V → Slice G V → ℝ) :=
  let μ := links ν (V × Fin 3)
  discrimination (twins M) (μ.prod μ) (joint μ K) (independent μ K)

theorem sandwich (M : ProductMesh A s I d) (ht : 0 < t) :
    let K := slab A ν s t
    let h := 1 - affinity (links ν _) K
    let B := macroScore M.obs ν K
    B / 4 ≤ h ∧ h ≤ (B + ∑ j, (exp (4*d j)-1)^2)/2 := by
  have gl := slab_gluing (ν := ν) A s
  have hc := gl.cont t ht
  obtain ⟨_,l,hl,lev⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (lev t ht).lower
  have u := necessary (twins M.obs) (joint_cont hc) (independent_cont hc)
    (joint_norm hc hp) (independent_norm hp)
  rw [affinity_dot hc] at u
  have v := (discrimination_bounds (twins M.obs) (joint_cont hc) (independent_cont hc)
    (joint_norm hc hp) (independent_norm hp)).1
  dsimp only [macroScore]
  constructor
  · linarith only [u]
  · linarith only [v,product_bound ν M ht]

end YMMassGap.Opposite
