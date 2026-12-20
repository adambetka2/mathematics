module

public import ym_mass_gap.opposite.coarse

/-! A one-box sufficient condition on just the diagonal connected
correlations of a finite measurement. All microscopic estimates are
uniform in the propagation time. The measurement may depend on the mesh. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal
open YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus

variable {G V I : Type} [Group G] [TopologicalSpace G] [Fintype V] [Fintype I]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsOpenPosMeasure] [ν.IsInvInvariant] {A : Action G} {s : Fin 3 → V → V} {t : ℕ}

/-- The diagonal budget is the sum of upper bounds on the connected
probability of repeating an outcome, divided by its marginal mass.
The multiplicative form covers outcomes of zero probability. -/
def Diagonal (μ : Measure (Slice G V)) (K : Slice G V → Slice G V → ℝ)
    (M : Observation (Slice G V) I) (D : ℝ) :=
  ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) ≤ D ∧
    ∀ i, cov μ K (M.mask i) (M.mask i) ≤ d i * mean μ K (M.mask i)

/-- The macroscopic and microscopic estimates add at second order. -/
theorem two_scales {b D : ℝ} (M : Mesh A s I b) (ht : 0 < t) (even : Even t)
    (diag : Diagonal (links ν _) (slab A ν s t) M.obs D) :
    1 - affinity (links ν _) (slab A ν s t) ≤ (D^2 + (exp (4*b)-1)^2)/2 := by
  obtain ⟨d,nn,budget,diag⟩ := diag
  have split := mesh_bound A s ν ht M
  have gl := slab_gluing (ν := ν) A s
  obtain ⟨_,l,hl,lev⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (lev t ht).lower
  have coarse : 2 * M.reading A s ν t ≤ (∑ i, d i)^2 := by
    obtain ⟨k,hk⟩ := even
    rw [← two_mul] at hk
    have eq := gl.double (by omega : 0 < k)
    unfold Mesh.reading
    rw [hk,eq] at diag hp ⊢
    exact diagonal_bound M.obs (gl.cont k (by omega)) hp d nn diag
  linarith only [split,coarse,pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => nn i) budget 2]

def radius := log (65/64) / 4

theorem radius_pos : 0 < radius := div_pos (log_pos (by norm_num)) (by norm_num)

abbrev space (t : ℕ) := Cube (side t) (side t) (side t)
abbrev shiftAt (t : ℕ) := shift₃ (side t) (side t) (side t)

/-- A finite observable criterion, with no assumptions about a vacuum,
a spectral measure, a partition function ratio or a continuum theory. -/
def Pass (A : Action G) (ν : Measure G) (t : ℕ) :=
  Even t ∧ ∃ (I : Type) (_ : Fintype I) (M : Mesh A (shiftAt t) I radius),
    Diagonal (links ν _) (slab A ν (shiftAt t) t) M.obs (1/64)

theorem loss_of_pass (ht : 0 < t) (h : Pass A ν t) : loss A ν t ≤ 1/4096 := by
  obtain ⟨ev,J,inst,M,hd⟩ := h
  have b := two_scales M ht ev hd
  rw [radius, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),exp_log (by norm_num)] at b
  exact b.trans (by norm_num)

theorem excess_of_small (H : Tori (table A ν)) (ht : 3 ≤ t) (small : loss A ν t ≤ 1/4096) :
    ThermalBridge.excess H t ≤ 1/2000 := by
  obtain ⟨s,_,e,_,u⟩ := comparison H ht
  have lb : 4095/4096 ≤ s := by linarith
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lb 2)
    (show 0 ≤ 1 + ThermalBridge.excess H t by
      unfold ThermalBridge.excess; linarith only [exp_pos (seed H.thermal t)])
  linarith only [a,e]

theorem test_of_small [T2Space G] (ht : 3 ≤ t) (h : loss A ν t ≤ 1/4096) :
    Test (table A ν) t := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  have b := excess_of_small H ht h
  unfold ThermalBridge.excess at b
  change ThermalBridge.defect (table A ν) t ≤ _
  linarith only [(ThermalBridge.partition H ht).2, b, add_one_le_exp (seed H.thermal t)]

theorem excess_of_pass (H : Tori (table A ν)) (ht : 3 ≤ t) (h : Pass A ν t) :
    ThermalBridge.excess H t ≤ 1/2000 :=
  excess_of_small H ht (loss_of_pass (by omega) h)

theorem test_of_pass [T2Space G] (ht : 3 ≤ t) (h : Pass A ν t) :
    Test (table A ν) t :=
  test_of_small ht (loss_of_pass (by omega) h)

end YMMassGap.Opposite
