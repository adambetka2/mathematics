module

public import ym_mass_gap.opposite.discrimination
public import ym_mass_gap.opposite.resolution
public import ym_mass_gap.opposite.endpoint

/-! The link resolution scales as the inverse square root of the number
of spatial links. Only a macroscopic discrimination estimate remains in
this sufficient finite-volume criterion. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal
open YMMassGap.ContinuumTarget

namespace YMMassGap.Opposite
open Torus YMMassGap.RigidityStep

def tolerance (J : Type) [Fintype J] :=
  log (1 + 1/(64 * √((Fintype.card J : ℝ)+1))) / 4

theorem tolerance_pos (J : Type) [Fintype J] : 0 < tolerance J :=
  div_pos (log_pos (lt_add_of_pos_right _ (by positivity))) (by norm_num)

theorem microscopic (J : Type) [Fintype J] :
    (∑ _ : J, (exp (4 * tolerance J) - 1)^2) ≤ 1/4096 := by
  rw [tolerance,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),exp_log (by positivity),
    add_sub_cancel_left,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow,mul_pow,
    Real.sq_sqrt (by positivity),← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

variable {G V I : Type} [Group G] [TopologicalSpace G] [Fintype V] [Fintype I]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsOpenPosMeasure] [ν.IsInvInvariant] [ν.IsMulLeftInvariant] [T2Space G]
  {A : Action G} {t : ℕ}

abbrev Fine (A : Action G) (t : ℕ) (I : Type) [Fintype I] :=
  ProductMesh A (shiftAt t) I (fun _ => tolerance (space t × Fin 3))

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem fine_exists (A : Action G) (t : ℕ) : ∃ (I : Type) (_ : Fintype I), Nonempty (Fine A t I) := by
  exact finite_product A (shiftAt t) (tolerance_pos (space t × Fin 3))

def Resolved (A : Action G) (ν : Measure G) (t : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (M : Fine A t I),
    macroScore M.obs ν (slab A ν (shiftAt t) t) ≤ 1/4096

theorem resolved_of_loss (ht : 0 < t) (h : loss A ν t ≤ 1/16384) : Resolved A ν t := by
  obtain ⟨I,inst,⟨M⟩⟩ := fine_exists A t
  refine ⟨I,inst,M,?_⟩
  unfold loss at h
  linarith only [h,(sandwich ν M ht).1]

omit [T2Space G] in
theorem loss_of_resolved (ht : 0 < t) (h : Resolved A ν t) : loss A ν t ≤ 1/4096 := by
  obtain ⟨I,inst,M,b⟩ := h
  unfold loss
  apply (sandwich ν M ht).2.trans
  linarith only [b,microscopic (space t × Fin 3)]

theorem test_of_resolved (ht : 3 ≤ t) (h : Resolved A ν t) : Test (table A ν) t :=
  test_of_small ht (loss_of_resolved (by omega) h)

def Sequence.resolved (C : Sequence G) (h : ∀ i, Resolved (C.A i) ν (C.t i)) (i : ℕ) :
    Cutoff ν where
  A := C.A i
  t := C.t i
  n := C.n i
  a := C.a i
  ha := C.ha i
  ht := C.ht i
  hn := C.hn i
  test := test_of_resolved (C.ht i) (h i)

end YMMassGap.Opposite

namespace YMMassGap.Final
open Opposite
attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelRes (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpaceRes (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem from_resolved {g : Gauge} {R : Reference g} (Q : Theory R)
    (C : Opposite.Sequence g.G)
    (b : ∀ i, Resolved (C.A i) (Torus.haar g.G) (C.t i)) {s τ : ℝ}
    (matchData : Torus.Match Q.sector (tests Q) (C.resolved b) s τ) :
    ∃ m : ℝ, AtMass Q m ∧ log (125/98) / τ ≤ m :=
  from_boxes Q matchData

end YMMassGap.Final
