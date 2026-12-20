module

public import ym_mass_gap.opposite.physical
public import ym_mass_gap.torus.plaquette
public import ym_mass_gap.volume_gap.strong_coupling
public import ym_mass_gap.master_assembly.su2_schwinger_dyson

/-! A bound uniform over every finite observation of both slices.
The estimate in terms of Wilson forces holds at arbitrary coupling.
The independent numerical estimate below is in the strong coupling region. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {t : ℕ} [Fintype I]

def AllScores (A : Action G) (ν : Measure G) (t : ℕ) (u : ℝ) :=
  ∀ (I : Type) [Fintype I] (M : Observation (Slice G (space t)) I),
    macroScore M ν (slab A ν (shiftAt t) t) ≤ u

omit [T2Space G] in
theorem scores_le (ht : 0 < t) : AllScores A ν t (4 * loss A ν t) := by
  intro I inst M
  have gl := slab_gluing (ν := ν) A (shiftAt t)
  have hc := gl.cont t ht
  obtain ⟨_,l,hl,lev⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (lev t ht).lower
  have u := necessary (twins M) (joint_cont hc) (independent_cont hc)
    (joint_norm hc hp) (independent_norm hp)
  rw [affinity_dot hc] at u
  exact u

omit [T2Space G] in
theorem loss_le_seed (H : Tori (table A ν)) (ht : 3 ≤ t) :
    loss A ν t ≤ (3/2)*seed H.thermal t := by
  obtain ⟨s,sp,e,lo,_⟩ := comparison H ht
  let X := seed H.thermal t
  have r : exp X * s^2 = 1 := by
    unfold ThermalBridge.excess at e
    rwa [add_sub_cancel] at e
  have sq : s^2 = (exp (-X/2))^2 := by
    rw [← exp_natCast_mul,show ((2:ℕ):ℝ)*(-X/2) = -X by push_cast; ring,exp_neg]
    exact (eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans r))
  have eq : s = exp (-X/2) := (sq_eq_sq₀ sp.le (exp_pos _).le).mp sq
  rw [eq,← exp_natCast_mul] at lo
  push_cast at lo
  change _ ≤ _ * X
  linarith only [lo,add_one_le_exp (3*(-X/2))]

theorem pressure_bound (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (ht : 3 ≤ t) :
    AllScores A ν t (4 * ThermalBridge.pressure (table A ν) t) := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  intro I inst M
  refine (scores_le (by omega : 0 < t) I M).trans ?_
  linarith only [loss_le_seed H ht,(ThermalBridge.partition H ht).1,
    ThermalBridge.pressure_controls H ht]

open ThermalBridge.Wilson VolumeGap MasterAssembly.SU2SchwingerDyson

theorem su2_bound (b : ℝ) (ht : 3 ≤ t) :
    AllScores (su2 b) su2Haar t (4 * P (2*t) b) := by
  rw [← matches_pressure (table_matches b) ht]
  exact pressure_bound _ _ ht

def force (n : ℕ) (x : ℝ) :=
  27 * x * (n:ℝ)^4 * (meanTransverseFluct4 n x - meanTransverseFluct4 (3*n) x)

theorem force_increment {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    (∫ x in a..b, force n x) = P n b - P n a := by
  have e : force n = response n := funext fun x => (su2_4d_response_eq_transverse_diff hn x).symm
  rw [e,increment]

theorem force_bound (ht : 3 ≤ t) (b : ℝ) :
    AllScores (su2 b) su2Haar t (4 * ∫ x in (0:ℝ)..b, force (2*t) x) := by
  rw [force_increment (by omega),zero,sub_zero]
  exact su2_bound b ht

theorem strong_scores (ht : 3 ≤ t) {b : ℝ} (hb : 0 ≤ b) (hu : b < 1/72) :
    AllScores (su2 b) su2Haar t
      (1944 * (2*(t:ℝ))^4 * strongCouplingConst * b * (72*b)^(t-2)) := by
  intro I inst M
  apply (su2_bound b ht I M).trans
  have e := wilson_P_le_strong_coupling (by omega : 5 ≤ 2*t) hb hu
  rw [show (2*t-1)/2-1 = t-2 by omega] at e
  push_cast at e
  linarith only [e]

end YMMassGap.Opposite
