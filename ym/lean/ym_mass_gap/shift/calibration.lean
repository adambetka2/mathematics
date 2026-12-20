module

public import ym_mass_gap.shift.run
public import ym_mass_gap.quantum_rigidity.stripped_continuum_core

/-!
# The pressure ladder implies the shifted test with its full exponent
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real Filter
open YMMassGap.QuantumRigidity.StrippedContinuumCore YMMassGap.Torus

namespace YMMassGap.Shift

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {n t : ℕ}

theorem pressure_defect (ht : 2000 ≤ t) (hn : 3*t ≤ n)
    (test : ThermalBridge.pressure (table A ν) t ≤ 151/100000) (h : ℕ) :
    defect A ν n h ≤ (1/24) * exp (n * (log (96/1900) / t)) := by
  obtain ⟨H⟩ := exists_tori (ν:=ν) A
  have b := ((openai_mesh_rates_1900 H ht test).2.2.2.2 n hn).2
  rw [← exp_natCast_mul] at b
  refine (defect_bound A H (by omega : 3 ≤ n) h).trans ?_
  unfold Gromov.Quantum.Thermal.Tori.thermal at b
  linarith only [b]

/-- At one fixed physical side 2L, take the published mesh n=R D / 2.
The stronger pressure hypothesis concerns smaller auxiliary boxes.
The conclusion concerns a single shifted seam on the main box. -/
theorem pressure_pass {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop, 2000 ≤ L*D N ∧
      3*(L*D N) ≤ b.t p N ∧ 2*(b.t p N:ℝ) = b.R p * D N ∧
      ThermalBridge.pressure (table (b.action p N) ν) (L*D N) ≤ 151/100000) :
    Pass b.R (b.cost ν) (log (1900/96)/(2*L)) := by
  refine ⟨1/24, test.mono fun p hp => hp.mono fun N hN => ?_⟩
  obtain ⟨ht,hn,he,h⟩ := hN
  have hd : 0 < D N := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at ht; omega)
  have hh := pressure_defect ht hn h (b.shift p N)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
  rw [mul_left_comm, ← exp_add, show (96/1900:ℝ) = (1900/96)⁻¹ by norm_num,
    log_inv, Nat.cast_mul]
  have e : log (1900/96) / (2*(L:ℝ)) * b.R p + (b.t p N:ℝ) *
      (-log (1900/96)/((L:ℝ)*D N)) = 0 := by
    field_simp
    linarith only [congrArg (fun x => x * log (1900/96)) he]
  rw [e, exp_zero, mul_one]

end YMMassGap.Shift
