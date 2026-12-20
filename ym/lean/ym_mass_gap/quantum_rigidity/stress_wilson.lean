module

public import ym_mass_gap.quantum_rigidity.stress_transfer
public import ym_mass_gap.quantum_rigidity.stress_chord
public import ym_mass_gap.quantum_rigidity.stress_even_convex

/-!
Equation (5) of stress-innovation.md for the actual finite Wilson kernels.
The half-period T may be odd. In that case the short endpoint in the
trace interpolation is rounded down to the even length 2 floor(T/2).
No mode expansion is needed. The bounded endpoint function is the input
after averaging the mark inside the first s links.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.StressTransfer
open RigidityStep StressKernel Torus

namespace Transfer
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ℕ → X → X → ℝ} (L : Transfer μ F)

def pressure (T : ℕ) := log (hs μ (L.power (T/2))) - log (hs μ (L.power T))

theorem rounded {s T : ℕ} (p : 0 < s) (h : 2*s ≤ T)
    {U : X → X → ℂ} {b : ℝ} (meas : Measurable (Function.uncurry U))
    (bound : ∀ x z, ‖U x z‖ ≤ b) :
    cost μ F s T U ≤ 2*b^2*((s:ℝ)/((T+1)/2 : ℕ))*L.pressure T := by
  have q : s < T := by omega
  let A := L.bridge p q
  have m : ∀ x, Measurable (U x) := fun x => meas.comp (measurable_const.prodMk measurable_id)
  have c := StressChord.floor_chord (fun i => log (hs μ (L.power i)))
    (StressEvenConvex.convex L.glued) (by omega : 2 ≤ T) h
  have a : log (A.short / A.Z) ≤ ((s:ℝ)/((T+1)/2 : ℕ))*L.pressure T := by
    rw [log_div A.short_pos.ne' A.Z_pos.ne', L.short_eq, L.trace_eq]
    exact c
  rw [← L.loss_eq p q]
  apply (A.loss_information m bound).trans
  rw [mul_assoc (2*b^2)]
  exact mul_le_mul_of_nonneg_left (A.information.trans a) (by positivity)

theorem pressure_nonneg {T : ℕ} (h : 2 ≤ T) : 0 ≤ L.pressure T := by
  have c := L.rounded (s := 1) one_pos h (U := fun _ _ => 0) (b := 1)
    measurable_const (fun _ _ => by simp)
  have z : cost μ F 1 T (fun _ _ => 0) = 0 := by simp [cost]
  rw [z] at c
  have p : 0 < ((T+1)/2 : ℕ) := by omega
  exact nonneg_of_mul_nonneg_right c (by positivity)

theorem bound {s T : ℕ} (p : 0 < s) (h : 2*s ≤ T)
    {U : X → X → ℂ} {b : ℝ} (meas : Measurable (Function.uncurry U))
    (hu : ∀ x z, ‖U x z‖ ≤ b) :
    cost μ F s T U ≤ 4*b^2*((s:ℝ)/T)*L.pressure T := by
  apply (L.rounded p h meas hu).trans
  apply mul_le_mul_of_nonneg_right _ (L.pressure_nonneg (by omega))
  have pT : 0 < T := by omega
  have pc : 0 < ((T+1)/2 : ℕ) := by omega
  have le : (T:ℝ) ≤ 2*(((T+1)/2 : ℕ):ℝ) := by exact_mod_cast (show T ≤ 2*((T+1)/2) by omega)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg b)]

end Transfer

section Wilson
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)
  {V : Type} [Fintype V] (d : Fin 3 → V → V)

def wilson := build (slab_gluing (ν := ν) A d)

theorem partition {n : ℕ} (hn : 0 < n) :
    hs (links ν (V × Fin 3)) ((wilson ν A d).power n) =
      part A ν (cyl d (2*n)) / ((wilson ν A d).r^n)^2 := by
  rw [Transfer.scale, part_hs A d hn]

theorem far_pin {s T : ℕ} (p : 0 < s) (h : 2*s ≤ T)
    {U : Slice G V → Slice G V → ℂ} {b : ℝ}
    (m : Measurable (Function.uncurry U)) (hu : ∀ x z, ‖U x z‖ ≤ b) :
    cost (links ν (V × Fin 3)) (slab A ν d) s T U ≤
      4*b^2*((s:ℝ)/T)*(wilson ν A d).pressure T :=
  (wilson ν A d).bound p h m hu

/-- For an even half-period this is exactly the log ratio in (5), using
the two original Wilson partition functions and the common Perron factor. -/
theorem even_pressure {m : ℕ} (hm : 0 < m) :
    (wilson ν A d).pressure (2*m) =
      log (part A ν (cyl d (2*m)) * (wilson ν A d).r^(2*m) /
        part A ν (cyl d (2*(2*m)))) := by
  let L := wilson ν A d
  have p := StressEvenConvex.positive L.glued m hm
  have q := StressEvenConvex.positive L.glued (2*m) (by omega)
  unfold Transfer.pressure
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← log_div p.ne' q.ne',
    partition ν A d hm, partition ν A d (by omega : 0 < 2*m)]
  congr 1
  have r := (wilson ν A d).pos
  rw [two_mul m, pow_add]
  field_simp

end Wilson
end YMMassGap.StressTransfer
