module

public import ym_mass_gap.quantum_rigidity.stress_wilson
public import ym_mass_gap.shift.measurements

/-!
The endpoint average in (5) for continuous real marks on the periodic Wilson tape.
The numerator keeps the outgoing links until the mark has been evaluated.
Locality is needed for extension to the outer pin, not for boundedness.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.StressMark
open Torus Shift Shift.Cycle Shift.Sheet RigidityStep StressTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)
  {t s : ℕ} [NeZero t] (F : Observable G t)

def avg (s : ℕ) (x z : Surface G t) : ℝ :=
  marked ν A s F (x,z) / emptySheet ν A t s (x,z)

theorem positive (p : 0 < s) (x z : Surface G t) :
    0 < emptySheet ν A t s (x,z) :=
  (slab_gluing (ν := ν) A (spatial t)).pos _ p x z

theorem cont (p : 0 < s) :
    Continuous (Function.uncurry (avg ν A F s)) :=
  (marked ν A s F).continuous.div (emptySheet ν A t s).continuous
    (fun x => (positive ν A p x.1 x.2).ne')

theorem bounded (p : 0 < s) (q : s < 2*t) {b : ℝ} (hb : ∀ u, |F u| ≤ b)
    (x z : Surface G t) : |avg ν A F s x z| ≤ b := by
  rw [avg, abs_div, abs_of_pos (positive ν A p x z), div_le_iff₀ (positive ν A p x z),
    ← marked_one ν A p q]
  let w := weight A t s
  let k := fun u : Loop G t => pin s x z u
  have c : Continuous k := pin_cont s continuous_const continuous_const continuous_id
  have i := (w.continuous.comp c).integrable_of_hasCompactSupport
    (μ := law ν t) (.of_compactSpace _)
  change |∫ u, w (k u) * F (k u) ∂law ν t| ≤ b * ∫ u, w (k u) * 1 ∂law ν t
  simp only [mul_one, ← Real.norm_eq_abs]
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((w.continuous.comp c).mul (F.continuous.comp c) |>.norm
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)) (i.const_mul b)
  intro u
  have hw : 0 ≤ w (k u) := by
    simp only [w, Cycle.weight, ContinuousMap.coe_mk]
    apply Finset.prod_nonneg
    intro j _
    exact (exp_pos _).le
  change ‖w (k u) * F (k u)‖ ≤ b * w (k u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb _) hw

theorem extend (p : 0 < s) (q : s < t) (loc : Local s F) (x y : Surface G t) :
    (∫ z, (emptySheet ν A t s (x,z) * emptySheet ν A t (t-s) (z,y) /
      emptySheet ν A t t (x,y)) * avg ν A F s x z ∂slices ν t) =
      avg ν A F t x y := by
  have e := marked_after ν A p (show 0 < t-s by omega) (by omega) loc
  rw [Nat.add_sub_of_le q.le] at e
  unfold avg
  rw [e, glue_apply, ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  have a := positive ν A p x z
  have b := positive ν A (by omega : 0 < t) x y
  field_simp

def near (s : ℕ) (x : Surface G t) :=
  (∫ z, marked ν A s F (x,z) * emptySheet ν A t (2*t-s) (x,z) ∂slices ν t) /
    emptySheet ν A t (2*t) (x,x)

theorem close (p : 0 < s) (x : Surface G t) :
    (∫ z, (emptySheet ν A t s (x,z) * emptySheet ν A t (2*t-s) (x,z) /
      emptySheet ν A t (2*t) (x,x)) * avg ν A F s x z ∂slices ν t) =
      near ν A F s x := by
  unfold near avg
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  have a := positive ν A p x z
  have b := positive ν A (show 0 < 2*t from Nat.mul_pos (by decide) (NeZero.pos _)) x x
  field_simp

def loss (s : ℕ) :=
  (∫ x, ∫ y, emptySheet ν A t t (x,y) ^ 2 *
    |avg ν A F t x y - near ν A F s x|^2 ∂slices ν t ∂slices ν t) /
    hs (slices ν t) (slab A ν (spatial t) t)

theorem identify (p : 0 < s) (q : s < t) (loc : Local s F) :
    loss ν A F s = StressTransfer.cost (slices ν t) (slab A ν (spatial t)) s t
      (fun x z => (avg ν A F s x z : ℂ)) := by
  unfold loss StressTransfer.cost
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [← extend ν A F p q loc x y, ← close ν A F p x]
  simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rfl

theorem estimate (p : 0 < s) (h : 2*s ≤ t) (loc : Local s F)
    {b : ℝ} (hb : ∀ u, |F u| ≤ b) :
    loss ν A F s ≤ 4*b^2*((s:ℝ)/t)*(wilson ν A (spatial t)).pressure t := by
  rw [identify ν A F p (by omega) loc]
  apply far_pin ν A (spatial t) p h
  · exact (cont ν A F p).ofReal.measurable
  intro x z
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact bounded ν A F p (by omega) hb x z

end YMMassGap.StressMark
