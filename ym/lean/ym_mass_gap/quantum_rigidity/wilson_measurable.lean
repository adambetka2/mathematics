module

public import ym_mass_gap.quantum_rigidity.wilson_order

/-!
# Measurable pin weights in the finite Wilson law

For detector-coupling.md, replace both spatial endpoints by fresh
independent Haar draws. This preserves the full prior. Conditioning is
then a Fubini identity, including for discontinuous acceptance regions.
The marks on the two open halves remain continuous.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift YMMassGap.Shift.Cycle YMMassGap.WilsonPins
open YMMassGap.WilsonDetector
namespace YMMassGap.WilsonMeasurable

section Resample
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) (η : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {L : ℕ} [NeZero L]

theorem replace_one (i : ZMod L) :
    MeasurePreserving (fun p : X × Tape L X Y => write i p.1 p.2)
      (μ.prod (prior μ η L)) (prior μ η L) := by
  have a := (spatial_pres μ η i).prod (MeasurePreserving.id (prior μ η L))
  have b : Measurable (fun p : X × Tape L X Y => write i p.1 p.2) :=
    (write_cont i continuous_fst continuous_snd).measurable
  refine ⟨b,?_⟩
  rw [← a.map_eq,Measure.map_map b a.measurable]
  exact (fresh μ η i).map_eq

theorem replace_both (m : ℕ) :
    MeasurePreserving (fun p : (X × X) × Tape L X Y => pin m p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod (prior μ η L)) (prior μ η L) :=
  (replace_one μ η (0 : ZMod L)).comp
    (((MeasurePreserving.id μ).prod (replace_one μ η (m : ZMod L))).comp
      (measurePreserving_prodAssoc μ μ (prior μ η L)))

end Resample

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

abbrev base (t : ℕ) := (slices ν t).prod (slices ν t)

theorem conditional {F H : Observable G t} (f : Local t F) (h : Local t H) (p : Pins G t) :
    (∫ U, let V := pin t p.1 p.2 U
          weight A t (2*t) V * (F V * H (back 0 V)) ∂law ν t) =
      marked ν A t F p * marked ν A t H p := by
  let : (links ν (Grid t)).IsInvInvariant :=
    ⟨(measurePreserving_pi _ _ (fun _ : Grid t => Measure.measurePreserving_inv ν)).map_eq⟩
  have ht := NeZero.pos t
  have e := split_integral (slices ν t) (links ν (Grid t)) (F:=weight A t t * F)
    (G:=reverse t (weight A t t * H)) ((weight_local A _ _).mul f)
    ((weight_local A _ _).mul h).back ht ht (two_mul t).symm.le
    (x:=p.1) (y:=p.1) (fun _ => rfl) p.2
  rw [reverse_sheet _ _ ht (by omega)] at e
  have z (U : Loop G t) : pin (t+t) p.1 p.1 (write t p.2 U) = pin t p.1 p.2 U := by
    funext j
    by_cases hj : j=0 <;> simp [pin,write,← two_mul t,hj]
  refine Eq.trans ?_ e
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [z]
  simp only [join,reverse,ContinuousMap.coe_mk,mul_apply,back_advance,← Nat.cast_add,
    ← two_mul t,ZMod.natCast_self,half_weight]
  ring

def pair (W : Pins G t → ℝ) (F H : Observable G t) :=
  mean ν A (fun U => W (pins U) * F U * H (back 0 U))

theorem disintegrate {W : Pins G t → ℝ} (hw : Measurable W)
    (cap : ∀ p, W p ∈ Set.Icc (0:ℝ) 1) {F H : Observable G t}
    (f : Local t F) (h : Local t H) :
    pair ν A W F H =
      pinAverage ν A (fun p => W p * predict ν A F p * predict ν A H p) := by
  let μ := law ν t
  let g := fun U => weight A t (2*t) U * (F U * H (back 0 U))
  let k := fun U => W (pins U) * g U
  have cg : Continuous g := (weight A t (2*t)).continuous.mul
    (F.continuous.mul (H.continuous.comp (back_cont _)))
  have cp : Continuous (pins (G:=G) (t:=t)) :=
    (continuous_apply _).fst.prodMk (continuous_apply _).fst
  have ik : Integrable k μ := (ci cg).bdd_mul (hw.comp cp.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => by
      change ‖W (pins U)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (cap _).1]
      exact (cap _).2)
  have mp := replace_both (L:=2*t) (slices ν t) (links ν (Grid t)) t
  have e : (∫ U, k U ∂μ) =
      ∫ p, W p * (marked ν A t F p * marked ν A t H p) ∂base ν t := by
    have j : Integrable (fun z : Pins G t × Loop G t => k (pin t z.1.1 z.1.2 z.2))
        ((base ν t).prod μ) := mp.integrable_comp_of_integrable ik
    have eq : μ = Measure.map (fun z : Pins G t × Loop G t =>
        pin t z.1.1 z.1.2 z.2) ((base ν t).prod μ) := mp.map_eq.symm
    conv_lhs => rw [eq,integral_map mp.measurable.aemeasurable
      (show Measurable k from (hw.comp cp.measurable).mul cg.measurable).aestronglyMeasurable]
    rw [integral_prod _ j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have ht := NeZero.pos t
    have z (U : Loop G t) : pins (pin t p.1 p.2 U) = p := by
      rw [pins,pin_zero,pin_end ht (by omega) (by omega)]
    simp only [k,z,integral_const_mul]
    exact congrArg (W p * ·) (conditional ν A f h p)
  have b (U : Loop G t) : weight A t (2*t) U * (W (pins U) * F U * H (back 0 U)) = k U :=
    by unfold k g; ring
  unfold pair mean pinAverage
  simp_rw [b]
  rw [e,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [density,predict]
  have hp := K_pos ν A p
  have hz := normalizer ν A t
  field_simp

end YMMassGap.WilsonMeasurable
