module

public import ym_mass_gap.quantum_rigidity.stress_mark


/-!
Test the two predictions of (5) against continuous functions of the
observed slices under the original periodic Wilson measure.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.StressProjection
open StressMark
open Torus Shift Shift.Cycle Shift.Sheet RigidityStep StressTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)
  {t s : ℕ} [NeZero t] (F : Observable G t)

def read (s : ℕ) (H : Sheet (Surface G t)) : Observable G t :=
  ⟨fun u => H ((u 0).1,(u s).1),
    H.continuous.comp ((continuous_apply _).fst.prodMk (continuous_apply _).fst)⟩

theorem test (p : 0 < s) (q : s < 2*t) (loc : Local s F) (H : Sheet (Surface G t)) :
    mean ν A (fun u => F u * read s H u) =
      (∫ x, ∫ z, marked ν A s F (x,z) * H (x,z) *
        emptySheet ν A t (2*t-s) (x,z) ∂slices ν t ∂slices ν t) / total ν A t := by
  let D := F * read s H
  have r : Local s (read s H) := by
    intro u v a b
    have e := a 0 p
    simp only [Nat.cast_zero] at e
    simp only [read, ContinuousMap.coe_mk, e, b]
  have n : 0 < 2*t-s := by omega
  have e := circle (slices ν t) (links ν (Grid t))
    (F := Cycle.weight A t s * D) ((weight_local A _ _).mul (loc.mul r))
    (G := Cycle.weight A t (2*t-s) * 1) ((weight_local A _ _).mul (one_local t _))
    p n (Nat.add_sub_of_le q.le)
  change _ = scalar _ (marked ν A s D) (flip (marked ν A (2*t-s) (1 : Observable G t))) at e
  have sym : flip (emptySheet ν A t (2*t-s)) = emptySheet ν A t (2*t-s) :=
    (stack ν A t 0).sym _ n
  rw [marked_one ν A n (by omega), sym, scalar_eq] at e
  have val (x z : Surface G t) : marked ν A s D (x,z) = marked ν A s F (x,z) * H (x,z) := by
    change (∫ u, Cycle.weight A t s (pin s x z u) * (F (pin s x z u) *
      H (((pin s x z u) 0).1, ((pin s x z u) s).1)) ∂law ν t) =
        (∫ u, Cycle.weight A t s (pin s x z u) * F (pin s x z u) ∂law ν t) * H (x,z)
    simp_rw [pin_zero, pin_end p q.le (x := x) (y := z) (by omega), ← mul_assoc,
      integral_mul_const]
  simp_rw [val] at e
  unfold mean
  congr 1
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with u
  have a := weight_add A t s (2*t-s) u
  rw [Nat.add_sub_of_le q.le] at a
  simp only [Cycle.join, ContinuousMap.coe_mk, mul_apply,
    one_apply, D, a]
  ring

theorem both (loc : Local t F) (H : Sheet (Surface G t)) :
    mean ν A (fun u => F u * read t H u) =
    mean ν A (fun u => avg ν A F t (u 0).1 (u t).1 * read t H u) := by
  have p := NeZero.pos t
  let J : Sheet (Surface G t) := ⟨_, cont ν A F p⟩
  have e := test ν A (1 : Observable G t) p (by omega) (one_local t t) (J * H)
  simp only [one_apply, one_mul, marked_one ν A (t := t) p (by omega)] at e
  rw [test ν A F p (by omega) loc H]
  refine Eq.trans ?_ e.symm
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  have a := positive ν A p x y
  simp only [mul_apply, J, ContinuousMap.coe_mk, Function.uncurry, avg]
  field_simp

theorem near_cont (p : 0 < s) (q : s < 2*t) : Continuous (near ν A F s) := by
  have c := (glue (slices ν t) (marked ν A s F)
    (flip (emptySheet ν A t (2*t-s)))).continuous
  exact (c.comp (continuous_id.prodMk continuous_id)).div
    ((emptySheet ν A t (2*t)).continuous.comp (continuous_id.prodMk continuous_id))
    (fun x => (positive ν A (by omega : 0 < 2*t) x x).ne')

theorem single (p : 0 < s) (q : s < 2*t) (loc : Local s F) (H : C(Surface G t,ℝ)) :
    mean ν A (fun u => F u * H (u 0).1) =
    mean ν A (fun u => near ν A F s (u 0).1 * H (u 0).1) := by
  let J : Sheet (Surface G t) := ⟨fun v => H v.1, H.continuous.comp continuous_fst⟩
  let K : Sheet (Surface G t) := ⟨fun v => near ν A F s v.1 * H v.1,
    ((near_cont ν A F p q).mul H.continuous).comp continuous_fst⟩
  have e := test ν A (1 : Observable G t) p q (one_local t s) K
  simp only [one_apply, one_mul, marked_one ν A p q] at e
  refine (test ν A F p q loc J).trans (Eq.trans ?_ e.symm)
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have a := positive ν A (by omega : 0 < 2*t) x x
  have b := congrFun ((slab_gluing (ν := ν) A (spatial t)).join s (2*t-s) p (by omega) x) x
  rw [Nat.add_sub_of_le q.le] at b
  have g : (∫ z, emptySheet ν A t s (x,z) * emptySheet ν A t (2*t-s) (x,z) ∂slices ν t) =
      emptySheet ν A t (2*t) (x,x) := by
    refine Eq.trans ?_ b.symm
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _
  simp only [J, K, ContinuousMap.coe_mk, mul_right_comm _ (H x),
    mul_right_comm _ (near ν A F s x * H x), integral_mul_const, g]
  unfold near
  field_simp

theorem path_loss (p : 0 < s) (q : s < 2*t) :
    mean ν A (fun u => (avg ν A F t (u 0).1 (u t).1 - near ν A F s (u 0).1)^2) =
      loss ν A F s := by
  have ht := NeZero.pos t
  let H : Sheet (Surface G t) := ⟨fun v => (avg ν A F t v.1 v.2 - near ν A F s v.1)^2,
    ((cont ν A F ht).sub ((near_cont ν A F p q).comp continuous_fst)).pow 2⟩
  have e := test ν A (1 : Observable G t) ht (by omega) (one_local t t) H
  simp only [one_apply, one_mul, marked_one ν A (t := t) ht (by omega),
    show 2*t-t = t by omega] at e
  refine e.trans ?_
  unfold loss
  congr 1
  · apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    rw [sq_abs, show H (x,y) = (avg ν A F t x y - near ν A F s x)^2 from rfl]
    ring
  · rw [← total_stack ν A t 0]
    exact size_eq (slices ν t) (emptySheet ν A t t)

theorem path_bound (p : 0 < s) (h : 2*s ≤ t) (loc : Local s F)
    {b : ℝ} (hb : ∀ u, |F u| ≤ b) :
    mean ν A (fun u => (avg ν A F t (u 0).1 (u t).1 - near ν A F s (u 0).1)^2) ≤
      4*b^2*((s:ℝ)/t)*(wilson ν A (spatial t)).pressure t := by
  rw [path_loss ν A F p (by omega)]
  exact StressMark.estimate ν A F p h loc hb

end YMMassGap.StressProjection
