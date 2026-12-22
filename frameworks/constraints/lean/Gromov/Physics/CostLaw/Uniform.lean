module

public import Gromov.Physics.Defect.Tests
public import Gromov.Physics.Projected.Consequences

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

def Q (t r : ℝ) : Y →L[ℝ] State := normalized r (weights t) (system t r)

theorem read_Q (t r : ℝ) (f : Y) (k : Fin 10) :
    Q t r f k = pairing (Frames.frame k) t r f / (r^3*(|weights t k|+r)) :=
  Transfer.read _ _ _ _ _

theorem right_inverse : ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ R : Y →L[ℝ] X, Solves (L t r) (Q t r) R C := by
  obtain ⟨ε,C,he,hc,hh⟩ := Defect.tests
  obtain ⟨η,hη,_,_,h⟩ := hh.solvers hc he
  refine ⟨C,min (1/2) (η^2),hc,by positivity,min_le_left _ _,fun t r ht hr hr' => ?_⟩
  have hs : Real.sqrt r ≤ η := Real.sqrt_le_iff.mpr ⟨hη.le, hr'.trans (min_le_right _ _)⟩
  simpa only [measureAt,Q,Real.sq_sqrt hr.le] using h _ (Real.sqrt_pos.mpr hr) hs t ht

def Order (f : Y) (d : ℕ) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x : X, L t r x = f ∧ (Real.sqrt r)^d * ‖x‖ ≤ D

theorem order_iff (f : Y) (d : ℕ) : Order f d ↔ Cost L f d := by
  constructor
  · rintro ⟨D,δ,hd,hδ,h⟩
    refine ⟨D,hd,Real.sqrt δ,Real.sqrt_pos.mpr hδ,fun s hs hs' t ht => ?_⟩
    simpa only [Real.sqrt_sq hs.le] using h t (s^2) ht (pow_pos hs 2)
      ((Real.le_sqrt hs.le hδ.le).mp hs')
  · rintro ⟨D,hd,η,hη,h⟩
    refine ⟨D,η^2,hd,pow_pos hη 2,fun t r ht hr hr' => ?_⟩
    simpa only [Real.sq_sqrt hr.le] using h _ (Real.sqrt_pos.mpr hr)
      (Real.sqrt_le_iff.mpr ⟨hη.le,hr'⟩) t ht

theorem measured (f : Y) (d : ℕ) (hd : d ≤ 8) :
    Order f d ↔ MomentTable.Bounded addr (raw (Moments.table f)) d := by
  obtain ⟨ε,C,he,hc,hh⟩ := Defect.tests
  exact (order_iff f d).trans (hh.cost_iff hc he (matches_all ε) f d hd)

theorem criterion (f : Y) (d : Fin 9) :
    Order f d.val ↔ Observable.ZeroThrough (Moments.table f) (Profile.ranks d) :=
  (measured f d.val (by omega)).trans (Observable.prefix_iff d _)

theorem ranks (d : Fin 9) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ Order f d.val) ∧
      Module.finrank ℝ (Y ⧸ S) = (![26,24,16,15,10,8,2,2,0] : Fin 9 → ℕ) d := by
  obtain ⟨ε,C,he,hc,hh⟩ := Defect.tests
  obtain ⟨S,hS,hq⟩ := hh.ranks hc he (matches_all ε) Moments.table_onto d
  exact ⟨S,fun f => (hS f).trans (order_iff f d.val).symm,hq⟩

theorem two_momenta (f : Y) :
    Order f 6 ↔ Moments.table f 2 0 = 0 ∧ Moments.table f 3 0 = 0 :=
  (measured f 6 (by decide)).trans (Observable.two_momenta _)

theorem no_seventh (f : Y) : Order f 7 ↔ Order f 6 :=
  (criterion f 7).trans (criterion f 6).symm

theorem eight (f : Y) : Order f 5 ↔ Observable.Eight (Moments.table f) :=
  (measured f 5 (by decide)).trans (Observable.half_power _)

theorem ten (f : Y) : Order f 4 ↔ Observable.Flat (Moments.table f) :=
  (measured f 4 (by decide)).trans (Observable.ten_moments _)

end Gromov.Physics.CostLaw
