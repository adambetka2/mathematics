module

public import Gromov.Physics.Sensors.Pencil
public import Gromov.Physics.Transition.Param

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

abbrev Full := DiffOp3 3 Entry (Fin 10)

def diff (t : ℝ) (x : Vec 3) : CMat := A t 0 - A t x
def near (t : ℝ) : Full := (raw t).add (DiffOp3.leftMul (diff t) (recover t))

def obs (fast : Bool) (t : ℝ) : Full :=
  if fast then DiffOp3.leftMul (fun _ => D3 t) (near t)
  else DiffOp3.leftMul (fun _ => D4 t) (recover t)

def factor (fast : Bool) (t : ℝ) (i : Fin 10) : ℝ :=
  if fast then weights t i else 1

theorem obs_apply (fast : Bool) (t : ℝ) (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3)
    (hn : ContDiff ℝ ∞ N) (hy : ContDiff ℝ ∞ Y)
    {x : Vec 3} (hx : x ∈ vacPatch3) (ha : AugNoKIDJet vacMetric3 (vacK3 t) vacRows x) :
    (obs fast t).apply (adjField (vacK3 t) N Y) x =
      fun i => factor fast t i * coordinates t (kidState3 vacMetric3 N Y x) i := by
  have hg (z : Vec 3) (_ : z ∈ vacPatch3) := vacMetric3_isMetric.atPt z
  have hk (z : Vec 3) (hz : z ∈ vacPatch3) :=
    And.intro (vacK3_contDiffAt_patch t hz) (vacK3_symm t z)
  have he : (raw t).apply (adjField (vacK3 t) N Y) x = A t x *ᵥ kidState3 vacMetric3 N Y x :=
    augMinorOp_apply vacPatch3_isOpen sensors hg hk hx (Reg.of_global hn) (Reg.of_global hy)
  have hf : (recover t).apply (adjField (vacK3 t) N Y) x = kidState3 vacMetric3 N Y x :=
    augStateRecoverOp_apply vacPatch3_isOpen vacRows hg hk hx ha (Reg.of_global hn) (Reg.of_global hy)
  cases fast
  · simp only [obs, Bool.false_eq_true, ↓reduceIte, DiffOp3.apply_leftMul,hf,D4_exact,factor,one_mul]
  · simp only [obs,↓reduceIte,DiffOp3.apply_leftMul, near,DiffOp3.apply_add,he,hf,diff,
      Matrix.sub_mulVec,add_sub_cancel,D3_exact,factor]

private lemma column_mul (M B : CMat) (F : Matrix (Fin 10) Entry ℝ)
    (p : Fin 3 × Fin 3) (h : ∀ i, F i (.inl p) = 0) (a : Fin 10) :
    (M * F) a (.inl p) = 0 ∧ (M * (B * F)) a (.inl p) = 0 := by
  simp [Matrix.mul_apply,h]

lemma obs_top (fast : Bool) (t : ℝ) (i j k : Fin 3) (y : Vec 3) (a : Fin 10) (p : Fin 3 × Fin 3) :
    (obs fast t).c3 i j k y a (Sum.inl p) = 0 := by
  cases fast
  · exact (column_mul (D4 t) 0 _ p (fun c => recover_metric t i j k y c p) a).1
  · change (D3 t * ((raw t).c3 i j k y + diff t y * (recover t).c3 i j k y)) a (.inl p) = _
    rw [raw_top,zero_add]
    exact (column_mul _ _ _ p (fun c => recover_metric t i j k y c p) a).2

lemma obs_top_zero (t : ℝ) (i j k : Fin 3) : (obs true t).c3 i j k 0 = 0 := by
  change D3 t * ((raw t).c3 i j k 0 + diff t 0 * (recover t).c3 i j k 0) = _
  rw [raw_top,diff,sub_self, Matrix.zero_mul,zero_add,Matrix.mul_zero]

lemma obs_second (t : ℝ) (i j : Fin 3) (a : Fin 10) (p : Fin 3 × Fin 3) :
    (obs true t).c2 i j 0 a (Sum.inl p) = 0 := by
  change (D3 t * ((raw t).c2 i j 0 + diff t 0 * (recover t).c2 i j 0)) a (.inl p) = _
  rw [diff,sub_self,Matrix.zero_mul,add_zero]
  exact (column_mul _ 0 _ p (fun c => raw_metric t i j 0 c p) a).1

def res (fast : Bool) (p : P) := weighted (obs fast p.1) p.2

theorem res_zero (t : ℝ) : res true (t,0) = DiffOp3.zero :=
  weighted_zero _ (obs_top_zero t) (obs_second t)

theorem obs_joint {w : Q} {δ : ℝ} (hd : Healthy δ) (hw : w ∈ region δ)
    (fast : Bool) : Joint (obs fast) w := by
  have hd3 : Varies (fun t _ => D3 t) w := fun a c =>
    (D3_smooth a c).contDiffAt.comp (f := fun z : Q => z.1.1) w (by fun_prop)
  have hd4 : Varies (fun t _ => D4 t) w := fun a c =>
    (D4_smooth a c).contDiffAt.comp (f := fun z : Q => z.1.1) w (by fun_prop)
  have h : Varies diff w := by
    let f (z : Q) : Q := ((z.1.1,0),z.2)
    have he (z : Q) : point (f z) = 0 := by simp [point,f]
    have h : point (f w) ∈ vacPatch3 := by simp [he,vacPatch3]
    have hu : Varies A w := varies_minor (hd.chart hw) sensors
    have hv : Varies A (f w) := varies_minor h sensors
    intro i j
    have hc := (hv i j).comp (f := f) w (by unfold f; fun_prop)
    simp only [Function.comp_def,he] at hc
    exact hc.sub (hu i j)
  cases fast
  · exact (joint_recover hd hw).left _ hd4
  · exact ((joint_sources (w := w) (hd.chart hw) sensors).add
      ((joint_recover hd hw).left _ h)).left _ hd3

theorem smooth_res {w : Q} {δ : ℝ} (hd : Healthy δ) (hw : w ∈ region δ)
    (fast : Bool) : SmoothAt (res fast) w := by
  have hh := obs_joint hd hw fast
  have hr (m : ℕ) : ContDiffAt ℝ ∞ (fun z : Q => z.1.2^m) w := by fun_prop
  exact ⟨fun a e => (hr (4-degree e)).mul (hh.c0 a e),
    fun i a e => (hr (3-degree e)).mul (hh.c1 i a e),
    fun i j a e => (hr (2-degree e)).mul (hh.c2 i j a e),
    fun i j k a e => hh.c3 i j k a e⟩

end Gromov.Physics.Sensors
