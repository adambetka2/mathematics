module

public import Gromov.EqualMetrics.SmallProjections

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine

open Module

variable {d : ℕ}

abbrev LinearChoice (d : ℕ) := (ℝ × R d) →L[ℝ] ℝ

def midpoint (d : ℕ) : LinearChoice d := (1/2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (R d)

abbrev Choice (d : ℕ) := ↥(Metric.ball (midpoint d) (1/2))

abbrev Options (T J : Type) (d : ℕ) := Shift T × (J → Choice d)

lemma choice_bound (a : Choice d) {x : R d} (hx : ‖x‖ ≤ 1) : a.val (1,x) ∈ Icc (0:ℝ) 1 := by
  have ha : dist a.val (midpoint d) < 1 / 2 := a.property
  rw [dist_eq_norm] at ha
  have h := (a.val - midpoint d).le_opNorm (1,x)
  rw [Prod.norm_def,norm_one,max_eq_left hx,mul_one,Real.norm_eq_abs] at h
  change |a.val (1,x) - midpoint d (1,x)| ≤ _ at h
  have he : midpoint d (1,x) = 1/2 := by simp [midpoint]
  rw [he] at h
  obtain ⟨hl,hu⟩ := abs_lt.mp (h.trans_lt ha)
  exact ⟨by linarith,by linarith⟩

def restrict (S : Finset J) (p : Options T J d) : Params T S d :=
  (p.1,fun i => (p.2 i).val)

omit [Fintype T] in
lemma restrict_continuous (S : Finset J) :
    Continuous (restrict (T := T) (d := d) S) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    continuous_subtypeVal.comp ((continuous_apply i.val).comp continuous_snd))

omit [Fintype T] in
lemma restrict_open (S : Finset J) : IsOpenMap (restrict (T := T) (d := d) S) := by
  classical
  have hg : IsOpenMap (fun p : J → Choice d => fun i : S => p i) :=
    isOpenMap_fst.comp (Homeomorph.piEquivPiSubtypeProd (· ∈ S) (fun _ => Choice d)).isOpenMap
  have hv : IsOpenMap (fun f : S → Choice d => fun i => (f i).val) :=
    IsOpenMap.piMap (f := fun _ : S => fun a : Choice d => a.val)
      (fun _ => Metric.isOpen_ball.isOpenMap_subtypeVal) (by simp [cofinite_eq_bot])
  exact IsOpenMap.id.prodMap (hv.comp hg)

lemma choices_baire [Countable J] : BaireSpace (Options T J d) := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Choice d) :=
    Metric.isOpen_ball.isCompletelyMetrizableSpace
  infer_instance

lemma generic_choice [Countable J] {L : Options T J d → Prop} (hl : ∀ᶠ p in residual _, L p) :
    ∃ p, ‖p.1‖ < 1 ∧ L p := by
  have := choices_baire (J := J) (T := T) (d := d)
  let a : Choice d := ⟨midpoint d,Metric.mem_ball_self (by norm_num)⟩
  have hd : Dense {p | L p} := dense_of_mem_residual hl
  exact hd.inter_open_nonempty _ (isOpen_lt continuous_fst.norm continuous_const)
    ⟨(0,fun _ => a),by simp⟩

end Fine

end Gromov.EqualMetrics.Folding
end
