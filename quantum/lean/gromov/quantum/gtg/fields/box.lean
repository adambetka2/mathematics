module

public import gromov.quantum.gtg.evolution.balance
public import gromov.physics.yang_mills.defs
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology ContDiff
open Set Real MeasureTheory Filter
open Gromov.Physics
namespace Gromov.Quantum.GTG.Fields.Box

open Evolution

variable {m : ℕ}

/-- A space-time point. Coordinate zero is time. -/
def event (t : ℝ) (y : Vec m) : Vec (m+1) := Fin.cons t y

def total (e : Vec (m+1) → ℝ) (t : ℝ) : ℝ := ∫ y in Icc (0 : Vec m) 1, e (event t y)

/-- Invariance under unit translations in every spatial direction. -/
def Periodic {X : Type*} (f : Vec (m+1) → X) : Prop := ∀ (j : Fin m) x, f (x + eVec j.succ) = f x

def embed (m : ℕ) : Vec m →L[ℝ] Vec (m+1) :=
  ContinuousLinearMap.pi fun i => Fin.cases (0 : Vec m →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j) i

theorem embed_single (j : Fin m) : embed m (Pi.single j 1) = eVec j.succ := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [embed, eVec]
  · simp [embed, eVec, Pi.single_apply]

theorem event_space (t : ℝ) (y : Vec m) : HasFDerivAt (event t) (embed m) y := by
  rw [hasFDerivAt_pi']
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact hasFDerivAt_const t y
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt

theorem event_time (t : ℝ) (y : Vec m) : HasDerivAt (fun s => event s y) (eVec 0) t := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [event, eVec] using hasDerivAt_id' t
  · simpa [event, eVec] using hasDerivAt_const t (y k)

theorem event_cont : Continuous (fun p : ℝ × Vec m => event p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_fst
  · exact (continuous_apply k).comp continuous_snd

theorem cell_compact : IsCompact (Icc (0 : Vec m) 1) := isCompact_Icc

/-- The flux through opposite faces cancels. -/
theorem flux {J : Fin (m+1) → Vec (m+2) → ℝ} (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (per : ∀ j, Periodic (J j)) (t : ℝ) :
    (∫ y in Icc (0 : Vec (m+1)) 1, ∑ j, pderiv j.succ (J j) (event t y)) = 0 := by
  have hd (j : Fin (m+1)) (y : Vec (m+1)) : HasFDerivAt (fun z => J j (event t z))
      ((fderiv ℝ (J j) (event t y)).comp (embed (m+1))) y :=
    (((hJ j).differentiable one_ne_zero) _).hasFDerivAt.comp y (event_space t y)
  have ev : Continuous (event (m := m+1) t) := event_cont.comp (continuous_const.prodMk continuous_id)
  have eq (j : Fin (m+1)) (y : Vec (m+1)) : pderiv j.succ (J j) (event t y) =
      ((fderiv ℝ (J j) (event t y)).comp (embed (m+1))) (Pi.single j 1) := by
    rw [ContinuousLinearMap.comp_apply, embed_single]
    rfl
  have cont : Continuous fun y => ∑ j, pderiv j.succ (J j) (event t y) :=
    continuous_finsetSum _ fun j _ =>
      (((hJ j).continuous_fderiv one_ne_zero).comp ev).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable' (0 : Vec (m+1)) 1
    (fun i => zero_le_one) (fun j y => J j (event t y))
    (fun j y => (fderiv ℝ (J j) (event t y)).comp (embed (m+1))) ∅ countable_empty
    (fun j => ((hJ j).continuous.comp ev).continuousOn) (fun y _ j => hd j y)
    (by
      simp only [← eq]
      exact cont.continuousOn.integrableOn_compact cell_compact)
  simp only [← eq] at h
  rw [h]
  refine Finset.sum_eq_zero fun j _ => sub_eq_zero.mpr ?_
  congr 1
  funext z
  have e : event t (j.insertNth ((1 : Vec (m+1)) j) z) =
      event t (j.insertNth ((0 : Vec (m+1)) j) z) + eVec j.succ := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [event, eVec]
    · refine Fin.succAboveCases j ?_ (fun l => ?_) k
      · simp [event, eVec]
      · simp [event, eVec, Fin.succAbove_ne]
  change J j (event t (j.insertNth ((1 : Vec (m+1)) j) z)) = _
  rw [e, per j j]

/-- A local balance law with periodic flux integrates to a global energy balance
in any number of space dimensions. -/
theorem balance {e D : Vec (m+2) → ℝ} {J : Fin (m+1) → Vec (m+2) → ℝ} {g t : ℝ}
    (he : ContDiff ℝ 1 e) (hD : Continuous D) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (per : ∀ j, Periodic (J j))
    (law : ∀ y, pderiv 0 e (event t y) =
      ∑ j, pderiv j.succ (J j) (event t y) + (g*e (event t y) - D (event t y))) :
    Flow (total e) (total D) g t := by
  have ev (s : ℝ) : Continuous (event (m := m+1) s) :=
    event_cont.comp (continuous_const.prodMk continuous_id)
  have cd : Continuous (pderiv 0 e) :=
    (he.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M,hM⟩ := ((isCompact_Icc : IsCompact (Icc (t-1) (t+1))).prod
    (cell_compact (m := m+1))).exists_bound_of_continuousOn (cd.comp event_cont).continuousOn
  have on {f : Vec (m+1) → ℝ} (hf : Continuous f) : IntegrableOn f (Icc 0 1) :=
    hf.continuousOn.integrableOn_compact cell_compact
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := (volume : Measure (Vec (m+1))).restrict (Icc 0 1))
    (F := fun s y => e (event s y)) (F' := fun s y => pderiv 0 e (event s y))
    (bound := fun _ => M) (x₀ := t) (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (Eventually.of_forall fun s => (he.continuous.comp (ev s)).aestronglyMeasurable)
    (on (he.continuous.comp (ev t))) (cd.comp (ev t)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun y hy s hs => hM (s,y) ⟨hs,hy⟩))
    (on continuous_const)
    (Eventually.of_forall fun y s _ =>
      ((he.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (event_time s y))
  have cJ : Continuous fun y => ∑ j, pderiv j.succ (J j) (event (m := m+1) t y) :=
    continuous_finsetSum _ fun j _ =>
      (((hJ j).continuous_fderiv one_ne_zero).comp (ev t)).clm_apply continuous_const
  have ie : IntegrableOn (fun y => g*e (event t y)) (Icc 0 1) :=
    on (continuous_const.mul (he.continuous.comp (ev t)))
  have iD : IntegrableOn (fun y => D (event t y)) (Icc 0 1) := on (hD.comp (ev t))
  refine hd.2.congr_deriv ?_
  simp_rw [law]
  refine (integral_add (on cJ) (ie.sub iD)).trans ?_
  rw [flux hJ per t, zero_add]
  refine (integral_sub ie iD).trans ?_
  rw [integral_const_mul]
  rfl

end Gromov.Quantum.GTG.Fields.Box
