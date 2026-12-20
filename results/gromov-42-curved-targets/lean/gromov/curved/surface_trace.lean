module

public import gromov.curved.surface_specialize

@[expose] public section

/-! Evaluation along actual maps commutes with the total derivatives. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

open Gromov.Jets.RealChart

variable {O : Set (R 2)} {o : O} {p : Pair} {X : Fields o 4} {hO : IsOpen O} {k : ℕ}

def stream (hO : IsOpen O) (X : Fields o 4) (x : O) : Seq :=
  fun t => sample hO o x t X

lemma stream_smooth (hO : IsOpen O) (X : Fields o 4) (a : ι → Key) (x : O) :
    ContDiffAt ℝ ∞ (fun y => draw a (stream hO X (retract o y))) x.val :=
  contDiffAt_pi.mpr fun i => sample_smooth hO (a i) X x

omit [Fintype ι] in
lemma stream_d (hO : IsOpen O) (X : Fields o 4) (a : ι → Key) (x : O) (i : Fin 2) :
    fderiv ℝ (fun y => draw a (stream hO X (retract o y))) x.val (basisVector i) =
      draw a ((Axis.rise i).rate (stream hO X x)) := by
  unfold draw stream
  rw [fderiv_pi (φ := fun t y => sample hO o (retract o y) (a t) X)
    (fun t => (sample_smooth hO (a t) X).diff x)]
  funext t
  change partialD o i (fun y => sample hO o y (a t) X) x =
    sample hO o x (shift i (a t)) X
  simp only [sample_apply]
  exact (lift_regular (X (a t).1).property hO).deriv i _ x

def Inside (Ω : Region) (hO : IsOpen O) (X : Fields o 4) :=
  ∀ x : O, stream hO X x ∈ Ω.dom

def trace (h : Inside Ω hO X) (K : Param) (f : Obs Ω) (x : O) := point K (h x) f

lemma trace_smooth (h : Inside Ω hO X) (K : Param) (f : Obs Ω) :
    RealChart.Smooth o (trace h K f) := by
  obtain ⟨ι,hi,a,g,r⟩ := has_reader f
  intro x
  have he : (fun y => trace h K f (retract o y)) =
      g K ∘ fun y => draw a (stream hO X (retract o y)) :=
    funext fun y => (r K _ (h (retract o y))).1
  rw [he]
  refine ContDiffAt.comp _ ?_ (stream_smooth hO X a x)
  rw [retract_val]
  exact (r K _ (h x)).2

lemma trace_diff (h : Inside Ω hO X) (K : Param) (f : Obs Ω) (i : Fin 2) :
    partialD o i (trace h K f) = trace h K (diff Ω (.rise i) f) := by
  obtain ⟨ι,hi,a,g,r⟩ := has_reader f
  funext x
  let F := fun y => draw a (stream hO X (retract o y))
  have he : (fun y => trace h K f (retract o y)) = g K ∘ F :=
    funext fun y => (r K _ (h (retract o y))).1
  have e : F x.val = draw a (stream hO X x) := by simp only [F,retract_val]
  have hg : ContDiffAt ℝ ∞ (g K) (F x.val) := e.symm ▸ (r K _ (h x)).2
  rw [partialD,he,fderiv_comp _ (hg.differentiableAt (by simp))
    ((stream_smooth hO X a x).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,e]
  change fderiv ℝ _ _ (fderiv ℝ F _ (basisVector i)) = slope f K _ _
  rw [slope_eq r K (h x),show fderiv ℝ F _ (basisVector i) = _ from stream_d hO X a x i]

lemma trace_jet (h : Inside Ω hO X) (K : Param) (f : Obs Ω) (α : MI 2) (x : O) :
    trace h K (towerD α f) x = RealChart.lift o (trace h K f) x α := by
  have hw : order (word_exists α).choose = α := funext (word_exists α).choose_spec
  rw [← hw]
  generalize (word_exists α).choose = l
  induction l generalizing x with
  | nil =>
    rw [show order ([] : List (Fin 2)) = 0 by funext i; simp [order],
      lift_zero (trace_smooth h K f) hO]
    rfl
  | cons i l ih =>
    rw [order_cons,towerD_add,← trace_diff,← (lift_regular (trace_smooth h K f) hO).deriv]
    rw [show trace h K (towerD (order l) f) =
      fun y => RealChart.lift o (trace h K f) y (order l) from funext ih]
    rfl

def coefficients (h : Inside (region p) hO X) (K : Param) : Fields o 12 :=
  fun r => ⟨trace h K (profile p r),trace_smooth _ _ _⟩

lemma trace_poly (h : Inside (region p) hO X) (K : Param) (b : Pol) (x : O) :
    point K (h x) (η p b) = RealChart.raw (coefficients h K) x b := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    simp only [η,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      RealChart.raw,evaluate]
    rfl
  | add b c hb hc => simp only [map_add,hb,hc]
  | mul_X b t hb =>
    rw [map_mul,map_mul,hb,map_mul]
    congr 1
    simp only [η,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X,RealChart.raw,evaluate]
    exact trace_jet h K (profile p t.1) t.2 x

end Gromov.Curved.Surface.ChartRing
end
