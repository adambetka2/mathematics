module

public import gromov.rate

@[expose] public section

/-! Repeated partial derivatives of a weighted pullback. This avoids
requiring an a priori theory of the jet bundle on a manifold. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Gromov.Jets.RealChart

namespace Gromov.Targets

variable {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def traceAlong (g : R n → R n) (a : R n → F →L[ℝ] ℝ) :
    (l : List (Fin n)) → Reader n l.length F
  | [] => fun x => (a x).comp (probe 0 [])
  | i::l => advance g (traceAlong g a l) i

def readAlong (g : R n → R n) (a : R n → F →L[ℝ] ℝ) (k : ℕ)
    (l : List (Fin n)) : Reader n k F :=
  if h : l.length ≤ k then fun x => (traceAlong g a l x).comp (truncateTower h)
  else 0

variable {g : R n → R n} {a : R n → F →L[ℝ] ℝ} {x : R n}

lemma trace_smooth (hg : ContDiffAt ℝ ∞ g x) (ha : ContDiffAt ℝ ∞ a x)
    (l : List (Fin n)) : ContDiffAt ℝ ∞ (traceAlong g a l) x := by
  induction l with
  | nil => exact ha.clm_comp (contDiffAt_const (c := probe (F := F) (n := n) 0 []))
  | cons i l ih => exact advance_smooth hg ih i

theorem read_smooth (hg : ContDiffAt ℝ ∞ g x) (ha : ContDiffAt ℝ ∞ a x)
    (k : ℕ) (l : List (Fin n)) : ContDiffAt ℝ ∞ (readAlong g a k l) x := by
  unfold readAlong
  split
  · rename_i h
    exact (trace_smooth hg ha l).clm_comp (contDiffAt_const (c := truncateTower
      (n := n) (F := F) h))
  · exact contDiffAt_const

lemma advance_zero {a : Reader n k F} (g : R n → R n) (ha : a =ᶠ[𝓝 x] 0) (i : Fin n) :
    advance g a i x = 0 := by
  unfold advance
  rw [ha.eq_of_nhds,ha.fderiv_eq]
  simp

lemma trace_zero (g : R n → R n) (ha : a =ᶠ[𝓝 x] 0) (l : List (Fin n)) :
    traceAlong g a l =ᶠ[𝓝 x] 0 := by
  induction l with
  | nil =>
    filter_upwards [ha] with y hy
    simp [traceAlong,hy]
  | cons i l ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    exact advance_zero g hy i

theorem read_zero (g : R n → R n) (ha : a =ᶠ[𝓝 x] 0) (k : ℕ) (l : List (Fin n)) :
    readAlong g a k l x = 0 := by
  unfold readAlong
  split
  · simp [(trace_zero g ha l).eq_of_nhds]
  · rfl

variable {O : Set (R n)} {p : O} {f : R n → F} {v : O → ℝ}

lemma trace_eval (hO : IsOpen O) (hg : OnPatch O g) (ha : OnPatch O a)
    (hf : ∀ y : O, ContDiffAt ℝ ∞ f (g y.val)) (hv : ∀ y : O, v y = a y.val (f (g y.val)))
    (l : List (Fin n)) (y : O) :
    traceAlong g a l y.val (jet l.length f (g y.val)) = iterD p l v y := by
  induction l generalizing y with
  | nil =>
    rw [iterD,hv,traceAlong,ContinuousLinearMap.comp_apply,probe,dite_eq_left (show ([] : List (Fin n)).length ≤ 0 from le_rfl)]
    exact congrArg (a y.val) (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := f) (x := g y.val) (axes []))
  | cons i l ih =>
    have he : (fun w => iterD p l v (retract p w)) =ᶠ[𝓝 y.val]
        (fun w => traceAlong g a l w (jet l.length f (g w))) := by
      filter_upwards [hO.eventually_mem y.property] with w hw
      rw [show retract p w = ⟨w,hw⟩ by simp [retract,hw]]
      exact (ih ⟨w,hw⟩).symm
    rw [iterD,partialD,he.fderiv_eq]
    exact advance_eval (hg y) (trace_smooth (hg y) (ha y) l) (hf y) i

theorem read_eval (hO : IsOpen O) (hg : OnPatch O g) (ha : OnPatch O a)
    (hf : ∀ y : O, ContDiffAt ℝ ∞ f (g y.val)) (hv : ∀ y : O, v y = a y.val (f (g y.val)))
    {l : List (Fin n)} (hl : l.length ≤ k) (y : O) :
    readAlong g a k l y.val (jet k f (g y.val)) = iterD p l v y := by
  rw [readAlong,dite_eq_left hl,ContinuousLinearMap.comp_apply,truncate_jet]
  exact trace_eval hO hg ha hf hv l y

end Gromov.Targets
end
