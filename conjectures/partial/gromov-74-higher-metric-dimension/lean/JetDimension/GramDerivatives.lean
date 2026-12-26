module

public import JetDimension.GramExpressions

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


namespace Formula

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Jet n (Fin q) ℝ} {y : E} {e : Formula n}

lemma smooth (hf : ∀ a b c, ContDiffAt ℝ ∞ (fun v => mixed (F v) a b c) y)
    (he : good (F y) e) : ContDiffAt ℝ ∞ (fun v => eval (F v) e) y := by
  induction e with
  | num => exact contDiffAt_const
  | gram => exact hf _ _ _
  | sub f g if' ig => exact (if' he.1).sub (ig he.2)
  | mul f g if' ig => exact (if' he.1).mul (ig he.2)
  | inv f ih => exact (ih he.1).inv he.2

lemma nearby (hf : ∀ a b c, ContDiffAt ℝ ∞ (fun v => mixed (F v) a b c) y)
    (he : good (F y) e) : ∀ᶠ v in 𝓝 y, good (F v) e := by
  induction e with
  | num | gram => exact Eventually.of_forall fun _ => trivial
  | sub f g if' ig | mul f g if' ig => exact (if' he.1).and (ig he.2)
  | inv f ih => exact (ih he.1).and ((smooth hf he.1).continuousAt.eventually_ne he.2)

lemma smooth_at {y : Domain n q k m} (he : good (unpack y) e) :
    ContDiffAt ℝ ∞ (fun v => eval (unpack v) e) y :=
  smooth (fun a b c => (smooth_mixed a b c).contDiffAt) he

variable {O : Set (Space n)} {p x : O} {X : Fin q → O → ℝ}

lemma chart_mixed (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (x : O) (a b c : MI n) :
    ContDiffAt ℝ ∞ (fun v => mixed (liftAll p X (retract p v)) a b c) x.val :=
  (mixed_field hO hX a b).good c x

lemma chart_smooth (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (he : good (liftAll p X x) e) :
    ContDiffAt ℝ ∞ (fun v => eval (liftAll p X (retract p v)) e) x.val := by
  apply smooth (F := fun u => liftAll p X (retract p u)) (chart_mixed hO hX x)
  rwa [retract_val]

lemma chart_near (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (he : good (liftAll p X x) e) :
    ∀ᶠ v in 𝓝 x.val, good (liftAll p X (retract p v)) e := by
  apply nearby (F := fun u => liftAll p X (retract p u)) (chart_mixed hO hX x)
  rwa [retract_val]

lemma chart_diff (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (he : good (liftAll p X x) e) :
    DifferentiableAt ℝ (fun v => eval (liftAll p X (retract p v)) e) x.val :=
  (chart_smooth hO hX he).differentiableAt (by simp)

lemma deriv (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (i : Fin n)
    (he : good (liftAll p X x) e) :
    partialD p i (fun u => eval (liftAll p X u) e) x = eval (liftAll p X x) (D i e) := by
  induction e with
  | num r => exact congrFun ((calculus p).d_const i r) x
  | gram a b c => exact (mixed_field hO hX a b).deriv i c x
  | sub f g hf hg =>
    simp only [partialD,D,eval]
    rw [fderiv_fun_sub (chart_diff hO hX he.1) (chart_diff hO hX he.2)]
    exact congrArg₂ (· - ·) (hf he.1) (hg he.2)
  | mul f g hf hg =>
    simp only [partialD,D,eval_plus,eval]
    rw [fderiv_fun_mul (chart_diff hO hX he.1) (chart_diff hO hX he.2)]
    simp only [retract_val]
    rw [← hf he.1,← hg he.2]
    rw [add_comm _ (eval _ f * _),mul_comm _ (eval _ g)]
    rfl
  | inv f ih =>
    let F (u : Space n) := eval (liftAll p X (retract p u)) f
    have hn : F x.val ≠ 0 := by simpa [F] using he.2
    have hc := fderiv_fun_comp x.val (hasDerivAt_inv hn).differentiableAt
      (chart_diff hO hX he.1)
    simp only [D,eval,← ih he.1,partialD]
    rw [hc,fderiv_inv]
    simp only [F,retract_val,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
    ring


lemma good.iter (he : good (liftAll p X x) e) (l : List (Fin n)) :
    good (liftAll p X x) (iter l e) := by
  induction l with
  | nil => exact he
  | cons i l ih => exact ih.deriv i

lemma iter_eq (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (f : O → ℝ)
    (he : good (liftAll p X x) e) (l : List (Fin n))
    (hf : ∀ᶠ u in 𝓝 x.val, f (retract p u) = eval (liftAll p X (retract p u)) e) :
    iterD p l f x = eval (liftAll p X x) (iter l e) := by
  induction l generalizing x with
  | nil => simpa [iter,iterD] using hf.self_of_nhds
  | cons i l ih =>
    have eq : (fun y => iterD p l f (retract p y)) =ᶠ[𝓝 x.val]
        (fun y => eval (liftAll p X (retract p y)) (iter l e)) := by
      filter_upwards [hO.eventually_mem x.property,chart_near hO hX he,eventually_eventually_nhds.mpr hf]
        with v hv he' ht
      apply ih he'
      simpa [retract,hv] using ht
    rw [iterD,iter,← deriv hO hX i (he.iter l)]
    unfold partialD
    rw [eq.fderiv_eq]

lemma lift_eq (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (f : O → ℝ)
    (he : good (liftAll p X x) e) (a : MI n)
    (hf : ∀ᶠ u in 𝓝 x.val, f (retract p u) = eval (liftAll p X (retract p u)) e) :
    lift p f x a = eval (liftAll p X x) (jet a e) :=
  iter_eq hO hX f he _ hf

end Formula

end Wave3.JetDimension.Graded
end
