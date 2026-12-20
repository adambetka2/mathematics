module

public import gromov.sharp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Lift an ordinary smooth field on a real open set to its holonomic jet.
Symmetry of second Fréchet derivatives makes the lift independent of the word. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology

namespace Gromov.Jets.RealChart

variable {n : ℕ} {S : Type} {O : Set (Space n)} {p : O} {f : O → ℝ}

lemma partial_germ (hO : IsOpen O) (p x : O) (i : Fin n) (f : O → ℝ) :
    (fun y => partialD p i f (retract p y)) =ᶠ[𝓝 (x : Space n)]
      fun y => fderiv ℝ (fun w => f (retract p w)) y (Pi.single i 1) := by
  filter_upwards [hO.eventually_mem x.property] with y hy
  unfold partialD
  rw [show (retract p y : Space n) = y by simp [retract, hy]]

lemma Smooth.partial (hf : Smooth p f) (hO : IsOpen O) (i : Fin n) :
    Smooth p (partialD p i f) := by
  intro x
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => f (retract p w))) (x : Space n) :=
    (hf x).fderiv_right (by simp)
  exact (hh.clm_apply contDiffAt_const).congr_of_eventuallyEq (partial_germ hO p x i f)

lemma Smooth.second (hf : Smooth p f) (hO : IsOpen O) (i j : Fin n) (x : O) :
    partialD p i (partialD p j f) x =
      fderiv ℝ (fderiv ℝ (fun w => f (retract p w))) (x : Space n)
        (Pi.single i 1) (Pi.single j 1) := by
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => f (retract p w))) (x : Space n) :=
    (hf x).fderiv_right (by simp)
  change fderiv ℝ (fun y => partialD p j f (retract p y)) (x : Space n) (Pi.single i 1) = _
  rw [(partial_germ hO p x j f).fderiv_eq,
    fderiv_clm_apply (hh.differentiableAt (by simp)) (differentiableAt_const _)]
  simp

lemma Smooth.commute (hf : Smooth p f) (hO : IsOpen O) (i j : Fin n) :
    partialD p i (partialD p j f) = partialD p j (partialD p i f) := by
  funext x
  rw [hf.second hO, hf.second hO]
  exact (hf x).isSymmSndFDerivAt (by simp) _ _

def iterD (p : O) : List (Fin n) → (O → ℝ) → O → ℝ
  | [], g => g
  | i::l, g => partialD p i (iterD p l g)

theorem Smooth.iter (hf : Smooth p f) (hO : IsOpen O) (l : List (Fin n)) :
    Smooth p (iterD p l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.partial hO i

theorem Smooth.perm (hf : Smooth p f) (hO : IsOpen O)
    {l m : List (Fin n)} (h : l.Perm m) : iterD p l f = iterD p m f := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (partialD p i) ih
  | swap i j l => exact (hf.iter hO l).commute hO j i
  | trans _ _ ih ih' => exact ih.trans ih'

def order (l : List (Fin n)) : MI n := fun i => l.count i

lemma order_cons (i : Fin n) (l : List (Fin n)) :
    order (i :: l) = order l + unitMI i := by
  funext j
  by_cases h : i = j
  · subst j; simp [order, unitMI]
  · simp [order, unitMI, h, Ne.symm h]

def lift (p : O) (f : O → ℝ) (x : O) (a : MI n) : ℝ :=
  iterD p (word_exists a).choose f x

theorem lift_word (hf : Smooth p f) (hO : IsOpen O) (l : List (Fin n)) (x : O) :
    lift p f x (order l) = iterD p l f x :=
  congrFun (hf.perm hO (List.perm_iff_count.mpr (word_exists (order l)).choose_spec)) x

theorem lift_zero (hf : Smooth p f) (hO : IsOpen O) (x : O) :
    lift p f x 0 = f x := by
  have e : order ([] : List (Fin n)) = 0 := by funext i; simp [order]
  rw [← e, lift_word hf hO]
  rfl

theorem lift_regular (hf : Smooth p f) (hO : IsOpen O) :
    ScalarField (calculus p) (lift p f) := by
  refine ⟨fun a => hf.iter hO (word_exists a).choose, ?_⟩
  intro i a x
  have h := lift_word hf hO (i :: (word_exists a).choose) x
  rw [order_cons, show order (word_exists a).choose = a from
    funext (word_exists a).choose_spec] at h
  exact h.symm

def liftAll (p : O) (X : S → O → ℝ) : O → Jet n S ℝ :=
  fun x s => lift p (X s) x

theorem lift_holonomic (hO : IsOpen O) {X : S → O → ℝ} (hX : ∀ s, Smooth p (X s)) :
    Holonomic (calculus p) (liftAll p X) :=
  ⟨fun s => (lift_regular (hX s) hO).good, fun i s => (lift_regular (hX s) hO).deriv i⟩

theorem test_word {z : O → Jet n S ℝ} (hz : Holonomic (calculus p) z)
    (s : S) (l : List (Fin n)) :
    iterD p l (fun x => z x s 0) = (fun x => z x s (order l)) := by
  induction l with
  | nil =>
    have e : order ([] : List (Fin n)) = 0 := by funext i; simp [order]
    rw [e]
    rfl
  | cons i l ih =>
    rw [iterD, ih, order_cons]
    exact funext (hz.deriv i s (order l))

end Gromov.Jets.RealChart
end
