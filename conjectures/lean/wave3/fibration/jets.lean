module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import wave3.fibration.statement
@[expose] public section
noncomputable section
namespace Wave3.Lift
open Function
variable {A : Type} [TopologicalSpace A] {f g : Fam A} {n : ℕ}

lemma Jet.cont (h : Jet n f) : Continuous (uncurry f) := by
  cases n with
  | zero => exact h
  | succ n => exact (show _ ∧ _ ∧ _ from h).1

lemma Jet.down (h : Jet (n+1) f) : Jet n f := by
  induction n generalizing f with
  | zero => exact h.cont
  | succ n ih =>
    rw [Jet] at h ⊢
    exact ⟨h.1,h.2.1,ih h.2.2⟩

lemma Smooth.cont (h : Smooth f) : Continuous (uncurry f) := h 0
lemma Smooth.diff (h : Smooth f) : Diff f := by
  have e := h 1
  rw [Jet] at e
  exact e.2.1

def plug (f g : Fam A) : Fam A := fun a x => f a (g a x)
omit [TopologicalSpace A] in
lemma dmul (h : Diff f) (k : Diff g) : D (f*g) = D f * g + f * D g := by
  funext a x
  exact ((h a x).hasDerivAt.mul (k a x).hasDerivAt).deriv
omit [TopologicalSpace A] in
lemma dplug (h : Diff f) (k : Diff g) : D (plug f g) = plug (D f) g * D g := by
  funext a x
  exact ((h a _).hasDerivAt.comp x (k a x).hasDerivAt).deriv

lemma Jet.add (h : Jet n f) (k : Jet n g) : Jet n (f+g) := by
  have c : Continuous (uncurry (f+g)) := h.cont.add k.cont
  induction n generalizing f g with
  | zero => exact c
  | succ n ih =>
    rw [Jet] at h k ⊢
    refine ⟨c,fun a => (h.2.1 a).add (k.2.1 a),?_⟩
    rw [show D (f+g) = D f + D g by
      funext a x; exact ((h.2.1 a x).hasDerivAt.add (k.2.1 a x).hasDerivAt).deriv]
    exact ih h.2.2 k.2.2 (h.2.2.cont.add k.2.2.cont)

lemma Jet.mul (h : Jet n f) (k : Jet n g) : Jet n (f*g) := by
  induction n generalizing f g with
  | zero => exact h.cont.mul k.cont
  | succ n ih =>
    have u := h.down
    have v := k.down
    rw [Jet] at h k ⊢
    refine ⟨h.1.mul k.1,fun a => (h.2.1 a).mul (k.2.1 a),?_⟩
    rw [dmul h.2.1 k.2.1]
    exact (ih h.2.2 v).add (ih u k.2.2)

lemma constFamily {c : A → ℝ} (hc : Continuous c) : Smooth (fun a _ => c a) := by
  intro n
  induction n generalizing c with
  | zero => exact hc.comp continuous_fst
  | succ n ih =>
    rw [Jet]
    refine ⟨hc.comp continuous_fst,fun a => differentiable_const _,?_⟩
    rw [show D (fun a _ => c a) = fun _ _ => (0:ℝ) by funext a x; exact deriv_const _ _]
    exact ih continuous_const

lemma Jet.inv (h : Jet n f) (p : ∀ a x, f a x ≠ 0) : Jet n f⁻¹ := by
  induction n generalizing f with
  | zero => exact h.cont.inv₀ (fun z => p z.1 z.2)
  | succ n ih =>
    have u := ih h.down p
    rw [Jet] at h ⊢
    refine ⟨h.1.inv₀ (fun z => p z.1 z.2),fun a => (h.2.1 a).inv (p a),?_⟩
    rw [show D f⁻¹ = (fun _ _ => (-1:ℝ)) * D f * f⁻¹ * f⁻¹ by
      funext a x
      change deriv (fun t => (f a t)⁻¹) x = -1 * deriv (f a) x * (f a x)⁻¹ * (f a x)⁻¹
      erw [((h.2.1 a x).hasDerivAt.inv (p a x)).deriv]
      ring]
    exact (((constFamily continuous_const n).mul h.2.2).mul u).mul u

lemma Jet.comp (h : Jet n f) (k : Jet n g) : Jet n (plug f g) := by
  induction n generalizing f g with
  | zero => exact h.cont.comp (continuous_fst.prodMk k.cont)
  | succ n ih =>
    have v := k.down
    rw [Jet] at h k ⊢
    refine ⟨h.1.comp (continuous_fst.prodMk k.1),fun a => (h.2.1 a).comp (k.2.1 a),?_⟩
    rw [dplug h.2.1 k.2.1]
    exact (ih h.2.2 v).mul k.2.2

end Wave3.Lift
