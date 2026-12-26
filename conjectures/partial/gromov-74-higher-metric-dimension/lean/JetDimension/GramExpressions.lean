module

public import JetDimension.MixedProducts

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


inductive Formula (n : ℕ) where
  | num (r : ℝ)
  | gram (a b c : MI n)
  | sub (f g : Formula n)
  | mul (f g : Formula n)
  | inv (f : Formula n)

namespace Formula

variable {z w : Jet n (Fin q) ℝ} {e : Formula n}

def plus (e f : Formula n) := sub e (sub (.num 0) f)

def eval (z : Jet n (Fin q) ℝ) : Formula n → ℝ
  | .num r => r
  | .gram a b c => mixed z a b c
  | .sub f g => eval z f - eval z g
  | .mul f g => eval z f * eval z g
  | .inv f => (eval z f)⁻¹

def good (z : Jet n (Fin q) ℝ) : Formula n → Prop
  | .num _ | .gram _ _ _ => True
  | .sub f g | .mul f g => good z f ∧ good z g
  | .inv f => good z f ∧ eval z f ≠ 0

def uses (P : MI n → MI n → MI n → Prop) : Formula n → Prop
  | .num _ => True
  | .gram a b c => P a b c
  | .sub f g | .mul f g => uses P f ∧ uses P g
  | .inv f => uses P f

def D (i : Fin n) : Formula n → Formula n
  | .num _ => .num 0
  | .gram a b c => .gram a b (c + unitMI i)
  | .sub f g => .sub (D i f) (D i g)
  | .mul f g => plus (.mul (D i f) g) (.mul f (D i g))
  | .inv f => .mul (.sub (.num 0) (D i f)) (.mul (.inv f) (.inv f))

def iter : List (Fin n) → Formula n → Formula n
  | [], e => e
  | i::l, e => D i (iter l e)

def jet (a : MI n) (e : Formula n) := iter (word_exists a).choose e

@[simp] lemma eval_plus (z : Jet n (Fin q) ℝ) (e f : Formula n) :
    eval z (plus e f) = eval z e + eval z f := by simp [plus,eval]

lemma good.deriv (h : good z e) (i : Fin n) : good z (D i e) := by
  induction e with
  | num | gram => trivial
  | sub f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | mul f g hf hg => exact ⟨⟨hf h.1,h.2⟩,trivial,h.1,hg h.2⟩
  | inv f hf => exact ⟨⟨trivial,hf h.1⟩,h,h⟩

lemma good.jet (h : good z e) (a : MI n) : good z (jet a e) := by
  unfold Formula.jet
  generalize (word_exists a).choose = l
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.deriv i

variable {P Q : MI n → MI n → MI n → Prop}

lemma uses.congr (h : uses P e) (hm : ∀ a b c, P a b c → mixed z a b c = mixed w a b c) :
    eval z e = eval w e := by
  induction e with
  | num => rfl
  | gram a b c => exact hm a b c h
  | sub f g hf hg | mul f g hf hg => simp only [eval,hf h.1,hg h.2]
  | inv f hf => simp only [eval,hf h]

lemma uses.mono (h : uses P e) (hm : ∀ a b c, P a b c → Q a b c) : uses Q e := by
  induction e with
  | num => trivial
  | gram a b c => exact hm a b c h
  | sub f g hf hg | mul f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | inv f hf => exact hf h

lemma uses.deriv (h : uses P e) (i : Fin n)
    (hm : ∀ a b c, P a b c → Q a b c) (hs : ∀ a b c, P a b c → Q a b (c + unitMI i)) :
    uses Q (D i e) := by
  induction e with
  | num => trivial
  | gram a b c => exact hs a b c h
  | sub f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | mul f g hf hg => exact ⟨⟨hf h.1,uses.mono h.2 hm⟩,trivial,uses.mono h.1 hm,hg h.2⟩
  | inv f hf => exact ⟨⟨trivial,hf h⟩,uses.mono h hm,uses.mono h hm⟩

lemma uses.jet {R : MI n → MI n → Prop} (h : uses (fun a b c => R a b ∧ c = 0) e)
    (d : MI n) : uses (fun a b c => R a b ∧ c ≤ d) (jet d e) := by
  suffices ∀ l : List (Fin n), uses (fun a b c => R a b ∧ c ≤ order l) (iter l e) by
    simpa only [Formula.jet,show order (word_exists d).choose = d from
      funext (word_exists d).choose_spec] using this (word_exists d).choose
  intro l
  induction l with
  | nil => exact h.mono (fun _ _ _ h' => ⟨h'.1,by simp [h'.2]⟩)
  | cons i l ih =>
    have ho : order (i::l) = order l + unitMI i := by
      funext j
      by_cases hj : i = j <;> simp [order,unitMI,hj,Ne.symm]
    rw [ho,iter]
    exact ih.deriv i (fun _ _ _ h' => ⟨h'.1,fun j => (h'.2 j).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ _ h' => ⟨h'.1,add_le_add_left h'.2 _⟩)

end Formula

end Wave3.JetDimension.Graded
end
