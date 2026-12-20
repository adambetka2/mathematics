module

public import gromov.rational
public import gromov.local_result

@[expose] public section

/-! A uniform smooth finite-jet rule. The order here is a bound extracted
from the actual expression tree. It can exceed the order of the denominator. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Jets Gromov.Jets.RealChart MvPolynomial

namespace Gromov.Universal.Expr

variable {n q : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def weight (f : RingX n q) : ℕ :=
  f.vars.sup fun t => (word_exists t.2).choose.length

def depth : Expr n q → ℕ
  | .zero => 0
  | .entry _ l => l.length
  | .add a d => max (depth a) (depth d)
  | .neg a => depth a
  | .scale f a => max (weight f) (depth a)
  | .divide a => depth a

def budget (A : Plan.System n q) (b : RingX n q) : ℕ :=
  max (weight b) (Finset.univ.sup fun r => Finset.univ.sup fun t => depth (compile A b r t))

lemma depth_le (A : Plan.System n q) (b : RingX n q) (r : Fin q) (t : SymSlot n) :
    depth (compile A b r t) ≤ budget A b := by
  refine le_trans ?_ (le_max_right _ _)
  exact (Finset.le_sup (f := fun s => depth (compile A b r s)) (Finset.mem_univ t)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun s => depth (compile A b j s))
      (Finset.mem_univ r))

abbrev Data (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  SymSlot n → List (Fin n) → F →L[ℝ] ℝ

def rule (z : Index n q → ℝ) (H : Data n F) (c : ℝ) : Expr n q → F →L[ℝ] ℝ
  | .zero => 0
  | .entry t l => H t l
  | .add a d => rule z H c a + rule z H c d
  | .neg a => -rule z H c a
  | .scale f a => aeval z f • rule z H c a
  | .divide a => c • rule z H c a

def component (A : Plan.System n q) (b : RingX n q) (r : Fin q)
    (z : Index n q → ℝ) (H : Data n F) : F →L[ℝ] ℝ :=
  ∑ t, rule z H (aeval z b)⁻¹ (compile A b r t)

lemma polynomial_smooth {z : E → Index n q → ℝ} {x : E}
    (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x) (f : RingX n q) :
    ContDiffAt ℝ ∞ (fun w => aeval (z w) f) x := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact contDiffAt_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f t hf => simp only [map_mul,aeval_X]; exact hf.mul (hz t)

theorem rule_smooth {z : E → Index n q → ℝ} {H : E → Data n F} {c : E → ℝ} {x : E}
    (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x)
    (hh : ∀ t l, ContDiffAt ℝ ∞ (fun w => H w t l) x)
    (hc : ContDiffAt ℝ ∞ c x) (a : Expr n q) :
    ContDiffAt ℝ ∞ (fun w => rule (z w) (H w) (c w) a) x := by
  induction a with
  | zero => exact contDiffAt_const
  | entry t l => exact hh t l
  | add a d ha hd => exact ha.add hd
  | neg a ha => exact ha.neg
  | scale f a ha => exact (polynomial_smooth hz f).smul ha
  | divide a ha => exact hc.smul ha

theorem component_smooth {z : E → Index n q → ℝ} {H : E → Data n F} {x : E}
    (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x)
    (hh : ∀ t l, ContDiffAt ℝ ∞ (fun w => H w t l) x)
    (A : Plan.System n q) (b : RingX n q) (hb : aeval (z x) b ≠ 0) (r : Fin q) :
    ContDiffAt ℝ ∞ (fun w => component A b r (z w) (H w)) x := by
  unfold component
  exact ContDiffAt.sum fun t _ => rule_smooth hz hh ((polynomial_smooth hz b).inv hb) _

variable {O : Set (Space n)} {p : O} {k : ℕ}

def Reads (k : ℕ) (Z : Fields p q) (x : O) (z : Index n q → ℝ) : Prop :=
  ∀ t, (word_exists t.2).choose.length ≤ k →
    z t = lift p (Z t.1).val x t.2

def ReadsData (k : ℕ) (h : Input p) (x : O) (H : Data n F) (v : F) : Prop :=
  ∀ t l, l.length ≤ k → H t l v = iterD p l (h t).val x

lemma read_weight {Z : Fields p q} {x : O} {z : Index n q → ℝ}
    (hz : Reads k Z x z) {f : RingX n q} (hf : weight f ≤ k) :
    aeval z f = raw Z x f := by
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  exact fun t ht _ => hz t ((Finset.le_sup (s := f.vars)
    (f := fun t => (word_exists t.2).choose.length) ht).trans hf)

def fieldModel (hO : IsOpen O) (Z : Fields p q) : Realization n q (Fn p) :=
  model hO (underlying Z) (fun r => (Z r).property)

lemma field_eval (hO : IsOpen O) (Z : Fields p q) (f : RingX n q) (x : O) :
    ((fieldModel hO Z).ev f).val x = raw Z x f :=
  model_eval hO _ _ f x

lemma read_input (hO : IsOpen O) (Z : Fields p q) (h : Fn p) (l : List (Fin n)) :
    (readInput (fieldModel hO Z) h l).val = iterD p l h.val := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (partialD p i) ih

theorem apply_rule (hO : IsOpen O) {Z : Fields p q} {x : O} {z : Index n q → ℝ}
    {h : Input p} {H : Data n F} {v : F}
    (hz : Reads k Z x z) (hh : ReadsData k h x H v) (c : Fn p)
    (a : Expr n q) (ha : depth a ≤ k) :
    rule z H (c.val x) a v = (eval (fieldModel hO Z) c h a).val x := by
  induction a with
  | zero => rfl
  | entry t l =>
    rw [rule,eval,read_input]
    exact hh t l ha
  | add a d h₁ h₂ =>
    exact congrArg₂ (· + ·) (h₁ (max_le_iff.mp ha).1) (h₂ (max_le_iff.mp ha).2)
  | neg a h₁ => exact congrArg Neg.neg (h₁ ha)
  | scale f a h₁ =>
    have e := (read_weight hz (max_le_iff.mp ha).1).trans (field_eval hO Z f x).symm
    exact congrArg₂ (· * ·) e (h₁ (max_le_iff.mp ha).2)
  | divide a h₁ => exact congrArg (c.val x * ·) (h₁ ha)


lemma apply_component (hO : IsOpen O) {Z : Fields p q} {x : O} {z : Index n q → ℝ}
    {h : Input p} {H : Data n F} {v : F}
    (hz : Reads k Z x z) (hh : ReadsData k h x H v)
    (A : Plan.System n q) (b : RingX n q) (hk : budget A b ≤ k)
    (c : Fn p) (hc : (fieldModel hO Z).ev b * c = 1) (r : Fin q) :
    component A b r z H v = (Plan.solve (fieldModel hO Z) A c h r).val x := by
  have he : aeval z b = ((fieldModel hO Z).ev b).val x :=
    (read_weight hz ((le_max_left _ _).trans hk)).trans (field_eval hO Z b x).symm
  have hc' : (aeval z b)⁻¹ = c.val x := by
    rw [he]
    exact inv_eq_of_mul_eq_one_right (congrArg (fun w : Fn p => w.val x) hc)
  let e := fun t => eval (fieldModel hO Z) c h (compile A b r t)
  rw [← eval_compile (fieldModel hO Z) b c hc,component,hc']
  change ContinuousLinearMap.apply ℝ ℝ v (∑ t, rule z H (c.val x) (compile A b r t)) = _
  rw [map_sum]
  change _ = (smoothRing p).val (∑ t, e t) x
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun t _ => apply_rule hO hz hh c _ ((depth_le A b r t).trans hk)

/-- A single output satisfies the differential equation, and every
presentation of the input jets gives that same output. -/
theorem solve_all (hO : IsOpen O) (Z : Fields p q) (h : Input p)
    (A : Plan.System n q) (b : RingX n q) (hA : Plan.Inverts A b) (hb : Clear b Z) :
    ∃ V : Fields p q,
      (∀ x i j, linearMetric p (underlying Z) (underlying V) x i j =
        (h (Sym2.mk i j)).val x) ∧
      ∀ (x : O) (z : Index n q → ℝ) (H : Data n F) (v : F),
        Reads (budget A b) Z x z → ReadsData (budget A b) h x H v →
        ∀ r, component A b r z H v = (V r).val x := by
  obtain ⟨c,hc⟩ := RealChart.reciprocal hO (underlying Z) (fun r => (Z r).property) b hb
  refine ⟨Plan.solve (fieldModel hO Z) A c h,?_,?_⟩
  · exact interpreted hO (underlying Z) (fun r => (Z r).property) A b hA c hc h
  · intro x z H v hz hh
    exact apply_component hO hz hh A b le_rfl c hc

end Gromov.Universal.Expr
end
