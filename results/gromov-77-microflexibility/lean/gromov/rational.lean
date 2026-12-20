module

public import gromov.plan

@[expose] public section

/-! Compile the transposed operator once, symbolically. Output expressions
are linear in the jet of h and use only polynomial coefficients and the
reciprocal of a single polynomial in the jet of X. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets

namespace Gromov.Universal

inductive Expr (n q : ℕ) where
  | zero
  | entry (t : SymSlot n) (l : List (Fin n))
  | add (a b : Expr n q)
  | neg (a : Expr n q)
  | scale (f : RingX n q) (a : Expr n q)
  | divide (a : Expr n q)

namespace Expr

variable {n q : ℕ}

def diff (b : RingX n q) (i : Fin n) : Expr n q → Expr n q
  | .zero => .zero
  | .entry t l => .entry t (i::l)
  | .add a c => .add (diff b i a) (diff b i c)
  | .neg a => .neg (diff b i a)
  | .scale f a => .add (.scale (total q i f) a) (.scale f (diff b i a))
  | .divide a => .divide (.add (diff b i a) (.neg (.divide (.scale (total q i b) a))))

def transfer (b : RingX n q) (a : Expr n q) : List (Fin n) → Expr n q
  | [] => a
  | i::l => .neg (diff b i (transfer b a l))

def expand (b : RingX n q) (r : Fin q) : Plan n q → Expr n q → Expr n q
  | .zero, _ => .zero
  | .add v w, a => .add (expand b r v a) (expand b r w a)
  | .scale f v, a => expand b r v (.scale f a)
  | .word s l, a => if r = s then .neg (transfer b a l) else .zero

def compile (A : Plan.System n q) (b : RingX n q) (r : Fin q) (t : SymSlot n) : Expr n q :=
  expand b r (A t) (.divide (.entry t []))

variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)

def readInput (h : S) : List (Fin n) → S
  | [] => h
  | i::l => P.D i (readInput h l)

def eval (c : S) (h : SymSlot n → S) : Expr n q → S
  | .zero => 0
  | .entry t l => readInput P (h t) l
  | .add a d => eval c h a + eval c h d
  | .neg a => -eval c h a
  | .scale f a => P.ev f * eval c h a
  | .divide a => c * eval c h a

variable (b : RingX n q) (c : S) (hc : P.ev b * c = 1) (h : SymSlot n → S)

include hc

lemma reciprocal (i : Fin n) : P.D i c = -(c * (c * P.ev (total q i b))) := by
  have he := congrArg (P.D i) hc
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,P.chain,Derivation.map_one_eq_zero] at he
  have he' := congrArg (c * ·) he
  rw [mul_add,← mul_assoc,mul_comm c (P.ev b),hc,one_mul,mul_zero] at he'
  exact eq_neg_of_add_eq_zero_left he'

theorem eval_diff (i : Fin n) (a : Expr n q) :
    eval P c h (diff b i a) = P.D i (eval P c h a) := by
  induction a with
  | zero => simp [diff,eval]
  | entry => rfl
  | add a d ha hd => simp [diff,eval,ha,hd]
  | neg a ha => simp [diff,eval,ha]
  | scale f a ha =>
    simp only [diff,eval,ha,Derivation.leibniz,smul_eq_mul,P.chain]
    ring
  | divide a ha =>
    simp only [diff,eval,ha,Derivation.leibniz,smul_eq_mul,reciprocal P b c hc]
    ring

lemma eval_transfer (a : Expr n q) (l : List (Fin n)) :
    eval P c h (transfer b a l) = P.minus l (eval P c h a) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [transfer,eval,eval_diff P b c hc,ih,Realization.minus_cons]

theorem eval_expand (r : Fin q) (v : Plan n q) (a : Expr n q) :
    eval P c h (expand b r v a) = Plan.run P v (eval P c h a) r := by
  induction v generalizing a with
  | zero => rfl
  | add v w hv hw => simp [expand,eval,Plan.run,hv,hw]
  | scale f v hv => exact hv (.scale f a)
  | word s l =>
    by_cases hr : r = s
    · subst r
      simp [expand,eval,Plan.run,eval_transfer P b c hc]
    simp [expand,eval,Plan.run,hr]

theorem eval_compile (A : Plan.System n q) (r : Fin q) :
    (∑ t, eval P c h (compile A b r t)) = Plan.solve P A c h r := by
  simp only [compile,eval_expand P b c hc,eval,readInput,Plan.solve,Finset.sum_apply]

end Expr
end Gromov.Universal
end
