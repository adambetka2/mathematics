module
public import wave3.local_embedding.statement
@[expose] public section
noncomputable section
namespace Wave3.Long
open Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Horner

structure Ops (α : Type) where
  z : α
  add : α → α → α
  mul : α → α → α
  zero : α → Bool

structure Eval (α : Type) extends Ops α where
  ev : α → ℂ
  zv : ev z = 0
  av : ∀ a b, ev (add a b) = ev a + ev b
  mv : ∀ a b, ev (mul a b) = ev a * ev b
  ok : ∀ a, zero a = true → ev a = 0

def base : Eval ℤ where
  z := 0
  add := (· + ·)
  mul := (· * ·)
  zero a := a == 0
  ev a := a
  zv := by simp
  av := by simp
  mv := by simp
  ok := by simp

variable {α : Type} (o : Ops α)
def add : List α → List α → List α
  | [],b => b
  | a,[] => a
  | a::p,b::q => o.add a b :: add p q

def mul : List α → List α → List α
  | [],_ => []
  | a::p,q => add o (q.map (o.mul a)) (o.z::mul p q)

variable (e : Eval α) (t : ℂ)
def ev : List α → ℂ
  | [] => 0
  | a::p => e.ev a + t * ev p

lemma add_eq (p q : List α) : ev e t (add e.toOps p q) = ev e t p + ev e t q := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => simp only [add,ev,e.av,ih]; ring

lemma smul_eq (a : α) (q : List α) :
    ev e t (q.map (e.mul a)) = e.ev a * ev e t q := by
  induction q with
  | nil => simp [ev]
  | cons b q ih => simp only [List.map_cons,ev,e.mv,ih]; ring

lemma mul_eq (p q : List α) : ev e t (mul e.toOps p q) = ev e t p * ev e t q := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih => simp only [mul,add_eq,smul_eq,ev,e.zv,ih]; ring

lemma zero_eq (p : List α) : p.all e.zero = true → ev e t p = 0 := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true]
    rintro ⟨ha,hp⟩
    rw [ev,e.ok a ha,ih hp,mul_zero,add_zero]

def step : Eval (List α) where
  z := []
  add := add e.toOps
  mul := mul e.toOps
  zero p := p.all e.zero
  ev := ev e t
  zv := rfl
  av := add_eq e t
  mv := mul_eq e t
  ok := zero_eq e t

abbrev Poly := List (List (List (List ℤ)))
def at4 (x y z w : ℂ) : Eval Poly := step (step (step (step base w) z) y) x
def test (a b c d u v s t r : Poly) : Bool :=
  let E := at4 0 0 0 0
  E.zero (E.add (E.add (E.mul a u) (E.mul b v)) (E.add (E.add (E.mul c s) (E.mul d t)) r))

lemma eliminate {a b c d u v s t r : Poly} (h : test a b c d u v s t r = true)
    (x y z w : ℂ) (ha : (at4 x y z w).ev a = 0) (hb : (at4 x y z w).ev b = 0)
    (hc : (at4 x y z w).ev c = 0) (hd : (at4 x y z w).ev d = 0) :
    (at4 x y z w).ev r = 0 := by
  let E := at4 x y z w
  have he := E.ok (E.add (E.add (E.mul a u) (E.mul b v))
    (E.add (E.add (E.mul c s) (E.mul d t)) r)) h
  simp only [E,Eval.av,Eval.mv,ha,hb,hc,hd,zero_mul,zero_add] at he
  exact he
end Horner
end Wave3.Long
