module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Wave3.HigherFreeness.Certifier
open Complex

abbrev G := ℤ × ℤ
abbrev P := List G
abbrev Table (n : ℕ) := Fin n → Fin n → P

def plus (a b : G) : G := (a.1+b.1,a.2+b.2)
def prod (a b : G) : G := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => plus a b :: add p q

def mul : P → P → P
  | [], _ => []
  | a::p, q => add (q.map (prod a)) ((0,0)::mul p q)

def total : (n : ℕ) → (Fin n → P) → P
  | 0,_ => []
  | n+1,f => add (f 0) (total n (fun i => f i.succ))

def det : (n : ℕ) → Table n → P
  | 0,_ => [(1,0)]
  | n+1,M => total (n+1) fun j =>
    mul ((M 0 j).map (prod ((-1 : ℤ)^j.val,0)))
      (det n (fun i k => M i.succ (j.succAbove k)))

def cost (a : G) := a.1.natAbs + a.2.natAbs
def budget : P → ℕ
  | [] => 0
  | a::p => cost a + budget p

def lower : P → ℕ → ℤ
  | [],_ => 0
  | a::p,0 => (a.1.natAbs : ℤ) - budget p
  | a::p,i+1 => lower p i - cost a

noncomputable section
def val (a : G) : ℂ := a.1 + (a.2 : ℂ)*I
def ev (u : ℂ) : P → ℂ
  | [] => 0
  | a::p => val a + u * ev u p

def matrix {n : ℕ} (u : ℂ) (M : Table n) := Matrix.of (fun i j => ev u (M i j))

variable (u : ℂ)
lemma ev_add (a b : P) : ev u (add a b) = ev u a + ev u b := by
  induction a generalizing b with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases b with
    | nil => simp [add,ev]
    | cons b q => simp [add,ev,ih,val,plus]; ring

lemma ev_scale (a : G) (p : P) : ev u (p.map (prod a)) = val a * ev u p := by
  have v (b : G) : val (prod a b) = val a * val b := by
    simp [prod,val]
    linear_combination -(a.2 : ℂ) * b.2 * Complex.I_sq
  induction p with
  | nil => simp [ev]
  | cons b q ih => simp only [List.map_cons,ev,v,ih]; ring

lemma ev_mul (a b : P) : ev u (mul a b) = ev u a * ev u b := by
  induction a with
  | nil => simp [ev,mul]
  | cons a p ih => simp [mul,ev_add,ev_scale,ev,ih,val]; ring

lemma ev_total (n : ℕ) (f : Fin n → P) :
    ev u (total n f) = ∑ i, ev u (f i) := by
  induction n with
  | zero => simp [ev,total]
  | succ n ih => rw [total,ev_add,ih,Fin.sum_univ_succ]

theorem ev_det (n : ℕ) (M : Table n) : ev u (det n M) = (matrix u M).det := by
  induction n with
  | zero => simp [det,ev,val]
  | succ n ih =>
    rw [det,ev_total,Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [ev_mul,ev_scale,ih]
    simp only [val,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero,zero_mul,add_zero]
    rfl

lemma val_bound (a : G) : ‖val a‖ ≤ (cost a : ℝ) := by
  refine (norm_add_le _ _).trans ?_
  simp [cost]

lemma budget_bound (hu : ‖u‖ = 1) (p : P) : ‖ev u p‖ ≤ (budget p : ℝ) := by
  induction p with
  | nil => simp [ev,budget]
  | cons a p ih =>
    rw [ev,budget,Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add (val_bound a) ?_)
    rwa [norm_mul,hu,one_mul]

lemma lower_bound (hu : ‖u‖ = 1) (p : P) (i : ℕ) : (lower p i : ℝ) ≤ ‖ev u p‖ := by
  induction p generalizing i with
  | nil => simp [lower,ev]
  | cons a p ih =>
    have h : ‖u*ev u p‖ = ‖ev u p‖ := by rw [norm_mul,hu,one_mul]
    rw [ev]
    cases i with
    | zero =>
      have h₀ : (a.1.natAbs : ℝ) ≤ ‖val a‖ := by
        simpa [val] using Complex.abs_re_le_norm (val a)
      have h₁ := norm_sub_le (val a + u*ev u p) (u*ev u p)
      rw [add_sub_cancel_right,h] at h₁
      simp only [lower,Int.cast_sub,Int.cast_natCast]
      linarith [budget_bound u hu p]
    | succ i =>
      have h₁ := norm_sub_le (val a + u*ev u p) (val a)
      rw [add_sub_cancel_left,h] at h₁
      simp only [lower,Int.cast_sub,Int.cast_natCast]
      linarith [ih i,val_bound a]

theorem certify {n : ℕ} (M : Table n) (i : ℕ) (h : 0 < lower (det n M) i)
    (hu : ‖u‖ = 1) : (matrix u M).det ≠ 0 := by
  rw [← ev_det,← norm_pos_iff]
  exact lt_of_lt_of_le (by exact_mod_cast h) (lower_bound u hu _ i)
end
end Wave3.HigherFreeness.Certifier
