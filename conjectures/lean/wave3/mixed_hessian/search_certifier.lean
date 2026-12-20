module
public import wave3.higher_freeness.certifier

@[expose] public section
namespace Wave3.MixedHessian.Bi
open Wave3.HigherFreeness.Certifier

abbrev Poly := List P
abbrev Table₂ (n : ℕ) := Fin n → Fin n → Poly

def add₂ : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | a::p,b::q => add a b :: add₂ p q

def mul₂ : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => add₂ (q.map (mul a)) ([]::mul₂ p q)

def total₂ : (n : ℕ) → (Fin n → Poly) → Poly
  | 0,_ => []
  | n+1,f => add₂ (f 0) (total₂ n (fun i => f i.succ))

def scale₂ (c : ℤ) (p : Poly) : Poly :=
  p.map fun row => row.map (prod (c,0))

def det₂ : (n : ℕ) → Table₂ n → Poly
  | 0,_ => [[(1,0)]]
  | n+1,M => total₂ (n+1) fun j =>
    mul₂ (scale₂ ((-1 : ℤ)^j.val) (M 0 j))
      (det₂ n (fun i k => M i.succ (j.succAbove k)))

def budget₂ : Poly → ℕ
  | [] => 0
  | a::p => budget a + budget₂ p

def lower₂ : Poly → ℕ → ℕ → ℤ
  | [],_,_ => 0
  | a::p,0,j => lower a j - budget₂ p
  | a::p,i+1,j => lower₂ p i j - budget a

noncomputable section
def ev₂ (u v : ℂ) : Poly → ℂ
  | [] => 0
  | a::p => ev v a + u*ev₂ u v p

def mat {n : ℕ} (u v : ℂ) (M : Table₂ n) := Matrix.of fun i j => ev₂ u v (M i j)

variable (u v : ℂ)
lemma sum_eval (a b : Poly) : ev₂ u v (add₂ a b) = ev₂ u v a + ev₂ u v b := by
  induction a generalizing b with
  | nil => simp [add₂,ev₂]
  | cons a p ih =>
    cases b with
    | nil => simp [add₂,ev₂]
    | cons b q => simp only [add₂,ev₂,ev_add,ih]; ring

lemma scale_eval (c : ℤ) (p : Poly) : ev₂ u v (scale₂ c p) = c*ev₂ u v p := by
  unfold scale₂
  induction p with
  | nil => simp [ev₂]
  | cons a p ih => simp [ev₂,ev_scale,ih,val]; ring

lemma map_eval (a : P) (p : Poly) : ev₂ u v (p.map (mul a)) = ev v a * ev₂ u v p := by
  induction p with
  | nil => simp [ev₂]
  | cons b p ih => simp only [List.map_cons,ev₂,ev_mul,ih]; ring

lemma mul_eval (a b : Poly) : ev₂ u v (mul₂ a b) = ev₂ u v a * ev₂ u v b := by
  induction a with
  | nil => simp [ev₂,mul₂]
  | cons a p ih => simp only [mul₂,sum_eval,map_eval,ev₂,ev,ih]; ring

lemma total_eval (n : ℕ) (f : Fin n → Poly) :
    ev₂ u v (total₂ n f) = ∑ i, ev₂ u v (f i) := by
  induction n with
  | zero => simp [ev₂,total₂]
  | succ n ih => rw [total₂,sum_eval,ih,Fin.sum_univ_succ]

theorem det_eval (n : ℕ) (M : Table₂ n) : ev₂ u v (det₂ n M) = (mat u v M).det := by
  induction n with
  | zero => simp [det₂,ev₂,ev,val]
  | succ n ih =>
    rw [det₂,total_eval,Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_eval,scale_eval,ih]
    push_cast
    rfl

variable (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
include hu hv
lemma upper_eval (p : Poly) : ‖ev₂ u v p‖ ≤ (budget₂ p : ℝ) := by
  induction p with
  | nil => simp [ev₂,budget₂]
  | cons a p ih =>
    rw [ev₂,budget₂,Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add (budget_bound v hv a) ?_)
    rwa [norm_mul,hu,one_mul]

lemma lower_eval (p : Poly) (i j : ℕ) : (lower₂ p i j : ℝ) ≤ ‖ev₂ u v p‖ := by
  induction p generalizing i with
  | nil => simp [lower₂,ev₂]
  | cons a p ih =>
    have h : ‖u*ev₂ u v p‖ = ‖ev₂ u v p‖ := by rw [norm_mul,hu,one_mul]
    rw [ev₂]
    cases i with
    | zero =>
      have h₁ := norm_sub_le (ev v a + u*ev₂ u v p) (u*ev₂ u v p)
      rw [add_sub_cancel_right,h] at h₁
      simp only [lower₂,Int.cast_sub,Int.cast_natCast]
      linarith [upper_eval u v hu hv p,lower_bound v hv a j]
    | succ i =>
      have h₁ := norm_sub_le (ev v a + u*ev₂ u v p) (ev v a)
      rw [add_sub_cancel_left,h] at h₁
      simp only [lower₂,Int.cast_sub,Int.cast_natCast]
      linarith [ih i,budget_bound v hv a]

theorem nonzero {n : ℕ} (M : Table₂ n) (i j : ℕ) (h : 0 < lower₂ (det₂ n M) i j) :
    (mat u v M).det ≠ 0 := by
  rw [← det_eval,← norm_pos_iff]
  exact lt_of_lt_of_le (by exact_mod_cast h) (lower_eval u v hu hv _ i j)
end
end Wave3.MixedHessian.Bi
