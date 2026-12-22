import DPColoring.Products
open Polynomial
namespace DP
noncomputable section
open scoped Classical
variable {q : ℕ}

structure Expansion where
  forest : Polynomial ℝ
  squares : List Block
  odd : ∀ b ∈ squares, ¬ balanced b
  someSquare : 1 ≤ squares.length
  rest : List Term

def evalTerms (p : Cover q) (ts : List Term) : ℝ :=
  (ts.map fun t => t.sign * product p t.blocks).sum
def termPoly (ts : List Term) : Polynomial ℝ :=
  (ts.map fun t => C t.sign * ideal t.blocks).sum
def squaresValue (p : Cover q) (bs : List Block) : ℝ :=
  (bs.map (weight p)).sum

def Expansion.value (A : Expansion) (p : Cover q) : ℝ :=
  A.forest.eval (q : ℝ) + D p * (q : ℝ)^17 +
    squaresValue p A.squares * (q : ℝ)^16 + evalTerms p A.rest

def Expansion.baseline (A : Expansion) := A.forest + termPoly A.rest

theorem terms_error (p : Cover q) (ht : p 64 = 1) (hq : 1 ≤ (q : ℝ)) (ts : List Term) :
    |evalTerms p ts - (termPoly ts).eval (q : ℝ)| ≤ ts.length * err p := by
  induction ts with
  | nil => simp [evalTerms,termPoly]
  | cons t ts ih =>
    simp only [evalTerms,termPoly,List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,
      List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [add_sub_add_comm, add_mul,one_mul,add_comm (_ * err p)]
    exact (abs_add_le _ _).trans (add_le_add (term_bound p ht hq t) ih)

theorem squares_error (p : Cover q) (ht : p 64 = 1)
    (bs : List Block) (h : ∀ b ∈ bs, ¬ balanced b) :
    |squaresValue p bs - bs.length * F p| ≤ bs.length * (2*D p) := by
  induction bs with
  | nil => simp [squaresValue]
  | cons b bs ih =>
    specialize ih (fun c hc => h c (by simp [hc]))
    simp only [squaresValue,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at *
    rw [add_comm (_ : ℝ) 1,add_mul,one_mul,add_sub_add_comm,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add (odd_error p ht b (h b (by simp))) ih)

theorem exact_even (A : Expansion) (hq : 1 ≤ (q : ℝ)) (p : Cover q)
    (ht : p 64 = 1) (hd : D p = 0) (hf : F p = 0) :
    A.value p = A.baseline.eval (q : ℝ) := by
  have hh := terms_error p ht hq A.rest
  have hs := squares_error p ht A.squares A.odd
  simp [err,hd,hf] at hh hs
  simp [Expansion.value,Expansion.baseline,hd,hs,sub_eq_zero.mp hh]

def Expansion.cut (A : Expansion) : ℕ := 1 + 2*A.squares.length + 34*A.rest.length

theorem separation (A : Expansion) (hq : A.cut ≤ q) (p : Cover q)
    (ht : p 64 = 1) :
    A.baseline.eval (q : ℝ) + D p * (q : ℝ)^16 + F p * (q : ℝ)^15 ≤ A.value p := by
  unfold Expansion.cut at hq
  have hqr : (1:ℝ) + 2*A.squares.length + 34*A.rest.length ≤ q := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hl : (1:ℝ) ≤ A.squares.length := by exact_mod_cast A.someSquare
  have hs := (abs_le.mp (squares_error p ht A.squares A.odd)).1
  have hr := (abs_le.mp (terms_error p ht hq1 A.rest)).1
  have hd := D0 p
  have hf := F0 p
  have hgap : (1:ℝ)+16*A.rest.length ≤ A.squares.length * (q : ℝ) := by
    have hu : 0 ≤ (A.squares.length:ℝ) := Nat.cast_nonneg _
    have hv : 0 ≤ (A.rest.length:ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold err at hr
  unfold Expansion.baseline Expansion.value
  rw [eval_add]
  linarith only [hr, mul_le_mul_of_nonneg_right hs (show 0 ≤ (q:ℝ)^16 by positivity),
    mul_le_mul_of_nonneg_right hqr (show 0 ≤ D p * (q : ℝ)^16 by positivity),
    mul_le_mul_of_nonneg_right hgap (show 0 ≤ F p * (q : ℝ)^15 by positivity)]

theorem strict_odd (A : Expansion) (hq : A.cut ≤ q) (ho : q % 2 = 1)
    (p : Cover q) (ht : p 64 = 1) : A.baseline.eval (q : ℝ) < A.value p := by
  have hd := D0 p
  have hf := F0 p
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hh := separation A hq p ht
  by_cases h : D p = 0
  · have hpos : 0 < F p := by
      have hh : defect p = 0 := by exact_mod_cast (show (defect p : ℝ) = 0 from h)
      have hh' : (fixed p).card ≠ 0 := fun h' => by have := parity p ht hh h'; omega
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh')
    rw [h,zero_mul,add_zero] at hh
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hh
  · have hpos := lt_of_le_of_ne hd (Ne.symm h)
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (show 0 < D p * (q:ℝ)^16 by positivity))
      ((le_add_of_nonneg_right (by positivity)).trans hh)

def EventuallyPolynomial (A : Expansion) : Prop :=
  ∃ (P : Polynomial ℝ) (N : ℕ), ∀ q ≥ N,
    IsLeast {z : ℝ | ∃ p : Cover q, p 64 = 1 ∧ A.value p = z} (P.eval (q : ℝ))

theorem not_eventually_polynomial (A : Expansion) : ¬ EventuallyPolynomial A := by
  rintro ⟨P,N,h⟩
  let k := N + A.cut
  have hEven (q : ℕ) (hq : k ≤ q) (h0 : q % 2 = 0) :
      P.eval (q : ℝ) = A.baseline.eval (q : ℝ) := by
    have hqn : N ≤ q := by unfold k at hq; omega
    have hqc : A.cut ≤ q := by unfold k at hq; omega
    have hq1 : (1:ℝ) ≤ q := by
      unfold Expansion.cut at hqc
      exact_mod_cast (show 1 ≤ q by omega)
    obtain ⟨p,hp,he⟩ := (h q hqn).1
    apply le_antisymm
    · exact (h q hqn).2 ⟨model q,model_frame q,exact_even A hq1 _ (model_frame q)
        (by simp [D, model_defect]) (by simp [F, model_fixed h0])⟩
    · rw [← he]
      have hd := D0 p
      have hf := F0 p
      exact le_trans ((le_add_of_nonneg_right (by positivity :
        0 ≤ D p * (q : ℝ)^16)).trans (le_add_of_nonneg_right (by positivity)))
        (separation A hqc p hp)
  have same : P = A.baseline := by
    let f : ℕ → ℝ := fun i => ((2*(k+i) : ℕ) : ℝ)
    have inj : Function.Injective f := by
      intro i j hij
      unfold f at hij
      have := Nat.cast_injective (R:=ℝ) hij
      omega
    apply P.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    exact hEven (2*(k+i)) (by omega) (by omega)
  obtain ⟨p,hp,he⟩ := (h (2*k+1) (by unfold k; omega)).1
  rw [same] at he
  exact (strict_odd A (by unfold k; omega) (by omega) p hp).ne he.symm

end
end DP
