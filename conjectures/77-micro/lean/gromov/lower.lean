module

public import gromov.partial_result

@[expose] public section

/-! The lower bound stated solely with real smooth functions, partial derivatives
and lists of coefficient terms. All infinite jet constructions are internal
to the proof. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff

namespace Gromov.Jets.RealChart

variable {n q : ℕ} {O : Set (Space n)} {p : O}

/-- One term a(x) ∂_{i₁} ⋯ ∂_{iₘ} h_{jk}. The empty list has order zero. -/
structure Term (p : O) where
  coeff : O → ℝ
  regular : Smooth p coeff
  indices : List (Fin n)
  component : SymSlot n

def row (p : O) (terms : List (Term p)) (h : SymSlot n → O → ℝ) (x : O) : ℝ :=
  (terms.map (fun t => t.coeff x * iterD p t.indices (h t.component) x)).sum

def translate (hO : IsOpen O) : List (Term p) → Formula (calculus p) (SymSlot n)
  | [] => .zero
  | t :: ts => .add (.term t.component (order t.indices) (lift p t.coeff)
      (lift_regular t.regular hO)) (translate hO ts)

theorem translate_row (hO : IsOpen O) (terms : List (Term p))
    {z : O → Jet n (SymSlot n) ℝ} (hz : Holonomic (calculus p) z) (x : O) :
    (translate hO terms).value x (z x) = row p terms (fun t y => z y t 0) x := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [translate, Formula.value, lift_zero t.regular hO, ih, row,
      List.map_cons, List.sum_cons, test_word hz]

theorem lift_first {f : O → ℝ} (hO : IsOpen O) (hf : Smooth p f) (i : Fin n) (x : O) :
    lift p f x (unitMI i) = partialD p i f x := by
  have e : order [i] = unitMI i := by
    rw [order_cons, show order ([] : List (Fin n)) = 0 by funext j; simp [order], zero_add]
  rw [← e, lift_word hf hO]
  rfl

/-- The linearization of the Euclidean metric evaluated on a variation Y. -/
def linearMetric (p : O) (X Y : Fin q → O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  ∑ r, (partialD p i (X r) x * partialD p j (Y r) x +
        partialD p j (X r) x * partialD p i (Y r) x)

/-- Every ordinary differential right inverse forces q > n(n+1)/2.
Here p witnesses that O is nonempty and gives an arbitrary extension outside O.
The derivatives are computed at interior points only. -/
theorem necessary_dimension (hO : IsOpen O) (p : O) (hn : 0 < n)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (R : Fin q → List (Term p))
    (right : ∀ h : SymSlot n → O → ℝ, (∀ t, Smooth p (h t)) → ∀ x i j,
      linearMetric p X (fun r => row p (R r) h) x i j = h (Sym2.mk i j) x) :
    n * (n+1) / 2 < q := by
  by_contra! hq
  apply no_metric_inverse hO p hn hq (liftAll p X) (lift_holonomic hO hX)
  refine ⟨fun r => translate hO (R r), ?_⟩
  intro z hz x i j
  let h : SymSlot n → O → ℝ := fun t y => z y t 0
  have he (r : Fin q) : applyFormula (fun k => translate hO (R k)) z r = row p (R r) h :=
    funext (translate_row hO (R r) hz)
  have ex (r : Fin q) (l : Fin n) :
      liftAll p X x r (unitMI l) = partialD p l (X r) x := lift_first hO (hX r) l x
  simp only [he, ex]
  exact right h (fun t => hz.regular t 0) x i j

/-- The lower half of sharpness. No immersion or genericity assumptions. -/
theorem impossible_at_or_below (hO : IsOpen O) (p : O) (hn : 0 < n)
    (hq : q ≤ n * (n+1) / 2) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r)) :
    ¬∃ R : Fin q → List (Term p), ∀ h : SymSlot n → O → ℝ,
      (∀ t, Smooth p (h t)) → ∀ x i j,
      linearMetric p X (fun r => row p (R r) h) x i j = h (Sym2.mk i j) x := by
  rintro ⟨R, right⟩
  exact (not_lt_of_ge hq) (necessary_dimension hO p hn X hX R right)

theorem four_dimensional {O' : Set (Space 4)} (hO : IsOpen O') (p' : O') (hq : q ≤ 10)
    (X : Fin q → O' → ℝ) (hX : ∀ r, Smooth p' (X r)) :
    ¬∃ R : Fin q → List (Term p'), ∀ h : SymSlot 4 → O' → ℝ,
      (∀ t, Smooth p' (h t)) → ∀ x i j,
      linearMetric p' X (fun r => row p' (R r) h) x i j = h (Sym2.mk i j) x :=
  impossible_at_or_below hO p' (by decide) hq X hX

end Gromov.Jets.RealChart
end
