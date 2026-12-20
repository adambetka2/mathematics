module

public import gromov.formula
public import gromov.real_chart

@[expose] public section

/-! No finite-order differential inverse at or below the square dimension.
The hypothesis on the putative inverse is an equation of ordinary values,
with real derivatives taken *after* applying the candidate formula. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

variable {n q : ℕ} {U K : Type} [Field K] {C : Calculus n U K}

lemma coefficient_field {X : U → Jet n (Fin q) K} (hX : Holonomic C X)
    (r : Fin q) (i : Fin n) : ScalarField C (fun y => delta i (X y r)) :=
  ScalarField.delta (f := fun y => X y r)
    ⟨fun a => hX.regular r a, fun j a => hX.deriv j r a⟩ i

theorem metric_row {X : U → Jet n (Fin q) K} (hX : Holonomic C X)
    (i j : Fin n) (F : Finset (Fin q)) :
    ∃ p : Formula C (Fin q), ∀ (x : U) (z : Jet n (Fin q) K),
      p.value x z = ∑ r ∈ F, (X x r (unitMI i) * z r (unitMI j) +
                               X x r (unitMI j) * z r (unitMI i)) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨.zero, by simp [Formula.value]⟩
  | @insert r F hr ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.add (.add (.term r (unitMI j) _ (coefficient_field hX r i))
        (.term r (unitMI i) _ (coefficient_field hX r j))) p, ?_⟩
    intro x z
    rw [Finset.sum_insert hr, ← hp]
    simp [Formula.value, delta]

theorem metric_system {X : U → Jet n (Fin q) K} (hX : Holonomic C X) :
    ∃ p : SymSlot n → Formula C (Fin q), Linearizes X (Formula.system p) := by
  have hex : ∀ t : SymSlot n, ∃ p : Formula C (Fin q), ∀ x z,
      p.value x z = variation (X x) z t.out.1 t.out.2 :=
    fun t => metric_row hX t.out.1 t.out.2 Finset.univ
  choose p hp using hex
  refine ⟨p, ?_⟩
  intro x z i j
  rw [Formula.system_value, hp]
  have h := Sym2.mk_fst_out_snd_out (Sym2.mk i j)
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _

/-- Application of an ordinary finite sum of coefficients times derivatives.
No jet action on the output occurs in this definition. -/
def applyFormula (R : Fin q → Formula C (SymSlot n)) (z : U → Jet n (SymSlot n) K)
    (r : Fin q) (x : U) : K := (R r).value x (z x)

/-- The smooth right-inverse equation on the coordinate chart. -/
def Splits (C : Calculus n U K) (X : U → Jet n (Fin q) K)
    (R : Fin q → Formula C (SymSlot n)) : Prop :=
  ∀ z, Holonomic C z → ∀ x i j,
    (∑ r, (X x r (unitMI i) * C.d j (applyFormula R z r) x +
           X x r (unitMI j) * C.d i (applyFormula R z r) x)) = z x (Sym2.mk i j) 0

/-- Works over any characteristic-zero calculus admitting centered coordinates. -/
theorem sharp_lower [CharZero K] [Nonempty U] (E : Coordinates C) (hn : 0 < n)
    {X : U → Jet n (Fin q) K} (hX : Holonomic C X)
    {R : Fin q → Formula C (SymSlot n)} (hR : Splits C X R) : slots n < q := by
  obtain ⟨d, hd⟩ := metric_system hX
  have hr := Formula.system_prolonged E R
  apply metric_threshold_on_fields E hn X hd (Formula.system_prolonged E d) hr
  intro z hz x i j
  have h (r : Fin q) (l : Fin n) :
      Formula.system R x (z x) r (unitMI l) = C.d l (applyFormula R z r) x := by
    have e := (hr.holonomic hz).deriv l r 0 x
    simp only [Formula.system_value, zero_add] at e
    exact e.symm
  unfold variation
  simp only [h]
  exact hR z hz x i j

namespace RealChart

/-- C, in ordinary coordinates. Every element of Formula is a finite sum of
smooth scalar coefficients times ordinary partial derivatives. Holonomic fields
store a smooth value and its consistent real partial derivatives at every order.
No prolongation or formal jet inverse is assumed. -/
theorem no_metric_inverse {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (hn : 0 < n) (hq : q ≤ n*(n+1)/2)
    (X : O → Jet n (Fin q) ℝ) (hX : Holonomic (calculus p) X) :
    ¬∃ R : Fin q → Formula (calculus p) (SymSlot n),
        ∀ z, Holonomic (calculus p) z → ∀ x i j,
          (∑ r, (X x r (unitMI i) * partialD p j (applyFormula R z r) x +
                 X x r (unitMI j) * partialD p i (applyFormula R z r) x)) =
            z x (Sym2.mk i j) 0 := by
  rintro ⟨R, hR⟩
  have : Nonempty O := ⟨p⟩
  exact (not_lt_of_ge hq) (sharp_lower (frame hO p) hn hX (R := R) hR)

end RealChart
end Gromov.Jets
end
