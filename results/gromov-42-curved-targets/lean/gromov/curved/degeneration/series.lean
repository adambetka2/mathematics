module

public import gromov.curved.degeneration.gain

@[expose] public section

/-! An infinite sequence of new relations, disjoint in their variables, independent at the smaller prime and with a diagonal Jacobian at the larger prime. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

theorem independent_rates [Algebra ℝ K] (x : ℕ → K) (δ : ℕ → Derivation ℚ K K)
    (hc : ∀ i r, δ i (algebraMap ℝ K r) = 0)
    (h : ∀ i j, j < i → δ i (x j) = 0) (hn : ∀ i, δ i (x i) ≠ 0) :
    AlgebraicIndependent ℝ x := by
  apply algebraicIndependent_iff.mpr
  intro f
  suffices hh : ∀ k (g : MvPolynomial ℕ ℝ), g.totalDegree < k → aeval x g = 0 → g = 0 from
    hh _ _ (Nat.lt_succ_self _)
  clear f
  intro k
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
    intro g hg he
    by_cases hz : g.vars.Nonempty
    · let i := g.vars.max' hz
      have hi : i ∈ g.vars := Finset.max'_mem _ _
      have hv : ∀ j ∈ g.vars, j ∈ insert i (Set.Iio i) := by
        intro j hj
        exact Set.mem_insert_iff.mpr (eq_or_lt_of_le (Finset.le_max' _ _ hj))
      have ht := singleton_rate (p := (aeval x).toRingHom) (δ := δ i)
        (S := Set.Iio i) (fun j hj => by simpa using h i j hj)
        (fun r => by simpa using hc i r) (lt_irrefl i) hv
      change δ i (aeval x g) = aeval x (pderiv i g) * δ i (aeval x (X i : MvPolynomial ℕ ℝ)) at ht
      rw [he,map_zero,aeval_X] at ht
      have hlt := drop_total hi
      exact (used hi (ih _ (by omega) ((mul_eq_zero.mp ht.symm).resolve_right (hn i)))).elim
    have hh := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hz)
    rw [hh,aeval_C] at he
    rw [hh,(map_eq_zero_iff _ (algebraMap ℝ K).injective).mp he,map_zero]

def Sequence (p : Pol n q →+* K) (P : Ideal (Pol n q)) : Prop :=
  letI : Algebra ℝ K := (p.comp C).toAlgebra
  ∃ (f : ℕ → Pol n q) (j : ℕ → Component q × MI q),
    AlgebraicIndependent ℝ (fun i => p (f i)) ∧
    (∀ i, f i ∈ P ∧ pderiv (.inr (j i)) (f i) ∉ P ∧
      ∀ a ∈ (f i).vars, a ∉ E ∧ ∃ k, a = Sum.inr k) ∧
    (∀ i l, i ≠ l → Disjoint (f i).vars (f l).vars) ∧
    ∀ i l, i ≠ l → pderiv (.inr (j i)) (f l) = 0

theorem sequence (hP : P.IsPrime) (hb : Bounded P) (hl : RingHom.ker p ≤ P)
    (hu : ¬Bounded (RingHom.ker p)) : Sequence E p P := by
  classical
  choose F J D h using fun A => gain A hP hb hl hu
  let B : ℕ → Finset (Address n q) := Nat.rec E fun _ s => s ∪ (F s).vars
  have hm : Monotone B := monotone_nat_of_le_succ (fun i => Finset.subset_union_left)
  have he (i) : E ⊆ B i := hm (Nat.zero_le i)
  have hv (i l : ℕ) (hil : i < l) : (F (B i)).vars ⊆ B l :=
    fun _ ha => hm (show i + 1 ≤ l from hil) (Finset.mem_union.mpr (Or.inr ha))
  have hd (i l : ℕ) (hil : i < l) : Disjoint (F (B i)).vars (F (B l)).vars :=
    Finset.disjoint_left.mpr fun a ha hk => ((h (B l)).2.2.1 a hk).1 (hv i l hil ha)
  have hd' (i l : ℕ) (hil : i ≠ l) : Disjoint (F (B i)).vars (F (B l)).vars :=
    (lt_or_gt_of_ne hil).elim (hd i l) (fun h => (hd l i h).symm)
  let _ : Algebra ℝ K := (p.comp C).toAlgebra
  refine ⟨F ∘ B,J ∘ B,?_,?_,hd',?_⟩
  · apply independent_rates _ (D ∘ B)
    · exact fun i r => (h (B i)).2.2.2.1 (C r) (by simp)
    · exact fun i l hli => (h (B i)).2.2.2.1 _ (fun _ ha => hv l i hli ha)
    exact fun i => (h (B i)).2.2.2.2
  · intro i
    exact ⟨(h (B i)).1,(h (B i)).2.1,fun a ha =>
      ⟨fun hi => ((h (B i)).2.2.1 _ ha).1 (he i hi),((h (B i)).2.2.1 _ ha).2⟩⟩
  intro i l hil
  apply pderiv_eq_zero_of_notMem_vars
  exact Finset.disjoint_left.mp (hd' i l hil) (NewRelation.fresh _ (h (B i)))

end Gromov.Curved.Conormal.Degeneration
end
