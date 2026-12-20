import wave3.weighted_powers.proof

open Wave3 Wave3.Weighted
-- Unpack arbitrary coordinate arrays independently of the power basis.
example {n p : ℕ} (hp : 3 ≤ p) (a : (Fin p → Fin n) → Space ℂ n → ℂ)
    (ha : ∀ i x, AnalyticAt ℂ (a i) x) :
    ∃ (m : ℕ) (f : Fin m → Space ℂ n → ℂ), (∀ j x, AnalyticAt ℂ (f j) x) ∧
      ∀ x v : Space ℂ n, ∑ j, (fderiv ℂ (f j) x v) ^ p =
        ∑ i : Fin p → Fin n, a i x * ∏ k, v (i k) := by
  let T (w : Space ℂ n × Space ℂ n) :=
    ∑ i : Fin p → Fin n, a i w.1 * ∏ k, w.2 (i k)
  have ht : T ∈ tensors (entire n) p := by
    let l (i : Fin p → Fin n) (k : Fin p) (v : Space ℂ n) := v (i k)
    have h (i : Fin p → Fin n) (s : Finset (Fin p)) :
        (∏ k ∈ s, l i k) ∈ powers (covectors ℂ n) s.card := by
      induction s using Finset.induction_on with
      | empty => simpa using atom (covectors ℂ n).zero_mem 0
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.add_comm]
        exact combine (linear (f := l i k) ⟨ContinuousLinearMap.proj (i k),rfl⟩) ih
    have eq : T = ∑ i, term (a i) (∏ k, l i k) := by
      funext w
      simp [T,term,l,Finset.sum_apply,Finset.prod_apply]
    rw [eq]
    apply Submodule.sum_mem
    intro i _
    exact pureTerm (A := entire n) (ha i) (by simpa using h i Finset.univ)
  have deg : 2 ≤ p := by omega
  obtain ⟨m,f,hf,_,he⟩ := realize (fun c => IsAlgClosed.exists_pow_nat_eq c (by omega))
    (expand (entire_closed n) deg ht)
  exact ⟨m,f,hf,he⟩

#print axioms Wave3.Weighted.complex_polynomial
#print axioms Wave3.Weighted.complex_entire
#print axioms Wave3.Weighted.real_polynomial
#print axioms Wave3.Weighted.even_obstruction
