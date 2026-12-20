import wave3.homotopy_classes.proof
open Wave3.Classes Wave3.FreeTori
open scoped ContDiff

example (n : ℕ) (hn : 2 ≤ n) :
    ∃ σ : Fin (n * (n + 3) / 2) → Slot (Fin n),
      (∀ i, ∃ l, σ l = .inl i) ∧ (∀ i j, ∃ l, σ l = .inr (i,j) ∨ σ l = .inr (j,i)) :=
  (deLeo n hn).1

example (n q : ℕ) (hn : 2 ≤ n) (hq : q = n*(n+3)/2)
    (σ : Fin q → Slot (Fin n)) (h₁ : ∀ i, ∃ l, σ l = .inl i)
    (h₂ : ∀ i j, ∃ l, σ l = .inr (i,j) ∨ σ l = .inr (j,i))
    (A : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hp : ∀ i x, A (x + (2*Real.pi) • e i) = A x)
    (hd : ∀ x, (A x).det ≠ 0) :
    ∃ F : Fin q → (Fin n → ℝ) → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧
      (∀ j i x, F j (x + (2*Real.pi) • e i) = F j x) ∧
      (∀ x (g : Fin n → ℝ) (b : Fin n → Fin n → ℝ), (∀ i j, b i j = b j i) →
        ∃ c : Fin q → ℝ,
          (∀ i, ∑ l, c l * fderiv ℝ (F l) x (e i) = g i) ∧
          ∀ i j, ∑ l, c l * fderiv ℝ (fun y => fderiv ℝ (F l) y (e j)) x (e i) = b i j) ∧
      ∃ h : Time → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ,
        Continuous (Function.uncurry h) ∧ (∀ t x, (h t x).det ≠ 0) ∧
        (∀ t i x, h t (x + (2*Real.pi) • e i) = h t x) ∧ h 0 = A ∧
        ∀ x r k, h 1 x r k =
          Sum.elim (fun i => fderiv ℝ (F r) x (e i))
            (fun p => fderiv ℝ (fun y => fderiv ℝ (F r) y (e p.2)) x (e p.1)) (σ k) := by
  subst q
  obtain ⟨F,hF,m,hm,dm,pm,m₀,m₁⟩ := (deLeo n hn).2 σ ⟨h₁,h₂⟩ A
    ⟨fun i j => ⟨ha i j,fun k x => by simp only [hp]⟩,hd⟩
  refine ⟨F,fun j => (hF.regular j).smooth,fun j => (hF.regular j).period,
    hF.onto,m,hm,dm,pm,m₀,?_⟩
  intro x r k
  rw [m₁]
  simp only [frame,Matrix.of_apply]
  cases σ k <;> rfl

#print axioms Wave3.Classes.circuit_even
#print axioms Wave3.Classes.deform_twist
#print axioms Wave3.Classes.three
#print axioms Wave3.Classes.all_orders
#print axioms Wave3.Classes.deLeo
