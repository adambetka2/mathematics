import homotopy_classes.smooth_homotopy
open Wave3.Classes Wave3.FreeTori
open scoped ContDiff

/-- Independent expanded audit: every smooth `2π`-periodic invertible formal frame
at the critical dimension `q = n(n+3)/2` (`n ≥ 2`) is connected to the jet frame of
a smooth `2π`-periodic free map by a globally `C^∞` `2π`-periodic invertible homotopy
`h : ℝ × (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ` matching the exact smooth endpoints
at `t = 0` and `t = 1`. -/
example (n q : ℕ) (hn : 2 ≤ n) (hq : q = n * (n + 3) / 2)
    (σ : Fin q → Slot (Fin n)) (h₁ : ∀ i, ∃ l, σ l = .inl i)
    (h₂ : ∀ i j, ∃ l, σ l = .inr (i, j) ∨ σ l = .inr (j, i))
    (A : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hp : ∀ i x, A (x + (2 * Real.pi) • e i) = A x)
    (hd : ∀ x, (A x).det ≠ 0) :
    ∃ F : Fin q → (Fin n → ℝ) → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧
      (∀ j i x, F j (x + (2 * Real.pi) • e i) = F j x) ∧
      (∀ x (g : Fin n → ℝ) (b : Fin n → Fin n → ℝ), (∀ i j, b i j = b j i) →
        ∃ c : Fin q → ℝ,
          (∀ i, ∑ l, c l * fderiv ℝ (F l) x (e i) = g i) ∧
          ∀ i j, ∑ l, c l * fderiv ℝ (fun y => fderiv ℝ (F l) y (e j)) x (e i) = b i j) ∧
      ∃ h : ℝ × (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ,
        (∀ r k, ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => h p r k)) ∧
        (∀ t x, (h (t, x)).det ≠ 0) ∧
        (∀ t i x, h (t, x + (2 * Real.pi) • e i) = h (t, x)) ∧
        (∀ x, h (0, x) = A x) ∧
        ∀ x r k, h (1, x) r k =
          Sum.elim (fun i => fderiv ℝ (F r) x (e i))
            (fun p => fderiv ℝ (fun y => fderiv ℝ (F r) y (e p.2)) x (e p.1)) (σ k) := by
  subst q
  obtain ⟨F, hF, h, hs, hdet, hper, h0, h1⟩ := (smooth_deLeo n hn).2 σ ⟨h₁, h₂⟩ A
    ⟨fun i j => ⟨ha i j, fun k x => by simp only [hp]⟩, hd⟩
  refine ⟨F, fun j => (hF.regular j).smooth, fun j => (hF.regular j).period,
    hF.onto, h, hs, hdet, hper, h0, ?_⟩
  intro x r k
  rw [h1 x]
  simp only [frame, Matrix.of_apply]
  cases σ k <;> rfl

#print axioms Wave3.Classes.smooth_approx_periodic
#print axioms Wave3.Classes.smooth_of_deforms
#print axioms Wave3.Classes.deforms_of_smooth
#print axioms Wave3.Classes.formal_frame
#print axioms Wave3.Classes.smooth_all_orders
#print axioms Wave3.Classes.smooth_deLeo
