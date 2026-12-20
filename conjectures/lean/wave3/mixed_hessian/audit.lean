import wave3.mixed_hessian.proof
open Wave3.MixedHessian
open scoped ContDiff
example : ∃ f : Fin 4 ⊕ Fin 5 → ((Fin 3 ⊕ Fin 3) → ℝ) → ℝ,
    (∀ i, ContDiff ℝ ∞ (f i)) ∧
    (∀ i j x, f i (x + (2*Real.pi) • Pi.single j (1:ℝ)) = f i x) ∧
    ∀ (c : (Fin 4 ⊕ Fin 5) ≃ Fin 3 × Fin 3) x,
      (Matrix.of fun i j => fderiv ℝ
        (fun z => fderiv ℝ (f i) z (Pi.single (Sum.inr (c j).2) 1)) x
        (Pi.single (Sum.inl (c j).1) 1)).det ≠ 0 := by
  obtain ⟨f,hf,hd⟩ := cross_free_three
  exact ⟨f,fun i => (hf i).smooth,fun i => (hf i).period,hd⟩
#print axioms Wave3.MixedHessian.cross_free_three
