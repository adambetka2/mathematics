import wave3.local_embedding.proof
open Wave3.Long Matrix

example : (Wave3.Long.cast seed).PosSemidef ∧
    (Wave3.Long.cast seed).rank = 6 ∧
    (∀ x, Wave3.Long.cast seed *ᵥ x = 0 ↔
      ∃ z, (Wave3.Long.cast quadrics)ᵀ *ᵥ z = x) :=
  ⟨gram.2.2.1,rank_six,nullspace⟩

example : Function.Surjective (Wave3.Long.cast gauss).mulVec ∧
    ∀ x, Wave3.Long.cast gauss *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • weights :=
  ⟨onto,line⟩

example (u : Fin 4 → ℂ) (h : u ≠ 0) :
    fderiv ℂ (fun y => (jacobian y).det) u ≠ 0 :=
  fun hz => h (regular u hz)

#print axioms Wave3.Long.gram
#print axioms Wave3.Long.regular
#print axioms Wave3.Long.certificate
