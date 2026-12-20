import wave3.killing_data.proof
open Wave3.KID

example (Λ : ℝ) : ∃ z, Vacuum Λ z ∧ Excludes Λ z :=
  ⟨seed Λ,seed_vacuum Λ,excludes (seed_score Λ)⟩

example (Λ : ℝ) : ∃ D : Set Data, IsOpen D ∧
    (∀ z ∈ D, ∀ w : Fin 10 → ℝ,
      (∀ i j, lie Λ z w i j = 0) → (∀ a i j, curl Λ z w a i j = 0) → w = 0) ∧
    ∀ z, Vacuum Λ z → z ∈ closure (D ∩ {y | Vacuum Λ y}) := by
  obtain ⟨D,hd,hk,h⟩ := generic Λ
  exact ⟨D,hd,fun z hz w h₁ h₂ => hk z hz w ⟨h₁,h₂⟩,h⟩

#print axioms Wave3.KID.seed_vacuum
#print axioms Wave3.KID.seed_score
#print axioms Wave3.KID.vacuum_path
#print axioms Wave3.KID.generic
