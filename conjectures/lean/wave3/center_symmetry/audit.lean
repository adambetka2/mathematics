import wave3.center_symmetry.proof
open Wave3.Center YMMassGap YMMassGap.Strings Filter

example (β : ℝ) (N : ℕ) (hn : 1 ≤ N)
    (hs : ∀ δ μ, SlabGibbs (wilson β N) δ μ →
      ∀ f : Obs, Continuous f → mean μ (f ∘ flip) = mean μ f) :
    ∃ V : ℕ → ℝ, Tendsto V atTop atTop ∧ ∀ μ, Bulk (wilson β N) μ →
      ∀ R T : ℕ, 1 ≤ R → R ≤ T →
        |mean μ (fun U => 2 * rectWilsonLoopZ4 R T U)| ≤ Real.exp (-(V R) * T) :=
  fundamental β hn hs

#print axioms Wave3.Center.fundamental
#print axioms Wave3.Center.wilson_mean
#print axioms Wave3.Center.wilson_partition_pos
#print axioms Wave3.Center.slab_exists

example (β : ℝ) (N : ℕ) (hn : 1 ≤ N) (hs : Unbroken (wilson β N)) :
    ∃ V : ℕ → ℝ, Tendsto V atTop atTop ∧ ∀ μ, DLR β μ →
      ∀ R T : ℕ, 1 ≤ R → R ≤ T →
        |mean μ (fun U => 2 * rectWilsonLoopZ4 R T U)| ≤ Real.exp (-(V R) * T) := by
  obtain ⟨V,hV,b⟩ := fundamental β hn hs
  exact ⟨V,hV,fun μ h => b μ (h.bulk N)⟩
#print axioms Wave3.Center.DLR.bulk
