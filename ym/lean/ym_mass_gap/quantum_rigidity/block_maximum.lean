import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification

/-! Weighted maximum principle for oscillations of a block Poisson solution. -/
namespace YMMassGap.QuantumRigidity.BlockMaximum

theorem bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (v w : ι → ℝ) (N : ι → Finset ι) (D : ι → ℝ)
    {q b c : ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 < w i)
    (hb : 0 ≤ b) (hsmall : q*b < 1)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ q)
    (hlocal : ∀ i j, j ∈ N i → w i ≤ b * w j)
    (hstep : ∀ i m, 0 ≤ m → (∀ j ∈ N i, v j ≤ m) →
      w i * v i ≤ c + w i * (D i * m)) :
    ∀ i, w i * v i ≤ c / (1 - q*b) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => w i * v i) Finset.univ_nonempty
  let M := w k * v k
  have hm : 0 ≤ M := mul_nonneg (hw k).le (hv k)
  have he : ∀ i, w i * v i ≤ M := fun i => hk i (Finset.mem_univ _)
  have hs := hstep k (b*M / w k) (by have := hw k; positivity) (by
    intro j hj
    apply (le_div_iff₀ (hw k)).2
    calc v j * w k ≤ v j * (b * w j) := mul_le_mul_of_nonneg_left (hlocal k j hj) (hv j)
      _ = b * (w j * v j) := by ring
      _ ≤ b * M := mul_le_mul_of_nonneg_left (he j) hb)
  have hid : w k * (D k * (b*M / w k)) = D k * (b*M) := by
    have := hw k
    field_simp
  rw [hid] at hs
  intro i
  apply (he i).trans
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).2
  change M ≤ _ at hs
  nlinarith [mul_le_mul_of_nonneg_right (hD k).2 (mul_nonneg hb hm)]

#print axioms bound
end YMMassGap.QuantumRigidity.BlockMaximum
