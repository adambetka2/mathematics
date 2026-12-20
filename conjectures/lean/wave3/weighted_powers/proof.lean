module
public import wave3.weighted_powers.algebra

@[expose] public section
noncomputable section
namespace Wave3.Weighted
variable {K : Type} [NontriviallyNormedField K] (n : ℕ)

theorem polynomial_closed : Closed (polynomials K n) := by
  let A := polynomials K n
  have hc (c : K) : (fun _ : Space K n => c) ∈ A := A.algebraMap_mem c
  have H (f : Space K n → K) (h : f ∈ polynomials K n) :
      Differentiable K f ∧ ∀ v, (fun x => fderiv K f x v) ∈ A := by
    induction h using Algebra.adjoin_induction with
    | mem l hl =>
      obtain ⟨L,rfl⟩ := hl
      refine ⟨L.differentiable,fun v => ?_⟩
      simp only [ContinuousLinearMap.fderiv]
      exact hc _
    | algebraMap c =>
      change Differentiable K (fun _ : Space K n => c) ∧
        ∀ v, (fun x => fderiv K (fun _ : Space K n => c) x v) ∈ A
      exact ⟨differentiable_const _,fun v => by simpa using hc 0⟩
    | add f g _ _ hf hg =>
      refine ⟨hf.1.add hg.1,fun v => ?_⟩
      convert A.add_mem (hf.2 v) (hg.2 v) using 1
      funext x
      simp [fderiv_add (hf.1 x) (hg.1 x)]
    | mul f g h₁ h₂ hf hg =>
      refine ⟨hf.1.mul hg.1,fun v => ?_⟩
      convert A.add_mem (A.mul_mem h₁ (hg.2 v)) (A.mul_mem h₂ (hf.2 v)) using 1
      funext x
      simp [((hf.1 x).hasFDerivAt.mul (hg.1 x).hasFDerivAt).fderiv]
  exact ⟨fun l => Algebra.subset_adjoin (show ⇑l ∈ covectors K n from ⟨l,rfl⟩),
    fun f hf => (H f hf).1,fun f hf => (H f hf).2⟩

theorem entire_closed : Closed (entire n) where
  lin l x := l.analyticAt x
  smooth _ h x := (h x).differentiableAt
  direction _ h v x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h x).fderiv

theorem complex_polynomial (p : ℕ) (hp : 2 ≤ p) : Classifies (polynomials ℂ n) p :=
  classify (polynomial_closed n) hp fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)

theorem complex_entire (p : ℕ) (hp : 2 ≤ p) : Classifies (entire n) p :=
  classify (entire_closed n) hp fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)

theorem real_polynomial (p : ℕ) (hp : 2 ≤ p) (ho : Odd p) :
    Classifies (polynomials ℝ n) p := by
  apply classify (polynomial_closed n) hp
  intro c
  by_cases hc : 0 ≤ c
  · exact ⟨c ^ ((p : ℝ)⁻¹),Real.rpow_inv_natCast_pow hc (by omega)⟩
  refine ⟨-((-c) ^ ((p : ℝ)⁻¹)),?_⟩
  rw [ho.neg_pow,Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge hc))
    (by omega : p ≠ 0),neg_neg]

theorem even_obstruction {p : ℕ} (he : Even p) {T : Form ℝ n}
    (h : WeightedSum (polynomials ℝ n) p T) (x v : Space ℝ n) : 0 ≤ T (x,v) := by
  obtain ⟨m,ψ,φ,_,_,hw⟩ := h
  rw [← hw]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (he.pow_nonneg _) (he.pow_nonneg _)

end Wave3.Weighted
