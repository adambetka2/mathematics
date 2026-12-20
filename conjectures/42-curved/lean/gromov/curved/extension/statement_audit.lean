import gromov.curved.extension

/-! Check the coefficient assumptions, order of quantifiers, independent
map derivatives and the actual prolonged rows of the curved adjoint. -/

set_option autoImplicit false
noncomputable section
open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.Curved.Conormal.Ambient
  Gromov.Curved.Conormal.Extension MvPolynomial

variable {n q : ℕ}

example (hn : 0 < n) (hq : n*(n+1)/2 < q)
    (a : (Fin q × Fin q × Fin q) → (Fin q → ℕ) → ℝ)
    (x : Fin q → ℝ) :
    ∃ b : MvPolynomial (Universal.Index n q) (MvPowerSeries (Fin q) ℝ),
      (∀ j : SymSlot n, Finsupp.single (j,0) b ∈
        Submodule.span (Maps n q (MvPowerSeries (Fin q) ℝ))
          {w | ∃ (r : Fin q) (l : List (Fin n)),
            w = readRow (read (formal a) n) (wordD q l (Ambient.row r))}) ∧
        fiber MvPowerSeries.constantCoeff x n b ≠ 0 := by
  obtain ⟨b,hb,hs⟩ := formal_survival x a hn hq
  refine ⟨b,fun j => ?_,hs⟩
  have hh : b • readRow (read (formal a) n) (valueRow q j) ∈
      systemRows (read (formal a) n) := hb j
  rw [valueRow,Extension.read_single,map_one,Finsupp.smul_single,smul_eq_mul,mul_one] at hh
  refine Submodule.span_mono ?_ hh
  rintro w ⟨z,⟨r,l,rfl⟩,rfl⟩
  exact ⟨r,l,rfl⟩

example (hn : 0 < n) (hq : n*(n+1)/2 < q) (a : Table q ℝ) :
    ∃ (B : Finset ↥(Extension.ideal (read (formal a) n)))
      (G : Finset (Extension.Test n q (Series q ℝ))),
      ∀ P : Ideal (Maps n q (Series q ℝ)), P.IsPrime →
        (∀ b ∈ B, b.val ∈ P) → ∃ z ∈ G,
          (∀ i : Fin (n+1), (z.t i).2 ≠ 0 ∧ z.f i ∈ P ∧ pderiv (z.t i) (z.f i) ∉ P) ∧
          (∀ i j, i < j → pderiv (z.t j) (z.f i) ∈ P) := by
  obtain ⟨B,G,H⟩ := formal_tests a hn hq
  refine ⟨B,G,?_⟩
  intro P hp hB
  obtain ⟨z,hz,h⟩ := H P hp hB
  exact ⟨z,hz,fun i => ⟨z.pos i,h.1 i⟩,h.2⟩

-- The first open smooth dimension pair is included at every formal center.
example (a : Table 67 ℝ) (x : Fin 67 → ℝ) :
    Extension.FiniteTests ((Extension.ideal (read (formal a) 11)).map
      (fiber MvPowerSeries.constantCoeff x 11)) :=
  formal_fiber x a (by decide) (by decide)

example (a : Table q ℝ) (g : Component q) (b : MI q) :
    MvPowerSeries.constantCoeff ((formal a).Γ g b) = a g b :=
  series_value a g b

-- The genuine variation of the metric has three terms. The solution uses
-- the same finite lists at every good map jet for this one fixed metric.
example (hn : 0 < n) (hq : n*(n+1)/2 < q)
    (h : Matrix (Fin q) (Fin q) (MvPowerSeries (Fin q) ℝ))
    (hs : ∀ i j, h i j = h j i)
    (hd : (h.map (MvPowerSeries.constantCoeff : Germ q →+* ℝ)).det ≠ 0) :
    ∃ (b : Maps n q (Germ q)) (F : SymSlot n →
        List (Fin q × List (Fin n) × Maps n q (Germ q))),
      (∀ (x : Fin q → ℝ) (A : Universal.Index n q → Set ℝ), (∀ t, (A t).Infinite) →
        ∃ v : MapTable n q, (∀ r, v (r,0) = x r) ∧ (∀ t, t.2 ≠ 0 → v t ∈ A t) ∧
          atCenter v b ≠ 0) ∧
      ∀ v : MapTable n q, atCenter v b ≠ 0 → ∀ g : SymSlot n → MvPowerSeries (Fin n) ℝ,
        ∀ i j : Fin n,
        let V := metricSolve h v b F g
        let U := fun r k => MvPowerSeries.pderiv k (position v r)
        (∑ u, ∑ w, U u i * U w j *
          ∑ l, target v (MvPowerSeries.pderiv l (h u w)) * V l) +
        (∑ w, U w j * ∑ l, target v (h w l) * MvPowerSeries.pderiv i (V l)) +
        (∑ u, U u i * ∑ l, target v (h u l) * MvPowerSeries.pderiv j (V l)) =
          g (Sym2.mk i j) := by
  obtain ⟨b,F,_,hr,_,he⟩ := metric_inverse h hn hq hs ((nonsingular_at h).mpr hd)
  refine ⟨b,F,hr,?_⟩
  intro v hv g i j
  simpa only [Extension.variation,Extension.mixed,Extension.targetChange,Extension.tangent_eq] using he v hv g i j

example (q : ℕ) : symmetric (1 : Metric q) ∧ nonsingular (1 : Metric q) := by
  constructor
  · intro i j
    simp [Matrix.one_apply,eq_comm]
  · simp [nonsingular]
