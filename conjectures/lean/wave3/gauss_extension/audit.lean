import wave3.gauss_extension.annulus
open MeasureTheory Metric Set Wave3.Gauss
open scoped RealInnerProductSpace ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

example : AnnularCorrection E := annular

example : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ A : Wave3.Gauss.Field E,
    (∀ S : Set X, IsCompact S → MemLp A 2 (volume.restrict S)) →
    (∀ x v u, ⟪u,A x v u⟫ = 0) →
    ∀ U : Electric E, ∀ hU : MemLp U 2 (volume.restrict (out R ∩ ball 0 (4*R))),
      GaussOn A U (out R ∩ ball 0 (4*R)) →
    ∃ V : Electric E, ∃ hV : MemLp V 2 volume,
      ‖hV.toLp _‖ ≤ K * ‖hU.toLp _‖ ∧
      (∀ ⦃x⦄, x ∈ out R ∩ ball 0 (2*R) → V x = U x) ∧
      ∀ φ : X → E, Test φ → tsupport φ ⊆ out R →
        Integrable (pairing A V φ) volume ∧ (∫ x, pairing A V φ x) = 0 :=
  annulus

#print axioms Wave3.Gauss.hardy
#print axioms Wave3.Gauss.weighted
#print axioms Wave3.Gauss.annular
#print axioms Wave3.Gauss.ball_correction
#print axioms Wave3.Gauss.radial_rough
#print axioms Wave3.Gauss.annulus
