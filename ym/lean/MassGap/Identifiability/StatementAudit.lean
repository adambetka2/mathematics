import MassGap.Identifiability

set_option autoImplicit false
open Real YMMassGap.Bending YMMassGap.Identifiability

example (b : ℝ) (hb : 0 < b) :
    ∃ S : Spectrum, S.cut = 0 ∧ S.edge = b ∧ S.Excited ∧
      (∀ t, 0 < t → S.D t = exp (-t*b)/t) ∧
      ∀ (T : Finset ℝ) (k : ℕ) (δ : ℝ), 0 < δ →
        ∃ U : Spectrum, U.cut = 0 ∧ U.edge = 0 ∧ U.Excited ∧
        (∀ t, 0 < t → S.D t ≤ U.D t ∧ U.D t ≤ S.D t + δ) ∧
        ∀ t ∈ T, 0 < t → ∀ i ≤ k, iteratedDeriv i U.D t = iteratedDeriv i S.D t :=
  jets hb

example (A : Type) (g : ℝ) (hg : 0 < g) :
    ∃ S : Spectrum, S.cut = 0 ∧ S.edge = g ∧ S.Excited ∧
      (∀ t, 0 < t → S.D t = exp (-t*g)/t) ∧
      ∀ (P : Plan A) (δ : ℝ), 0 < δ → ∃ U : Spectrum,
        U.cut = 0 ∧ U.edge = 0 ∧ U.Excited ∧
        (∀ t, 0 < t → S.D t ≤ U.D t ∧ U.D t ≤ S.D t + δ) ∧ P.run U = P.run S :=
  Plan.blind hg

example (P : Plan Bool) :
    ¬ ∀ S : Spectrum, S.cut = 0 → S.Excited → (P.run S = true ↔ 0 < S.edge) :=
  Plan.undecidable_by_samples P
