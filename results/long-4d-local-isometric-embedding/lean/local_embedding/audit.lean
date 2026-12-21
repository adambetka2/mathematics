import local_embedding.proof
import local_embedding.extensions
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

example (R : Fin 20 → ℝ) :
    ∃ (S : Mat 6 6 ℝ) (H : Mat 6 10 ℝ),
      S.PosDef ∧ Hᵀ * H = (Wave3.Long.cast basis)ᵀ * S * Wave3.Long.cast basis ∧
      (Hᵀ * H).PosSemidef ∧ (Hᵀ * H).rank = 6 ∧
      Wave3.Long.cast gauss *ᵥ packSym6 S = R ∧
      (∀ u, (Hᵀ * H) *ᵥ u = 0 ↔ ∃ z, (Wave3.Long.cast quadrics)ᵀ *ᵥ z = u) ∧
      Regular :=
  every_curvature_realized_by_long_sff R

example : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ : Fin 4 → ℝ,
    c₀ * ‖ξ‖ ^ 3 ≤ ‖fderiv ℂ charQuartic (fun i => (ξ i : ℂ))‖ :=
  real_principal_type_sphere_lower_bound

example (m : ℕ) :
    (∀ i j k l : Fin (4 + m),
      liftedGram m (mkPair i j) (mkPair k l) = liftedGram m (mkPair i k) (mkPair j l)) ∧
    (liftedGram m).PosSemidef ∧
    Function.Injective ((liftedQuadrics m)ᵀ).mulVec ∧
    (∀ u, liftedGram m *ᵥ u = 0 ↔ ∃ z, (liftedQuadrics m)ᵀ *ᵥ z = u) ∧
    (liftedGram m).rank = (4 + m) * (3 + m) / 2 :=
  higher_dim_gram_certificate m

example (m : ℕ) (x : Fin (4 + m) → ℂ) :
    (liftedJacobian m x).det =
      (jacobian (fun i : Fin 4 => x (Fin.castAdd m i))).det *
        ∏ a : Fin m, (2 * x (Fin.natAdd 4 a) - x (Fin.castAdd m 3)) :=
  liftedJacobian_det m x

#print axioms Wave3.Long.gram
#print axioms Wave3.Long.regular
#print axioms Wave3.Long.certificate
#print axioms Wave3.Long.every_curvature_realized_by_long_sff
#print axioms Wave3.Long.real_principal_type_sphere_lower_bound
#print axioms Wave3.Long.higher_dim_gram_certificate
#print axioms Wave3.Long.liftedJacobian_det
