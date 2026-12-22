import EllipticSurfaces.QuotientBridge
import EllipticSurfaces.Surface
open Wave3.Elliptic
open scoped RealInnerProductSpace ContDiff Manifold ComplexConjugate

example :
    Nonempty BolzaSurface ∧ CompactSpace BolzaSurface ∧ PathConnectedSpace BolzaSurface ∧
    IsCompact bolzaDirichletOctagon ∧
    (∀ (i : Fin 4) (w : Disk), bolzaProj (bolzaGen i w) = bolzaProj w) ∧
    (∀ (F : BolzaSurface → V), Invariant bolzaRadius (BolzaSurface.liftPlane F)) :=
  ⟨inferInstance, inferInstance, inferInstance, bolzaDirichletOctagon_isCompact,
    bolzaProj_gen, BolzaSurface.liftPlane_invariant⟩

example (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]
    (g : Metric2 S)
    (π : diskOpen → S)
    (hπ_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ π)
    (hπ_inv : ∀ (i : Fin 4) (w : Disk), π (toDiskOpen (bolzaGen i w)) = π (toDiskOpen w))
    (hπ_iso : ∀ (u : diskOpen) (v w : Plane),
      g (π u) (dDisk π u v) (dDisk π u w) = poincareMetric u.1 v w)
    (F ν : S → V)
    (hF_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ F)
    (hν_diff : MDifferentiable 𝓘(ℝ, Plane) 𝓘(ℝ, V) ν)
    (hiso : ∀ (p : S) (v w : TangentSpace 𝓘(ℝ, Plane) p),
      ⟪dVec F p v, dVec F p w⟫ = g p v w)
    (hnorm : ∀ (p : S) (v : TangentSpace 𝓘(ℝ, Plane) p),
      ⟪ν p, dVec F p v⟫ = 0)
    (hunit : ∀ p : S, ⟪ν p, ν p⟫ = 1)
    (hell : ∀ (p : S) (v : TangentSpace 𝓘(ℝ, Plane) p),
      v ≠ 0 → 0 < -⟪dVec ν p v, dVec F p v⟫) : False :=
  (no_smooth_elliptic_bolza_manifold
    ⟨g, π, hπ_smooth, hπ_inv, hπ_iso⟩).false
    ⟨F, ν, hF_smooth, hν_diff, hiso, hnorm, hunit, hell⟩

#print axioms Wave3.Elliptic.bolzaProj_gen
#print axioms Wave3.Elliptic.BolzaSurface.liftPlane_invariant
#print axioms Wave3.Elliptic.bolzaDirichletOctagon_isCompact
#print axioms Wave3.Elliptic.bolzaProj_surj_on_compact_ball
#print axioms Wave3.Elliptic.no_smooth_elliptic_bolza_manifold
#print axioms Wave3.Elliptic.no_smooth_elliptic_bolzaSurface

example :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (ℝ × ℝ) S),
      T2Space S ∧ CompactSpace S ∧ ConnectedSpace S ∧ IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ S ∧
      ∃ g : ∀ p : S, TangentSpace 𝓘(ℝ, ℝ × ℝ) p → TangentSpace 𝓘(ℝ, ℝ × ℝ) p → ℝ,
        Riemannian g ∧
        (∃ π : diskOpen → S, IsCoveringMap π ∧ Function.Surjective π ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ π ∧
          ∀ (u : diskOpen) (v w : ℝ × ℝ), g (π u) (dDisk π u v) (dDisk π u w) =
            (v.1 * w.1 + v.2 * w.2) / ((1 - u.1.1 ^ 2 - u.1.2 ^ 2) / 2) ^ 2) ∧
        ¬ ∃ F ν : S → EuclideanSpace ℝ (Fin 4),
          ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F ∧
          MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ν ∧
          (∀ p v w, ⟪dVec F p v, dVec F p w⟫ = g p v w) ∧
          (∀ p v, ⟪ν p, dVec F p v⟫ = 0) ∧
          (∀ p, ⟪ν p, ν p⟫ = 1) ∧
          ∀ p v, v ≠ 0 → 0 < -⟪dVec ν p v, dVec F p v⟫ := by
  obtain ⟨S, a, b, h1, h2, h3, h4, g, hg, hπ, he⟩ := elliptic_question_negative
  exact ⟨S, a, b, h1, h2, h3, h4, g, hg, hπ,
    fun ⟨F, ν, k1, k2, k3, k4, k5, k6⟩ => he.false ⟨F, ν, k1, k2, k3, k4, k5, k6⟩⟩

#print axioms Wave3.Elliptic.deck_free
#print axioms Wave3.Elliptic.deckDiscontinuous
#print axioms Wave3.Elliptic.surface_riemannian
#print axioms Wave3.Elliptic.elliptic_question_negative
