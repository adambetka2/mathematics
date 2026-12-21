import elliptic_surfaces.quotient_bridge
open Wave3.Elliptic
open scoped RealInnerProductSpace ContDiff Manifold ComplexConjugate

/-- Independent audit of the explicit Bolza quotient space `BolzaSurface`:
compactness, connectedness, universal lifting/descending property, and
nonexistence of smooth elliptic isometric immersions into `ℝ⁴` from any smooth
hyperbolic surface quotient `S` under the four Bolza side-pairing transformations. -/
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
