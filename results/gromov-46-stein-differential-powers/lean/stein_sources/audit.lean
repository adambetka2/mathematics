import stein_sources.models
open Wave3.Stein
open scoped ContDiff Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
  {p n : ℕ}

example (e : M → Space n) (r : Space n → M)
    (he : ContMDiff I 𝓘(ℂ, Space n) ω e)
    (hr : ∀ x, ContMDiffAt 𝓘(ℂ, Space n) I ω r (e x))
    (h : ∀ x, r (e x) = x) (hp : 2 ≤ p) (g : Field I M p)
    (hg : ∀ (k : ℕ) (u : Space k → M) (y : Space k),
      ContMDiffAt 𝓘(ℂ, Space k) I ω u y → ∀ b : Fin p → Space k,
        ContMDiffAt 𝓘(ℂ, Space k) 𝓘(ℂ) ω
          (fun z => g (u z) (fun j => mfderiv 𝓘(ℂ, Space k) I u z (b j))) y) :
    ∃ (q : ℕ) (f : Fin q → M → ℂ), (∀ i, ContMDiff I 𝓘(ℂ) ω (f i)) ∧
      ∀ x (v : TangentSpace I x), ∑ i, (mvfderiv I (f i) x v)^p = g x (fun _ => v) :=
  gromov46 (I := I) (g := g) ⟨n,e,r,he,hr,funext h⟩ hp hg

#print axioms Wave3.Stein.gromov46
#print axioms Wave3.Stein.affine
#print axioms Wave3.Stein.retract_trans
#print axioms Wave3.Stein.retract_open_subset
#print axioms Wave3.Stein.induced_openDomain
#print axioms Wave3.Stein.induced_complexTorus
#print axioms Wave3.Stein.retract_prod
#print axioms Wave3.Stein.induced_prod
#print axioms Wave3.Stein.homogIsManifold
#print axioms Wave3.Stein.retract_homogLevelSet
#print axioms Wave3.Stein.induced_homogLevelSet
#print axioms Wave3.Stein.induced_fermatHypersurface
#print axioms Wave3.Stein.induced_complexSphere
#print axioms Wave3.Stein.induced_SL
