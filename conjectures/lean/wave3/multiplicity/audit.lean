import wave3.multiplicity.proof
open scoped ContDiff Manifold
open Set Topology Gromov Gromov.Targets Gromov.Lifting Gromov.Freedom
open Gromov.Rigidity Gromov.Unification Wave3.Multiplicity

example {n q : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] (hn : 0 < n) (hq : slots n < q) :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧
      ∀ X ∈ U, ∀ D : Set M, IsOpen D → D.Nonempty → Dᶜ.Nonempty →
        ∃ (Y : (ℕ → Time) → M → R q) (K : Set M), IsCompact K ∧ K ⊆ D ∧
          IsEmbedding Y ∧ Maps n univ Y ∧ Y 0 = X ∧
          (∀ u, Realizes n X (Y u) univ) ∧ (∀ u, EqOn (Y u) X Kᶜ) ∧
          ∀ u v, Motion (Y u) (Y v) → u = v := by
  obtain ⟨U,hu,h⟩ := gromov77 (M := M) hn hq
  refine ⟨U,hu,?_⟩
  intro X hx D hd hn' ha
  obtain ⟨Y,K,hk,hs,hm,h0,hr,ho,hsep⟩ := h X hx D hd hn' ha
  exact ⟨Y,K,hk,hs,embedded hm hsep,hm,h0,hr,ho,hsep⟩

#print axioms Wave3.Multiplicity.gromov77
#print axioms Wave3.Multiplicity.embedded
