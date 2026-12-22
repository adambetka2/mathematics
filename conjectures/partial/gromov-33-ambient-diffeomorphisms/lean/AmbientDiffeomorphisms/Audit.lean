import AmbientDiffeomorphisms.Proof
import AmbientDiffeomorphisms.Increment
open Wave3.Ambient Gromov.Targets
open scoped ContDiff Manifold
variable {n q : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (R n) M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

example (hn : 0 < n) (hq : n*(n+1)/2 < q) :
    ∃ U : Set (M → R q), GoodSet n U ∧
      ∀ X ∈ U, Topology.IsEmbedding X →
      ∃ w : Window n M, ∀ h : Tensors n M, SmoothTensor h → Close w (metric X) h →
      ∃ F : R q ≃ₜ R q, ContDiff ℝ ∞ (F : R q → R q) ∧ ContDiff ℝ ∞ (F.symm : R q → R q) ∧
        HasCompactSupport (fun y => F y - y) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target, metric (F ∘ X) c x = h c x := by
  obtain ⟨U,hu,h⟩ := gromov33 (M := M) hn hq
  refine ⟨U,hu,fun X hx he => ?_⟩
  obtain ⟨w,hw⟩ := h X hx he
  refine ⟨w,fun g hg hc => ?_⟩
  obtain ⟨F,hF,hi,hk,hm⟩ := hw g hg hc
  exact ⟨F,hF,hi,hk,fun c _ hx => hm c hx⟩
#print axioms Wave3.Ambient.ambient_extension
#print axioms Wave3.Ambient.gromov33

variable {N : Type} [TopologicalSpace N] [CompactSpace N] [ChartedSpace (R n) N] [T2Space N]
  [IsManifold 𝓘(ℝ,R n) ∞ N]

example (X : N → R q) (hX : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ X)
    (hi : ∀ c : Chart n N, ∀ x ∈ c.val.target,
      Function.Injective (fderiv ℝ (X ∘ c.val.symm) x))
    (he : Topology.IsEmbedding X) (g : Tensors n N) (hg : SmoothTensor g)
    (hpos : ∀ c : Chart n N, ∀ x ∈ c.val.target, ∀ v : R n, v ≠ 0 →
      0 < ∑ i, ∑ j, v i * v j * g c x i j) :
    ∃ (m : ℕ) (F : R (q + m) ≃ₜ R (q + m)),
      ContDiff ℝ ∞ (F : R (q + m) → R (q + m)) ∧
      ContDiff ℝ ∞ (F.symm : R (q + m) → R (q + m)) ∧
      HasCompactSupport (fun z => F z - z) ∧
      ∀ c : Chart n N, ∀ x ∈ c.val.target, ∀ i j,
        metric (fun p => F (Fin.addCases (X p) (fun _ => 0))) c x i j =
          metric X c x i j + g c x i j := by
  obtain ⟨m, F, hF, hs, h⟩ := arbitrary_increment
    ⟨Wave3.GlobalEmbedding.smooth_iff.mpr hX, hi⟩ he ⟨hg, hpos⟩
  exact ⟨m, F, hF.1, hF.2, hs, fun c x hx i j => congrFun (congrFun (h c hx) i) j⟩

#print axioms Wave3.Ambient.arbitrary_increment
#print axioms Wave3.Ambient.kick
#print axioms Wave3.Ambient.hamiltonian_increment
