import wave3.globalization.proof
open Wave3.Global
open scoped ContDiff Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {p : ℕ}

example (hp : 2 ≤ p) (ho : Odd p) (g : TM I M → ℝ)
    (hg : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ (m : ℕ) (a : Fin m → M → ℝ) (z : Fin m → Fin p → M → ℝ),
        (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (a j) U) ∧
        (∀ j k, ContMDiffOn I 𝓘(ℝ) ∞ (z j k) U) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          g ⟨y,v⟩ = ∑ j, a j y * ∏ k, mvfderiv I (z j k) y v) :
    ∃ (q : ℕ) (f : Fin q → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
      Topology.IsEmbedding (fun x => fun i => f i x) ∧
      (∀ x, Function.Injective (fun v : TangentSpace I x => fun i => mvfderiv I (f i) x v)) ∧
      ∀ x (v : TangentSpace I x), (∑ i, mvfderiv I (f i) x v ^ p) = g ⟨x,v⟩ := by
  obtain ⟨q,f,hf,hi,hd,he⟩ := gromov54_compact (I := I) (g := g) hp ho hg
  exact ⟨q,f,hf,hi,hd,fun x v => he ⟨x,v⟩⟩
#print axioms Wave3.Global.gromov54_compact
