module
public import wave3.differential_waring.baire
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE Gromov.Targets
open TopologicalSpace Topology Set Filter Function Patch
open scoped ContDiff Manifold
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [SecondCountableTopology M]
local notation "I" => 𝓘(ℝ,R n)

/-- On every smooth manifold, a single family of S_p+n exact covectors
has spanning p-th powers at every point. No compactness or parity is needed. -/
theorem spanning (hn : 0 < n) (p : ℕ) :
    ∃ z : Fin (symDim n p + n) → M → ℝ, (∀ j, ContMDiff I 𝓘(ℝ) ∞ (z j)) ∧
      Spans (n := n) p z := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨ι,b,_⟩ := SmoothBumpCovering.exists_isSubordinate I (isClosed_univ (X := M))
    (U := fun _ => univ) (fun _ _ => univ_mem)
  have : Countable ι := countable_univ_iff.mp
    (b.locallyFinite.countable_univ (fun i => (b i).nonempty_support))
  let i (x : M) := b.ind x trivial
  have core (x : M) : ∃ K : Set M, K ∈ 𝓝 x ∧ IsCompact K ∧ ∀ y ∈ K, b (i x) =ᶠ[𝓝 y] 1 := by
    have h : ∀ᶠ y in 𝓝 x, b (i x) =ᶠ[𝓝 y] 1 :=
      eventually_eventually_nhds.mpr (b.eventuallyEq_one x trivial)
    obtain ⟨K,⟨hx,hc⟩,hs⟩ := (compact_basis_nhds x).mem_iff.mp h
    exact ⟨K,hx,hc,fun _ hy => hs hy⟩
  choose K hx hc hs using core
  obtain ⟨s,sc,cover⟩ := countable_cover_nhds_of_sigmaCompact hx
  have : Countable s := sc.to_subtype
  let U (x : s) := good b p (i x) (K x)
  have hd : Dense (⋂ x : s, U x) := dense_iInter_of_isOpen
    (fun x => open_good b p _ _ (hc x) (hs x)) (fun x => dense_good b hn p _ _ (hs x))
  obtain ⟨A,hA⟩ := hd.nonempty
  refine ⟨z b A,z_ok b A,fun y => ?_⟩
  obtain ⟨x,hx',hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ x ∈ s, K x by rw [cover]; trivial)
  exact ⟨b.c (i x),b.mem_chartAt_source_of_eq_one (hs x y hy).eq_of_nhds,
    mem_iInter.mp hA (⟨x,hx'⟩ : s) y hy⟩
end Wave3.Waring
