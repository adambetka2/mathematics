module
public import wave3.ambient_diffeomorphisms.window
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {X Y : M → R q}

variable [Nonempty M] [CompactSpace M]

theorem ambient_extension (hx : Immersion n X) (he : Topology.IsEmbedding X) :
    ∃ w : Window n M, ∀ Y : M → R q, SmoothMap n Y → Close w (localMap X) (localMap Y) →
      ∃ F : R q ≃ₜ R q, ContDiff ℝ ∞ (F : R q → R q) ∧ ContDiff ℝ ∞ (F.symm : R q → R q) ∧
        HasCompactSupport (fun y => F y - y) ∧ F ∘ X = Y := by
  classical
  choose P hP using patches hx he
  have hc := isCompact_range he.continuous
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x => (P x).V) (fun x => (P x).opened)
    (by rintro _ ⟨x,rfl⟩; exact mem_iUnion.mpr ⟨x,hP x⟩)
  have cover : range X ⊆ ⋃ i : ↥s, (P i.val).V := by
    intro y hy
    obtain ⟨x,hx',h⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,h⟩
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,R q) hc.isClosed
    (fun i : ↥s => (P i.val).V) (fun i => (P i.val).opened) cover
  exact extension hx.1 (fun i : ↥s => P i.val) (fun i => φ i)
    (fun i => (φ i).contMDiff.contDiff) hφ (fun x => by
      simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_range_self x))

theorem regular : RegularCase n q M := by
  intro U hu ho X hX he
  obtain ⟨v,hv⟩ := ambient_extension (hu.1 X hX) he
  obtain ⟨w,hw⟩ := ho X hX v
  refine ⟨w,fun h hh hc => ?_⟩
  obtain ⟨Y,hY,hd,hm⟩ := hw h hh hc
  obtain ⟨F,hf,hg,hk,eq⟩ := hv Y (hu.1 Y hY).1 hd
  exact ⟨F,hf,hg,hk,by rw [eq]; exact hm⟩

theorem gromov33 [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hn : 0 < n) (hq : Gromov.slots n < q) :
    ∃ U : Set (M → R q), GoodSet n U ∧ ∀ X ∈ U, Topology.IsEmbedding X → AmbientOpen n X := by
  obtain ⟨U,hu,_,ho⟩ := joint n q hn hq M
  exact ⟨U,hu,regular U hu ho⟩
end Wave3.Ambient
