module
public import wave3.free_surfaces.puncture
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    {N : Type} [TopologicalSpace N] [ChartedSpace Plane N] {T : Type}
    {p : Spot M} {q : Spot N} {δ : ℝ} {x : S}
    {f : M → V} {J : CirclePoint → V} {g : N → V} {K : CirclePoint → V}

lemma Chamber.patch {side : S → T} {tag : Piece M → T}
    (h : Chamber side tag p δ x) (hf : Ready p δ f J) :
    ∃ c : Chart S, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ S ∧ x ∈ c.source ∧
      ∃ a : Plane → Piece M, Regular (Sum.elim f J ∘ a) (c x) ∧
        side ∘ c.symm =ᶠ[𝓝 (c x)] tag ∘ a := by
  rcases h with ⟨y,hl⟩ | ⟨c,a,hc,hx,hb,he,ha⟩
  · obtain ⟨d,hd,hy,hr⟩ := hf.free.localAt y
    obtain ⟨c,hc,hx,he,hg⟩ := hl d hd hy
    refine ⟨c,hc,hx,Sum.inl ∘ d.symm,?_,hg⟩
    rw [he]
    exact hr
  · refine ⟨c,hc,hx,a,(hf.annulus _ hb).congr ?_,he⟩
    by_cases hw : (c x).1 = 1
    · have ht : Tendsto Prod.fst (𝓝 (c x)) (𝓝 (1:ℝ)) := hw ▸ continuousAt_fst
      filter_upwards [ha,ht.eventually hf.outer] with z hz hu
      rcases hz with h'|⟨_,h'⟩
      · simp [h']
      · simp [h',hu]
    · filter_upwards [ha] with z hz
      simp [hz.resolve_right (fun hs => hw hs.1)]

lemma AtlasSum.joined {side : S → Piece M ⊕ Piece N} (h : AtlasSum p q δ side)
    (hf : Ready p δ f J) (hg : Ready q δ g K) : Joined side (Sum.elim f J) (Sum.elim g K) δ := by
  intro x
  rcases h x with h'|h'|⟨c,hc,hx,h0,hs⟩
  · obtain ⟨c,hc,hx,ha⟩ := h'.patch hf
    exact ⟨c,hc,hx,.inl ha⟩
  · obtain ⟨c,hc,hx,ha⟩ := h'.patch hg
    exact ⟨c,hc,hx,.inr (.inl ha)⟩
  · refine ⟨c,hc,hx,.inr (.inr ?_)⟩
    have hl : Tendsto Prod.fst (𝓝 (c x)) (𝓝 (0:ℝ)) := h0 ▸ continuousAt_fst
    have hr : Tendsto (fun z : Plane => -z.1) (𝓝 (c x)) (𝓝 0) := by simpa using hl.neg
    filter_upwards [hs,hl.eventually hf.inner,hr.eventually hg.inner] with z hz he hk
    rcases hz with h'|h'
    · rw [h']; exact he _
    · rw [h']; exact hk _

/-- De Leo, Theorem 1 for any surface with connected-sum coordinates.
No freeness assumption on the neck, normalized inputs, or transversality. -/
theorem connected_sum [Nonempty M] [Nonempty N] [T2Space M] [T2Space N]
    (hs : SumCharts M N S) (hf : Free f) (hg : Free g) : ∃ h : S → V, Free h := by
  obtain ⟨p,hp⟩ := spot_of_free hf
  obtain ⟨q,hq⟩ := spot_of_free hg
  have he := (hs p q).and_eventually
    ((puncture hf p hp).and ((puncture hg q hq).and self_mem_nhdsWithin))
  obtain ⟨δ,⟨side,hd⟩,⟨f',J,hf'⟩,⟨g',K,hg'⟩,hδ⟩ := he.exists
  exact ⟨_,glued hδ (hd.joined hf' hg')⟩

theorem connected_embedding [Nonempty M] [Nonempty N] [T2Space M] [T2Space N]
    [CompactSpace S] [T2Space S] [IsManifold 𝓘(ℝ,Plane) ∞ S]
    (hs : SumCharts M N S) (hf : Free f) (hg : Free g) : ∃ h : S → V, FreeEmbedding h := by
  obtain ⟨_,h⟩ := connected_sum hs hf hg
  exact embed h
end Wave3.FreeSurfaces
