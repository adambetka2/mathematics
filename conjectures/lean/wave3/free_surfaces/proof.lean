module
public import wave3.free_surfaces.torus
public import wave3.free_surfaces.veronese
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


open Veronese Matrix

/-- A ray in three-space is provided at each point. Around each point,
in coordinates centered there and a suitably rotated orthonormal basis
of three-space, these are the lines through (1,x,y). The choice of
representative of a line can be arbitrary, including its sign. -/
def Projective (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  ∃ q : M → Vec3, ∀ x : M, ∃ (c : Chart M) (A : Mat3),
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧ x ∈ c.source ∧ c x = 0 ∧ Aᵀ * A = 1 ∧
    ∀ᶠ z in 𝓝 (0:Plane), ∃ r : ℝ, r ≠ 0 ∧ q (c.symm z) = r • (A *ᵥ dir z)

theorem projective_free (h : Projective M) : ∃ f : M → V, Free f := by
  obtain ⟨q,hq⟩ := h
  refine ⟨fun x => enc (form (q x)),free_of_charts fun x => ?_⟩
  obtain ⟨c,A,hc,hx,h0,ha,he⟩ := hq x
  refine ⟨c,hc,hx,?_⟩
  rw [h0]
  apply (standard.aff (Veronese.det A ha) (enc (A * form (dir 0) * Aᵀ))).congr
  filter_upwards [he] with z hz
  obtain ⟨r,hr,hz⟩ := hz
  simp only [Function.comp_apply,hz]
  exact rotate z A ha r hr

/-- Finite connected sum expressions, specified in local coordinates. -/
inductive Model : ∀ (M : Type), [TopologicalSpace M] → [ChartedSpace Plane M] → Prop where
  | torus {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] : Toric M → Model M
  | line {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] : Projective M → Model M
  | sum {M N S : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
      [ChartedSpace Plane M] [ChartedSpace Plane N] [ChartedSpace Plane S]
      [Nonempty M] [Nonempty N] [T2Space M] [T2Space N] :
      Model M → Model N → SumCharts M N S → Model S

theorem Model.free (h : Model M) : ∃ f : M → V, Free f := by
  induction h with
  | torus h => exact torus_free h
  | line h => exact projective_free h
  | sum _ _ h ih ik =>
    obtain ⟨_,hf⟩ := ih
    obtain ⟨_,hg⟩ := ik
    exact connected_sum h hf hg

/-- Coordinates pulled back from a disjoint family of connected models.
One can use the connected components as the indexing type. -/
def Presented (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  ∃ (ι : Type) (N : ι → Type) (_ : ∀ i, TopologicalSpace (N i))
    (_ : ∀ i, ChartedSpace Plane (N i)) (q : M → Σ i, N i),
    (∀ i, Model (N i)) ∧ ∀ x : M, ∃ (i : ι) (y : N i),
      ∀ d : Chart (N i), d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ (N i) → y ∈ d.source →
        ∃ c : Chart M, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧ x ∈ c.source ∧
          c x = d y ∧ ∀ᶠ z in 𝓝 (c x), q (c.symm z) = ⟨i,d.symm z⟩

theorem Presented.free (h : Presented M) : ∃ f : M → V, Free f := by
  obtain ⟨ι,N,t,a,q,hn,hq⟩ := h
  choose f hf using fun i => (hn i).free
  let g (y : Σ i, N i) := f y.1 y.2
  refine ⟨g ∘ q,free_of_charts fun x => ?_⟩
  obtain ⟨i,y,hx⟩ := hq x
  obtain ⟨d,hd,hy,hr⟩ := (hf i).localAt y
  obtain ⟨c,hc,hw,he,hg⟩ := hx d hd hy
  refine ⟨c,hc,hw,?_⟩
  rw [← he] at hr
  apply hr.congr
  filter_upwards [hg] with z hz
  simp only [Function.comp_apply,hz]; rfl

variable [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,Plane) ∞ M]

theorem model_embedding (h : Model M) : ∃ f : M → V, FreeEmbedding f := by
  obtain ⟨_,hf⟩ := h.free
  exact embed hf

theorem presented_embedding (h : Presented M) : ∃ f : M → V, FreeEmbedding f := by
  obtain ⟨_,hf⟩ := h.free
  exact embed hf

def Classification : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ,Plane) ∞ M], Presented M

theorem of_classification (h : Classification) : DeLeo := by
  intro M _ _ _ _ _
  exact presented_embedding (h M)
end Wave3.FreeSurfaces
