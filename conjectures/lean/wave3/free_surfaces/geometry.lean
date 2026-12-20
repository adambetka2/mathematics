module
public import wave3.free_surfaces.normal
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


structure Spot (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  chart : Chart M
  smooth : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M
  center : Plane
  inside : center ∈ chart.target

def Spot.map (p : Spot M) (z : Plane) := p.chart.symm (p.center + z)
def Spot.coords (p : Spot M) (x : M) := p.chart x - p.center

abbrev Piece (M : Type) := M ⊕ CirclePoint

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    {N : Type} [TopologicalSpace N] [ChartedSpace Plane N] {T : Type}

/-- An ordinary patch away from the seam admits the same local coordinates
as the original manifold. In a cylindrical patch the outer rim may use
either description, with radius 2δu on the surface side. -/
def Chamber (side : S → T) (tag : Piece M → T) (p : Spot M) (δ : ℝ) (x : S) : Prop :=
  (∃ y : M, ∀ d : Chart M, d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M → y ∈ d.source →
    ∃ c : Chart S, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ S ∧ x ∈ c.source ∧
      c x = d y ∧ ∀ᶠ z in 𝓝 (c x), side (c.symm z) = tag (.inl (d.symm z))) ∨
  (∃ (c : Chart S) (a : Plane → Piece M),
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ S ∧ x ∈ c.source ∧
    (c x).1 ∈ Icc (0:ℝ) 1 ∧ side ∘ c.symm =ᶠ[𝓝 (c x)] tag ∘ a ∧
    ∀ᶠ z in 𝓝 (c x), a z = .inr (circ z) ∨
      ((c x).1 = 1 ∧ a z = .inl (p.map (point δ z.1 z.2))))

/-- Local description of the connected sum after cutting out two disks
and inserting a signed cylinder, independent of all maps to five-space. -/
def AtlasSum (p : Spot M) (q : Spot N) (δ : ℝ) (side : S → Piece M ⊕ Piece N) : Prop :=
  ∀ x : S, Chamber side Sum.inl p δ x ∨ Chamber side Sum.inr q δ x ∨
    ∃ c : Chart S, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ S ∧ x ∈ c.source ∧ (c x).1 = 0 ∧
      ∀ᶠ z in 𝓝 (c x), side (c.symm z) = .inl (.inr (circ z)) ∨
        side (c.symm z) = .inr (.inr (circ (-z.1,z.2)))

/-- The prescribed surface admits such coordinates at arbitrarily small
positive scales, for both chosen punctures. This only records the local
coordinate consequences of the connected-sum construction. -/
def SumCharts (M N S : Type) [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [TopologicalSpace S] [ChartedSpace Plane S] : Prop :=
  ∀ (p : Spot M) (q : Spot N), ∃ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ side : S → Piece M ⊕ Piece N, AtlasSum p q δ side
end Wave3.FreeSurfaces
