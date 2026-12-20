module
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
abbrev Plane := ℝ × ℝ
abbrev V := Fin 5 → ℝ
abbrev Chart (M : Type) [TopologicalSpace M] := OpenPartialHomeomorph M Plane

def D (u : Plane) (F : Plane → V) (x : Plane) := fderiv ℝ F x u

def frame (F : Plane → V) (x : Plane) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![D (1,0) F x,D (0,1) F x,D (1,0) (D (1,0) F) x,
    D (1,0) (D (0,1) F) x,D (0,1) (D (0,1) F) x]

def Regular (F : Plane → V) (x : Plane) : Prop :=
  ContDiffAt ℝ ∞ F x ∧ (frame F x).det ≠ 0

def Free {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (f : M → V) : Prop :=
  ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ,V) ∞ f ∧
  ∀ x : M, ∃ c : Chart M, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧
    x ∈ c.source ∧ (frame (f ∘ c.symm) (c x)).det ≠ 0

def FreeEmbedding {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (f : M → V) : Prop :=
  Free f ∧ Topology.IsEmbedding f

def DeLeo : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ,Plane) ∞ M], ∃ f : M → V, FreeEmbedding f
end Wave3.FreeSurfaces
