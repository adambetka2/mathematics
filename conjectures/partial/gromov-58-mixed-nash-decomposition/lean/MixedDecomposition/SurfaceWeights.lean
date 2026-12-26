module

public import EllipticSurfaces.Surface
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

def differential (f : S → ℝ) (p : S) : TangentSpace J p →L[ℝ] ℝ :=
  (tangentSpaceCastModel R (f p)).toContinuousLinearMap.comp (mfderiv J R f p)

structure MixedMetric (g : Metric2 S) (w h f u : S → ℝ) : Prop where
  weight : ContMDiff J R ∞ w
  potential : ContMDiff J R ∞ h
  first : ContMDiff J R ∞ f
  second : ContMDiff J R ∞ u
  eq : ∀ (p : S) (v t : TangentSpace J p), g p v t =
    w p * differential h p v * differential h p t +
      differential f p v * differential f p t + differential u p v * differential u p t

def Hyperbolic (g : Metric2 S) : Prop :=
  ∃ π : diskOpen → S, IsCoveringMap π ∧ Function.Surjective π ∧ ContMDiff J J ∞ π ∧
    ∀ x v t, g (π x) (dDisk π x v) (dDisk π x t) = poincareMetric x.val v t

def SignConstraint : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] [IsManifold J ∞ S]
    (g : Metric2 S), Hyperbolic g →
    ∀ w h f u, MixedMetric g w h f u →
      (∀ p, IsLocalMax h p → w p < 0) ∧ (∀ p, IsLocalMax f p → 0 < w p)

def ClosedExample (P : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace Plane S],
    Metric2 S → Prop) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace Plane S),
    T2Space S ∧ SecondCountableTopology S ∧ CompactSpace S ∧ ConnectedSpace S ∧
    IsManifold J ∞ S ∧ ∃ g : Metric2 S, Riemannian g ∧ Hyperbolic g ∧ P S g

def OneWeight : Prop :=
  ClosedExample fun S _ _ g =>
    (¬ ∃ w h f u : S → ℝ, (∀ p, 0 ≤ w p) ∧ MixedMetric g w h f u) ∧
    (¬ ∃ ψ h f u : S → ℝ, ContMDiff J R ∞ ψ ∧ MixedMetric g (fun p => ψ p ^ 2) h f u) ∧
    (∀ w h f u : S → ℝ, MixedMetric g w h f u → (∃ p, w p < 0) ∧ (∃ p, 0 < w p))

def Unrestricted : Prop :=
  ClosedExample fun S _ _ g => ¬ ∃ w h f u : S → ℝ, MixedMetric g w h f u

end Wave3.Mixed.Surface
end
