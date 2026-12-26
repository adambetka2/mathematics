import MixedDecomposition.SurfaceObstruction

open Wave3.Elliptic Wave3.Mixed.Surface
open scoped Manifold ContDiff

local notation "J" => 𝓘(ℝ, ℝ × ℝ)
local notation "R" => 𝓘(ℝ, ℝ)

example :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (ℝ × ℝ) S),
      T2Space S ∧ SecondCountableTopology S ∧ CompactSpace S ∧ ConnectedSpace S ∧
      IsManifold J ∞ S ∧ ∃ g : Metric2 S, Riemannian g ∧
        ¬ ∃ w h f u : S → ℝ, (∀ p, 0 ≤ w p) ∧ ContMDiff J R ∞ w ∧
          ContMDiff J R ∞ h ∧ ContMDiff J R ∞ f ∧ ContMDiff J R ∞ u ∧
          ∀ p : S, ∀ v t : TangentSpace J p, g p v t =
            w p * differential h p v * differential h p t +
              differential f p v * differential f p t + differential u p v * differential u p t := by
  obtain ⟨S,ts,cs,t2,sc,cp,c,m,g,hg,_,hn,_,_⟩ := one_weight
  refine ⟨S,ts,cs,t2,sc,cp,c,m,g,hg,?_⟩
  rintro ⟨w,h,f,u,hw,cw,ch,cf,cu,he⟩
  exact hn ⟨w,h,f,u,hw,cw,ch,cf,cu,he⟩

example (ψ h f u : Closed → ℝ) :
    ¬ MixedMetric surfaceMetric (fun p => ψ p ^ 2) h f u :=
  no_nonnegative hyperbolic_surface (fun _ => sq_nonneg _)

#print axioms Wave3.Mixed.Surface.one_weight
#print axioms Wave3.Mixed.Surface.sign_constraint
#print axioms Wave3.Mixed.Surface.critical_identity
#print axioms Wave3.Mixed.Surface.opposite_signs
#print axioms Wave3.Mixed.Surface.no_nonnegative
#print axioms Wave3.Elliptic.surface_riemannian
