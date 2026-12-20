module
public import wave3.elliptic_surfaces.vertices
public import wave3.elliptic_surfaces.octagon
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval
open Topology Filter

theorem polygon (v : Fin 8 → Disk) (G : Fin 4 → C(Disk,Disk)) (θ : Fin 4 → C(Disk,ℝ))
    (h₀ : ∀ i, G i (v (Fin.castAdd 4 i)) = v (Fin.natAdd 4 i + 1))
    (h₁ : ∀ i, G i (v (Fin.castAdd 4 i + 1)) = v (Fin.natAdd 4 i))
    (turn : ∀ i, θ i (v (Fin.castAdd 4 i)) < θ i (v (Fin.castAdd 4 i + 1)))
    (z : C(Disk,Plane)) (f N : Plane → V) (hp : PositiveNormal z f N)
    (hg : ∀ i w, ∃ (g : Plane → Plane) (φ : Plane → ℝ),
      g (z w) = z (G i w) ∧ φ (z w) = θ i w ∧
      (∀ᶠ u in 𝓝 (z w), RotationAt g u (φ u)) ∧
      f ∘ g =ᶠ[𝓝 (z w)] f ∧ N ∘ g =ᶠ[𝓝 (z w)] N) : False := by
  let p (i : Fin 4) := PathConnectedSpace.somePath (v (Fin.castAdd 4 i)) (v (Fin.castAdd 4 i + 1))
  let q (i : Fin 4) := (G i).comp (p i).symm.toContinuousMap
  let E : Fin 8 → C(I,Disk) := Fin.append (fun i => (p i).toContinuousMap) q
  have a (i) : E i 0 = v i := by
    refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) i
    · rw [show E _ = _ from Fin.append_left _ _ j]
      exact (p j).source
    · rw [show E _ = _ from Fin.append_right _ _ j]
      simpa [q] using h₁ j
  have b (i) : E i 1 = v (i+1) := by
    refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) i
    · rw [show E _ = _ from Fin.append_left _ _ j]
      exact (p j).target
    · rw [show E _ = _ from Fin.append_right _ _ j]
      simpa [q] using h₀ j
  let P : Octagon Disk := ⟨v,E,a,b,fun i => (θ i).comp (p i).toContinuousMap,by
    intro i
    simpa using turn i⟩
  apply octagon P z f N hp
  intro i t
  simp only [P,E,Fin.append_right,Fin.append_left]
  simpa [q] using hg i (p i t)
end Wave3.Elliptic
