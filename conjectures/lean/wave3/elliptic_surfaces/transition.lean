module
public import wave3.elliptic_surfaces.nonexistence
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology Filter

/-- A disk coordinate change whose derivative in the orthonormal frames
is rotation by θ. -/
def RotationAt (g : Plane → Plane) (x : Plane) (θ : ℝ) :=
  DifferentiableAt ℝ g x ∧
  fderiv ℝ g x (s x • ex) =
    Real.cos θ • (s (g x) • ex) + Real.sin θ • (s (g x) • ey) ∧
  fderiv ℝ g x (s x • ey) =
    (-Real.sin θ) • (s (g x) • ex) + Real.cos θ • (s (g x) • ey)

lemma transform {g : Plane → Plane} {x : Plane} {θ : ℝ} {f : Plane → V}
    (hg : RotationAt g x θ) (hf : DifferentiableAt ℝ f (g x))
    (he : f ∘ g =ᶠ[𝓝 x] f) :
    Pair (tangent f ex) (tangent f ey) x (g x) θ := by
  have eq := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf hg.1] at eq
  have aux (u : Plane) : tangent f u x = fderiv ℝ f (g x) (fderiv ℝ g x (s x • u)) := by
    change s x • fderiv ℝ f x u = _
    rw [← map_smul]
    exact (DFunLike.congr_fun eq _).symm
  unfold Pair
  rw [aux ex,aux ey,hg.2.1,hg.2.2]
  simp only [map_add,map_smul,tangent,D,and_self]

variable {U : Type} [TopologicalSpace U]

/-- Side identifications and local representatives of the lifted map
and its positive unit normal. -/
def Glued (P : Octagon U) (z : U → Plane) (f N : Plane → V) :=
  ∀ (i : Fin 4) (t : I),
    let x := z (P.edge (Fin.castAdd 4 i) t)
    let y := z (P.edge (Fin.natAdd 4 i) (unitInterval.symm t))
    ∃ (g : Plane → Plane) (θ : Plane → ℝ), g x = y ∧ θ x = P.angle i t ∧
      (∀ᶠ w in 𝓝 x, RotationAt g w (θ w)) ∧ f ∘ g =ᶠ[𝓝 x] f ∧ N ∘ g =ᶠ[𝓝 x] N

/-- Isometric immersion and a positive unit normal in disk coordinates.
The metric is 4(dx²+dy²)/(1-x²-y²)². -/
def PositiveNormal (z : U → Plane) (f N : Plane → V) :=
  let X := tangent f ex
  let Y := tangent f ey
  (∀ i, ∀ᶠ w in 𝓝 (z i), ContDiffAt ℝ ∞ f w ∧
    ⟪X w,X w⟫ = 1 ∧ ⟪X w,Y w⟫ = 0 ∧ ⟪Y w,Y w⟫ = 1 ∧
    ⟪N w,X w⟫ = 0 ∧ ⟪N w,Y w⟫ = 0 ∧ ⟪N w,N w⟫ = 1) ∧
  (∀ i, DifferentiableAt ℝ N (z i)) ∧
  (∀ i, spin ex X N (z i) > 0 ∧
    spin ex X N (z i) * spin ey Y N (z i) - spin ey X N (z i)^2 > 0)
end Wave3.Elliptic
