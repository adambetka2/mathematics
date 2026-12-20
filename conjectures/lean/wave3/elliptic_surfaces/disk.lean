module
public import wave3.elliptic_surfaces.glue
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology
variable {U : Type} [TopologicalSpace U]

def tangent (f : Plane → V) (u w : Plane) := s w • D u f w
def frameOf (f N M : Plane → V) : Frame := ⟨tangent f ex,tangent f ey,N,M⟩

/-- Compatibility of first derivatives, expressed in disk unit vectors. -/
def Descends (P : Octagon U) (z : U → Plane) (f : Plane → V) :=
  ∀ (i : Fin 4) (t : I), Pair (tangent f ex) (tangent f ey)
    (z (P.edge (Fin.castAdd 4 i) t)) (z (P.edge (Fin.natAdd 4 i) (unitInterval.symm t)))
    (P.angle i t)

def EllipticImmersion (P : Octagon U) (z : U → Plane) (f N M : Plane → V) : Prop :=
  let F := frameOf f N M
  (∀ i, ∀ᶠ w in 𝓝 (z i), ContDiffAt ℝ ∞ f w ∧ Ortho F w ∧ ⟪F.X w,F.X w⟫ = 1) ∧
  (∀ i, ContinuousAt N (z i) ∧ DifferentiableAt ℝ M (z i)) ∧
  (∀ i, spin ex F.X N (z i) > 0 ∧
    spin ex F.X N (z i) * spin ey F.Y N (z i) - spin ey F.X N (z i)^2 > 0) ∧
  Descends P z f ∧ Descends P z M

lemma spin_cont {X N : Plane → V} {z : Plane} (u : Plane)
    (h : ContDiffAt ℝ ∞ X z) (hn : ContinuousAt N z) : ContinuousAt (spin u X N) z := by
  have hd : ContinuousAt (D u X) z :=
    (h.fderiv_right (m := 1) (by simp)).continuousAt.clm_apply continuousAt_const
  have hs : ContinuousAt s z := by unfold s; fun_prop
  exact hs.mul (hd.inner hn)

def shape (z : C(U, Plane)) (X Y N : Plane → V) (hx : ∀ i, ContDiffAt ℝ ∞ X (z i))
    (hy : ∀ i, ContDiffAt ℝ ∞ Y (z i)) (hn : ∀ i, ContinuousAt N (z i)) : Form U :=
  ⟨⟨spin ex X N ∘ z,continuous_iff_continuousAt.mpr fun i =>
    (spin_cont ex (hx i) (hn i)).comp (z.continuous.continuousAt)⟩,
   ⟨spin ey X N ∘ z,continuous_iff_continuousAt.mpr fun i =>
    (spin_cont ey (hx i) (hn i)).comp (z.continuous.continuousAt)⟩,
   ⟨spin ey Y N ∘ z,continuous_iff_continuousAt.mpr fun i =>
    (spin_cont ey (hy i) (hn i)).comp (z.continuous.continuousAt)⟩⟩
end Wave3.Elliptic
