module
public import wave3.elliptic_surfaces.proof
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology
abbrev Plane := ℝ × ℝ
abbrev V := EuclideanSpace ℝ (Fin 4)
def ex : Plane := (1,0)
def ey : Plane := (0,1)
def s (z : Plane) := (1 - z.1^2 - z.2^2)/2
def D (u : Plane) (X : Plane → V) (z : Plane) := fderiv ℝ X z u
def spin (u : Plane) (X Y : Plane → V) (z : Plane) := s z * ⟪D u X z,Y z⟫

structure Frame where
  X : Plane → V
  Y : Plane → V
  N : Plane → V
  M : Plane → V

/-- The four Gauss formulas for the orthonormal Poincaré disk frame. -/
def Equations (F : Frame) (z : Plane) (a b c d e f : ℝ) :=
  s z • D ex F.X z = (-z.2) • F.Y z + a • F.N z + d • F.M z ∧
  s z • D ey F.X z = z.1 • F.Y z + b • F.N z + e • F.M z ∧
  s z • D ex F.Y z = z.2 • F.X z + b • F.N z + e • F.M z ∧
  s z • D ey F.Y z = (-z.1) • F.X z + c • F.N z + f • F.M z

structure Ortho (F : Frame) (z : Plane) : Prop where
  xy : ⟪F.X z,F.Y z⟫ = 0
  yy : ⟪F.Y z,F.Y z⟫ = 1
  nx : ⟪F.N z,F.X z⟫ = 0
  ny : ⟪F.N z,F.Y z⟫ = 0
  nn : ⟪F.N z,F.N z⟫ = 1
  mx : ⟪F.M z,F.X z⟫ = 0
  my : ⟪F.M z,F.Y z⟫ = 0
  mn : ⟪F.M z,F.N z⟫ = 0
  mm : ⟪F.M z,F.M z⟫ = 1

/-- Only first derivatives are glued, for the immersion and second normal. -/
def Pair (X Y : Plane → V) (x y : Plane) (θ : ℝ) : Prop :=
  X x = Real.cos θ • X y + Real.sin θ • Y y ∧
  Y x = (-Real.sin θ) • X y + Real.cos θ • Y y

variable {U : Type} [TopologicalSpace U]
structure Adapted (P : Octagon U) (z : U → Plane) (F : Frame) (A B : Form U) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ F.X (z i) ∧ ContDiffAt ℝ ∞ F.Y (z i) ∧
    DifferentiableAt ℝ F.M (z i)
  localFrame : ∀ i, ∀ᶠ w in 𝓝 (z i), Ortho F w ∧ ∃ a b c d e f, Equations F w a b c d e f
  coeff : ∀ i, Equations F (z i) (A.a i) (A.b i) (A.c i) (B.a i) (B.b i) (B.c i)
  positive : ∀ i, A.a i > 0 ∧ A.det i > 0
  edges : ∀ (i : Fin 4) (t : I),
    let x := z (P.edge (Fin.castAdd 4 i) t)
    let y := z (P.edge (Fin.natAdd 4 i) (unitInterval.symm t))
    Pair F.X F.Y x y (P.angle i t) ∧
    Pair (fun w => s w • D ex F.M w) (fun w => s w • D ey F.M w) x y (P.angle i t)
end Wave3.Elliptic
