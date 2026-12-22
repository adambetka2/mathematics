module

public import MassGap.ContinuumTarget.Sector
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped ContDiff Manifold
open Gromov.Physics Gromov.Physics.YangMills
open Filter Topology
namespace YMMassGap.ContinuumTarget

structure Gauge where
  d : ℕ
  alg : MetricLieAlg d
  nonabelian : ∃ v w, alg.bracket v w ≠ 0
  simple : ∀ I : Submodule ℝ (Vec d),
    (∀ v w, w ∈ I → alg.bracket v w ∈ I) → I = ⊥ ∨ I = ⊤
  ca : ℝ
  positive : 0 < ca
  casimir : HasAdjointCasimir alg ca
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [compact : CompactSpace G]
  [connected : ConnectedSpace G]
  [charts : ChartedSpace (Vec d) G]
  [lie : LieGroup 𝓘(ℝ, Vec d) ∞ G]
  Exp : Vec d → G
  smooth : ContMDiff 𝓘(ℝ, Vec d) 𝓘(ℝ, Vec d) ∞ Exp
  regular : Function.Bijective (mfderiv 𝓘(ℝ, Vec d) 𝓘(ℝ, Vec d) Exp 0)
  at_zero : Exp 0 = 1
  flow : ∀ (v : Vec d) (s t : ℝ), Exp ((s+t) • v) = Exp (s • v) * Exp (t • v)
  Ad : G → Vec d ≃ₗ[ℝ] Vec d
  action : ∀ a b v, Ad (a*b) v = Ad a (Ad b v)
  conjugation : ∀ a v, Exp (Ad a v) = a * Exp v * a⁻¹
  metric : ∀ a v w, euclInner (Ad a v) (Ad a w) = euclInner v w
  tangent : ∀ v w, HasDerivAt (fun t : ℝ => Ad (Exp (t • v)) w) (alg.bracket v w) 0

structure Lorentz where
  L : X ≃L[ℝ] X
  metric : ∀ x y, mink (L x) (L y) = mink x y
  orientation : LinearMap.det L.toLinearEquiv.toLinearMap = 1
  orthochronous : ∀ p, Forward p → Forward (L p)

instance : TopologicalSpace Lorentz :=
  TopologicalSpace.induced (fun Λ : Lorentz => Λ.L.toContinuousLinearMap) inferInstance

def Lorentz.id : Lorentz where
  L := ContinuousLinearEquiv.refl ℝ X
  metric := by intros; rfl
  orientation := LinearMap.det_id
  orthochronous := fun _ h => h

def Lorentz.mul (Λ M : Lorentz) : Lorentz where
  L := M.L.trans Λ.L
  metric := fun x y => (Λ.metric (M.L x) (M.L y)).trans (M.metric x y)
  orientation := by
    change LinearMap.det (Λ.L.toLinearEquiv.toLinearMap * M.L.toLinearEquiv.toLinearMap) = 1
    rw [map_mul, Λ.orientation, M.orientation, one_mul]
  orthochronous := fun p hp => Λ.orthochronous _ (M.orthochronous p hp)

namespace Gauge
variable (g : Gauge)

abbrev Jet := (n : ℕ) → (Fin n → Index) → Index → Index → Vec g.d

def covariant (A : YMField 4 g.d) (i j : Index) :
    (n : ℕ) → (Fin n → Index) → X → Vec g.d
  | 0, _ => fun x => ymCurvature g.alg A x i j
  | n+1, a => fun x =>
    ymCovDeriv g.alg A (covariant A i j n (fun k => a k.succ)) x (a 0)

def jet (A : YMField 4 g.d) (x : X) : g.Jet :=
  fun n a i j => g.covariant A i j n a x

def rotate (u : g.G) (J : g.Jet) : g.Jet := fun n a i j => g.Ad u (J n a i j)

def pull (Λ : Lorentz) (J : g.Jet) : g.Jet := fun n a i j =>
  ∑ b : Fin n → Index, ∑ k : Index, ∑ l : Index,
    ((∏ r, Λ.L (eVec (a r)) (b r)) * Λ.L (eVec i) k * Λ.L (eVec j) l) • J n b k l

inductive Poly : ℕ → (g.Jet → ℝ) → Prop
  | const (c : ℝ) : Poly 0 (fun _ => c)
  | slot {n : ℕ} (a : Fin n → Index) (i j : Index) (b : Fin g.d) :
      Poly (n+2) (fun J => J n a i j b)
  | add {n : ℕ} {p q : g.Jet → ℝ} : Poly n p → Poly n q → Poly n (fun J => p J + q J)
  | mul {n m : ℕ} {p q : g.Jet → ℝ} :
      Poly n p → Poly m q → Poly (n+m) (fun J => p J * q J)
  | weaken {n m : ℕ} {p : g.Jet → ℝ} : Poly n p → n ≤ m → Poly m p

structure Label where
  dim : ℕ
  val : g.Jet → ℝ
  poly : g.Poly dim val
  invariant : ∀ u J, val (g.rotate u J) = val J

def identity : g.Label where
  dim := 0
  val := fun _ => 1
  poly := .const 1
  invariant := by intros; rfl

theorem poly_sum {ι : Type} {n : ℕ} (s : Finset ι) (p : ι → g.Jet → ℝ)
    (hp : ∀ i, g.Poly n (p i)) : g.Poly n (fun J => ∑ i ∈ s, p i J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (g := g) 0).weaken (Nat.zero_le n)
  | @insert a s h ih =>
    simp only [Finset.sum_insert h]
    exact .add (hp a) ih

def curvaturePair (i j k l : Index) : g.Label where
  dim := 4
  val := fun J => euclInner (J 0 Fin.elim0 i j) (J 0 Fin.elim0 k l)
  poly := by
    refine g.poly_sum Finset.univ (fun b J => J 0 Fin.elim0 i j b * J 0 Fin.elim0 k l b) ?_
    intro b
    exact .mul (.slot Fin.elim0 i j b) (.slot Fin.elim0 k l b)
  invariant := fun u _ => g.metric u _ _

theorem curvaturePair_eval (A : YMField 4 g.d) (x : X) (i j k l : Index) :
    (g.curvaturePair i j k l).val (g.jet A x) =
      euclInner (ymCurvature g.alg A x i j) (ymCurvature g.alg A x k l) := rfl

end Gauge
end YMMassGap.ContinuumTarget
