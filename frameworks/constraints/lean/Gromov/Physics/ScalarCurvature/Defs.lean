module

public import Gromov.Physics.Core.Geometry

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set

namespace Gromov.Physics.ScalarCurvature

variable {n : ℕ}

def linScalar (g h : Vec n → SMat n) (x : Vec n) : ℝ :=
  -(∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a b * invMetric g x i j *
      covDeriv3 g (covDerivMat g h) x a b i j) +
  (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a i * invMetric g x b j *
      covDeriv3 g (covDerivMat g h) x a b i j) -
  innerMat g (ricci g x) (h x) x

def adjScalar (g : Vec n → SMat n) (f : Vec n → ℝ) (x : Vec n) (i j : Fin n) : ℝ :=
  hessian g f x i j - laplacian g f x * g x i j - f x * ricci g x i j

def IsStaticPotential (g : Vec n → SMat n) (U : Set (Vec n)) (f : Vec n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x ∈ U, adjScalar g f x = 0

def NonStaticOn (g : Vec n → SMat n) (U : Set (Vec n)) : Prop :=
  ∀ f : Vec n → ℝ, IsStaticPotential g U f → ∀ x ∈ U, f x = 0

abbrev ScalarIdx (n : ℕ) := Unit ⊕ Fin n

def scalarState (f : Vec n → ℝ) (x : Vec n) : ScalarIdx n → ℝ
  | Sum.inl () => f x
  | Sum.inr i => pderiv i f x

def staticTensor (g : Vec n → SMat n) (x : Vec n) (i j : Fin n) : ℝ :=
  ricci g x i j - (scalarCurvature g x / ((n : ℝ) - 1)) * g x i j

def scalarConnMat (g : Vec n → SMat n) (x : Vec n) (k : Fin n) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ
  | Sum.inl (), Sum.inl () => 0
  | Sum.inl (), Sum.inr l => if l = k then 1 else 0
  | Sum.inr j, Sum.inl () => staticTensor g x k j
  | Sum.inr j, Sum.inr l => christoffel g x l k j

def scalarCurvMat (g : Vec n → SMat n) (x : Vec n) (m k : Fin n) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  fun r c =>
    pderiv m (fun y => scalarConnMat g y k r c) x -
    pderiv k (fun y => scalarConnMat g y m r c) x +
    (scalarConnMat g x k * scalarConnMat g x m -
     scalarConnMat g x m * scalarConnMat g x k) r c

def scalarGram (g : Vec n → SMat n) (x : Vec n) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  ∑ m : Fin n, ∑ k : Fin n, (scalarCurvMat g x m k)ᵀ * scalarCurvMat g x m k

def NonStaticJet (g : Vec n → SMat n) (x : Vec n) : Prop :=
  IsSymm (g x) ∧ PosDef (g x) ∧ 0 < (scalarGram g x).det

end Gromov.Physics.ScalarCurvature
end
