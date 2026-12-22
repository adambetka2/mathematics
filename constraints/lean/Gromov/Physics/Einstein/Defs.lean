module

public import Gromov.Physics.ScalarCurvature.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set
open Gromov.Physics.ScalarCurvature

namespace Gromov.Physics.Einstein

variable {n : ℕ}

def hamiltonian (g K : Vec n → SMat n) (x : Vec n) : ℝ :=
  scalarCurvature g x + (traceMat g K x) ^ 2 - innerMat g (K x) (K x) x

def momentum (g K : Vec n → SMat n) (x : Vec n) (j : Fin n) : ℝ :=
  2 * (∑ i, ∑ k, invMetric g x i k * covDerivMat g K x k i j -
       ∑ a, ∑ b, invMetric g x a b * covDerivMat g K x j a b)

def einsteinMap (g K : Vec n → SMat n) (x : Vec n) : ℝ × Vec n :=
  (hamiltonian g K x, momentum g K x)

def matSquare (g K : Vec n → SMat n) (x : Vec n) (i j : Fin n) : ℝ :=
  ∑ a, ∑ b, K x i a * invMetric g x a b * K x b j

def linHamiltonian (g K h k : Vec n → SMat n) (x : Vec n) : ℝ :=
  linScalar g h x +
  2 * innerMat g (fun i j => matSquare g K x i j - traceMat g K x * K x i j) (h x) x +
  2 * innerMat g (fun i j => traceMat g K x * g x i j - K x i j) (k x) x

def linMomentum (g K h k : Vec n → SMat n) (x : Vec n) (j : Fin n) : ℝ :=
  2 * (∑ i, ∑ a, invMetric g x i a * covDerivMat g k x a i j -
       ∑ a, ∑ b, invMetric g x a b * covDerivMat g k x j a b) +
  2 * (-(∑ i, ∑ a, ∑ p, ∑ q, invMetric g x i p * invMetric g x a q * h x p q *
          covDerivMat g K x a i j) -
       (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l *
          covDerivMat g h x a i m * K x l j) +
       (1 / 2 : ℝ) * (∑ m, ∑ a, ∑ b, ∑ c, invMetric g x m a * invMetric g x b c *
          covDerivMat g h x a b c * K x m j) +
       (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b *
          K x a b * covDerivMat g h x j i l) +
       (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b *
          covDerivMat g K x j a b * h x i l))

def linEinstein (g K h k : Vec n → SMat n) (x : Vec n) : ℝ × Vec n :=
  (linHamiltonian g K h k x, linMomentum g K h k x)

def divYK (g K : Vec n → SMat n) (Y : Vec n → Vec n) (x : Vec n) : ℝ :=
  ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b *
    (covDerivVec g Y x a b * K x m l + Y x b * covDerivMat g K x a m l)

def adjEinsteinH (g K : Vec n → SMat n) (N : Vec n → ℝ) (Y : Vec n → Vec n)
    (x : Vec n) (i j : Fin n) : ℝ :=
  adjScalar g N x i j +
  2 * N x * (matSquare g K x i j - traceMat g K x * K x i j) +
  lieDerivMat g Y K x i j -
  divCovec g Y x * K x i j -
  divYK g K Y x * g x i j

def adjEinsteinK (g K : Vec n → SMat n) (N : Vec n → ℝ) (Y : Vec n → Vec n)
    (x : Vec n) (i j : Fin n) : ℝ :=
  2 * (divCovec g Y x + N x * traceMat g K x) * g x i j -
  (lieDerivMetric g Y x i j + 2 * N x * K x i j)

def adjEinstein (g K : Vec n → SMat n) (N : Vec n → ℝ) (Y : Vec n → Vec n)
    (x : Vec n) : SMat n × SMat n :=
  (adjEinsteinH g K N Y x, adjEinsteinK g K N Y x)

def IsKID (g K : Vec n → SMat n) (U : Set (Vec n)) (N : Vec n → ℝ) (Y : Vec n → Vec n) : Prop :=
  ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ Y ∧ ∀ x ∈ U, adjEinstein g K N Y x = (0, 0)

def NoKIDOn (g K : Vec n → SMat n) (U : Set (Vec n)) : Prop :=
  ∀ N Y, IsKID g K U N Y → ∀ x ∈ U, N x = 0 ∧ Y x = 0

abbrev StrictPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

abbrev KIDIdx (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n ⊕ StrictPair n

def omegaEntry (W : KIDIdx n → ℝ) (i j : Fin n) : ℝ :=
  if h1 : i < j then W (Sum.inr (Sum.inr (Sum.inr ⟨(i, j), h1⟩)))
  else if h2 : j < i then -W (Sum.inr (Sum.inr (Sum.inr ⟨(j, i), h2⟩)))
  else 0

def kidState (g : Vec n → SMat n) (N : Vec n → ℝ) (Y : Vec n → Vec n)
    (x : Vec n) : KIDIdx n → ℝ
  | Sum.inl () => N x
  | Sum.inr (Sum.inl i) => pderiv i N x
  | Sum.inr (Sum.inr (Sum.inl i)) => Y x i
  | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)) =>
      (1 / 2 : ℝ) * (covDerivVec g Y x i j - covDerivVec g Y x j i)

def kidConnApply (g K : Vec n → SMat n) (x : Vec n) (k : Fin n)
    (W : KIDIdx n → ℝ) : KIDIdx n → ℝ :=
  let Nv : ℝ := W (Sum.inl ())
  let pv : Vec n := fun i => W (Sum.inr (Sum.inl i))
  let Yv : Vec n := fun i => W (Sum.inr (Sum.inr (Sum.inl i)))
  let Om : SMat n := fun i j => omegaEntry W i j
  let tau : ℝ := traceMat g K x
  let Ksq : ℝ := innerMat g (K x) (K x) x
  let divK : Vec n := fun j => ∑ a, ∑ b, invMetric g x a b * covDerivMat g K x a b j
  let Xmat : SMat n := fun i j =>
    -Nv * (ricci g x i j + tau * K x i j) +
    ∑ l, ∑ m, invMetric g x l m *
      (Yv m * covDerivMat g K x l i j + Om i m * K x l j + Om j m * K x l i)
  let trX : ℝ := ∑ i, ∑ j, invMetric g x i j * Xmat i j
  let YdivK : ℝ := ∑ l, ∑ b, invMetric g x l b * Yv b * divK l
  let phiScal : ℝ := (trX + Nv * Ksq - YdivK) / ((n : ℝ) - 1)
  fun idx =>
    match idx with
    | Sum.inl () => pv k
    | Sum.inr (Sum.inl j) =>
        (-Xmat k j + phiScal * g x k j) + ∑ l, christoffel g x l k j * pv l
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        Om k j - Nv * K x k j + ∑ l, christoffel g x l k j * Yv l
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)) =>
        (∑ l, riemann g x l k i j * Yv l) +
        (-pv i * K x j k + pv j * K x i k -
          Nv * (covDerivMat g K x i j k - covDerivMat g K x j i k)) +
        ∑ l, (christoffel g x l k i * Om l j + christoffel g x l k j * Om i l)

def kidConnMat (g K : Vec n → SMat n) (x : Vec n) (k : Fin n) :
    Matrix (KIDIdx n) (KIDIdx n) ℝ :=
  fun r c => kidConnApply g K x k (Pi.single c 1) r

def kidCurvMat (g K : Vec n → SMat n) (x : Vec n) (m k : Fin n) :
    Matrix (KIDIdx n) (KIDIdx n) ℝ :=
  fun r c =>
    pderiv m (fun y => kidConnMat g K y k r c) x -
    pderiv k (fun y => kidConnMat g K y m r c) x +
    (kidConnMat g K x k * kidConnMat g K x m -
     kidConnMat g K x m * kidConnMat g K x k) r c

def kidGram (g K : Vec n → SMat n) (x : Vec n) :
    Matrix (KIDIdx n) (KIDIdx n) ℝ :=
  ∑ m : Fin n, ∑ k : Fin n, (kidCurvMat g K x m k)ᵀ * kidCurvMat g K x m k

def NoKIDJet (g K : Vec n → SMat n) (x : Vec n) : Prop :=
  IsSymm (g x) ∧ PosDef (g x) ∧ IsSymm (K x) ∧ 0 < (kidGram g K x).det

end Gromov.Physics.Einstein
end
