module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Wave3.KID
open Filter Topology Set

abbrev I := Fin 3
abbrev S := I → I → ℝ
abbrev T := I → S
abbrev U := I → T
/-- In an orthonormal frame, Ric, K, ∇Ric, ∇K and ∇²K, with derivative slots first. -/
abbrev Data := S × S × T × T × U
def R (z : Data) := z.1
def K (z : Data) := z.2.1
def V (z : Data) := z.2.2.1
def B (z : Data) := z.2.2.2.1
def H (z : Data) := z.2.2.2.2

def δ (i j : I) : ℝ := if i = j then 1 else 0
def tr (a : S) := ∑ i, a i i
def dot (a b : S) := ∑ i, ∑ j, a i j * b i j
def curv (r : S) (a b i j : I) :=
  δ a i*r b j + δ b j*r a i - δ a j*r b i - δ b i*r a j -
    tr r/2*(δ a i*δ b j - δ a j*δ b i)

def comm (r k : S) (a b i j : I) :=
  ∑ l, (curv r a b i l * k l j + curv r a b j l * k i l)

def mom (b : T) (i : I) := ∑ j, (b j i j - b i j j)

/-- Formal vacuum data through first derivatives of both constraints.
The commutator and contracted Bianchi identities encode the frame restrictions. -/
structure Vacuum (Λ : ℝ) (z : Data) : Prop where
  ric : ∀ i j, R z i j = R z j i
  second : ∀ i j, K z i j = K z j i
  dric : ∀ a i j, V z a i j = V z a j i
  dsecond : ∀ a i j, B z a i j = B z a j i
  ddsecond : ∀ a b i j, H z a b i j = H z a b j i
  commute : ∀ a b i j, H z a b i j - H z b a i j = comm (R z) (K z) a b i j
  bianchi : ∀ a, 2 * (∑ j, V z j a j) = tr (V z a)
  scalar : tr (R z) + (tr (K z))^2 - dot (K z) (K z) = 2*Λ
  vector : ∀ i, mom (B z) i = 0
  dscalar : ∀ a, tr (V z a) + 2 * tr (K z) * tr (B z a) - 2 * dot (K z) (B z a) = 0
  dvector : ∀ a i, mom (H z a) i = 0

/-- Lapse, shift, lapse gradient and independent rotation entries. -/
abbrev State := Fin 10 → ℝ
def X (w : State) (i : I) := w ⟨i.val+1,by omega⟩
def P (w : State) (i : I) := w ⟨i.val+4,by omega⟩
def F (w : State) : S := ![![0,w 7,w 8],![-w 7,0,w 9],![-w 8,-w 9,0]]
def A (z : Data) (w : State) (i j : I) := F w i j - w 0 * K z i j

def G (Λ : ℝ) (z : Data) (i j : I) :=
  R z i j + tr (K z) * K z i j - 2*(∑ l, K z i l * K z l j) - Λ * δ i j

def DG (z : Data) (a i j : I) :=
  V z a i j + tr (B z a)*K z i j + tr (K z)*B z a i j -
    2*(∑ l, (B z a i l*K z l j + K z i l*B z a l j))

/-- Vacuum KID Hessian from (5.4). -/
def Hess (Λ : ℝ) (z : Data) (w : State) (i j : I) :=
  w 0 * G Λ z i j - ∑ l, (X w l*B z l i j + A z w i l*K z l j + A z w j l*K z i l)

def NK (z : Data) (w : State) (a i j : I) := P w a*K z i j + w 0*B z a i j

def DDNK (Λ : ℝ) (z : Data) (w : State) (a b i j : I) :=
  Hess Λ z w a b*K z i j + P w a*B z b i j + P w b*B z a i j + w 0*H z a b i j

/-- (5.6), using the uncommuted second derivative order. -/
def lie (Λ : ℝ) (z : Data) (w : State) (i j : I) :=
  ∑ l, ((X w l*V z l i j + A z w i l*R z l j + A z w j l*R z i l) -
    (DDNK Λ z w l l i j + DDNK Λ z w i j l l -
      DDNK Λ z w l i j l - DDNK Λ z w l j i l))

def curlK (z : Data) (a i j : I) := B z a i j - B z i a j
def C (z : Data) (w : State) (j a l : I) := -(NK z w j a l + NK z w a j l - NK z w l j a)

/-- (5.7)–(5.8), evaluated at a first-order vacuum jet. -/
def curl (Λ : ℝ) (z : Data) (w : State) (a i j : I) :=
  (∑ l, (curv (R z) a i j l*P w l +
    X w l*(H z l a i j - H z l i a j) +
    A z w a l*curlK z l i j + A z w i l*curlK z a l j + A z w j l*curlK z a i l +
    C z w j a l*K z i l - C z w j i l*K z a l)) -
  (P w a*G Λ z i j + w 0*DG z a i j - P w i*G Λ z a j - w 0*DG z i a j)

def Compatible (Λ : ℝ) (z : Data) (w : State) : Prop :=
  (∀ i j, lie Λ z w i j = 0) ∧ (∀ a i j, curl Λ z w a i j = 0)

def Excludes (Λ : ℝ) (z : Data) : Prop := ∀ w, Compatible Λ z w → w = 0

def GenericExclusion : Prop :=
  ∀ Λ : ℝ, ∃ D : Set Data, IsOpen D ∧ (∀ z ∈ D, Excludes Λ z) ∧
    ∀ z, Vacuum Λ z → z ∈ closure (D ∩ {y | Vacuum Λ y})
end Wave3.KID
