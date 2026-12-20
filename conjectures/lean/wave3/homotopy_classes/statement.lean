module
public import wave3.free_tori.classification
public import wave3.free_tori.proof
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori
open scoped ContDiff
open scoped unitInterval in
abbrev Time := I
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
abbrev Slot (I : Type) := I ⊕ (I × I)
abbrev Mat (J : Type) := Matrix J J ℝ

def entry (f : Space I → ℝ) (x : Space I) : Slot I → ℝ
  | .inl i => D f i x
  | .inr (i,j) => H f i j x

def frame (σ : J → Slot I) (F : J → Space I → ℝ) (x : Space I) : Mat J :=
  Matrix.of fun i j => entry (F i) x (σ j)

def Formal (A : Space I → Mat J) : Prop :=
  (∀ i j, Periodic (fun x => A x i j)) ∧ ∀ x, (A x).det ≠ 0

def Deforms (A B : Space I → Mat J) : Prop :=
  ∃ h : Time → Space I → Mat J,
    Continuous (Function.uncurry h) ∧ (∀ t x, (h t x).det ≠ 0) ∧
    (∀ t i x, h t (x + (2*Real.pi) • e i) = h t x) ∧ h 0 = A ∧ h 1 = B

def RealizesAll (σ : J → Slot I) : Prop :=
  ∀ A : Space I → Mat J, Formal A →
    ∃ F : J → Space I → ℝ, Free F ∧ Deforms A (frame σ F)

def order3 : Fin 9 → Slot (Fin 3) :=
  ![.inl 0,.inl 1,.inr (0,0),.inr (1,1),.inl 2,.inr (2,2),.inr (0,1),.inr (0,2),.inr (1,2)]

def DeLeoThree := RealizesAll order3
end Wave3.Classes
