module

public import gromov.curved.symbol_pair.boundary

@[expose] public section

/-! The column ratio records an extra variable. Differentiating its skew restriction couples nine mixed products to six ordinary products. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

abbrev H := Fin 3
abbrev Block (R : Type) := H → H → R
abbrev At := Bool × H × H
abbrev State (R : Type) := At → R

def nxt : H → H := ![1,2,0]
def prv : H → H := ![2,0,1]

variable {R : Type} [CommRing R]

def axial (B : Block R) (i : H) := B (prv i) (nxt i) - B (nxt i) (prv i)

def transport (B : Block R) (h i : H) (x : H → R) :=
  B (nxt h) i * x (prv h) - B (prv h) i * x (nxt h)

def change (T : Block R) (h i : H) (x : H → R) :=
  T i (nxt h) * x (prv h) - T i (prv h) * x (nxt h)

/-- The first block stores a ⊗ g. The second stores g ⊗ g. -/
def step (B T : Block R) (h : H) (v : State R) : State R
  | (false,i,j) => axial B i * v (false,h,j) +
      change T h i (fun l => v (true,l,j)) +
      transport B h j (fun l => v (false,i,l))
  | (true,i,j) => transport B h i (fun l => v (true,l,j)) +
      transport B h j (fun l => v (true,i,l))

def see (v : State R) := v (false,0,0) + v (false,1,1) + v (false,2,2)

def Hidden (B T : Block R) (v : State R) : Prop :=
  (∀ i j, v (true,i,j) = v (true,j,i)) ∧ see v = 0 ∧
  (∀ h, see (step B T h v) = 0) ∧ (∀ h k, see (step B T h (step B T k v)) = 0) ∧
  (∀ h k l, see (step B T h (step B T k (step B T l v))) = 0)

def sampleB (R : Type) [CommRing R] (i j : H) : R :=
  if (i,j) = (0,0) ∨ (i,j) = (1,2) then 1 else 0

def sampleT (R : Type) [CommRing R] (i j : H) : R :=
  if (i,j) = (0,1) then 1 else 0

end Gromov.Curved.Conormal.Mixed
end
