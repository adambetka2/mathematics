module

public import gromov.curved.torsion.power
public import gromov.curved.overlap.range

@[expose] public section

/-! A persistent obstruction over an algebraically closed evaluation field. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed Ambient.Graded SymbolPair
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

variable {J : Ideal (RingS n q)}

structure ResidualPoint (B : Board A ξ d) : Prop where
  fixed : Stable (horizontal q) (RingHom.ker p)
  free : mobile (RingHom.ker p)
  normalized : ∃ i, ξ i = 1
  test : ann n q ≤ RingHom.ker (eval₂Hom p ξ)
  budget : Slice.Freedom p ξ (n-1)
  room : Many.Room A.mat ξ (B.vec false) (B.vec true) (B.tag false) 3

end Gromov.Curved.Conormal.Torsion
end
