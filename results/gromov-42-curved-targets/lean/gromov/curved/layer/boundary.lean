module

public import gromov.curved.layer.symbol

@[expose] public section

/-! The same entry ideal cannot have both zero and nonzero square at a persistent point. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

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

open Coupled (traceless prescribe readT rateT)
open Gromov.Curved.Conormal.Torsion (ResidualPoint)

theorem killed (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B) :
    (Torsion.entries B)^2 ≤ Torsion.localAnn (eval₂Hom p ξ) := by
  let P := outside (eval₂Hom p ξ)
  have he (i) : Lead (B.out i false • gen B false + B.out i true • gen B true) := by
    simpa only [rowRel,Board.six,join_fst,join_snd] using relations B i
  have hv (i) : ∃ j, B.six i = B.out j false ∨ B.six i = B.out j true := by
    obtain ⟨j,rfl|rfl⟩ := columns i
    · exact ⟨j,Or.inl (join_fst _ _ _)⟩
    exact ⟨j,Or.inr (join_snd _ _ _)⟩
  have hD : B.Z.det ∈ P := B.determinant
  exact Layer.square (Localization P) P (LocalizedModule.mkLinearMap P (Residual n q))
    rfl hD (SymbolPair.span B) (frozen_gen B) he (fun i => B.zero_out i false)
    (fun i => B.zero_out i true) hv (Orbit.isotropic B hn hq h)
    (fun a => direction B a hn hq h)

theorem no_point (hn : 9 ≤ n) (hq : 0 < q) : ¬ ResidualPoint B :=
  fun h => Torsion.survives B hn hq h (killed B hn hq h)

theorem no_thick (hn : 9 ≤ n) (hq : 0 < q) : ¬ Torsion.Thick n q := by
  rintro ⟨E,_,_,_,p',ξ',ν',_,A',d',B',h,_⟩
  exact no_point B' hn hq h

end Gromov.Curved.Conormal.Layer
end
