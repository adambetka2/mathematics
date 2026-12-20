module

public import gromov.curved.coupled.root

@[expose] public section

/-! The stationary projective ratio is impossible at a moving prime even with three remaining restrictions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

theorem can_move (hn : 9 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 3)
    (hf : Slice.Freedom p ξ) (hz : ∀ i, quadLine (info B k) r i = 0) :
    CanMove (blockB B k r) (blockT B k r) := by
  obtain ⟨δ,x,y,hnz,hr,hv,ht⟩ := (lift B k r hn hq h hf).joint hz
  have hc := cross_change anti hv hr (by intro i; simp [adjust])
  refine ⟨δ,x,y,hnz,fun i j => ?_,ht⟩
  rw [← (combine x y).1]
  exact hc i j

theorem no_stationary (hn : 9 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 3)
    (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    {D : H → Derivation ℚ E E}
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r)
    (he : Evolution (poisson (horizontal q)) (eval₂Hom p ξ) w (column B k) (column B (!k)) u D)
    (hz : ∀ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i = 0) : False := by
  obtain ⟨z,hz',hh⟩ := stationary_witness hd he hz
  simp only [read_axis anti] at hz
  exact hz' (separate (can_move B k r hn hq h hf hz) hh)

end Gromov.Curved.Conormal.Coupled
end
