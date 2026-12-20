module

public import gromov.curved.orbit.ratio

@[expose] public section

/-! At a persistent point, the two columns determine a unique common isotropic direction, rational in the evaluated brackets. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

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

open Gromov.Curved.Conormal.Torsion (ResidualPoint)
theorem motion (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B) : CanMove B.omegaForm := by
  classical
  obtain ⟨u,hu,hu'⟩ := Coupled.steer B h.room hn (skew_family 1 0 0)
  obtain ⟨v,hv,hv'⟩ := Coupled.steer B h.room hn (skew_family 0 1 0)
  obtain ⟨w,hw,hw'⟩ := Coupled.steer B h.room hn (skew_family 0 0 1)
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 2 := by
    have := h.room.sizes.1
    omega
  obtain ⟨O,ho,hs⟩ := h.room.control_budget hq hc h.budget
    (fun f : ↥(samples (brackets B)) => f.val)
  obtain ⟨x,y,z,hnz,hm⟩ := Torsion.three O ho ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨δ,hi,hδ⟩ := hs _ hm
  let a := x • u + y • v + z • w
  have he : reads B a = family x y z := by
    simp only [a,map_add,map_smul,hu',hv',hw',add_family]
  refine ⟨δ,x,y,z,hnz,fun i j => ?_⟩
  rw [← he]
  exact atSymbol_field (F := brackets B) (v := a) δ hi (fun f hm => hδ ⟨f,hm⟩) i j


theorem isotropic (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B) :
    Root (Mixed.info B false) := by
  obtain ⟨v,hv,ht⟩ := obstruction_all (SymbolPair.span B) B.determinant (frozen_gen B)
    (relations B) B.zero_six (fun _ x => h.test x)
    (Torsion.nonzero_form B (Torsion.motion B hn hq h))
  rw [← Mixed.extract_info]
  exact root form_skew (motion B hn hq h) ht hv

theorem unique_ratio (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B) :
    ∃! y, ∀ i, quadLine (Mixed.info B false) y i = 0 := by
  have hh := isotropic B hn hq h
  exact ⟨_,(hh.unique _).mpr rfl,fun _ hy => (hh.unique _).mp hy⟩

end Gromov.Curved.Conormal.Orbit
end
