module

public import gromov.curved.torsion.square

@[expose] public section

/-! At the first missing dimension, a putative obstruction has symplectic bracket and nilpotence index at least three. -/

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

def Thick (n q : ℕ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
    (p : Pol n q →+* K) (ξ : Fin n → K) (ν : Type) (_ : Fintype ν)
    (A : Adapter p ν) (d : ℕ) (B : Board A ξ d), ResidualPoint B ∧ ¬Degenerate B.omegaForm ∧
    ∃ m : ℕ, 2 ≤ m ∧ ¬(entries B)^m ≤ localAnn (eval₂Hom p ξ) ∧
      (entries B)^(m+1) ≤ localAnn (eval₂Hom p ξ)

theorem last [IsAlgClosed K] (hn : 9 ≤ n) (hq : 0 < q)
    (h : ResidualPoint B) : ∃ m : ℕ, 2 ≤ m ∧ ¬(entries B)^m ≤ localAnn (eval₂Hom p ξ) ∧
      (entries B)^(m+1) ≤ localAnn (eval₂Hom p ξ) := by
  classical
  have hf : Slice.Freedom p ξ := Many.expand h.budget (by omega)
  have hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ ann n q := by
    intro s
    rw [A.sub]
    exact minor_mem _ _ (A.normal_c s)
  have hx := power B hn hq h.room hf hs
  have hu := survives B hn hq h
  have h1 : 2 < Nat.find hx := Nat.lt_of_not_ge (fun hh => hu (by
    exact (Ideal.pow_le_pow_right (I := entries B) hh).trans (Nat.find_spec hx)))
  refine ⟨Nat.find hx - 1,by omega,Nat.find_min hx (by omega),?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec hx

theorem necessary (hn : 9 ≤ n) (hq : slots n < q)
    (h2 : n ≤ 2 * (q - slots n) + 7) (h : ¬Case42 n q) : Thick n q := by
  obtain ⟨E,hE,_,r,z,μ,hμ,N,hs,hm,hI,⟨j,hj⟩,hz,_,_,_,_,hl,_⟩ :=
    Coupled.persistent_only hn hq h2 h
  let L := AlgebraicClosure E
  let a := algebraMap E L
  let w := a.comp r
  let y := a ∘ z
  have he : RingHom.ker w = RingHom.ker r := RingHom.ker_comp_of_injective r a.injective
  have hy : y j = 1 := by rw [show y j = a (z j) from rfl,hj,map_one]
  have hne : y ≠ 0 := fun h => one_ne_zero (α := L) (hy.symm.trans (congrFun h j))
  have ha : mobile (RingHom.ker w) := he.symm ▸ hm
  have hb : ∀ F ∈ ann n q, eval₂Hom w y F = 0 := by
    intro F hF
    have hu := congrArg a (show eval₂Hom r z F = 0 from hl hF)
    rw [MvPolynomial.map_eval₂Hom,map_zero] at hu
    exact hu
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  have hf : Slice.Freedom w y (n-1) := SymbolPair.free ha hy
  have hg : Slice.Freedom w y := Many.expand hf (by omega)
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt w (Adapter.rank hg.no_tests hu)
  obtain ⟨u,v,t,hp⟩ := A.pairs_of hq hne (slow ha hb) (fun s => by
    apply hb
    rw [A.sub]
    exact minor_mem _ _ (A.normal_c s))
  have hc := hp.either.resolve_right (fun ht =>
    hp.fixed_simple hne ht (hg.fixed A) (hq.trans_le A.count))
  have hr := Many.room (loss := 3) hq (by omega) (by omega) hp hc hne (hg.fixed A)
  obtain ⟨d,_,⟨B⟩⟩ := hr.board (by omega)
  have ht : ResidualPoint B := ⟨he.symm ▸ hs,ha,⟨j,hy⟩,fun _ => hb _,hf,Many.change_basis B hr⟩
  exact ⟨L, inferInstance,inferInstance,inferInstance,w,y,ν,hν,A,d,B,ht,invertible B (motion B hn (by omega) ht) ht,last B hn (by omega) ht⟩

theorem nine (h : ¬Case42 9 46) : Thick 9 46 :=
  necessary (by decide) (by decide) (by decide) h

end Gromov.Curved.Conormal.Torsion
end
