module

public import gromov.curved.torsion.obstruction
public import gromov.curved.torsion.limit

@[expose] public section

/-! Two residual constraints leave a direction in the three-parameter test. -/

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

omit [CharZero K] in
lemma three {E : Type} [AddCommGroup E] [Module K E]
    (O : E →ₗ[K] (Fin n → K)) (ho : finrank K (range O) ≤ 2) (a b c : E) :
    ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ O (x • a + y • b + z • c) = 0 := by
  let L : (Fin 3 → K) →ₗ[K] E := Fintype.linearCombination K ![a,b,c]
  have hi : ¬ Function.Injective (O.comp L) := by
    intro hi
    have hh := Submodule.finrank_mono (LinearMap.range_comp_le_range L O)
    rw [finrank_range_of_inj hi,finrank_pi,Fintype.card_fin] at hh
    omega
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨u,hu,hu'⟩ := hi
  refine ⟨u 0,u 1,u 2,?_,?_⟩
  · by_contra! h
    exact hu' (by funext i; fin_cases i <;> simp [h])
  simp only [LinearMap.comp_apply,L,Fintype.linearCombination_apply,Fin.sum_univ_three] at hu
  exact hu

omit [CharZero K] in
lemma add_net (x y z : K) :
    x • net 1 0 0 + y • net 0 1 0 + z • net 0 0 1 = net x y z := by
  funext i j
  simp only [net,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  split_ifs <;> simp

theorem motion (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B) : CanMove B.omegaForm := by
  classical
  obtain ⟨u,hu,hu'⟩ := Coupled.steer B h.room hn (net_skew 1 0 0)
  obtain ⟨v,hv,hv'⟩ := Coupled.steer B h.room hn (net_skew 0 1 0)
  obtain ⟨w,hw,hw'⟩ := Coupled.steer B h.room hn (net_skew 0 0 1)
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 2 := by
    have := h.room.sizes.1
    omega
  obtain ⟨O,ho,hs⟩ := h.room.control_budget hq hc h.budget
    (fun f : ↥(samples (brackets B)) => f.val)
  obtain ⟨x,y,z,hnz,hm⟩ := three O ho ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨δ,hi,hδ⟩ := hs _ hm
  let a := x • u + y • v + z • w
  have he : reads B a = net x y z := by
    simp only [a,map_add,map_smul,hu',hv',hw',add_net]
  refine ⟨δ,x,y,z,hnz,fun i j => ?_⟩
  rw [← he]
  exact atSymbol_field (F := brackets B) (v := a) δ hi (fun f hm => hδ ⟨f,hm⟩) i j

theorem nonzero_form (hd : CanMove B.omegaForm) : ∃ i j, B.omegaForm i j ≠ 0 := by
  obtain ⟨δ,a,b,c,hn,hδ⟩ := hd
  by_contra! hh
  have hu := hδ 4 0
  have hv := hδ 2 0
  have hw := hδ 2 5
  simp [hh,net] at hu hv hw
  exact hn.elim (fun h => h hu.symm) (fun h => h.elim (fun h => h hv.symm) (fun h => h hw.symm))

theorem invertible (hd : CanMove B.omegaForm) (h : ResidualPoint B) : ¬Degenerate B.omegaForm := by
  obtain ⟨z,hz,ht⟩ := obstruction_all (SymbolPair.span B) B.determinant (frozen_gen B)
    (relations B) B.zero_six (fun _ x => h.test x) (nonzero_form B hd)
  exact net_test hd ht hz

end Gromov.Curved.Conormal.Torsion
end
