module

public import gromov.curved.mixed.assemble
public import gromov.curved.mixed.moving

@[expose] public section

/-! Include all coefficients of the brackets and an arbitrary additional finite list in the same lifting problem. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

theorem augmented (k : Bool) (hq : 0 < q) (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    {u v w : Pol n q → K} (hu : u ∈ raw A) (hv : v ∈ raw A) (hw : w ∈ raw A)
    (S : Finset (Pol n q)) :
    ∃ (x y z : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (∀ i, δ (ξ i) = 0) ∧
      Evolves (info B k) δ (readData B k (x • u + y • v + z • w)) ∧
      ∀ f ∈ S, δ (p f) = (x • u + y • v + z • w) f := by
  classical
  let T := samples (brackets B) ∪ S
  obtain ⟨x,y,z,δ,hn,hi,hδ⟩ := lift_three hq h hf hu hv hw (fun i : ↥T => i.val)
  refine ⟨x,y,z,δ,hn,hi,?_,fun f hF => hδ ⟨f,Finset.mem_union_right _ hF⟩⟩
  have he (i j) : δ (B.omegaForm i j) = reads B (x • u + y • v + z • w) i j :=
    atSymbol_field (F := brackets B) (v := x • u + y • v + z • w) δ hi
      (fun f hm => hδ ⟨f,Finset.mem_union_left _ hm⟩) i j
  rw [← extract_info]
  exact ⟨fun _ => he _ _,fun _ _ => he _ _,fun _ => he _ _⟩

theorem rich (k : Bool) (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ) : Rich (info B k) := by
  intro P Q R
  obtain ⟨u,hu,heu⟩ := raw_data B k hn h P
  obtain ⟨v,hv,hev⟩ := raw_data B k hn h Q
  obtain ⟨w,hw,hew⟩ := raw_data B k hn h R
  obtain ⟨x,y,z,δ,hxyz,_,hh,_⟩ := augmented B k hq h hf hu hv hw ∅
  rw [map_add,map_add,map_smul,map_smul,map_smul,heu,hev,hew] at hh
  exact ⟨x,y,z,δ,hxyz,hh⟩

theorem fixed_only (k : Bool) (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    (ha : Alternative (poisson (horizontal q)) (eval₂Hom p ξ) (column B k) (column B (!k))) :
    ∃ u, (∀ i, quadLine (info B k) u i = 0) ∧
      ¬Steering
        (atBlock (eval₂Hom p ξ) u (crossBlock (poisson (horizontal q)) (column B k) (column B (!k))))
        (atBlock (eval₂Hom p ξ) u (triple (poisson (horizontal q)) (column B k) (column B (!k)))) :=
  must_stop anti (rich B k hn hq h hf) ha

end Gromov.Curved.Conormal.Mixed
end
