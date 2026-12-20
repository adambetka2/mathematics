module

public import gromov.curved.coupled.rank
public import gromov.curved.mixed.member

@[expose] public section

/-! All three projections for each nonzero kernel member remain independent even with three losses. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room Source)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

open Gromov.Curved.Conormal.Pencil (ShiftPair)

variable (F : Frame M ξ)

lemma one_absorb (h : Room M ξ b c t 3) {a : H → K}
    (he : Adapter.contract (F.combine a) b = 0)
    {y z : Sym n K} (hmv : ShiftPair M ξ b c y z) :
    Adapter.contract (F.combine a) y ∈ range (singleSpace F b c a) := by
  obtain ⟨δ,hi,hs,⟨u,v,hy⟩,_⟩ := hmv
  have hh := F.unchanged h.ne δ hi hs
  have hm := congrArg (fun u => δ ∘ u) he
  rw [show δ ∘ (0 : Vec n K) = 0 by ext; simp,deriv_vary,F.rate_comb δ hh] at hm
  have hp := congrArg (Adapter.contract (F.combine a)) hy
  rw [show (fun i => -δ (b i)) = -(δ ∘ b) from rfl,map_add,map_smul,map_smul,
    map_sub,map_neg,he,smul_zero,zero_add] at hp
  refine ⟨(δ ∘ a,-v),?_⟩
  change Adapter.vary b (Fintype.linearCombination K F.u (δ ∘ a)) +
    -v • Adapter.contract (F.combine a) c = _
  rw [Fintype.linearCombination_apply,neg_smul,hp]
  change Adapter.contract (F.combine (δ ∘ a)) b + _ = _
  rw [eq_neg_of_add_eq_zero_left hm]
  abel

theorem single_independent (h : Room M ξ b c t 3) (hn : 9 ≤ n) {a : H → K}
    (he : Adapter.contract (F.combine a) b = 0) : a = 0 := by
  by_contra ha
  obtain ⟨u,hu,hu'⟩ := Many.independent F h (by omega) ha
  have hk : finrank K (LinearMap.ker (scalar ξ)) ≤ finrank K (range (singleSpace F b c a)) + 3 := by
    let g := (Adapter.contract (F.combine a)).domRestrict (Source ξ)
    have hg : LinearMap.ker (scalar ξ) ≤ range g := by
      intro w hw
      exact move_ortho hu hu' hw
    apply (Submodule.finrank_mono hg).trans
    apply h.motion g _ 1 0
    intro y hm
    simpa only [g,one_smul,zero_smul,LinearMap.domRestrict_apply] using one_absorb F h he hm
  have hr := (scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi,Fintype.card_fin] at hr
  have hc := hk.trans (Nat.add_le_add_right (singleSpace F b c a).finrank_range_le _)
  rw [finrank_prod,finrank_pi,Fintype.card_fin,finrank_self] at hc
  omega

lemma project (h : Room M ξ b c t 3) (hn : 9 ≤ n) :
    Function.Surjective (projection F b) := by
  by_contra hs
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  obtain ⟨L,hl,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show v ∉ range (projection F b) from fun ⟨x,hx⟩ => hv x hx) inferInstance
  let a := fun i : H => L (unitRows K i)
  have he (x : H → K) : L x = ∑ i, x i * a i := by
    have hh : ∑ i, x i • unitRows K i = x := by
      ext j; simp [unitRows,Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [← hh,map_sum]
    simp [a]
  have ha : a = 0 := by
    apply single_independent F h hn
    apply dotProduct_eq_zero
    intro x
    have hx : L (projection F b x) ∈ (range (projection F b)).map L :=
      ⟨_,⟨x,rfl⟩,rfl⟩
    rw [hz,Submodule.mem_bot,he] at hx
    change Adapter.vary b (F.combine a) ⬝ᵥ x = 0
    simp only [Frame.combine,map_sum,map_smul,sum_dotProduct,smul_dotProduct,smul_eq_mul]
    simpa only [projection,LinearMap.pi_apply,Adapter.scalar,LinearMap.coe_mk,AddHom.coe_mk,
      mul_comm] using hx
  exact hl (by simp [he,ha])

variable (k : Bool) (r : K)

theorem member_room (h : Room A.mat ξ b c t 3) :
    Room A.mat ξ (member B k r) (B.vec (!k)) (B.tag k) 3 := by
  have hc : B.vec (!k) (B.tag k) = 0 := by cases k <;> simp [B.tags]
  have hl : B.vec (!k) ≠ 0 := by
    intro he
    have hu := B.tags (!k) (!k)
    rw [he,Pi.zero_apply,ite_eq_left rfl] at hu
    exact B.determinant hu.symm
  exact ⟨⟨by simp [member,mulVec_sub,mulVec_smul,B.normal],B.normal _,
    by simp [member,B.kills],pivot B k r,hc,hl,.inl (B.kills _)⟩,
    B.kills _,h.ne,h.sizes,h.fixed⟩


end Gromov.Curved.Conormal.Coupled
end
