module

public import gromov.curved.mixed.rank
public import gromov.curved.mixed.board

@[expose] public section

/-! Each nonzero member of the two-dimensional kernel gives three independent momentum gradients. A dependence would confine the image of the perpendicular hyperplane to four dimensions before the two losses. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open Gromov.Curved.Conormal.Pencil (ShiftPair)

variable (F : Frame M ξ)

def singleSpace (b c : Sym n K) (a : H → K) : ((H → K) × K) →ₗ[K] Vec n K :=
  ((Adapter.vary b).comp (Fintype.linearCombination K F.u)).coprod
    (LinearMap.id.smulRight (Adapter.contract (F.combine a) c))

lemma one_absorb (h : Gap M ξ b c t) {a : H → K}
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

theorem single_independent (h : Gap M ξ b c t) (hn : 8 ≤ n) {a : H → K}
    (he : Adapter.contract (F.combine a) b = 0) : a = 0 := by
  by_contra ha
  obtain ⟨u,hu,hu'⟩ := independent F h hn ha
  have hk : Trio (LinearMap.ker (scalar ξ)) (range (singleSpace F b c a)) := by
    intro w hw v hv l hl
    obtain ⟨y,rfl⟩ := move_ortho hu hu' hw
    obtain ⟨z,rfl⟩ := move_ortho hu hu' hv
    obtain ⟨r,rfl⟩ := move_ortho hu hu' hl
    obtain ⟨x,d,e,had,hm⟩ := h.move y.val 0 z.val 0 r.val 0
      y.property (map_zero _) z.property (map_zero _) r.property (map_zero _)
    refine ⟨x,d,e,had,?_⟩
    simpa only [map_add,map_smul,LinearMap.domRestrict_apply,Frame.combine] using one_absorb F h he hm
  have hr := (scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi,Fintype.card_fin] at hr
  have hc := hk.cost.trans (Nat.add_le_add_right (singleSpace F b c a).finrank_range_le _)
  rw [finrank_prod,finrank_pi,Fintype.card_fin,finrank_self] at hc
  omega

def projection (b : Sym n K) : Vec n K →ₗ[K] (H → K) :=
  LinearMap.pi fun i => scalar (Adapter.vary b (F.u i))

lemma project (h : Gap M ξ b c t) (hn : 8 ≤ n) :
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

end Gromov.Curved.Conormal.Mixed
end
