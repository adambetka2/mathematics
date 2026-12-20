module

public import gromov.curved.mixed.motion

@[expose] public section

/-! Three independent directions in the common perpendicular detect any dependence of the three left relations modulo the covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open Gromov.Curved.Conormal.Pencil (button extra vanish)
variable (F : Frame M ξ)

lemma vary (h : Gap M ξ b c t) (j : Cut) (w v u : Vec n K) :
    ∃ (a d e : K) (δ : Derivation ℚ K K), (a ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) ∧ (∀ i, δ (ξ i) = 0) ∧
      ∀ i, δ ∘ F.u i = (if i = j then (1:K) else 0) • (a • w + d • v + e • u) := by
  classical
  obtain ⟨B,hB⟩ := button F j w
  obtain ⟨C,hC⟩ := button F j v
  obtain ⟨E,hE⟩ := button F j u
  have hh (D : Matrix ν (SymSlot n) K) (u : Vec n K)
      (hd : ∀ z, D *ᵥ z = (u ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1) :
      Compatible M ξ b c D = 0 := by
    simp [Compatible,outputs,hd,h.pair.ker,h.second]
  obtain ⟨a,d,e,δ,hn,hr,hi⟩ := h.realize B C E (hh B w hB) (hh C v hC) (hh E u hE)
  have he (z) : rate δ M *ᵥ z =
      ((a • w + d • v + e • u) ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1 := by
    simp only [hr,add_mulVec,smul_mulVec,hB,hC,hE,add_dotProduct,smul_dotProduct,
      add_smul,smul_eq_mul,mul_smul]
  have hs (z) (hz : Adapter.contract ξ z = 0) : rate δ M *ᵥ z ∈ imageS M ξ := by
    rw [he,hz,dotProduct_zero,zero_smul]
    exact Submodule.zero_mem _
  refine ⟨a,d,e,δ,hn,hi,fun i => ?_⟩
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro y
  obtain ⟨z,rfl⟩ := contract_onto h.ne y
  rw [sub_dotProduct,← F.diff i δ hi,F.keep i δ hi hs,zero_dotProduct,zero_add,he,
    dotProduct_smul,dotProduct_single_one,F.norm,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    mul_comm,sub_self]

lemma third (hn : 8 ≤ n) (k l : Fin n) :
    ∃ x : Vec n K, ξ ⬝ᵥ x = 0 ∧ (∀ i, F.u i ⬝ᵥ x = 0) ∧ x k = 0 ∧ x l = 0 ∧ x ≠ 0 := by
  let L : Vec n K →ₗ[K] K × (Cut → K) × K × K :=
    (scalar ξ).prod ((LinearMap.pi (fun i => scalar (F.u i))).prod ((LinearMap.proj k).prod (LinearMap.proj l)))
  have hh : ¬Function.Injective L := by
    intro hi
    have := finrank_le_finrank_of_injective hi
    rw [finrank_prod,finrank_prod,finrank_prod,finrank_pi,finrank_self,finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at this
    omega
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨x,hx,he⟩ := hh
  have hy := congrArg Prod.snd hx
  exact ⟨x,congrArg Prod.fst hx,fun i => congrFun (congrArg Prod.fst hy) i,
    congrArg Prod.fst (congrArg Prod.snd hy),congrArg Prod.snd (congrArg Prod.snd hy),he⟩

theorem independent (h : Gap M ξ b c t) (hn : 8 ≤ n) {a : Cut → K} (ha : a ≠ 0) :
    ∃ x : Vec n K, ξ ⬝ᵥ x = 0 ∧ (∑ i, a i • F.u i) ⬝ᵥ x ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  obtain ⟨x,hx,hu,hne⟩ := perp F (by omega)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨y,hy,hv,hk',hne'⟩ := extra F (by omega) k
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne'
  obtain ⟨z,hz,hw,hk'',hl',hne''⟩ := third F hn k l
  obtain ⟨m,hm⟩ := Function.ne_iff.mp hne''
  obtain ⟨a',d,e,δ,hd,hi,hδ⟩ := vary F h j (unitRows K k) (unitRows K l) (unitRows K m)
  by_contra! h0
  have h1 := vanish F (a := a) (j := j) hj δ hi hδ h0 z hz hw
  have h2 := vanish F (a := a) (j := j) hj δ hi hδ h0 y hy hv
  have h3 := vanish F (a := a) (j := j) hj δ hi hδ h0 x hx hu
  simp [unitRows,add_dotProduct,smul_dotProduct,hk',hk'',hl'] at h1 h2 h3
  have he : e = 0 := h1.resolve_right hm
  rw [he,zero_mul,add_zero] at h2 h3
  have hd' : d = 0 := (mul_eq_zero.mp h2).resolve_right hl
  rw [hd',zero_mul,add_zero] at h3
  have ha' := (mul_eq_zero.mp h3).resolve_right hk
  simp [he,hd',ha'] at hd

end Gromov.Curved.Conormal.Mixed
end
