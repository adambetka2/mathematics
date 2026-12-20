module

public import gromov.curved.pencil.motion

@[expose] public section

/-! Two common perpendiculars make the three normalized row relations independent modulo the covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

variable (F : Frame M ξ)

open Classical in
lemma button (j : Cut) (w : Vec n K) :
    ∃ B : Matrix ν (SymSlot n) K, ∀ z, B *ᵥ z =
      (w ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1 := by
  classical
  let L : Sym n K →ₗ[K] (ν → K) :=
    ((scalar w).comp (Adapter.contract ξ)).smulRight (Pi.single (F.ax j) 1)
  exact ⟨LinearMap.toMatrix' L,fun z => LinearMap.toMatrix'_mulVec L z⟩

lemma change (h : Almost M ξ b c t budget) (j : Cut) (w v : Vec n K) :
    ∃ (a d : K) (δ : Derivation ℚ K K), (a ≠ 0 ∨ d ≠ 0) ∧ (∀ i, δ (ξ i) = 0) ∧
      ∀ i, δ ∘ F.u i = (if i = j then (1:K) else 0) • (a • w + d • v) := by
  classical
  obtain ⟨B,hB⟩ := button F j w
  obtain ⟨C,hC⟩ := button F j v
  have hh (D : Matrix ν (SymSlot n) K) (u : Vec n K)
      (hd : ∀ z, D *ᵥ z = (u ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1) :
      Compatible M ξ b c D = 0 := by
    simp [Compatible,outputs,hd,h.pair.ker,h.second]
  obtain ⟨a,d,δ,hn,hr,hi⟩ := h.realize B C (hh B w hB) (hh C v hC)
  have he (z) : rate δ M *ᵥ z =
      ((a • w + d • v) ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1 := by
    rw [hr,add_mulVec,smul_mulVec,smul_mulVec,hB,hC,add_dotProduct,smul_dotProduct,
      smul_dotProduct,add_smul,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul]
  have hs (z) (hz : Adapter.contract ξ z = 0) : rate δ M *ᵥ z ∈ imageS M ξ := by
    rw [he,hz,dotProduct_zero,zero_smul]
    exact Submodule.zero_mem _
  refine ⟨a,d,δ,hn,hi,fun i => ?_⟩
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro y
  obtain ⟨z,rfl⟩ := contract_onto h.ne y
  rw [sub_dotProduct,← F.diff i δ hi,F.keep i δ hi hs,zero_dotProduct,zero_add,he,
    dotProduct_smul,dotProduct_single_one,F.norm,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    mul_comm,sub_self]

lemma extra (hn : 7 ≤ n) (k : Fin n) :
    ∃ x : Vec n K, ξ ⬝ᵥ x = 0 ∧ (∀ i, F.u i ⬝ᵥ x = 0) ∧ x k = 0 ∧ x ≠ 0 := by
  let L : Vec n K →ₗ[K] K × (Cut → K) × K :=
    (scalar ξ).prod ((LinearMap.pi (fun i => scalar (F.u i))).prod (LinearMap.proj k))
  have hh : ¬Function.Injective L := by
    intro hi
    have := finrank_le_finrank_of_injective hi
    rw [finrank_prod,finrank_prod,finrank_pi,finrank_self,finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at this
    omega
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨x,hx,he⟩ := hh
  have hy := congrArg Prod.snd hx
  exact ⟨x,congrArg Prod.fst hx,fun i => congrFun (congrArg Prod.fst hy) i,
    congrArg Prod.snd hy,he⟩

lemma vanish {a : Cut → K} {j : Cut} (hj : a j ≠ 0) {w : Vec n K}
    (δ : Derivation ℚ K K) (hd : ∀ i, δ (ξ i) = 0)
    (hδ : ∀ i, δ ∘ F.u i = (if i = j then (1:K) else 0) • w)
    (hz : ∀ y, ξ ⬝ᵥ y = 0 → (∑ i, a i • F.u i) ⬝ᵥ y = 0)
    (x : Vec n K) (hx : ξ ⬝ᵥ x = 0) (hu : ∀ i, F.u i ⬝ᵥ x = 0) :
    w ⬝ᵥ x = 0 := by
  have hh := congrArg δ (hz x hx)
  have he : ξ ⬝ᵥ (δ ∘ x) = 0 := by
    have ht := congrArg δ hx
    rwa [deriv_dot,show δ ∘ ξ = 0 from funext hd,zero_dotProduct,zero_add,map_zero] at ht
  rw [deriv_dot,hz _ he,map_zero,add_zero,deriv_comb,add_dotProduct,sum_dotProduct,
    sum_dotProduct] at hh
  simp only [smul_dotProduct,hu,Finset.sum_const_zero,add_zero,hδ,
    smul_eq_mul,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hh
  exact (mul_eq_zero.mp hh).resolve_left hj

theorem independent (h : Almost M ξ b c t budget) (hn : 7 ≤ n) {a : Cut → K} (ha : a ≠ 0) :
    ∃ x : Vec n K, ξ ⬝ᵥ x = 0 ∧ (∑ i, a i • F.u i) ⬝ᵥ x ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  obtain ⟨x,hx,hu,hne⟩ := perp F (by omega)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨y,hy,hv,hk',hne'⟩ := extra F hn k
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne'
  obtain ⟨a',d,δ,hd,hi,hδ⟩ := change F h j (unitRows K k) (unitRows K l)
  by_contra! hz
  have h1 := vanish F (a := a) (j := j) hj δ hi hδ hz y hy hv
  have h2 := vanish F (a := a) (j := j) hj δ hi hδ hz x hx hu
  simp [unitRows,add_dotProduct,smul_dotProduct,hk'] at h1 h2
  have he : d = 0 := h1.resolve_right hl
  rw [he,zero_mul,add_zero] at h2
  exact mul_ne_zero (hd.resolve_right (not_not.mpr he)) hk h2

end Gromov.Curved.Conormal.Pencil
end
