module

public import gromov.curved.quadratic.probe
public import gromov.curved.quadratic.action

@[expose] public section

/-! The left relations can be varied independently through the contraction rows at equality. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

structure Frame (M : Matrix ν (SymSlot n) K) (ξ : Vec n K) where
  ax : Cut → ν
  r : Cut → ν → K
  u : Cut → Vec n K
  norm : ∀ i j, r i (ax j) = if i = j then 1 else 0
  rel : ∀ i z, r i ⬝ᵥ (M *ᵥ z) = u i ⬝ᵥ Adapter.contract ξ z
  frozen : ∀ i (δ : Derivation ℚ K K),
    (∀ y ∈ imageS M ξ, (δ ∘ r i) ⬝ᵥ y = 0) → δ ∘ r i = 0

lemma deriv_dot {σ : Type} [Fintype σ] (δ : Derivation ℚ K K) (x y : σ → K) :
    δ (x ⬝ᵥ y) = (δ ∘ x) ⬝ᵥ y + x ⬝ᵥ (δ ∘ y) := by
  simp only [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,
    Function.comp_apply]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

omit [Fintype ν] in
lemma deriv_mat (δ : Derivation ℚ K K) (M : Matrix ν (SymSlot n) K) (z : Sym n K) :
    δ ∘ (M *ᵥ z) = (rate δ M) *ᵥ z + M *ᵥ (δ ∘ z) :=
  funext fun i => deriv_dot δ (M i) z

lemma deriv_vary (δ : Derivation ℚ K K) (x : Vec n K) (z : Sym n K) :
    δ ∘ Adapter.contract x z =
    Adapter.contract (δ ∘ x) z + Adapter.contract x (δ ∘ z) :=
  funext fun i => deriv_dot δ x (fun j => z (Sym2.mk j i))

namespace Frame
variable (F : Frame M ξ)

lemma drops (i : Cut) (y) (hy : y ∈ imageS M ξ) : F.r i ⬝ᵥ y = 0 := by
  obtain ⟨z,rfl⟩ := hy
  change F.r i ⬝ᵥ (M *ᵥ z.val) = 0
  rw [F.rel,show Adapter.contract ξ z.val = 0 from z.property,dotProduct_zero]

lemma diff (i : Cut) (δ : Derivation ℚ K K) (hd : ∀ j, δ (ξ j) = 0) (z : Sym n K) :
    (δ ∘ F.r i) ⬝ᵥ (M *ᵥ z) + F.r i ⬝ᵥ (rate δ M *ᵥ z) =
      (δ ∘ F.u i) ⬝ᵥ Adapter.contract ξ z := by
  have he := congrArg δ (F.rel i z)
  rw [deriv_dot,deriv_dot,deriv_mat,deriv_vary,show δ ∘ ξ = 0 from funext hd,
    show Adapter.contract 0 z = 0 from (vary z).map_zero,zero_add,dotProduct_add,
    F.rel,← add_assoc] at he
  exact add_right_cancel he

lemma keep (i : Cut) (δ : Derivation ℚ K K) (hd : ∀ j, δ (ξ j) = 0)
    (hs : ∀ z, Adapter.contract ξ z = 0 → rate δ M *ᵥ z ∈ imageS M ξ) :
    δ ∘ F.r i = 0 := by
  apply F.frozen
  rintro _ ⟨z,rfl⟩
  have he := F.diff i δ hd z.val
  have hz : Adapter.contract ξ z.val = 0 := z.property
  rw [F.drops _ _ (hs _ hz),hz,dotProduct_zero,add_zero] at he
  exact he

lemma unchanged (hξ : ξ ≠ 0) (δ : Derivation ℚ K K) (hd : ∀ j, δ (ξ j) = 0)
    (hs : ∀ z, rate δ M *ᵥ z ∈ imageS M ξ) (i : Cut) : δ ∘ F.u i = 0 := by
  apply dotProduct_eq_zero
  intro y
  obtain ⟨z,rfl⟩ := contract_onto hξ y
  rw [← F.diff i δ hd,F.keep i δ hd (fun z _ => hs z),zero_dotProduct,
    F.drops i _ (hs z),zero_add]

theorem change (h : Tight M ξ b c t budget) (j : Cut) (w : Vec n K) :
    ∃ δ : Derivation ℚ K K, (∀ i, δ (ξ i) = 0) ∧
      ∀ i, δ ∘ F.u i = (if i = j then (1:K) else 0) • w := by
  classical
  let L : Sym n K →ₗ[K] (ν → K) :=
    ((scalar w).comp (Adapter.contract ξ)).smulRight (Pi.single (F.ax j) 1)
  let B := LinearMap.toMatrix' L
  have he (z) : B *ᵥ z = (w ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1 :=
    LinearMap.toMatrix'_mulVec L z
  have hs (z) (hz : Adapter.contract ξ z = 0) : B *ᵥ z ∈ imageS M ξ := by
    rw [he,hz,dotProduct_zero,zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨δ,hδ,hd⟩ := h.realize B (hs _ h.pair.ker) (hs _ h.second)
  have hr : rate δ M = B := Matrix.ext hδ
  refine ⟨δ,hd,fun i => ?_⟩
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro y
  obtain ⟨z,rfl⟩ := contract_onto h.ne y
  rw [sub_dotProduct,← F.diff i δ hd,F.keep i δ hd (by rw [hr]; exact hs),zero_dotProduct,
    zero_add,hr,he,dotProduct_smul,dotProduct_single_one,F.norm,smul_dotProduct,smul_eq_mul,
    smul_eq_mul,mul_comm,sub_self]

end Frame

lemma perp (F : Frame M ξ) (hn : 6 ≤ n) :
    ∃ x : Vec n K, ξ ⬝ᵥ x = 0 ∧ (∀ i, F.u i ⬝ᵥ x = 0) ∧ x ≠ 0 := by
  let L : Vec n K →ₗ[K] K × (Cut → K) :=
    (scalar ξ).prod (LinearMap.pi (fun i => scalar (F.u i)))
  have hh : ¬Function.Injective L := by
    intro hi
    have := finrank_le_finrank_of_injective hi
    rw [finrank_prod,finrank_pi,finrank_self,finrank_pi,Fintype.card_fin,Fintype.card_fin] at this
    omega
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨x,hx,he⟩ := hh
  exact ⟨x,congrArg Prod.fst hx,fun i => congrFun (congrArg Prod.snd hx) i,he⟩

lemma deriv_comb {σ ι : Type} [Fintype σ] (δ : Derivation ℚ K K)
    (a : σ → K) (u : σ → ι → K) :
    δ ∘ (∑ i, a i • u i) =
      (∑ i, a i • (δ ∘ u i)) + ∑ i, δ (a i) • u i := by
  funext j
  simp [Finset.sum_apply,Derivation.leibniz,Finset.sum_add_distrib,mul_comm]

lemma Frame.independent (F : Frame M ξ) (h : Tight M ξ b c t budget) (hn : 6 ≤ n)
    {a : Cut → K} (ha : a ≠ 0) :
    ∃ x : Vec n K, ξ ⬝ᵥ x = 0 ∧ (∑ i, a i • F.u i) ⬝ᵥ x ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  obtain ⟨x,hx,hu,hne⟩ := perp F hn
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  let w : Vec n K := Pi.single k (1:K)
  obtain ⟨δ,hd,hδ⟩ := F.change h j w
  by_contra! hz
  have hh := congrArg δ (hz x hx)
  have he : ξ ⬝ᵥ (δ ∘ x) = 0 := by
    have ht := congrArg δ hx
    rwa [deriv_dot,show δ ∘ ξ = 0 from funext hd,zero_dotProduct,zero_add,map_zero] at ht
  rw [deriv_dot,hz _ he,map_zero,add_zero,deriv_comb,add_dotProduct,sum_dotProduct,
    sum_dotProduct] at hh
  have hw : w ⬝ᵥ x ≠ 0 := by simpa [w] using hk
  simp only [smul_dotProduct,hu,Finset.sum_const_zero,add_zero,hδ,
    smul_eq_mul,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hh
  exact mul_ne_zero hj hw hh

end Gromov.Curved.Conormal.Quadratic
end
