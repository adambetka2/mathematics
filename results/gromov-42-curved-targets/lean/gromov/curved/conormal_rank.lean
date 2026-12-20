module

public import gromov.curved.conormal_count

@[expose] public section

/-! A simple stationary characteristic costs at least n+1 conditions. Even allowing n moving covector coordinates, two kernel vectors cost more. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter

open LinearMap Module
variable {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

omit [CharZero K] [Fintype ν] in
lemma Pairing.independent (h : Pairing M ξ b c t) : ∀ a : K, a • c ≠ b := by
  intro a ha
  have he := congrFun ha t
  exact h.pivot (by rw [← he,Pi.smul_apply,h.zero,smul_zero])

def vary (b : Sym n K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun := fun u => contract u b
  map_add' := by intros; ext; simp [contract,add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [contract,mul_assoc,Finset.mul_sum]

lemma derivative_contract (δ : Derivation ℚ K K) (h : contract ξ b = 0) :
    contract ξ (fun i => -δ (b i)) = vary b (δ ∘ ξ) := by
  ext j
  have he := congrArg δ (congrFun h j)
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,map_zero,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib] at he
  simp only [contract,vary,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,
    mul_neg,Finset.sum_neg_distrib]
  rw [← eq_neg_of_add_eq_zero_right he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def restrictedMap (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) :=
  M.mulVecLin.domRestrict (LinearMap.ker (contract ξ))

omit [CharZero K] [Fintype ν] in
lemma same_class (x y : Sym n K) (h : contract ξ x = contract ξ y) :
    (range (restrictedMap M ξ)).mkQ (M *ᵥ x) =
      (range (restrictedMap M ξ)).mkQ (M *ᵥ y) := by
  rw [← sub_eq_zero,← map_sub,← mulVec_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨x-y,by rw [mem_ker,map_sub,h,sub_self]⟩,rfl⟩

omit [CharZero K] in
lemma ker_size (h : ξ ≠ 0) : n + finrank K (LinearMap.ker (contract ξ)) = slots n := by
  have hh := (contract ξ).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (contract_onto h),finrank_top,finrank_pi,Fintype.card_fin,
    show finrank K (Sym n K) = slots n from (finrank_pi _).trans (symSlot_card n)] at hh
  exact hh

lemma Pairing.simple_bounds {d : ℕ} (h : Pairing M ξ b c t) (hξ : ξ ≠ 0) (hm : Budget d M)
    (hu : ∀ u, ∃ z, M *ᵥ z = 0 ∧ contract ξ z = contract u b) :
    Fintype.card ν + n + 1 ≤ slots n + d ∧
      2 * Fintype.card ν + n + 3 ≤ 2 * slots n + d := by
  let S := range (restrictedMap M ξ)
  let T := range M.mulVecLin
  obtain ⟨obs,ho⟩ := hm
  have hh (B : Matrix ν (SymSlot n) K) (hB : obs B = 0) :
      outputs b c S T B ∈ (⊥ : Submodule K _) := by
    obtain ⟨δ,hδ⟩ := ho B hB
    rw [Submodule.mem_bot]
    apply Prod.ext
    · change S.mkQ (B *ᵥ b) = 0
      obtain ⟨z,hz,hz'⟩ := hu (δ ∘ ξ)
      rw [differentiate δ hδ b h.first,
        same_class _ z ((derivative_contract δ h.ker).trans hz'.symm),hz,map_zero]
    · change T.mkQ (B *ᵥ c) = 0
      rw [differentiate δ hδ c h.second]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  have hb := output_bound obs _ (outputs_onto h.pivot h.zero h.live S T) _ hh
  rw [finrank_bot,finrank_prod] at hb
  have ha : finrank K S + 1 ≤ finrank K (LinearMap.ker (contract ξ)) :=
    one_loss (restrictedMap M ξ) ⟨b,h.ker⟩
      (fun he => h.pivot (congrFun (congrArg Subtype.val he) t)) h.first
  have hc : finrank K T + 2 ≤ finrank K (Sym n K) :=
    two_loss M.mulVecLin b c h.live h.independent h.first h.second
  have hs := S.finrank_quotient_add_finrank
  have ht := T.finrank_quotient_add_finrank
  rw [finrank_pi] at hs ht
  rw [show finrank K (Sym n K) = slots n from (finrank_pi _).trans (symSlot_card n)] at hc
  have := ker_size hξ
  omega

lemma Pairing.double_bounds {d : ℕ} (h : Pairing M ξ b c t) (hξ : ξ ≠ 0) (hm : Budget d M)
    (hc : contract ξ c = 0) : 2 * (Fintype.card ν + n + 2) + 1 ≤ 2 * slots n + n + d := by
  let S := range (restrictedMap M ξ)
  obtain ⟨L,hL⟩ := (contract ξ).exists_rightInverse_of_surjective (range_eq_top.mpr (contract_onto hξ))
  let g := S.mkQ.comp (M.mulVecLin.comp L)
  let G := (g.comp (vary b)).prod (g.comp (vary c))
  obtain ⟨obs,ho⟩ := hm
  have hh (B : Matrix ν (SymSlot n) K) (hB : obs B = 0) :
      outputs b c S S B ∈ range G := by
    obtain ⟨δ,hδ⟩ := ho B hB
    have hu (z : Sym n K) (hm : M *ᵥ z = 0) (hz : contract ξ z = 0) :
        S.mkQ (B *ᵥ z) = g (vary z (δ ∘ ξ)) := by
      rw [differentiate δ hδ z hm]
      apply same_class
      rw [derivative_contract δ hz]
      exact (LinearMap.congr_fun hL _).symm
    exact ⟨δ ∘ ξ,Prod.ext (hu b h.first h.ker).symm (hu c h.second hc).symm⟩
  have hb := output_bound obs _ (outputs_onto h.pivot h.zero h.live S S) _ hh
  rw [finrank_prod] at hb
  have ha : finrank K S + 2 ≤ finrank K (LinearMap.ker (contract ξ)) :=
    two_loss (restrictedMap M ξ) ⟨b,h.ker⟩ ⟨c,hc⟩ (fun he => h.live (congrArg Subtype.val he))
      (fun a he => h.independent a (congrArg Subtype.val he)) h.first h.second
  have hs := S.finrank_quotient_add_finrank
  have hG : G ξ = 0 := by
    change (g (contract ξ b),g (contract ξ c)) = 0
    rw [h.ker,hc,map_zero]
    rfl
  have hg := one_loss G ξ hξ hG
  rw [finrank_pi,Fintype.card_fin] at hg
  rw [finrank_pi] at hs
  have := ker_size hξ
  omega

lemma Pairing.simple (h : Pairing M ξ b c t) (hξ : ξ ≠ 0) (hm : Budget n M)
    (hu : ∀ u, ∃ z, M *ᵥ z = 0 ∧ contract ξ z = contract u b) :
    Fintype.card ν + 1 < slots n := by
  have := h.simple_bounds hξ hm hu
  omega

lemma Pairing.double (h : Pairing M ξ b c t) (hξ : ξ ≠ 0) (hm : Budget n M)
    (hc : contract ξ c = 0) : Fintype.card ν + 1 < slots n := by
  have := h.double_bounds hξ hm hc
  omega

theorem over_budget (hq : n + slots n ≤ q+1) (hq' : slots n < q) (hξ : ξ ≠ 0)
    (hs : Slow p ξ) (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0) :
    ¬ Budget n A.mat := by
  intro hm
  obtain ⟨b,c,t,h⟩ := A.pairs hq' hξ hs ht
  have := A.count
  have hh : Fintype.card ν + 1 < slots n := h.either.elim (h.double hξ hm) (h.simple hξ hm)
  omega

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
