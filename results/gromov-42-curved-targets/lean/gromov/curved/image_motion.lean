module

public import gromov.curved.conormal_image_lifts

@[expose] public section

/-! For fixed ξ the motion of the whole family of lifted vectors, modulo the restricted image, is determined by the motion of b. -/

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


def FixedBudget (d : ℕ) (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) :=
  ∃ obs : Matrix ν (SymSlot n) K →ₗ[K] (Fin d → K), ∀ B, obs B = 0 →
    ∃ δ : Derivation ℚ K K, (∀ i j, δ (M i j) = B i j) ∧ (∀ i, δ (ξ i) = 0)

def Family.compatible (L : Family M ξ b t) (S : Submodule K (ν → K))
    (g : (Fin n → K) →ₗ[K] ((ν → K) ⧸ S)) :
    rankTangent ξ b →ₗ[K] ((ν → K) × (Image b →ₗ[K] ((ν → K) ⧸ S))) where
  toFun := fun y => (M *ᵥ y.val,g.comp ((vary y.val).comp L.pre))
  map_add' := by
    intro x y
    refine Prod.ext (mulVec_add M x.val y.val) (LinearMap.ext fun u => ?_)
    change g (contract (L.pre u) (x.val+y.val)) = g (contract (L.pre u) x.val) + g (contract (L.pre u) y.val)
    rw [map_add,map_add]
  map_smul' := by
    intro a y
    refine Prod.ext (mulVec_smul M a y.val) (LinearMap.ext fun u => ?_)
    change g (contract (L.pre u) (a • y.val)) = a • g (contract (L.pre u) y.val)
    rw [map_smul,map_smul]

lemma vary_eq {u : Fin n → K} {z : Sym n K} (h : contract ξ z = contract u b)
    (δ : Derivation ℚ K K) (hδ : ∀ i, δ (ξ i) = 0) :
    contract ξ (fun s => -δ (z s)) =
      contract u (fun s => -δ (b s)) - contract (δ ∘ u) b := by
  ext j
  have he := congrArg δ (congrFun h j)
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Derivation.leibniz,
    smul_eq_mul,hδ,mul_zero,add_zero,Finset.sum_add_distrib] at he
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Function.comp_apply,
    mul_neg,Finset.sum_neg_distrib,he,neg_add,sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [CharZero K] [Fintype ν] in
lemma Family.zero_out (L : Family M ξ b t) (h : Pairing M ξ b c t)
    (g : (Fin n → K) →ₗ[K] ((ν → K) ⧸ range (restrictedMap M ξ)))
    (hg : ∀ u : Image b, g u.val = 0) :
    finrank K (range (L.compatible _ g)) + 1 ≤ finrank K (rankTangent ξ b) := by
  let v : rankTangent ξ b := ⟨b,h.ker,fun u _ => ⟨u,rfl⟩⟩
  apply one_loss _ v (fun he => h.pivot (congrFun (congrArg Subtype.val he) t))
  refine Prod.ext h.first (LinearMap.ext fun u => ?_)
  change g (contract (L.pre u) b) = 0
  rw [L.source,hg]

theorem Pairing.fixed_simple (h : Pairing M ξ b c t) (hξ : ξ ≠ 0)
    (hu : Lifts M ξ b) (hm : FixedBudget n M ξ) (hq : slots n < n + Fintype.card ν) : False := by
  let S := range (restrictedMap M ξ)
  obtain ⟨L⟩ := h.family hu
  obtain ⟨R,hR⟩ := (contract ξ).exists_rightInverse_of_surjective (range_eq_top.mpr (contract_onto hξ))
  let g := S.mkQ.comp (M.mulVecLin.comp R)
  have he (z) : S.mkQ (M *ᵥ z) = g (contract ξ z) :=
    same_class _ _ (LinearMap.congr_fun hR _).symm
  have hg (u : Image b) : g u.val = 0 := by
    rw [← L.target u,← he,L.rel,map_zero]
  have hz := L.zero_out h g hg
  obtain ⟨obs,ho⟩ := hm
  have hc (B) (hB : obs B = 0) : L.outputs S B ∈ range (L.compatible S g) := by
    obtain ⟨δ,hδ,hd⟩ := ho B hB
    refine ⟨⟨_,rankTangent_change h.ker δ hd⟩,Prod.ext (differentiate δ hδ b h.first).symm
      (LinearMap.ext fun u => ?_)⟩
    change g (contract (L.pre u) (fun s => -δ (b s))) = S.mkQ (B *ᵥ L.row u)
    have h₀ : contract ξ (L.row u) = contract (L.pre u) b :=
      (L.target u).trans (L.source u).symm
    rw [differentiate δ hδ _ (L.rel u),he,vary_eq h₀ δ hd,map_sub,
      show g (contract (δ ∘ L.pre u) b) = 0 from hg ⟨_,δ ∘ L.pre u,rfl⟩,sub_zero]
  have hb := output_bound obs _ (L.onto h.pivot h.ker S) _ hc
  rw [finrank_prod,finrank_pi,finrank_linearMap] at hb
  have ha : finrank K S + 1 ≤ finrank K (LinearMap.ker (contract ξ)) :=
    one_loss (restrictedMap M ξ) ⟨b,h.ker⟩
      (fun he => h.pivot (congrFun (congrArg Subtype.val he) t)) h.first
  have hq' := S.finrank_quotient_add_finrank
  rw [finrank_pi] at hq'
  have := ker_size hξ
  have hi : finrank K (Image b) * 2 ≤ finrank K (Image b) * finrank K ((ν → K) ⧸ S) :=
    Nat.mul_le_mul_left _ (by omega)
  have hu' := tangent_size b hξ
  change finrank K (rankTangent ξ b) + _ ≤ _ + finrank K (Image b) at hu'
  change finrank K (range (L.compatible S g)) + 1 ≤ _ at hz
  omega

theorem Pairing.fixed_double {d : ℕ} (h : Pairing M ξ b c t) (hξ : ξ ≠ 0)
    (hc : contract ξ c = 0) (hm : FixedBudget d M ξ) :
    2 * (Fintype.card ν + n + 2) ≤ 2 * slots n + d := by
  let S := range (restrictedMap M ξ)
  obtain ⟨obs,ho⟩ := hm
  have hh (B : Matrix ν (SymSlot n) K) (hB : obs B = 0) :
      outputs b c S S B ∈ (⊥ : Submodule K _) := by
    obtain ⟨δ,hδ,hd⟩ := ho B hB
    have hu (z : Sym n K) (hm : M *ᵥ z = 0) (hz : contract ξ z = 0) :
        S.mkQ (B *ᵥ z) = 0 := by
      rw [differentiate δ hδ z hm]
      exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨⟨_,(rankTangent_change hz δ hd).1⟩,rfl⟩
    rw [Submodule.mem_bot]
    exact Prod.ext (hu b h.first h.ker) (hu c h.second hc)
  have hb := output_bound obs _ (outputs_onto h.pivot h.zero h.live S S) _ hh
  rw [finrank_bot,add_zero,finrank_prod] at hb
  have ha : finrank K S + 2 ≤ finrank K (LinearMap.ker (contract ξ)) :=
    two_loss (restrictedMap M ξ) ⟨b,h.ker⟩ ⟨c,hc⟩ (fun he => h.live (congrArg Subtype.val he))
      (fun a he => h.independent a (congrArg Subtype.val he)) h.first h.second
  have hs := S.finrank_quotient_add_finrank
  rw [finrank_pi] at hs
  have := ker_size hξ
  omega

theorem fixed_exclusion (hq : slots n < q) (h2 : n + 2 * slots n < 2 * (q+2))
    (hξ : ξ ≠ 0) (hs : Slow p ξ)
    (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0) :
    ¬ FixedBudget n A.mat ξ := by
  intro hm
  obtain ⟨b,c,t,h⟩ := A.pairs hq hξ hs ht
  have := A.count
  rcases h.either with hh|hh
  · have := h.fixed_double hξ hh hm
    omega
  · exact h.fixed_simple hξ hh hm (by omega)

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
