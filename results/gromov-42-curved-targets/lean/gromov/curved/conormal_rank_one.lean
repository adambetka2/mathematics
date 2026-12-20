module

public import gromov.curved.conormal_rank
public import gromov.curved.conormal_kernel

@[expose] public section

/-! The borderline stationary kernel has just two normal relations. One of them is a scalar multiple of a square. -/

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

def Lifts (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) (b : Sym n K) :=
  ∀ u, ∃ z, M *ᵥ z = 0 ∧ contract ξ z = contract u b

lemma Pairing.rest_bound (h : Pairing M ξ b c t) (hξ : ξ ≠ 0) (hm : Budget n M)
    (hu : Lifts M ξ b) (hs : slots n ≤ Fintype.card ν + 2) :
    finrank K (rest M t) ≤ 1 := by
  let S := range (restrictedMap M ξ)
  have he (δ : Derivation ℚ K K) (B : Matrix ν (SymSlot n) K)
      (hδ : ∀ i j, δ (M i j) = B i j) : S.mkQ (B *ᵥ b) = 0 := by
    obtain ⟨z,hz,hz'⟩ := hu (δ ∘ ξ)
    rw [differentiate δ hδ b h.first,
      same_class _ z ((derivative_contract δ h.ker).trans hz'.symm),hz,map_zero]
  have hb := kernel_bound hm h.pivot S he
  have ha : finrank K S + 1 ≤ finrank K (LinearMap.ker (contract ξ)) :=
    one_loss (restrictedMap M ξ) ⟨b,h.ker⟩
      (fun he => h.pivot (congrFun (congrArg Subtype.val he) t)) h.first
  have hS := S.finrank_quotient_add_finrank
  have hT := (range M.mulVecLin).finrank_quotient_add_finrank
  rw [finrank_pi] at hS hT
  have hR := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,symSlot_card] at hR
  have hk := ker_size hξ
  by_contra ht
  have hz : finrank K (LinearMap.ker M.mulVecLin) ≥ 3 := by
    let L : LinearMap.ker M.mulVecLin →ₗ[K] K :=
      (LinearMap.proj t).comp (LinearMap.ker M.mulVecLin).subtype
    have hs : Function.Surjective L := fun w =>
      ⟨⟨(w/b t) • b,by rw [mem_ker,map_smul,mulVecLin_apply,h.first,smul_zero]⟩,
        div_mul_cancel₀ _ h.pivot⟩
    let J : rest M t →ₗ[K] LinearMap.ker M.mulVecLin :=
      (rest M t).subtype.codRestrict _ (fun x => x.property.1)
    let G := J.codRestrict (LinearMap.ker L) fun x => x.property.2
    have hG : Function.Injective G := fun _ _ h' =>
      Subtype.ext (congrArg (fun z : LinearMap.ker L => z.val.val) h')
    have := finrank_le_finrank_of_injective hG
    have hh := L.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hs,finrank_top,finrank_self] at hh
    omega
  have : 2 * 1 ≤ finrank K (rest M t) * finrank K ((ν → K) ⧸ range M.mulVecLin) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

omit [CharZero K] [Fintype ν] in
lemma Pairing.plane (h : Pairing M ξ b c t) (hr : finrank K (rest M t) ≤ 1)
    (z : Sym n K) (hz : M *ᵥ z = 0) :
    ∃ a : K, contract ξ z = a • contract ξ c := by
  let w := z - (z t / b t) • b
  let C : rest M t := ⟨c,h.second,h.zero⟩
  let W : rest M t := ⟨w,by change M.mulVecLin w = 0; rw [show w = z - _ from rfl,map_sub,map_smul,
      mulVecLin_apply,mulVecLin_apply,hz,h.first,smul_zero,sub_zero],
    show w t = 0 by simp [w,div_mul_cancel₀ _ h.pivot]⟩
  have hex : ∃ a : K, a • C = W := by
    by_contra! hne
    have hh : LinearIndependent K ![W,C] := linearIndependent_fin2.mpr
      ⟨fun he => h.live (congrArg Subtype.val he),hne⟩
    have := hh.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨a,ha⟩ := hex
  have hh : a • c = w := congrArg Subtype.val ha
  have he := congrArg (contract ξ) hh
  rw [map_smul,show w = z - _ from rfl,map_sub,map_smul,h.ker,smul_zero,sub_zero] at he
  exact ⟨a,he.symm⟩

def square (v : Fin n → K) : Sym n K :=
  Sym2.lift ⟨fun i j => v i * v j,fun _ _ => mul_comm _ _⟩

omit [CharZero K] in
lemma square_contract (v u : Fin n → K) : contract u (square v) = (u ⬝ᵥ v) • v := by
  ext j
  simp [contract,square,dotProduct,Finset.sum_mul,mul_assoc]

omit [CharZero K] in
lemma square_ne {v : Fin n → K} (hv : v ≠ 0) : square v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  intro h
  exact mul_self_ne_zero.mpr hi (congrFun h (Sym2.mk i i))

omit [CharZero K] [Fintype ν] in
lemma Pairing.square (h : Pairing M ξ b c t) (hr : finrank K (rest M t) ≤ 1)
    (hu : Lifts M ξ b) (h0 : contract ξ c ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ b = a • Adapter.square (contract ξ c) := by
  let v := contract ξ c
  have he (i : Fin n) : ∃ a : K, ∀ j, b (Sym2.mk i j) = a * v j := by
    obtain ⟨z,hz,hz'⟩ := hu (Pi.single i 1)
    obtain ⟨a,ha⟩ := h.plane hr z hz
    rw [hz'] at ha
    refine ⟨a,fun j => ?_⟩
    change contract (Pi.single i 1) b = a • v at ha
    simpa [contract,Pi.single_apply,ite_mul] using congrFun ha j
  choose α hα using he
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h0
  change v k ≠ 0 at hk
  have eq (i) : α i = α k / v k * v i := by
    have hu := hα i k
    rw [Sym2.eq_swap,hα] at hu
    rw [div_mul_eq_mul_div,eq_div_iff hk]
    exact hu.symm
  have hb : b = (α k / v k) • Adapter.square v := by
    funext s
    induction s using Sym2.ind with
    | _ i j =>
      change b (Sym2.mk i j) = α k / v k * (v i * v j)
      rw [hα,eq i,mul_assoc]
  refine ⟨_,?_,hb⟩
  intro hz
  rw [hz,zero_smul] at hb
  exact h.pivot (congrFun hb t)

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
