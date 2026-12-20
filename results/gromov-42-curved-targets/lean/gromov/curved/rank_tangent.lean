module

public import gromov.curved.conormal_square_cost

@[expose] public section

/-! An infinitesimal motion of b must send every vector of its kernel into its range. -/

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


def scalar (ξ : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun := fun z => ξ ⬝ᵥ z
  map_add' := dotProduct_add ξ
  map_smul' := fun a z => dotProduct_smul a ξ z

omit [CharZero K] in
lemma independent_null (hξ : ξ ≠ 0) (h : 2 ≤ finrank K (LinearMap.ker (vary b))) :
    ∃ u x, contract u b = 0 ∧ ξ ⬝ᵥ x = 0 ∧ u ⬝ᵥ x ≠ 0 := by
  by_contra! hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  change ξ i ≠ 0 at hi
  let L : LinearMap.ker (vary b) →ₗ[K] K :=
    (LinearMap.proj i).comp (LinearMap.ker (vary b)).subtype
  have he : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change u.val i = 0 at hu
    apply Subtype.ext
    funext j
    let x := Pi.single j (1:K) - (ξ j / ξ i) • Pi.single i (1:K)
    have hx : ξ ⬝ᵥ x = 0 := by
      simp [x,dotProduct_sub,dotProduct_smul,div_mul_cancel₀ _ hi]
    have hz := hh u.val x u.property hx
    simpa [x,dotProduct_sub,dotProduct_smul,hu] using hz
  have ha := finrank_le_finrank_of_injective he
  rw [finrank_self] at ha
  omega

omit [CharZero K] in
lemma move_ortho {u x : Fin n → K} (hx : ξ ⬝ᵥ x = 0) (hn : u ⬝ᵥ x ≠ 0) :
    LinearMap.ker (scalar ξ) ≤ range ((contract u).domRestrict (LinearMap.ker (contract ξ))) := by
  let L := (contract u).domRestrict (LinearMap.ker (contract ξ))
  have in_range (z : Fin n → K) (hz : ξ ⬝ᵥ z = 0) (hu : u ⬝ᵥ z ≠ 0) : z ∈ range L := by
    refine ⟨⟨(u ⬝ᵥ z)⁻¹ • square z,?_⟩,?_⟩
    · rw [mem_ker,map_smul,square_contract,hz,zero_smul,smul_zero]
    · change contract u ((u ⬝ᵥ z)⁻¹ • square z) = z
      rw [map_smul,square_contract,inv_smul_smul₀ hu]
  intro y hy
  change ξ ⬝ᵥ y = 0 at hy
  by_cases hu : u ⬝ᵥ y = 0
  · have hh := in_range (y+x) (by rw [dotProduct_add,hy,hx,add_zero])
      (by rw [dotProduct_add,hu,zero_add]; exact hn)
    exact (Submodule.add_mem_iff_left _ (in_range x hx hn)).mp hh
  exact in_range y hy hu

def rankTangent (ξ : Fin n → K) (b : Sym n K) : Submodule K (Sym n K) where
  carrier := {z | contract ξ z = 0 ∧ ∀ u, contract u b = 0 → contract u z ∈ range (vary b)}
  zero_mem' := ⟨map_zero _,fun u _ => by rw [map_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by rw [map_add,hx,hy,zero_add],fun u hu => by
      rw [map_add]; exact Submodule.add_mem _ (hx' u hu) (hy' u hu)⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    exact ⟨by rw [map_smul,hx,smul_zero],fun u hu => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (hx' u hu)⟩

lemma rankTangent_change (hb : contract ξ b = 0)
    (δ : Derivation ℚ K K) (hδ : ∀ i, δ (ξ i) = 0) :
    (fun s => -δ (b s)) ∈ rankTangent ξ b := by
  refine ⟨?_,fun u hu => ⟨δ ∘ u,(derivative_contract δ hu).symm⟩⟩
  rw [derivative_contract δ hb,show δ ∘ ξ = 0 from funext hδ,map_zero]

omit [CharZero K] in
theorem tangent_size (b : Sym n K) (hξ : ξ ≠ 0) :
    finrank K (rankTangent ξ b) + 2 * n ≤ slots n + 1 + finrank K (range (vary b)) := by
  let T := rankTangent ξ b
  let S := LinearMap.ker (contract ξ)
  have he : T ≤ S := fun _ hz => hz.1
  have hh := ker_size hξ
  change n + finrank K S = slots n at hh
  by_cases hn : 2 ≤ finrank K (LinearMap.ker (vary b))
  case neg =>
    have hv := (vary b).finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at hv
    have := Submodule.finrank_mono he
    change finrank K T + _ ≤ _
    omega
  obtain ⟨u,x,hu,hx,hn⟩ := independent_null hξ hn
  let L := (contract u).domRestrict T
  let J := (contract u).domRestrict S
  have hr : range L ≤ range (vary b) := by
    rintro _ ⟨y,rfl⟩
    exact y.property.2 u hu
  let j := Submodule.inclusion he
  let m := (j.comp (LinearMap.ker L).subtype).codRestrict (LinearMap.ker J)
    (fun z => z.property)
  have hm : Function.Injective m := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker J => z.val.val) h))
  have hl := L.finrank_range_add_finrank_ker
  have hj := J.finrank_range_add_finrank_ker
  have hb := (scalar ξ).finrank_range_add_finrank_ker
  have hd := (range (scalar ξ)).finrank_le
  rw [finrank_self] at hd
  rw [finrank_pi,Fintype.card_fin] at hb
  have H := finrank_le_finrank_of_injective hm
  have ha := Submodule.finrank_mono hr
  have ht : finrank K (LinearMap.ker (scalar ξ)) ≤ finrank K (range J) :=
    Submodule.finrank_mono (move_ortho hx hn)
  change finrank K T + _ ≤ _
  omega

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
