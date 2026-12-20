module

public import gromov.curved.conormal_motion

@[expose] public section

/-! A three-dimensional family of trivial changes exhausts the kernel at the smallest open pair. -/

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


def trivialStep (ξ : Fin n → K) (c : Sym n K) : K × K × K →ₗ[K] Step n K where
  toFun := fun u => (u.1 • square (contract ξ c) + u.2.1 • c, u.2.2 • ξ)
  map_add' := by intros; simp [add_smul,add_add_add_comm]
  map_smul' := by intros; simp [smul_add,mul_smul]

omit [Fintype ν] [CharZero K] in
lemma Pencil.trivial_inj (h : Pencil M ξ c t) (hξ : ξ ≠ 0) :
    Function.Injective (trivialStep ξ c) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b,d⟩ he
  have hd : d • ξ = 0 := congrArg Prod.snd he
  have he' : a • square (contract ξ c) + b • c = 0 := congrArg Prod.fst he
  have ha := congrFun he' t
  simp only [Pi.add_apply,Pi.smul_apply,h.zero,smul_zero,add_zero,Pi.zero_apply] at ha
  obtain rfl := (smul_eq_zero.mp ha).resolve_right h.pivot
  rw [zero_smul,zero_add] at he'
  obtain rfl := (smul_eq_zero.mp he').resolve_right h.c_ne
  obtain rfl := (smul_eq_zero.mp hd).resolve_right hξ
  rfl

omit [Fintype ν] [CharZero K] in
lemma Pencil.trivial_speed (h : Pencil M ξ c t) (u : K × K × K) :
    speed ξ c (trivialStep ξ c u) = (u.2.1 + u.2.2) • contract ξ c := by
  change contract ξ (u.1 • square (contract ξ c) + u.2.1 • c) + vary c (u.2.2 • ξ) = _
  rw [map_add,map_smul,map_smul,square_contract,h.ortho,zero_smul,smul_zero,
    zero_add,map_smul,add_smul]
  rfl

omit [Fintype ν] [CharZero K] in
lemma Pencil.trivial_constraint (h : Pencil M ξ c t) (u : K × K × K) :
    trivialStep ξ c u ∈ LinearMap.ker (constraint ξ c) := by
  change ξ ⬝ᵥ speed ξ c (trivialStep ξ c u) + (u.2.2 • ξ) ⬝ᵥ contract ξ c = 0
  rw [h.trivial_speed,dotProduct_smul,smul_dotProduct,h.ortho,smul_zero,smul_zero,add_zero]

omit [Fintype ν] [CharZero K] in
lemma Pencil.trivial_motion (h : Pencil M ξ c t) (u : K × K × K) :
    motion M ξ c (trivialStep ξ c u) = 0 := by
  change (M *ᵥ cross (contract ξ c) (speed ξ c (trivialStep ξ c u)),
    M *ᵥ (u.1 • square (contract ξ c) + u.2.1 • c)) = 0
  rw [h.trivial_speed,map_smul,cross_self,mulVec_smul,mulVec_add,mulVec_add,
    mulVec_smul,mulVec_smul,h.first,h.second]
  simp

def Pencil.trivial (h : Pencil M ξ c t) :
    K × K × K →ₗ[K] LinearMap.ker (allowed M ξ c) :=
  ((trivialStep ξ c).codRestrict _ h.trivial_constraint).codRestrict _
    (fun u => h.trivial_motion u)

omit [Fintype ν] [CharZero K] in
lemma Pencil.cost (h : Pencil M ξ c t) (hξ : ξ ≠ 0) :
    finrank K (range h.trivial) = 3 := by
  have hi : Function.Injective h.trivial := fun _ _ he =>
    h.trivial_inj hξ (congrArg (fun z : LinearMap.ker (allowed M ξ c) => z.val.val) he)
  rw [finrank_range_of_inj hi,finrank_prod,finrank_prod,finrank_self]

omit [CharZero K] in
lemma fills {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {U : Submodule K V} {W : Submodule K U} (f : K × K × K →ₗ[K] W)
    (he : finrank K (range f) = finrank K W) : Function.Surjective f :=
  range_eq_top.mp (Submodule.eq_top_of_finrank_eq he)

theorem Pencil.tight (h : Pencil M ξ c t) (hξ : ξ ≠ 0) (hm : Budget n M)
    (hs : 2 * n + slots n ≤ 2 * Fintype.card ν + 4) :
    (∀ d, Budget d M → n ≤ d) ∧ Function.Surjective h.trivial := by
  have hc := (range h.trivial).finrank_le
  rw [h.cost hξ] at hc
  constructor
  · intro d hd
    have := h.upper hξ hd
    omega
  · have he : finrank K (range h.trivial) = finrank K (LinearMap.ker (allowed M ξ c)) := by
      rw [h.cost hξ]
      have := h.upper hξ hm
      omega
    exact fills h.trivial he

theorem Pencil.fixed (h : Pencil M ξ c t) (hξ : ξ ≠ 0) (hm : Budget n M)
    (hs : 2 * n + slots n ≤ 2 * Fintype.card ν + 4) (hu : ∃ i, ξ i = 1)
    (δ : Derivation ℚ K K) (hδ : ∀ i j, δ (M i j) = 0) : ∀ i, δ (ξ i) = 0 := by
  have he : motion M ξ c (change δ c ξ) = 0 := by
    rw [motion_change (B := 0) δ hδ h.first h.second,zero_mulVec,zero_mulVec]
    rfl
  let W : LinearMap.ker (allowed M ξ c) := ⟨⟨change δ c ξ,constraint_change δ h.ortho⟩,he⟩
  obtain ⟨u,hu'⟩ := (h.tight hξ hm hs).2 W
  have heq : u.2.2 • ξ = fun i => -δ (ξ i) :=
    congrArg (fun z : LinearMap.ker (allowed M ξ c) => z.val.val.2) hu'
  obtain ⟨i,hi⟩ := hu
  have hu0 : u.2.2 = 0 := by simpa [hi] using congrFun heq i
  intro j
  simpa [hu0,eq_comm] using congrFun heq j

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
