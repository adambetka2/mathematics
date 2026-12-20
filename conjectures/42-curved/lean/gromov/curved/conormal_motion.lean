module

public import gromov.curved.conormal_square_cost

@[expose] public section

/-! Linearize v = c ξ, ξᵀv = 0, A(vvᵀ) = A c = 0 at the same time. -/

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


abbrev Step (n : ℕ) (K : Type) := Sym n K × (Fin n → K)

def speed (ξ : Fin n → K) (c : Sym n K) : Step n K →ₗ[K] (Fin n → K) :=
  ((contract ξ).comp (LinearMap.fst K _ _)) + ((vary c).comp (LinearMap.snd K _ _))

def constraint (ξ : Fin n → K) (c : Sym n K) : Step n K →ₗ[K] K where
  toFun := fun u => ξ ⬝ᵥ speed ξ c u + u.2 ⬝ᵥ contract ξ c
  map_add' := by intros; simp [dotProduct_add,add_dotProduct]; ring
  map_smul' := by intros; simp [dotProduct_smul,smul_dotProduct]; ring

def motion (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) (c : Sym n K) :
    Step n K →ₗ[K] (ν → K) × (ν → K) :=
  (M.mulVecLin.comp ((cross (contract ξ c)).comp (speed ξ c))).prod
    (M.mulVecLin.comp (LinearMap.fst K _ _))

def allowed (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) (c : Sym n K) :=
  (motion M ξ c).domRestrict (LinearMap.ker (constraint ξ c))

omit [CharZero K] in
lemma constraint_size (c : Sym n K) (hξ : ξ ≠ 0) :
    finrank K (LinearMap.ker (constraint ξ c)) + 1 = slots n + n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  change ξ i ≠ 0 at hi
  have he : Function.Surjective (constraint ξ c) := by
    intro w
    obtain ⟨z,hz⟩ := contract_onto hξ (Pi.single i (w / ξ i))
    refine ⟨(z,0),?_⟩
    change ξ ⬝ᵥ (contract ξ z + vary c 0) + (0 : Fin n → K) ⬝ᵥ contract ξ c = w
    simp [hz,dotProduct_single,mul_div_cancel₀ _ hi]
  have hh := (constraint ξ c).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr he,finrank_top,finrank_self,add_comm,finrank_prod,finrank_pi,
    finrank_pi,symSlot_card,Fintype.card_fin] at hh
  exact hh

def change (δ : Derivation ℚ K K) (c : Sym n K) (ξ : Fin n → K) : Step n K :=
  (fun s => -δ (c s),fun i => -δ (ξ i))

lemma speed_change (δ : Derivation ℚ K K) (c : Sym n K) (ξ : Fin n → K) :
    speed ξ c (change δ c ξ) = fun i => -δ (contract ξ c i) := by
  ext i
  simp [speed,change,vary,contract,mul_neg,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,mul_comm,add_comm]

lemma constraint_change (δ : Derivation ℚ K K) (h : ξ ⬝ᵥ contract ξ c = 0) :
    change δ c ξ ∈ LinearMap.ker (constraint ξ c) := by
  change ξ ⬝ᵥ speed ξ c (change δ c ξ) + (change δ c ξ).2 ⬝ᵥ contract ξ c = 0
  rw [speed_change]
  have he := congrArg δ h
  simp only [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,map_zero] at he
  simp only [change,dotProduct,neg_mul,mul_neg,Finset.sum_neg_distrib,← neg_add]
  rw [neg_eq_zero]
  convert he using 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype ν] in
lemma motion_change (δ : Derivation ℚ K K) {B : Matrix ν (SymSlot n) K}
    (hδ : ∀ i j, δ (M i j) = B i j)
    (hs : M *ᵥ square (contract ξ c) = 0) (hc : M *ᵥ c = 0) :
    motion M ξ c (change δ c ξ) = (B *ᵥ square (contract ξ c), B *ᵥ c) := by
  rw [differentiate δ hδ _ hs,derivative_square,differentiate δ hδ _ hc]
  change (M *ᵥ cross (contract ξ c) (speed ξ c (change δ c ξ)), _) = _
  rw [speed_change]
  rfl

structure Pencil (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (c : Sym n K) (t : SymSlot n) : Prop where
  live : contract ξ c ≠ 0
  ortho : ξ ⬝ᵥ contract ξ c = 0
  first : M *ᵥ square (contract ξ c) = 0
  second : M *ᵥ c = 0
  pivot : square (contract ξ c) t ≠ 0
  zero : c t = 0

lemma Pairing.pencil (h : Pairing M ξ b c t) (hξ : ξ ≠ 0)
    (hm : Budget n M) (hs : slots n ≤ Fintype.card ν + 2) : Pencil M ξ c t := by
  have h0 : contract ξ c ≠ 0 := by
    intro he
    have := h.double_bounds hξ hm he
    omega
  have hu : Lifts M ξ b := h.either.resolve_left h0
  obtain ⟨a,ha,he⟩ := h.square (h.rest_bound hξ hm hu hs) hu h0
  refine ⟨h0,?_,h.simple_square hξ hm hs h0,h.second,?_,h.zero⟩
  · have hh := h.ker
    rw [he,map_smul,square_contract] at hh
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left ha)).resolve_right h0
  · intro hn
    exact h.pivot (by rw [he,Pi.smul_apply,hn,smul_zero])

omit [Fintype ν] [CharZero K] in
lemma Pencil.c_ne (h : Pencil M ξ c t) : c ≠ 0 :=
  fun he => h.live (he ▸ map_zero (contract ξ))

theorem Pencil.upper {d : ℕ} (h : Pencil M ξ c t) (hξ : ξ ≠ 0) (hm : Budget d M) :
    2 * Fintype.card ν + 1 + finrank K (LinearMap.ker (allowed M ξ c)) ≤ d + slots n + n := by
  let g : Matrix ν (SymSlot n) K →ₗ[K] (ν → K) × (ν → K) := {
    toFun := fun B => (B *ᵥ square (contract ξ c), B *ᵥ c)
    map_add' := by intros; simp [add_mulVec]
    map_smul' := by intros; simp [smul_mulVec] }
  have hg : Function.Surjective g := by
    rintro ⟨u,v⟩
    obtain ⟨B,hb,hc⟩ := independent_change h.pivot h.zero h.c_ne u v
    exact ⟨B,Prod.ext hb hc⟩
  obtain ⟨obs,ho⟩ := hm
  have ha := output_bound obs g hg (range (allowed M ξ c)) (fun B hB => by
    obtain ⟨δ,hδ⟩ := ho B hB
    exact ⟨⟨change δ c ξ,constraint_change δ h.ortho⟩,motion_change δ hδ h.first h.second⟩)
  rw [finrank_prod,finrank_pi] at ha
  have := (allowed M ξ c).finrank_range_add_finrank_ker
  have := constraint_size c hξ
  omega

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
