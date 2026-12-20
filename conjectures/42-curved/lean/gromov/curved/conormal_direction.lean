module

public import gromov.curved.image_motion

@[expose] public section

/-! The elementary conormal count applied after removing the tangent frame. The direction is rational, even over an arbitrary coefficient field. -/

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


def action (K : Type) [Field K] [CharZero K] (n : ℕ) :=
  (TwoJet.symbol ℚ K n).comp (LinearMap.inl K (Sym n K) (Fin n → K))

lemma action_eq (z : Sym n K) (x : Fin n → ℚ) :
    action K n z x = contract (TwoJet.embed K x) z := by
  ext i
  change (∑ j, x j • z (Sym2.mk i j)) = ∑ j, algebraMap ℚ K (x j) * z (Sym2.mk j i)
  simp only [Algebra.smul_def]
  exact Finset.sum_congr rfl fun j _ => by rw [Sym2.eq_swap]

def directions (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Gromov.Conormal.Tests (action K n) (TwoJet.TestIndex n) where
  form := fun i => TwoJet.line (TwoJet.dir ℚ i)
  arg := fun i => (TwoJet.square K (TwoJet.dir ℚ i)).1
  vanish := fun i x h => (TwoJet.tests ℚ K n).vanish i x h
  detect := TwoJet.dir_detect

variable [DecidableEq ν]

def dualMatrix (K ν : Type) [Field K] [Fintype ν] [DecidableEq ν] (n : ℕ) :
    ((ν → K) →ₗ[K] Sym n K) →ₗ[K] Dual K (Matrix ν (SymSlot n) K) where
  toFun := fun z => {
    toFun := fun B => ∑ i, ∑ j, z (Pi.single i 1) j * B i j
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_left_comm,Finset.mul_sum] }
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum]

omit [CharZero K] in
lemma split_pi (v : ν → K) : ∑ i, v i • (Pi.single i (1 : K) : ν → K) = v := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

omit [CharZero K] in
lemma dual_injective : Function.Injective (dualMatrix K ν n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have he (i : ν) : z (Pi.single i 1) = 0 := by
    ext j
    have hh := LinearMap.congr_fun hz
      (Matrix.of fun r s => if i = r ∧ j = s then (1:K) else 0)
    simpa [dualMatrix,ite_and,mul_ite] using hh
  apply LinearMap.ext
  intro x
  rw [← split_pi x]
  simp [he]

omit [CharZero K] in
lemma dual_eval (z : Sym n K) (c : Dual K (ν → K)) (B : Matrix ν (SymSlot n) K) :
    dualMatrix K ν n (c.smulRight z) B = c (B *ᵥ z) := by
  conv_rhs => rw [← split_pi (B *ᵥ z),map_sum]
  simp only [dualMatrix,coe_mk,AddHom.coe_mk,smulRight_apply,Pi.smul_apply,smul_eq_mul,
    map_smul,mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharZero K] in
lemma dual_size (obs : Matrix ν (SymSlot n) K →ₗ[K] (Fin n → K)) :
    finrank K ((LinearMap.ker obs).dualAnnihilator.comap (dualMatrix K ν n)) ≤ n := by
  let T := (LinearMap.ker obs).dualAnnihilator
  let L := dualMatrix K ν n
  let H := T.comap L
  let f := (L.domRestrict H).codRestrict T (fun x => x.property)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (dual_injective (congrArg Subtype.val h))
  have hh : finrank K H ≤ finrank K T := finrank_le_finrank_of_injective hi
  have hr := obs.finrank_range_add_finrank_ker
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker obs)
  have hv := (range obs).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hv
  change _ + finrank K T = _ at he
  exact hh.trans (by omega)

omit [DecidableEq ν] in
lemma good (hn : 0 < n) (hm : slots n < n + Fintype.card ν)
    (ht : Budget n M) :
    ∃ η : Fin n → ℚ, ∀ b, M *ᵥ b = 0 → contract (TwoJet.embed K η) b = 0 → b = 0 := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨obs,ho⟩ := ht
  let T := (LinearMap.ker obs).dualAnnihilator.comap (dualMatrix K ν n)
  have hc : Gromov.Conormal.ContainsNormals M.mulVecLin (action K n) T := by
    constructor
    · intro u hu c he
      apply Submodule.mem_dualAnnihilator _ |>.mpr
      intro B hB
      obtain ⟨δ,hδ⟩ := ho B hB
      rw [dual_eval,differentiate δ hδ _ hu]
      exact LinearMap.congr_fun he _
    · intro x _ u hu hx b c he
      apply Submodule.mem_dualAnnihilator _ |>.mpr
      intro B hB
      obtain ⟨δ,hδ⟩ := ho B hB
      rw [dual_eval,differentiate δ hδ _ hu]
      let y : Sym n K := fun i => -δ (u i)
      have hd : δ ∘ (TwoJet.embed K x) = 0 := by ext i; exact δ.map_algebraMap _
      rw [action_eq] at hx
      have hh : action K n y x = 0 := by
        rw [action_eq,show contract (TwoJet.embed K x) y = _ from derivative_contract δ hx,
          hd,map_zero]
      exact (LinearMap.congr_fun he y).trans ((congrArg b hh).trans (map_zero b))
  by_contra! h
  have H (x : Fin n → ℚ) (_ : x ≠ 0) : Gromov.Conormal.fails M.mulVecLin (action K n) x := by
    obtain ⟨b,hb,hx,hb'⟩ := h x
    exact ⟨b,hb',hb,(action_eq b x).trans hx⟩
  have hr : finrank K (Sym n K) < finrank K (ν → K) + finrank K (Fin n → K) := by
    simp only [Sym,finrank_pi,symSlot_card,Fintype.card_fin]; omega
  have hz : ∀ b, M.mulVecLin b = 0 → action K n b = 0 → b = 0 :=
    fun b _ h => TwoJet.symbol_zero (k := ℚ) (b,0) h
  have hh := Gromov.Conormal.exceptional M.mulVecLin (action K n) (directions K n)
    (by simp) hr hz T hc H
  rw [finrank_pi,Fintype.card_fin] at hh
  exact Nat.not_lt_of_ge (dual_size obs) hh

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
