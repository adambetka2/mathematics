module

public import gromov.curved.slice.match_result
public import gromov.curved.conormal_affordable

@[expose] public section

/-! At the displaced point, at most n linear restrictions suffice to realize variations with the translated covector fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets Ambient
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}

variable {η : Fin n → ℚ} {l : Fin q} {a : MI n} {δ : Derivation ℚ K K}
variable {L : Type} [Field L] [CharZero L] {π : Plane n K →+* L}

open LinearMap Module

def Freedom (p : Pol n q →+* K) (ξ : Fin n → K) (budget : ℕ := n) :=
  ∀ {ι E : Type} [Fintype ι] [AddCommGroup E] [Module K E]
    (f : ι → Pol n q) (t : ι → Universal.Index n q), (∀ i, (t i).2 ≠ 0) →
    ∀ w : ι → Dual K E, ∃ obs : E →ₗ[K] (Fin budget → K), ∀ e, obs e = 0 →
      ∃ δ : Derivation ℚ K K, (∀ i, δ (ξ i) = 0) ∧
        ∀ j, δ (p (f j)) = ∑ i, w i e * p (Ambient.diff (t i) (f j))

theorem freedom (hb : Bounded (RingHom.ker p)) (hx : ∃ i, π (X (some i)) ≠ 0) :
    Freedom (position π p ξ η) (moved π ξ η) := by
  intro ι E _ _ _ f t ht w
  choose v hv hc hr using fun i => realize_list (ξ := ξ) (η := η) hb hx (ht i) f
  obtain ⟨i,hi⟩ := hx
  have H := bound (control π (n := n) (by simp) ⟨some i,hi⟩)
  obtain ⟨obs,ho⟩ := apply_bound H v hv w
  refine ⟨obs,fun e he => ?_⟩
  obtain ⟨d,hd⟩ := ho e he
  refine ⟨d,fun j => ?_,fun j => ?_⟩
  · change d (π (pencil K ξ η j)) = 0
    simp only [hd,hc,mul_zero,Finset.sum_const_zero]
  · change d (π (pull p ξ η (f j))) = _
    simp only [hd,hr]

lemma Freedom.no_tests (h : Freedom p ξ) : ¬Ambient.Tests (RingHom.ker p) := by
  rintro ⟨f,t,hf,ht⟩
  obtain ⟨obs,ho⟩ := h f t (fun i => (hf i).1) (fun i => LinearMap.proj i)
  have he : Function.Injective obs := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨d,_,hd⟩ := ho x hx
    funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hh := hd j
      rw [show p (f j) = 0 from (hf j).2.1,map_zero,Finset.sum_eq_single_of_mem j
        (Finset.mem_univ _)] at hh
      · exact (mul_eq_zero.mp hh.symm).resolve_right (hf j).2.2.1
      · intro i _ hi
        rcases lt_or_gt_of_ne hi with h'|h'
        · change x i * _ = 0
          rw [ih i h',Pi.zero_apply,zero_mul]
        · rw [show p (Ambient.diff (t i) (f j)) = 0 from ht j i h',mul_zero]
  have hh := finrank_le_finrank_of_injective he
  simp at hh

open Matrix Adapter

theorem Freedom.fixed {ν : Type} [Fintype ν] {budget : ℕ} (h : Freedom p ξ budget) (A : Adapter p ν) :
    FixedBudget budget A.mat ξ := by
  classical
  let f (z : ν × SymSlot n) := A.normalEntry z.1 z.2
  let t (z : ν × SymSlot n) := (A.index z.1,pairIndex z.2)
  let w (z : ν × SymSlot n) : Dual K (Matrix ν (SymSlot n) K) := {
    toFun := fun B => B z.1 z.2 / (p A.scale * weight z.2 K)
    map_add' := by intros; simp [add_div]
    map_smul' := by intros; simp [mul_div_assoc] }
  obtain ⟨obs,ho⟩ := h f t (fun _ => inc_ne _ _) w
  refine ⟨obs,fun B hB => ?_⟩
  obtain ⟨d,hd,hδ⟩ := ho B hB
  refine ⟨d,fun l s => ?_,hd⟩
  have hu : p A.scale * weight s K ≠ 0 := by
    apply mul_ne_zero A.unit
    unfold weight
    split <;> norm_num
  have hh := hδ (l,s)
  rw [Finset.sum_eq_single_of_mem (l,s) (Finset.mem_univ _)] at hh
  · change d (p (A.normalEntry l s)) = _
    exact hh.trans (by simp [w,t,f,A.entry_change,div_mul_cancel₀ _ hu])
  · rintro ⟨k,r⟩ _ hn
    simp [f,t,A.entry_change,hn]

end Gromov.Curved.Conormal.Slice
end
