module

public import gromov.curved.minor_sharp

@[expose] public section

/-! Limits of the first differentiated determinants. These obstructions apply to the stack test only. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {A : Frame n q} {b c : Vec n} {i j : Tag n}

lemma flat_double (hb : columns _ _ A b = 0) (hc : columns _ _ A c = 0)
    (hi : b i = 1) (hj : c j = 1) (hz : c i = 0) (k : Tag n) (W : Frame n q) :
    diffRes k A W = 0 := by
  let V : Frame n q := Pi.single i (columns _ _ W b)
  have he : columns _ _ W b = columns _ _ V b := by rw [show V = _ from rfl,pick,hi,one_smul]
  have hf : columns _ _ V c = columns _ _ (0 : Frame n q) c := by
    rw [show V = _ from rfl,pick,hz,zero_smul,map_zero]
    rfl
  rw [res_same k hb hi he,res_same k hc hj hf,map_zero]

lemma stack_fails (h : ¬ independent A)
    (hd : ∀ (k : Tag n) (W : Frame n q), diffRes k A W = 0) (L : Rate n q) :
    ¬ independent (stack A L) := by
  intro hi
  apply h
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  apply hi
  rw [map_zero]
  ext l
  let e := Fintype.equivFin (Fin q ⊕ Aux n q)
  obtain ⟨r,rfl⟩ := e.surjective l
  rcases r with r|r
  · simpa only [e,columns_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stack,block,
      Equiv.symm_apply_apply,Sum.elim_inl,Pi.zero_apply] using congrFun hw r
  · simp [e,columns_apply,stack,block,entries,hd]

theorem double_fails (hb : columns _ _ A b = 0) (hc : columns _ _ A c = 0)
    (hi : b i = 1) (hj : c j = 1) (hz : c i = 0) (L : Rate n q) :
    ¬ independent (stack A L) := by
  refine stack_fails ?_ (flat_double hb hc hi hj hz) L
  intro h
  rw [h (hb.trans (map_zero _).symm)] at hi
  exact zero_ne_one hi

theorem narrow_fails (hq : q < n + slots n) (A : Frame n q) (L : Rate n q) :
    ¬ independent (stack A L) := by
  have hn (C : Frame n q) : ¬ independent C := by
    intro hi
    have ht := LinearMap.finrank_le_finrank_of_injective
      (f := (columns _ _ C).toLinearMap) hi
    simp only [Coords,R,finrank_pi,Fintype.card_fin,Tag,Fintype.card_sum,symSlot_card] at ht
    omega
  apply stack_fails (hn A) _ L
  intro k W
  have hh : (fun C : Frame n q => residue C k) = 0 := by
    funext C
    have h := hn C
    unfold independent at h
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨a,ha,ha'⟩ := h
    obtain ⟨t,ht⟩ := Function.ne_iff.mp ha'
    change a t ≠ 0 at ht
    exact res_null k (b := (a t)⁻¹ • a) (by simp [ha]) (i := t) (inv_mul_cancel₀ ht)
  rw [diffRes,hh]
  simp

end Gromov.Curved.Minor
end
