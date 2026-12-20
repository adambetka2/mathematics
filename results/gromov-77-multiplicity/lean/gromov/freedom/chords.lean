module

public import gromov.freedom.threshold

@[expose] public section

/-! Read a deformation parameter from a squared chord, including at a self-intersection. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open Targets Rigidity Unification Matrix Lifting
variable {q : ℕ} {M ι : Type} {X : M → R q}

def Motion (X Y : M → R q) : Prop :=
  ∃ (B : MatQ q) (b : R q), Bᵀ * B = 1 ∧ ∀ z, Y z = B *ᵥ X z + b

lemma Motion.chord {Y : M → R q} (h : Motion X Y) (p a : M) :
    (Y p - Y a) ⬝ᵥ (Y p - Y a) = (X p - X a) ⬝ᵥ (X p - X a) := by
  obtain ⟨B,b,hB,he⟩ := h
  rw [he p,he a,add_sub_add_right_eq_sub,← mulVec_sub,dotProduct_mulVec,vecMul_mulVec,hB,vecMul_one]

open Classical in
def radial (d : R q) : R q := if d = 0 then fun _ => 1 else d

lemma recover {ε u v : Time} (hq : 0 < q) (he : 0 < ε) (d : R q)
    (h : let f := fun t : Time => d + (ε.val * t.val) • radial d
         (f u) ⬝ᵥ (f u) = (f v) ⬝ᵥ (f v)) : u = v := by
  let c : ℝ := if d = 0 then 0 else 1
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have hd : d = c • radial d := by by_cases h : d = 0 <;> simp [h,c,radial]
  have hw : radial d ≠ 0 := by
    by_cases hz : d = 0
    · intro hw
      have hh := congrFun hw ⟨0,hq⟩
      simp [radial,hz] at hh
    simp [radial,hz]
  have eq (w : Time) : d + (ε.val * w.val) • radial d =
      (c + ε.val * w.val) • radial d := by rw [add_smul,← hd]
  dsimp only at h
  simp only [eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc] at h
  have he' : (0 : ℝ) < ε.val := he
  have h' := mul_right_cancel₀ (mt dotProduct_self_eq_zero.mp hw) h
  have ha := mul_nonneg he'.le u.property.1
  have hb := mul_nonneg he'.le v.property.1
  exact Subtype.ext (mul_left_cancel₀ he'.ne' (add_left_cancel
    (show c + ε.val * u.val = c + ε.val * v.val by nlinarith)))

lemma distinguish (hq : 0 < q) {ε : Time} (he : 0 < ε) {a : M} {p : ι → M}
    {Y : (ι → Time) → M → R q} (ha : ∀ u, Y u a = X a)
    (hp : ∀ u i, Y u (p i) = X (p i) + (ε.val * (u i).val) • radial (X (p i) - X a))
    (u v) (hv : Motion (Y u) (Y v)) : u = v := by
  ext i : 1
  apply recover hq he (X (p i) - X a)
  have hc := hv.chord (p i) a
  rw [ha,ha,hp,hp,add_sub_right_comm,add_sub_right_comm (X (p i))] at hc
  exact hc.symm

end Gromov.Freedom
end
