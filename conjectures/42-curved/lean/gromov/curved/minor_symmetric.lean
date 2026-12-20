module

public import gromov.curved.minor_joint_gradient

@[expose] public section

/-! Every nonzero covector contracts symmetric coefficients onto all vectors, even after normalizing a kernel element. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

def action (g : R n) : Vec n →ₗ[ℝ] R n where
  toFun b j := dot (axis j b) g
  map_add' := by
    intro b c
    funext j
    rw [map_add,Curve.add_dot]
    rfl
  map_smul' := by
    intro a b
    funext j
    simp [dot,mul_assoc,Finset.mul_sum]

lemma action_apply (g : R n) (b : Vec n) (j : Fin n) : action g b j = dot (axis j b) g := rfl

lemma action_at (g : R n) (i j : Fin n) :
    action g (Pi.single (.inr (Sym2.mk i j)) 1) =
      g j • basisVector i + g i • basisVector j := by
  funext k
  rw [action_apply,axis,columns_apply,Finset.sum_eq_single_of_mem
    (.inr (Sym2.mk i j)) (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,one_smul,symAxis_eq,Curve.add_dot]
    have hh (l) : dot (basisVector l) g = g l := by simp [dot,basisVector,Pi.single_apply]
    have hz : dot 0 g = 0 := by simp [dot]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    · by_cases h : i = k
      · rw [ite_eq_left h,hh,h]; simp [basisVector]
      rw [ite_eq_right h,hz]; simp [basisVector,Ne.symm h]
    · by_cases h : j = k
      · rw [ite_eq_left h,hh,h]; simp [basisVector]
      rw [ite_eq_right h,hz]; simp [basisVector,Ne.symm h]
  intro l _ hl
  simp [Pi.single_eq_of_ne hl]

lemma action_onto {g : R n} (hg : g ≠ 0) : Function.Surjective (action g) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  change g i ≠ 0 at hi
  apply onto_by_dot
  intro u hu
  by_contra! h
  have he (j) : g j * u i + g i * u j = 0 := by
    have hh := h (Pi.single (.inr (Sym2.mk i j)) 1)
    rwa [action_at,Curve.dot_add,Curve.dot_smul,Curve.dot_smul,Curve.dot_basis,Curve.dot_basis] at hh
  have hh : u i = 0 := (mul_eq_zero.mp (show g i * u i = 0 by linarith only [he i])).resolve_left hi
  apply hu
  funext j
  have h' := he j
  rw [hh,mul_zero,zero_add] at h'
  exact (mul_eq_zero.mp h').resolve_left hi

lemma action_normal {g : R n} {b : Vec n} {i : Tag n} (hg : g ≠ 0) (hi : b i = 1)
    (he : action g b = 0) (u : R n) (t : ℝ) :
    ∃ c : Vec n, c i = t ∧ action g c = u := by
  obtain ⟨c,hc⟩ := action_onto hg u
  exact ⟨c+(t-c i) • b,by simp [hi],by rw [map_add,map_smul,hc,he,smul_zero,add_zero]⟩

end Gromov.Curved.Minor
end
