module

public import gromov.curved.minor_offset

@[expose] public section

/-! A zero diagonal entry or a two-by-two minor of the Hessian coefficients supplies one equation. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {b : Vec n} {j k : Fin n}

def diag (j : Fin n) : Vec n := Pi.single (.inr (Sym2.mk j j)) 1

lemma axis_diag (j k : Fin n) :
    axis j (diag k) = if k = j then (2:ℝ) • basisVector k else 0 := by
  rw [axis,diag,columns_apply,Finset.sum_eq_single_of_mem (.inr (Sym2.mk k k)) (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,one_smul,symAxis_eq]
    split <;> simp [two_smul]
  intro l _ hl
  simp [Pi.single_eq_of_ne hl]

def diagonal (j : Fin n) : Vec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (axis j)

def plane (j k : Fin n) (b : Vec n) :=
  axis j b j * axis k b k - axis j b k * axis k b j

lemma smooth_plane (j k : Fin n) : ContDiff ℝ ∞ (plane j k) :=
  ((contDiff_pi.mp (axis j).contDiff j).mul (contDiff_pi.mp (axis k).contDiff k)).sub
    ((contDiff_pi.mp (axis j).contDiff k).mul (contDiff_pi.mp (axis k).contDiff j))

lemma plane_d (j k : Fin n) (b e : Vec n) :
    fderiv ℝ (plane j k) b e =
      axis j e j * axis k b k + axis j b j * axis k e k -
      (axis j e k * axis k b j + axis j b k * axis k e j) := by
  have hh (r s : Fin n) := apply_component
    (((axis r).differentiableAt (x := b)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line b e) (by simp)) s
  have he := ((hh j j).mul (hh k k)).sub ((hh j k).mul (hh k j))
  have hd := ((smooth_plane j k).differentiable (by simp) b).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq 0 (line b e) (by simp)
  simp only [ContinuousLinearMap.fderiv,Function.comp_apply,zero_smul,add_zero] at he
  exact h.unique he

lemma plane_ne (hj : axis j b j ≠ 0) (hk : k ≠ j) :
    fderiv ℝ (plane j k) b (diag k) ≠ 0 := by
  rw [plane_d,axis_diag,axis_diag]
  simp [hk,basisVector,hk.symm,hj]

lemma plane_zero (hz : plane j k b = 0) : fderiv ℝ (plane j k) b b = 0 := by
  rw [plane_d]
  unfold plane at hz
  linear_combination 2 * hz

lemma plane_indep (hz : plane j k b ≠ 0) (t : ℝ) : axis k b ≠ t • axis j b := by
  intro he
  apply hz
  simp only [plane,he,Pi.smul_apply,smul_eq_mul]
  ring

lemma diagonal_ne (j : Fin n) (b : Vec n) : fderiv ℝ (diagonal j) b (diag j) ≠ 0 := by
  rw [(diagonal j).fderiv]
  change axis j (diag j) j ≠ 0
  simp [axis_diag,basisVector]

end Gromov.Curved.Minor
end
