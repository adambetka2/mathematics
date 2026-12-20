module

public import gromov.curved.dual

@[expose] public section

/-! A first-order scalar inverse using a third derivative test. The two coefficients enter as W = (fQ)′ + fR. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

abbrev J (q : ℕ) := (R q × R q) × (R q × R q)
abbrev Param (q : ℕ) := Fin q × Fin q
variable {G : R q × R q → R q} {h : R q → Mat q}

def wz (G : R q × R q → R q) (z : J q) := z.2.1 + G z.1
def wc (G : R q × R q → R q) (z : J q) := z.2.2 + fderiv ℝ G z.1 (z.1.2,z.2.1)

def cross (u : R q) (p : Param q) :=
  u p.1 • basisVector p.2 - u p.2 • basisVector p.1

def F (G : R q × R q → R q) (p : Param q) (z : J q) := dot (wz G z) (cross z.1.2 p)
def B (G : R q × R q → R q) (p : Param q) (z : J q) := dot (wz G z + z.2.1) (cross z.1.2 p)
def H (G : R q × R q → R q) (p : Param q) (z : J q) :=
  z.1.2 p.1 * dot (wc G z) (cross z.1.2 p) - wz G z p.1 * B G p z

def d (G : R q × R q → R q) (z : J q) := ∑ p, (F G p z ^ 2 + H G p z ^ 2)

def Q (G : R q × R q → R q) (z : J q) :=
  (d G z)⁻¹ • ∑ p, (H G p z * z.1.2 p.1) • cross z.1.2 p
def A (G : R q × R q → R q) (z : J q) :=
  (d G z)⁻¹ • ∑ p, ((H G p z * B G p z) • basisVector p.1 - F G p z • cross z.1.2 p)

lemma dot_basis (u : R q) (i : Fin q) : dot u (basisVector i) = u i := by
  simp [dot,basisVector,Pi.single_apply]

lemma dot_smul (v w : R q) (r : ℝ) : dot v (r • w) = r * dot v w := by
  simp [dot,Finset.mul_sum,mul_left_comm r]

lemma dot_sub (u v w : R q) : dot u (v-w) = dot u v - dot u w := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

lemma dot_add (u v w : R q) : dot u (v+w) = dot u v + dot u w := by
  simp [dot,mul_add,Finset.sum_add_distrib]

lemma dot_sum (u : R q) (v : Param q → R q) : dot u (∑ p, v p) = ∑ p, dot u (v p) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

lemma cross_eq (v u : R q) (p : Param q) :
    dot v (cross u p) = u p.1 * v p.2 - u p.2 * v p.1 := by
  rw [cross,dot_sub,dot_smul,dot_smul,dot_basis,dot_basis]

lemma perpendicular (u : R q) (p : Param q) : dot u (cross u p) = 0 := by
  rw [cross_eq,mul_comm,sub_self]

theorem solve (z : J q) (hz : d G z ≠ 0) :
    dot z.1.2 (Q G z) = 0 ∧
    dot z.1.2 (A G z) = dot (wz G z + z.2.1) (Q G z) ∧
    dot (wc G z) (Q G z) - dot (wz G z) (A G z) = 1 := by
  simp only [Q,A,dot_smul,dot_sum,dot_sub,dot_basis,perpendicular,mul_zero,sub_zero,
    Finset.sum_const_zero,true_and]
  constructor
  · apply congrArg ((d G z)⁻¹ * ·)
    exact Finset.sum_congr rfl fun p _ => by unfold B; ring
  · rw [← mul_sub,← Finset.sum_sub_distrib,← inv_mul_cancel₀ hz]
    apply congrArg ((d G z)⁻¹ * ·)
    exact Finset.sum_congr rfl fun p _ => by unfold H F; ring

lemma zero {z : J q} (hz : d G z = 0) (p : Param q) :
    F G p z = 0 ∧ H G p z = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun p => F G p z ^ 2 + H G p z ^ 2) (fun _ _ => by positivity)).mp hz p
      (Finset.mem_univ _)
  exact ⟨by nlinarith [sq_nonneg (H G p z)],by nlinarith [sq_nonneg (F G p z)]⟩

lemma components (hg : ContDiff ℝ ∞ G) (p : Param q) :
    ContDiff ℝ ∞ (F G p) ∧ ContDiff ℝ ∞ (B G p) ∧ ContDiff ℝ ∞ (H G p) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hg.fderiv_right (by simp)
  unfold F H B wz wc dot cross
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

lemma smooth_d (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (d G) :=
  ContDiff.sum fun p _ => ((components hg p).1.pow 2).add ((components hg p).2.2.pow 2)

lemma smooth_Q (hg : ContDiff ℝ ∞ G) {z : J q} (hz : d G z ≠ 0) :
    ContDiffAt ℝ ∞ (Q G) z := by
  apply ((smooth_d hg).contDiffAt.inv hz).smul
  apply ContDiffAt.sum
  intro p _
  have := (components hg p).2.2
  unfold cross
  fun_prop

lemma smooth_A (hg : ContDiff ℝ ∞ G) {z : J q} (hz : d G z ≠ 0) :
    ContDiffAt ℝ ∞ (A G) z := by
  apply ((smooth_d hg).contDiffAt.inv hz).smul
  apply ContDiffAt.sum
  intro p _
  obtain ⟨hf,hb,hh⟩ := components hg p
  unfold cross
  fun_prop

end Gromov.Curved.Curve
end
