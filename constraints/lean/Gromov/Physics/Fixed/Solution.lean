module

public import Gromov.Physics.Fixed.Estimate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def CostAt (f : Y) (t : ℝ) (d : ℕ) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ r : ℝ, 0 < r → r ≤ δ → ∃ x : X, L t r x = f ∧ (Real.sqrt r)^d * ‖x‖ ≤ D

theorem cost_iff (f : Y) {t : ℝ} (ht : |t| ≤ 1) (d : ℕ) :
    CostAt f t d ↔ Allowed (Moments.table f) t d := by
  obtain ⟨C,δ,hc,hδ,_,H⟩ := right_inverse
  have hc' : 0 < C := by linarith
  rw [← test_iff f ht d]
  constructor
  · rintro ⟨D,η,hd,hη,h⟩ i
    refine ⟨2*C*D,Real.sqrt (min δ η),by positivity,by positivity,fun s hs hs' => ?_⟩
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp ((Real.le_sqrt hs.le (by positivity)).mp hs')
    obtain ⟨x,hx,hb⟩ := h (s^2) (pow_pos hs 2) h₂
    rw [Real.sqrt_sq hs.le] at hb
    obtain ⟨R,hR⟩ := H t (s^2) ht (pow_pos hs 2) h₁
    have hu := hR.lower x
    rw [hx] at hu
    have hi : |Q t (s^2) f i| ≤ 2*C*‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left (norm_nonneg f)).trans hu)
    apply (mul_le_mul_of_nonneg_left hi (pow_nonneg hs.le _)).trans
    rw [mul_left_comm]
    gcongr
  · intro h
    choose M ε hm he hh using h
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ M Finset.univ_nonempty
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
    have hi' := hm i
    have hj' := he j
    refine ⟨14*C^3*(‖f‖+M i), min (min 1 δ) ((ε j)^2),by positivity,by positivity,
      fun r hr hr' => ?_⟩
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (show (r ≤ 1 ∧ r ≤ δ) ∧ r ≤ (ε j)^2 by
      simpa only [le_min_iff] using hr')
    have hs := Real.sqrt_pos.mpr hr
    have hu : Real.sqrt r ≤ ε j := Real.sqrt_le_iff.mpr ⟨hj'.le,h₃⟩
    have hs' : Real.sqrt r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa⟩
    have hq : (Real.sqrt r)^d*‖Q t r f‖ ≤ M i := by
      have hw : ‖(Real.sqrt r)^d • Q t r f‖ ≤ M i := by
        refine (pi_norm_le_iff_of_nonneg hi'.le).mpr fun l => ?_
        rw [Real.norm_eq_abs]
        change |(Real.sqrt r)^d * Q t r f l| ≤ M i
        rw [abs_mul,abs_pow,abs_of_pos hs]
        have hl := hh l _ hs (hu.trans (hj l (mem_univ _)))
        rw [Real.sq_sqrt hr.le] at hl
        exact hl.trans (hi l (mem_univ _))
      rwa [norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hs] at hw
    obtain ⟨R,hR⟩ := H t r ht hr h₂
    refine ⟨R f,hR.right f,?_⟩
    apply (mul_le_mul_of_nonneg_left (hR.upper f) (pow_nonneg hs.le _)).trans
    rw [mul_left_comm,mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs')) hq) (by positivity)

end Gromov.Physics.Fixed
