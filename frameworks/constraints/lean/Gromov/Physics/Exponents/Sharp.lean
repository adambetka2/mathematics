module

public import Gromov.Physics.Exponents.Paths

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Exponents
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

theorem alternative (f : Y) (d : ℕ) : Order f d ∨ ∃ j, Lower f (d+1) j := by
  by_cases h : ∃ j, Lower f (d+1) j
  · exact Or.inr h
  left
  push Not at h
  choose M δ hm hδ hh using fun p : Fin 3 × Fin 10 => (component f d p.1 p.2).resolve_right (h p.1)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ M Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  obtain ⟨C,η,hc,hη,_,H⟩ := right_inverse
  obtain ⟨B,hb,Hb⟩ := sample_profile
  have hc' : 0 < C := by linarith
  have hi' := hm i
  have hj' := hδ j
  apply (order_iff f d).mpr
  refine ⟨14*C^3*B*(‖f‖+M i),by positivity,min (min 1 (δ j)) (Real.sqrt η),by positivity,?_⟩
  intro s hs hs' t ht
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (show (s ≤ 1 ∧ s ≤ δ j) ∧ s ≤ Real.sqrt η by
    simpa only [le_min_iff] using hs')
  have hp := pow_pos hs d
  have bound (k : Fin 3) : profile (path k s) (s^2) f ≤ (‖f‖+M i)/s^d := by
    apply (le_div_iff₀' hp).mpr
    rw [profile,mul_add]
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le h₁)) ?_
    have hq : ‖s^d • Q (path k s) (s^2) f‖ ≤ M i := by
      refine (pi_norm_le_iff_of_nonneg hi'.le).mpr fun l => ?_
      rw [Real.norm_eq_abs]
      change |s^d * Q (path k s) (s^2) f l| ≤ M i
      rw [abs_mul,abs_pow,abs_of_pos hs]
      exact (hh (k,l) s hs (h₂.trans (hj _ (mem_univ _)))).trans (hi _ (mem_univ _))
    rwa [norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hs] at hq
  have hu := Hb hs h₁ f _ (bound 0) (bound 1) (bound 2) t ht
  obtain ⟨R,hR⟩ := H t (s^2) ht (pow_pos hs 2) ((Real.le_sqrt hs.le hη.le).mp h₃)
  refine ⟨R f,hR.right f,?_⟩
  calc
    _ ≤ s^d * (14*C^3*profile t (s^2) f) := mul_le_mul_of_nonneg_left (hR.upper f) hp.le
    _ ≤ s^d * (14*C^3*(B*((‖f‖+M i)/s^d))) := by gcongr
    _ = _ := by field_simp

theorem lower_zero {f : Y} (hf : f ≠ 0) : Lower f 0 0 := by
  obtain ⟨C,δ,hc,hδ,_,H⟩ := right_inverse
  have hc' : 0 < C := by linarith
  have hn := norm_pos_iff.mpr hf
  refine ⟨‖f‖/(2*C), Real.sqrt δ, by positivity,by positivity,fun s hs hs' x hx => ?_⟩
  obtain ⟨R,hR⟩ := H (path 0 s) (s^2) (by simp [path]) (pow_pos hs 2)
    ((Real.le_sqrt hs.le hδ.le).mp hs')
  rw [pow_zero,one_mul,div_le_iff₀' (by positivity : 0 < 2*C),← hx]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hR.lower x)

theorem top (f : Y) : Order f 8 := by
  apply (criterion f 8).mpr
  change Observable.ZeroThrough _ 0
  intro i hi
  omega

theorem sharp {f : Y} (hf : f ≠ 0) :
    ∃ d : ℕ, d ≤ 8 ∧ d ≠ 7 ∧ Order f d ∧ ∃ j, Lower f d j := by
  classical
  have he : ∃ d, Order f d := ⟨8,top f⟩
  have hd := Nat.find_spec he
  refine ⟨Nat.find he,Nat.find_min' he (top f),?_,hd,?_⟩
  · intro hn
    rw [hn] at hd
    exact Nat.find_min he (show 6 < Nat.find he by omega) ((no_seventh f).mp hd)
  · cases h : Nat.find he with
    | zero => exact ⟨0,lower_zero hf⟩
    | succ k => exact (alternative f k).resolve_left (Nat.find_min he (by omega))

end Gromov.Physics.Exponents
