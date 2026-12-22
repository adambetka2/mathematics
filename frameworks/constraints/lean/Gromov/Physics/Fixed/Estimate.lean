module

public import Gromov.Physics.Fixed.Divisor
public import Gromov.Physics.Fixed.Slices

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

def Priced (f : Y) (t : ℝ) (i : Fin 10) (d : ℕ) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → s^d * |Q t (s^2) f i| ≤ D

def Allowed (v : Source) (t : ℝ) (d : ℕ) : Prop :=
  ∀ (i : Fin 10) (u : Fin 11), d+u.val < index i t → row (raw v) t i u = 0

variable {t : ℝ}

theorem difference (f : Y) (ht : |t| ≤ 1) (i : Fin 10) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      |denom i s t * (s^d * |Q t (s^2) f i|) -
        s^d * (|sumPoly (row (data f) t i) s|)| ≤ B*s^(index i t) := by
  obtain ⟨C,hc,h⟩ := comparison
  obtain ⟨_,K,_,hk,hh⟩ := divisor i t
  refine ⟨C*‖f‖*K+1,by positivity,fun s hs hs' => ?_⟩
  have hp := denom_pos i hs t
  rw [grouped,mul_left_comm,← mul_sub,abs_mul,abs_pow,abs_of_pos hs]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.le hs'))
  rw [← abs_of_pos hp,← abs_mul]
  apply (abs_abs_sub_abs_le _ _).trans
  apply (h f i s t hs hs' ht).trans
  calc
    _ ≤ C*‖f‖*(K*s^(index i t)) := mul_le_mul_of_nonneg_left (hh s hs hs').2 (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith

theorem priced_iff (f : Y) (ht : |t| ≤ 1) (i : Fin 10) (d : ℕ) :
    Priced f t i d ↔ Bound (row (data f) t i) (index i t) d := by
  obtain ⟨B,hb,h⟩ := difference f ht i d
  obtain ⟨c,C,hc,hC,H⟩ := divisor i t
  constructor
  · rintro ⟨D,δ,hd,hδ,G⟩
    refine ⟨C*D+B,min 1 δ,by positivity,by positivity,fun s hs hs' => ?_⟩
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs'
    have hp := mul_le_mul (H s hs h₁).2 (G s hs h₂) (by positivity) (by positivity)
    linarith only [hp,(abs_le.mp (h s hs h₁)).1]
  · rintro ⟨M,δ,hm,hδ,G⟩
    refine ⟨(M+B)/c,min 1 δ,by positivity,by positivity,fun s hs hs' => ?_⟩
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs'
    have hp := mul_le_mul_of_nonneg_right (H s hs h₁).1
      (show 0 ≤ s^d * |Q t (s^2) f i| by positivity)
    rw [le_div_iff₀ hc]
    apply (mul_le_mul_iff_left₀ (pow_pos hs (index i t))).mp
    linarith only [hp,(abs_le.mp (h s hs h₁)).2,G s hs h₂]

theorem test_iff (f : Y) (ht : |t| ≤ 1) (d : ℕ) :
    (∀ i, Priced f t i d) ↔ Allowed (Moments.table f) t d := by
  simp_rw [priced_iff f ht,read_bound]
  rfl

end Gromov.Physics.Fixed
