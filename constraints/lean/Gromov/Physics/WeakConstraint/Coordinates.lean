module

public import Gromov.Physics.WeakConstraint.Scale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

open Einstein.SharpCost

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def change (R : W →L[ℝ] V) (N : V → W) (x : V) := x + R (N x)
def hidden (L : V →L[ℝ] W) (R : W →L[ℝ] V) (x : V) := x - R (L x)

variable {T : V →L[ℝ] W} {R : W →L[ℝ] V} {N : V → W} {ρ : ℝ}

theorem maps (h : ∀ f, T (R f) = f) (N : V → W) (x : V) :
    T (change R N x) = T x + N x := by rw [change,map_add,h]

theorem hidden_zero (h : ∀ f, T (R f) = f) (x : V) : T (hidden T R x) = 0 := by
  rw [hidden,map_sub,h,sub_self]

theorem hidden_fixed (h : ∀ f, T (R f) = f) (N : V → W) (x : V) :
    hidden T R (change R N x) = hidden T R x := by
  rw [hidden,maps h,map_add,hidden,change]
  abel

structure Chart (R : W →L[ℝ] V) (N : V → W) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  zero : N 0 = 0
  half : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖R (N x) - R (N y)‖ ≤ ‖x-y‖/2

namespace Chart

variable (h : Chart R N ρ) {x y : V}

include h

theorem origin : change R N 0 = 0 := by simp [change,h.zero]

theorem comparison (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖x-y‖/2 ≤ ‖change R N x - change R N y‖ ∧
    ‖change R N x - change R N y‖ ≤ 3*‖x-y‖/2 := by
  rw [change,change,add_sub_add_comm]
  have hu := h.half x y hx hy
  have he := norm_add_le (x-y) (R (N x)-R (N y))
  have hl := norm_sub_le ((x-y)+(R (N x)-R (N y))) (R (N x)-R (N y))
  rw [add_sub_cancel_right] at hl
  constructor <;> linarith

theorem norm (hx : ‖x‖ ≤ ρ) :
    ‖x‖/2 ≤ ‖change R N x‖ ∧ ‖change R N x‖ ≤ 3*‖x‖/2 := by
  simpa only [h.origin,sub_zero] using h.comparison hx (y := 0) (by simpa using h.pos.le)

theorem inj (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (he : change R N x = change R N y) : x = y := by
  have hu := (h.comparison hx hy).1
  rw [he,sub_self,norm_zero] at hu
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem inverse [CompleteSpace V] (hy : 2*‖y‖ ≤ ρ) :
    ∃! x, ‖x‖ ≤ ρ ∧ change R N x = y := by
  let F (x : V) := y - R (N x)
  have he : F 0 = y := by simp [F,h.zero]
  have hh (x z : V) (hx : ‖x‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) : ‖F x - F z‖ ≤ ‖x-z‖/2 := by
    unfold F
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact h.half x z hx hz
  obtain ⟨x,hx,hn,_⟩ := half_fixed F h.pos.le (by rw [he]; linarith) hh
  have hu : change R N x = y := (eq_sub_iff_add_eq.mp hx.symm)
  exact ⟨x,⟨hn,hu⟩,fun z hz => h.inj hz.1 hn (hz.2.trans hu.symm)⟩

theorem fibre [CompleteSpace V] (ht : ∀ f, T (R f) = f)
    (f : W) (k : V) (hk : T k = 0) (hs : 2*‖k + R f‖ ≤ ρ) :
    ∃! x, ‖x‖ ≤ ρ ∧ T x + N x = f ∧ hidden T R x = k := by
  have he (x : V) : (change R N x = k + R f) ↔ (T x + N x = f ∧ hidden T R x = k) := by
    constructor
    · intro hu
      refine ⟨by rw [← maps ht,hu,map_add,hk,ht,zero_add],?_⟩
      rw [← hidden_fixed ht N,hu,hidden,map_add,hk,ht,zero_add,add_sub_cancel_right]
    · rintro ⟨hx,hh⟩
      rw [← hh, ← hx,hidden,map_add,change]
      abel
  simp_rw [← he]
  exact h.inverse hs

end Chart

end Gromov.Physics.WeakConstraint
