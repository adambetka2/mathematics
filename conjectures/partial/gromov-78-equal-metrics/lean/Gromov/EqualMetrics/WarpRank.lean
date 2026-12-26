module

public import Gromov.EqualMetrics.LocalMeans

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine

variable [DecidableEq T] [Fintype J] {C : Cube T} {l : ℝ} {u : J → A T}

omit [Fintype T] in
lemma warp_vanish (hc : RegularBox C l) {a : J → ℝ} (ha : ∑ j, a j = 0)
    (hu : ∀ j, a j ≠ 0 → u j ∈ C.carrier)
    (he : ∑ j, a j • warp (u j) = 0) : ∑ j, a j • u j = 0 := by
  apply PiLp.ext
  intro i
  let L : A T →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  let m := width (C.low i)
  let c := tick (C.low i) - C.low i * m
  have hm : 0 < m := width_pos ((show (0:ℤ) ≤ 1 by decide).trans (hc.up i))
  have eq (j : J) : a j • L (warp (u j)) = a j * c + a j • L (u j) * m := by
    by_cases h : a j = 0
    · simp [h]
    · change a j * warp (u j) i = a j * c + a j * u j i * m
      rw [warp_coord (hu j h)]
      unfold c m
      ring
  have hh := congrArg L he
  rw [map_sum,map_zero] at hh
  simp only [map_smul,eq,Finset.sum_add_distrib,← Finset.sum_mul,ha,zero_mul,zero_add] at hh
  change L (∑ j, a j • u j) = L 0
  rw [map_sum,map_zero]
  simp only [map_smul]
  exact (mul_eq_zero.mp hh).resolve_right hm.ne'

lemma warp_injective (hc : RegularBox C l) {c : J → R n → ℝ} {x : R n}
    (hd : ∀ i, DifferentiableAt ℝ (c i) x) (ht : ∀ᶠ y in 𝓝 x, ∑ i, c i y = 1)
    (hi : Function.Injective (fderiv ℝ (average u c) x))
    (hu : ∀ v i, slope c x v i ≠ 0 → u i ∈ C.carrier) :
    Function.Injective (fderiv ℝ (average (warp ∘ u) c) x) := by
  suffices hh : ∀ v, fderiv ℝ (average (warp ∘ u) c) x v = 0 → v = 0 by
    exact LinearMap.ker_eq_bot.mp
      ((LinearMap.ker_eq_bot' (f := (fderiv ℝ (average (warp ∘ u) c) x).toLinearMap)).mpr hh)
  intro v hv
  apply hi
  rw [map_zero,average_deriv hd]
  rw [average_deriv hd] at hv
  exact warp_vanish hc (slope_zero hd ht v) (hu v) hv

end Fine

end Gromov.EqualMetrics.Folding
end
