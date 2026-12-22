module

public import Gromov.Physics.Shrinking.Uniform
public import Gromov.Physics.Shrinking.Smooth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

variable {t r : ℝ}

theorem SmoothOnto.lift (hs : SmoothOnto t r) :
    ∃ B : Z →L[ℝ] X, ∀ z, L t r (B z) = bumps z := by
  have hh (i : Fin 4) : ∃ x, L t r x = (dualBumpHL2 i, 0) := by
    obtain ⟨h,k,he,-⟩ := hs (dualBumpHCcInf i) 0
    exact ⟨_,he.trans (by simp [source, dualBumpHL2])⟩
  have hm (j : Fin 6) : ∃ x, L t r x = (0, dualBumpML2 j) := by
    obtain ⟨h,k,he,-⟩ := hs 0 (dualBumpMCcInf j)
    exact ⟨_,he.trans (by simp [source, dualBumpML2])⟩
  choose H hH using hh
  choose P hP using hm
  let B : Z →L[ℝ] X :=
    (∑ i : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ)
      (i.castAdd 6)).smulRight (H i)) +
    (∑ j : Fin 6, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ)
      (j.natAdd 4)).smulRight (P j))
  refine ⟨B, fun z => ?_⟩
  apply Prod.ext
  · rw [bumps_left]
    simp [B,map_sum,hH,hP,Prod.fst_sum]
  · rw [bumps_right]
    simp [B,map_sum,hH,hP,Prod.snd_sum]

theorem inverse_of_lift {G : Y →L[ℝ] X} {D : Y →L[ℝ] Z}
    (h : Reduction (L t r) G D) {B : Z →L[ℝ] X} (hb : ∀ z, L t r (B z) = bumps z) :
    ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧
      ∀ f, ‖R f‖ ≤ 2*‖S‖ * ‖f‖ + ‖B‖ * ‖D f‖ := by
  refine ⟨G + B.comp D, ?_, ?_⟩
  · intro f
    change L t r (G f + B (D f)) = f
    rw [map_add, hb, h.split, sub_add_cancel]
  · intro f
    exact (norm_add_le (G f) (B (D f))).trans
      (add_le_add ((G.le_opNorm f).trans (mul_le_mul_of_nonneg_right h.cost (norm_nonneg _)))
        (B.le_opNorm _))

theorem small_ball :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      Agrees (L t r) (second t r) ∧ SmoothOnto t r ∧
      ∃ (R G : Y →L[ℝ] X) (D : Y →L[ℝ] Z) (B : Z →L[ℝ] X),
        Reduction (L t r) G D ∧ (∀ z, L t r (B z) = bumps z) ∧
        (∀ f, L t r (R f) = f) ∧
        ∀ f, ‖R f‖ ≤ 2*‖S‖ * ‖f‖ + ‖B‖ * ‖D f‖ := by
  obtain ⟨a,ha,ha',h1⟩ := vacuum_reduction
  obtain ⟨b,hb,-,h2⟩ := smooth_onto
  refine ⟨min a b, lt_min ha hb, (min_le_left _ _).trans ha', ?_⟩
  intro t r ht hr hd
  obtain ⟨hra,hrb⟩ := le_min_iff.mp hd
  have hr' : |r| ≤ a := by rwa [abs_of_pos hr]
  obtain ⟨G,D,hG⟩ := h1 t r ht hr'
  have hs := h2 t r ht hr hrb
  obtain ⟨B,hB⟩ := hs.lift
  obtain ⟨R,hR,he⟩ := inverse_of_lift hG hB
  exact ⟨vacuum_agrees t (hr'.trans ha'),hs,R,G,D,B,hG,hB,hR,he⟩

theorem weak_right_inverse :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∀ T : X →L[ℝ] Y, Agrees T (second t r) → ∃ R : Y →L[ℝ] X, ∀ f, T (R f) = f := by
  obtain ⟨δ,hd,-,h⟩ := small_ball
  refine ⟨δ, hd, ?_⟩
  intro t r ht hr hr' T hT
  obtain ⟨ha,-,R,_,_,_,-,-,hR,-⟩ := h t r ht hr hr'
  rw [agrees_unique hT ha]
  exact ⟨R,hR⟩

end Gromov.Physics.Shrinking
