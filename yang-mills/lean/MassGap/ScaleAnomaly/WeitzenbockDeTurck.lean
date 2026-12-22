module

public import MassGap.ScaleAnomaly.UVLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

section Lattice4DHodgeDeTurck

abbrev Lat4 := Fin 4 → ℤ

def shiftUp4 (x : Lat4) (μ : Fin 4) : Lat4 :=
  fun i => if i = μ then x i + 1 else x i

def shiftDn4 (x : Lat4) (μ : Fin 4) : Lat4 :=
  fun i => if i = μ then x i - 1 else x i

private lemma shiftDn4_shiftUp4 (x : Lat4) (μ : Fin 4) :
    shiftDn4 (shiftUp4 x μ) μ = x := by
  funext i; simp only [shiftDn4, shiftUp4]; split_ifs <;> omega

private lemma shiftUp4_shiftDn4 (x : Lat4) (μ : Fin 4) :
    shiftUp4 (shiftDn4 x μ) μ = x := by
  funext i; simp only [shiftDn4, shiftUp4]; split_ifs <;> omega

private lemma shiftUp4_shiftDn4_comm (x : Lat4) (μ ν : Fin 4) (h : ν ≠ μ) :
    shiftUp4 (shiftDn4 x ν) μ = shiftDn4 (shiftUp4 x μ) ν := by
  funext i; unfold shiftDn4 shiftUp4
  by_cases hiμ : i = μ
  · subst hiμ
    have hμν : i ≠ ν := h.symm
    simp [hμν]
  · by_cases hiν : i = ν
    · subst hiν; simp [hiμ]
    · simp [hiμ, hiν]

def lat4Curl (ξ : Lat4 → Fin 4 → ℝ) (x : Lat4) (μ ν : Fin 4) : ℝ :=
  ξ x μ + ξ (shiftUp4 x μ) ν - ξ (shiftUp4 x ν) μ - ξ x ν

def lat4WilsonOp (ξ : Lat4 → Fin 4 → ℝ) (x : Lat4) (μ : Fin 4) : ℝ :=
  ∑ ν ∈ Finset.univ.erase μ,
    (lat4Curl ξ x μ ν - lat4Curl ξ (shiftDn4 x ν) μ ν)

def lat4GaugeDiv (ξ : Lat4 → Fin 4 → ℝ) (y : Lat4) : ℝ :=
  -∑ ν : Fin 4, (ξ y ν - ξ (shiftDn4 y ν) ν)

def lat4DeTurckOp (ξ : Lat4 → Fin 4 → ℝ) (x : Lat4) (μ : Fin 4) : ℝ :=
  lat4GaugeDiv ξ (shiftUp4 x μ) - lat4GaugeDiv ξ x

def lat4ScalarLinkLap (ξ : Lat4 → Fin 4 → ℝ) (x : Lat4) (μ : Fin 4) : ℝ :=
  8 * ξ x μ - ∑ ν : Fin 4, (ξ (shiftUp4 x ν) μ + ξ (shiftDn4 x ν) μ)

theorem hodge_deturck_cancels_all_twelve_perpendicular_links
    (ξ : Lat4 → Fin 4 → ℝ) (x : Lat4) (μ : Fin 4) :
    lat4WilsonOp ξ x μ + lat4DeTurckOp ξ x μ = lat4ScalarLinkLap ξ x μ := by
  unfold lat4WilsonOp lat4DeTurckOp lat4GaugeDiv lat4ScalarLinkLap
  have hdt :
      (-(∑ ν : Fin 4, (ξ (shiftUp4 x μ) ν - ξ (shiftDn4 (shiftUp4 x μ) ν) ν))) -
      (-(∑ ν : Fin 4, (ξ x ν - ξ (shiftDn4 x ν) ν))) =
      ∑ ν : Fin 4,
        ((ξ x ν - ξ (shiftDn4 x ν) ν) - (ξ (shiftUp4 x μ) ν - ξ (shiftDn4 (shiftUp4 x μ) ν) ν)) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rw [hdt]

  have hsplit :
      ∑ ν : Fin 4,
        ((ξ x ν - ξ (shiftDn4 x ν) ν) - (ξ (shiftUp4 x μ) ν - ξ (shiftDn4 (shiftUp4 x μ) ν) ν)) =
      ((ξ x μ - ξ (shiftDn4 x μ) μ) - (ξ (shiftUp4 x μ) μ - ξ (shiftDn4 (shiftUp4 x μ) μ) μ)) +
      ∑ ν ∈ Finset.univ.erase μ,
        ((ξ x ν - ξ (shiftDn4 x ν) ν) - (ξ (shiftUp4 x μ) ν - ξ (shiftDn4 (shiftUp4 x μ) ν) ν)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
  rw [hsplit]
  have hdiag :
      (ξ x μ - ξ (shiftDn4 x μ) μ) - (ξ (shiftUp4 x μ) μ - ξ (shiftDn4 (shiftUp4 x μ) μ) μ) =
      2 * ξ x μ - (ξ (shiftUp4 x μ) μ + ξ (shiftDn4 x μ) μ) := by
    rw [shiftDn4_shiftUp4]
    ring
  rw [hdiag]

  have hperp :
      (∑ ν ∈ Finset.univ.erase μ, (lat4Curl ξ x μ ν - lat4Curl ξ (shiftDn4 x ν) μ ν)) +
      (∑ ν ∈ Finset.univ.erase μ,
        ((ξ x ν - ξ (shiftDn4 x ν) ν) - (ξ (shiftUp4 x μ) ν - ξ (shiftDn4 (shiftUp4 x μ) ν) ν))) =
      ∑ ν ∈ Finset.univ.erase μ, (2 * ξ x μ - (ξ (shiftUp4 x ν) μ + ξ (shiftDn4 x ν) μ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
    unfold lat4Curl
    rw [shiftUp4_shiftDn4 x ν, shiftUp4_shiftDn4_comm x μ ν hne]
    ring
  have hrecomb :
      (2 * ξ x μ - (ξ (shiftUp4 x μ) μ + ξ (shiftDn4 x μ) μ)) +
      ∑ ν ∈ Finset.univ.erase μ, (2 * ξ x μ - (ξ (shiftUp4 x ν) μ + ξ (shiftDn4 x ν) μ)) =
      ∑ ν : Fin 4, (2 * ξ x μ - (ξ (shiftUp4 x ν) μ + ξ (shiftDn4 x ν) μ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
  have h8 :
      ∑ ν : Fin 4, (2 * ξ x μ - (ξ (shiftUp4 x ν) μ + ξ (shiftDn4 x ν) μ)) =
      8 * ξ x μ - ∑ ν : Fin 4, (ξ (shiftUp4 x ν) μ + ξ (shiftDn4 x ν) μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  linarith

end Lattice4DHodgeDeTurck

section CovariantLaplacianL1

def unitDir {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) : V :=
  open Classical in
  if v = 0 then 0 else (‖v‖)⁻¹ • v

private lemma inner_unitDir_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) : ⟪unitDir v, v⟫ = ‖v‖ := by
  classical
  unfold unitDir
  split_ifs with hv
  · simp [hv]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hpos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    field_simp [hpos]

private lemma norm_unitDir_le_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) : ‖unitDir v‖ ≤ 1 := by
  classical
  unfold unitDir
  split_ifs with hv
  · simp
  · rw [norm_smul, norm_inv, norm_norm]
    have hpos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [inv_mul_cancel₀ hpos]

theorem covariant_laplacian_l1_nonexpansive
    {E : Type*} [Fintype E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (adj : E → E → Prop) [DecidableRel adj]
    (hadj_symm : ∀ e e' : E, adj e e' ↔ adj e' e)
    (P : E → E → V → V)
    (hP_iso : ∀ e e' : E, ∀ w : V, ‖P e e' w‖ = ‖w‖)
    (ξ : E → V) :
    0 ≤ ∑ e : E, ⟪unitDir (ξ e), ∑ e' ∈ Finset.univ.filter (adj e), (ξ e - P e e' (ξ e'))⟫ := by

  have hterm : ∀ e e' : E,
      ‖ξ e‖ - ‖ξ e'‖ ≤ ⟪unitDir (ξ e), ξ e - P e e' (ξ e')⟫ := by
    intro e e'
    rw [inner_sub_right, inner_unitDir_self]
    have hcs : ⟪unitDir (ξ e), P e e' (ξ e')⟫ ≤ ‖unitDir (ξ e)‖ * ‖P e e' (ξ e')‖ :=
      real_inner_le_norm _ _
    have hbd : ‖unitDir (ξ e)‖ * ‖P e e' (ξ e')‖ ≤ 1 * ‖ξ e'‖ := by
      rw [hP_iso e e' (ξ e')]
      exact mul_le_mul_of_nonneg_right (norm_unitDir_le_one (ξ e)) (norm_nonneg _)
    linarith
  have hsum_le :
      (∑ e : E, ∑ e' ∈ Finset.univ.filter (adj e), (‖ξ e‖ - ‖ξ e'‖)) ≤
      ∑ e : E, ⟪unitDir (ξ e), ∑ e' ∈ Finset.univ.filter (adj e), (ξ e - P e e' (ξ e'))⟫ := by
    refine Finset.sum_le_sum fun e _ => ?_
    rw [inner_sum]
    exact Finset.sum_le_sum fun e' _ => hterm e e'

  have hzero : (∑ e : E, ∑ e' ∈ Finset.univ.filter (adj e), (‖ξ e‖ - ‖ξ e'‖)) = 0 := by
    have hite : ∀ e : E,
        (∑ e' ∈ Finset.univ.filter (adj e), (‖ξ e‖ - ‖ξ e'‖)) =
        ∑ e' : E, if adj e e' then (‖ξ e‖ - ‖ξ e'‖) else 0 := fun e => by
      rw [Finset.sum_filter]
    simp_rw [hite]
    have hswap :
        (∑ e : E, ∑ e' : E, if adj e e' then (‖ξ e‖ - ‖ξ e'‖) else 0) =
        ∑ e : E, ∑ e' : E, if adj e e' then (‖ξ e'‖ - ‖ξ e‖) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
      by_cases h : adj e e'
      · have h' : adj e' e := (hadj_symm e e').mp h
        simp [h, h']
      · have h' : ¬ adj e' e := mt (hadj_symm e e').mpr h
        simp [h, h']
    have hneg :
        (∑ e : E, ∑ e' : E, if adj e e' then (‖ξ e'‖ - ‖ξ e‖) else 0) =
        -(∑ e : E, ∑ e' : E, if adj e e' then (‖ξ e‖ - ‖ξ e'‖) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> ring
    linarith
  linarith

end CovariantLaplacianL1

section BareVsWeitzenbockContraction

theorem aperture_rate_bounds :
    (∀ β : ℝ, (0 < 2 - 24 * β) ↔ β < 1 / 12) ∧
    (∀ {c₀ C_W δ_p β : ℝ}, 0 < c₀ → 0 < C_W → 0 < β →
      δ_p ≤ (c₀ / (2 * C_W)) ^ 2 / 2 →
      2 + (c₀ / 2) * β ≤ 2 + (c₀ - C_W * Real.sqrt (2 * δ_p)) * β ∧
      2 < 2 + (c₀ - C_W * Real.sqrt (2 * δ_p)) * β) := by
  refine ⟨fun β => by constructor <;> intro h <;> linarith, ?_⟩
  intro c₀ C_W δ_p β hc₀ hCW hβ hsmall
  have hlin := (small_field_conditional_hessian_linear_growth hc₀ hCW (by norm_num : (0 : ℝ) ≤ 2)
    hβ hsmall (le_refl _)).1
  have hpos : 0 < (c₀ / 2) * β := by positivity
  exact ⟨by linarith, by linarith⟩

end BareVsWeitzenbockContraction

section PolynomialUVGapMiracle

end PolynomialUVGapMiracle

section MCRGStepBound

end MCRGStepBound

end YMMassGap.ScaleAnomaly
