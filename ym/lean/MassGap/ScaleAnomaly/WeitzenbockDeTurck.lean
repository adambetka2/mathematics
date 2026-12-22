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

theorem bare_wilson_vs_weitzenbock_deturck_contraction :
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

theorem multiscale_linear_inv_gap_recursion
    {C γ_fluct : ℕ → ℝ} {B D C_UV : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (K : ℕ)
    (hstep : ∀ j < K, C j ≤ 1 / γ_fluct j + 4 * C (j + 1))
    (hlin : ∀ j < K, 1 / γ_fluct j ≤ B + ((K - 1 - j : ℕ) : ℝ) * D)
    (hanchor : C K ≤ C_UV) :
    C 0 ≤ (4 : ℝ) ^ K * (C_UV + B / 3 + D / 9) := by

  have h_ind : ∀ m ≤ K,
      C (K - m) ≤ (4 : ℝ) ^ m * C_UV +
        B * ((4 : ℝ) ^ m - 1) / 3 +
        D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9 := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, one_mul, sub_self, mul_zero, zero_div, add_zero,
        Nat.cast_zero]
      exact hanchor
    | succ m ih =>
      have hm_lt : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      have hidx : K - 1 - (K - (m + 1)) = m := by omega
      have hprev := ih (by omega)
      have hs := hstep (K - (m + 1)) hm_lt
      rw [hsucc] at hs
      have hfl := hlin (K - (m + 1)) hm_lt
      rw [hidx] at hfl
      calc C (K - (m + 1))
          ≤ 1 / γ_fluct (K - (m + 1)) + 4 * C (K - m) := hs
        _ ≤ (B + (m : ℝ) * D) +
            4 * ((4 : ℝ) ^ m * C_UV +
              B * ((4 : ℝ) ^ m - 1) / 3 +
              D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9) := by
            linarith
        _ = (4 : ℝ) ^ (m + 1) * C_UV +
            B * ((4 : ℝ) ^ (m + 1) - 1) / 3 +
            D * ((4 : ℝ) ^ (m + 1) - 1 - 3 * ((m + 1 : ℕ) : ℝ)) / 9 := by
            rw [pow_succ']
            push_cast
            ring
  have h0 := h_ind K (le_refl K)
  rw [Nat.sub_self] at h0
  have hB_le : B * ((4 : ℝ) ^ K - 1) / 3 ≤ (4 : ℝ) ^ K * (B / 3) := by
    have : B * ((4 : ℝ) ^ K - 1) ≤ B * (4 : ℝ) ^ K := by nlinarith
    linarith
  have hD_le : D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9 ≤ (4 : ℝ) ^ K * (D / 9) := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have : D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) ≤ D * (4 : ℝ) ^ K := by nlinarith
    linarith
  calc C 0
      ≤ (4 : ℝ) ^ K * C_UV + B * ((4 : ℝ) ^ K - 1) / 3 +
          D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9 := h0
    _ ≤ (4 : ℝ) ^ K * C_UV + (4 : ℝ) ^ K * (B / 3) + (4 : ℝ) ^ K * (D / 9) := by linarith
    _ = (4 : ℝ) ^ K * (C_UV + B / 3 + D / 9) := by ring

theorem multiscale_linear_inv_gap_to_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_UV A_0 A_1 C_UV a₀ : ℝ}
    (hκ : 0 < κ) (hβUV : 0 ≤ β_UV) (hA0 : 0 ≤ A_0) (hA1 : 0 ≤ A_1)
    (hCUV : 0 < C_UV) (ha₀ : 0 < a₀)
    (K : ℕ → ℕ) (C γ_fluct : ℕ → ℕ → ℝ)
    (hK_le : ∀ k, (K k : ℝ) ≤ (β k - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k, C k j ≤ 1 / γ_fluct k j + 4 * C k (j + 1))
    (hlin : ∀ k, ∀ j < K k,
      1 / γ_fluct k j ≤
        (A_0 + A_1 * β_UV) + ((K k - 1 - j : ℕ) : ℝ) * (A_1 * (2 * κ * afBetaSlope g * Real.log 2)))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g))))
    (hMass : ∀ k, Real.sqrt (1 / C k 0) ≤ m k) :
    let Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
    let c₀ : ℝ := 1 / (4 * (C_UV + (A_0 + A_1 * β_UV) / 3 + (A_1 * Δβ) / 9))
    0 < Real.sqrt c₀ / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt c₀ / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  dsimp only
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope
    have hca : (0 : ℝ) < g.ca := g.positive
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  have hΔβ_pos : 0 < Δβ := by positivity
  set B_eff : ℝ := A_0 + A_1 * β_UV
  set D_eff : ℝ := A_1 * Δβ
  have hBeff : 0 ≤ B_eff := by positivity
  have hDeff : 0 ≤ D_eff := by positivity
  set M_eff : ℝ := C_UV + B_eff / 3 + D_eff / 9
  have hMeff_pos : 0 < M_eff := by positivity
  set c₀ : ℝ := 1 / (4 * M_eff)
  have hc₀_pos : 0 < c₀ := by positivity
  have hΔ_pos : 0 < Real.sqrt c₀ / a₀ := div_pos (Real.sqrt_pos.mpr hc₀_pos) ha₀

  have hBound : ∀ k, (Real.sqrt c₀ / a₀) * a k ≤ m k := by
    intro k
    have hrec : C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff :=
      multiscale_linear_inv_gap_recursion hBeff hDeff (K k) (hstep k) (hlin k) (hanchor k)

    have h4K : (4 : ℝ) ^ (K k) ≤ 4 * Real.exp ((β k - β_UV) / (κ * afBetaSlope g)) := by
      have h4eq : (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have hexp_le : ((K k) : ℝ) * (2 * Real.log 2) ≤
          2 * Real.log 2 + (β k - β_UV) / (κ * afBetaSlope g) := by
        have hmul := mul_le_mul_of_nonneg_right (hK_le k) (by positivity : 0 ≤ 2 * Real.log 2)
        have hsimp : ((β k - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1) * (2 * Real.log 2) =
            2 * Real.log 2 + (β k - β_UV) / (κ * afBetaSlope g) := by
          field_simp [hκ.ne', hb₀.ne', hlog2.ne']
          ring
        linarith
      have h4e : Real.exp (2 * Real.log 2) = 4 := by
        rw [show 2 * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by norm_num)]
        norm_num
      calc (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := h4eq
        _ ≤ Real.exp (2 * Real.log 2 + (β k - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (2 * Real.log 2) * Real.exp ((β k - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_add _ _
        _ = 4 * Real.exp ((β k - β_UV) / (κ * afBetaSlope g)) := by rw [h4e]
    have hC0_le : C k 0 ≤ 4 * M_eff * Real.exp ((β k - β_UV) / (κ * afBetaSlope g)) := by
      calc C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := hrec
        _ ≤ (4 * Real.exp ((β k - β_UV) / (κ * afBetaSlope g))) * M_eff :=
            mul_le_mul_of_nonneg_right h4K hMeff_pos.le
        _ = 4 * M_eff * Real.exp ((β k - β_UV) / (κ * afBetaSlope g)) := by ring
    have hinv_le : c₀ * Real.exp (-((β k - β_UV) / (κ * afBetaSlope g))) ≤ 1 / C k 0 := by
      have h1 := one_div_le_one_div_of_le (hC0_pos k) hC0_le
      have hlhs : c₀ * Real.exp (-((β k - β_UV) / (κ * afBetaSlope g))) =
          1 / (4 * M_eff * Real.exp ((β k - β_UV) / (κ * afBetaSlope g))) := by
        change 1 / (4 * M_eff) * Real.exp (-((β k - β_UV) / (κ * afBetaSlope g))) = _
        rw [Real.exp_neg]
        field_simp [hMeff_pos.ne', (Real.exp_pos _).ne']
      rwa [hlhs]
    have hsqrt_le : Real.sqrt c₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g))) ≤
        Real.sqrt (1 / C k 0) := by
      have hexp_sq : Real.exp (-((β k - β_UV) / (κ * afBetaSlope g))) =
          (Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g)))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : Real.sqrt (c₀ * Real.exp (-((β k - β_UV) / (κ * afBetaSlope g)))) =
          Real.sqrt c₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g))) := by
        rw [Real.sqrt_mul hc₀_pos.le, hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hsq]
      exact Real.sqrt_le_sqrt hinv_le
    have ha_mul : (Real.sqrt c₀ / a₀) * a k ≤
        Real.sqrt c₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g))) := by
      have h1 := mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      have h2 : (Real.sqrt c₀ / a₀) * (a₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g)))) =
          Real.sqrt c₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g))) := by
        field_simp [ha₀.ne']
      linarith
    exact (ha_mul.trans hsqrt_le).trans (hMass k)
  have hCont := Survival.of_frequent hScale hTransfer hΔ_pos (Frequently.of_forall hBound)
  refine ⟨hΔ_pos, hCont, fun S₀ hvac horth => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hCont S₀ hvac horth
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

end PolynomialUVGapMiracle

section MCRGStepBound

theorem mcrg_matched_middle_window_step_bound
    {β_seq : ℕ → ℝ} {β_low β_UV Δβ_min : ℝ} (hΔ : 0 < Δβ_min)
    (hstart : β_seq 0 ≤ β_UV)
    (hstep : ∀ j : ℕ, β_seq (j + 1) ≤ β_seq j - Δβ_min)
    (K_mid : ℕ) (hK : (β_UV - β_low) / Δβ_min ≤ (K_mid : ℝ)) :
    β_seq K_mid ≤ β_low := by
  have hind : ∀ n : ℕ, β_seq n ≤ β_UV - (n : ℝ) * Δβ_min := by
    intro n
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      have hs := hstep n
      push_cast
      linarith
  have hK' := hind K_mid
  have hmul : β_UV - β_low ≤ (K_mid : ℝ) * Δβ_min := by
    have := mul_le_mul_of_nonneg_right hK hΔ.le
    rwa [div_mul_cancel₀ _ hΔ.ne'] at this
  linarith

end MCRGStepBound

end YMMassGap.ScaleAnomaly
