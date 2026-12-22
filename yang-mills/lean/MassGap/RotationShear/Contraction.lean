module

public import MassGap.RotationShear.Geometry
public import MassGap.RotationShear.Shear
public import MassGap.Shared.Target
public import MassGap.AxisContinuum
public import MassGap.SelfRotor

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology Finset Real
open YMMassGap.ContinuumTarget
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.RotationShear

theorem dyadic_tree_decay {u : ℝ → ℝ} {ℓ b : ℝ}
    (hℓ : 0 < ℓ) (_hb : 0 ≤ b)
    (hnn : ∀ L > 0, 0 ≤ u L)
    (hbase : u (dyadicScale ℓ 0) ≤ K_rot⁻¹ * b)
    (hstep : ∀ j : ℕ, u (dyadicScale ℓ (j + 1)) ≤ K_rot * (u (dyadicScale ℓ j)) ^ 2) :
    ∀ j : ℕ, u (dyadicScale ℓ j) ≤ K_rot⁻¹ * b ^ (2 ^ j) := by
  intro j
  induction j with
  | zero =>
    simpa using hbase
  | succ j ih =>
    have hK : 0 < K_rot := K_rot_pos
    have hu_nn : 0 ≤ u (dyadicScale ℓ j) := hnn _ (dyadicScale_pos hℓ j)
    have hsq : (u (dyadicScale ℓ j)) ^ 2 ≤ (K_rot⁻¹ * b ^ (2 ^ j)) ^ 2 :=
      pow_le_pow_left₀ hu_nn ih 2
    have hmul : K_rot * (u (dyadicScale ℓ j)) ^ 2 ≤ K_rot * (K_rot⁻¹ * b ^ (2 ^ j)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hK.le
    have hpow : (b ^ (2 ^ j)) ^ 2 = b ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, ← pow_succ]
    have hrew : K_rot * (K_rot⁻¹ * b ^ (2 ^ j)) ^ 2 = K_rot⁻¹ * b ^ (2 ^ (j + 1)) := by
      rw [mul_pow, hpow]
      field_simp [hK.ne']
    exact (hstep j).trans (hmul.trans hrew.le)

theorem inter_scale_padding_bound {u : ℝ → ℝ} {ℓ b : ℝ}
    (hℓ : 0 < ℓ) (hb : 0 ≤ b)
    (hnn : ∀ L > 0, 0 ≤ u L)
    (hbase : u (dyadicScale ℓ 0) ≤ K_rot⁻¹ * b)
    (hstep : ∀ j : ℕ, u (dyadicScale ℓ (j + 1)) ≤ K_rot * (u (dyadicScale ℓ j)) ^ 2)
    (hpad : ∀ {L₁ L₂ : ℝ}, 0 < L₁ → L₁ ≤ L₂ → u L₂ ≤ (L₂ / L₁) ^ 4 * u L₁)
    {j : ℕ} {L : ℝ} (hlo : dyadicScale ℓ j ≤ L) (hhi : L ≤ dyadicScale ℓ (j + 1)) :
    u L ≤ (8 : ℝ) ^ 4 * K_rot⁻¹ * b ^ (2 ^ j) := by
  have hLj_pos : 0 < dyadicScale ℓ j := dyadicScale_pos hℓ j
  have hratio_le : L / dyadicScale ℓ j ≤ 8 := by
    rw [div_le_iff₀ hLj_pos]
    linarith [hhi, dyadicScale_succ ℓ j]
  have hratio_nn : 0 ≤ L / dyadicScale ℓ j := div_nonneg (hLj_pos.le.trans hlo) hLj_pos.le
  have hpow4 : (L / dyadicScale ℓ j) ^ 4 ≤ (8 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hratio_nn hratio_le 4
  have htree := dyadic_tree_decay hℓ hb hnn hbase hstep j
  have hu_nn : 0 ≤ u (dyadicScale ℓ j) := hnn _ hLj_pos
  calc
    u L ≤ (L / dyadicScale ℓ j) ^ 4 * u (dyadicScale ℓ j) := hpad hLj_pos hlo
    _ ≤ (8 : ℝ) ^ 4 * u (dyadicScale ℓ j) := mul_le_mul_of_nonneg_right hpow4 hu_nn
    _ ≤ (8 : ℝ) ^ 4 * (K_rot⁻¹ * b ^ (2 ^ j)) := mul_le_mul_of_nonneg_left htree (by positivity)
    _ = (8 : ℝ) ^ 4 * K_rot⁻¹ * b ^ (2 ^ j) := by ring

theorem tendsto_zero_of_contraction_lt_one {u : ℝ → ℝ} {ℓ L₀ b : ℝ}
    (hℓ : 0 < ℓ) (hL₀ : 0 < L₀) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hnn : ∀ L > 0, 0 ≤ u L)
    (hbase : u (dyadicScale ℓ 0) ≤ K_rot⁻¹ * b)
    (hstep : ∀ j : ℕ, u (dyadicScale ℓ (j + 1)) ≤ K_rot * (u (dyadicScale ℓ j)) ^ 2)
    (hpad : ∀ {L₁ L₂ : ℝ}, 0 < L₁ → L₁ ≤ L₂ → u L₂ ≤ (L₂ / L₁) ^ 4 * u L₁) :
    Tendsto (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k)) atTop (𝓝 0) := by
  have hpow_top : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k₀, hk₀⟩ := (hpow_top.eventually (eventually_ge_atTop (2 * ℓ / L₀))).exists
  have hbase_k₀ : 2 * ℓ ≤ L₀ * (2 : ℝ) ^ k₀ := by
    have hmul := (div_le_iff₀ hL₀).mp hk₀
    linarith
  let C₀ : ℝ := 4 * (L₀ * (2 : ℝ) ^ k₀) / (2 * ℓ)
  have hC₀_pos : 0 < C₀ := by unfold C₀; positivity
  let bound : ℕ → ℝ := fun k => C₀ ^ 4 * K_rot⁻¹ * b ^ (2 ^ ((k - k₀) / 3))
  have hexp_top : Tendsto (fun k : ℕ => 2 ^ ((k - k₀) / 3)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨k₀ + 3 * N, fun k hk => ?_⟩
    exact le_trans (by omega : N ≤ (k - k₀) / 3) Nat.lt_two_pow_self.le
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).comp hexp_top
    simpa [bound] using hp.const_mul (C₀ ^ 4 * K_rot⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun k => hnn _ (by positivity)) ?_ hbound_zero
  filter_upwards [eventually_ge_atTop k₀] with k hk
  let j : ℕ := (k - k₀) / 3
  have hj_le : 3 * j ≤ k - k₀ := Nat.mul_div_le (k - k₀) 3
  have hk_le : k - k₀ ≤ 3 * j + 2 := by omega
  have h8_eq : (8 : ℝ) ^ j = (2 : ℝ) ^ (3 * j) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
  have hLj_le : dyadicScale ℓ j ≤ L₀ * (2 : ℝ) ^ k := by
    unfold dyadicScale
    rw [h8_eq]
    have h2mono : (2 : ℝ) ^ (3 * j) ≤ (2 : ℝ) ^ (k - k₀) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hsplit]
    calc
      2 * ℓ * (2 : ℝ) ^ (3 * j)
          ≤ (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (3 * j) :=
            mul_le_mul_of_nonneg_right hbase_k₀ (by positivity)
      _ ≤ (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (k - k₀) :=
            mul_le_mul_of_nonneg_left h2mono (by positivity)
      _ = L₀ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀)) := by ring
  have hLj_pos : 0 < dyadicScale ℓ j := dyadicScale_pos hℓ j
  have hratio_le : (L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j ≤ C₀ := by
    rw [div_le_iff₀ hLj_pos]
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hrem : (2 : ℝ) ^ (k - k₀) ≤ 4 * (2 : ℝ) ^ (3 * j) := by
      have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
      rw [pow_add] at hle
      linarith [hle, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hC0_mul : C₀ * dyadicScale ℓ j = 4 * (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (3 * j) := by
      unfold C₀ dyadicScale
      rw [h8_eq]
      field_simp [hℓ.ne']
    rw [hC0_mul, hsplit]
    calc
      L₀ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀))
          = (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (k - k₀) := by ring
      _ ≤ (L₀ * (2 : ℝ) ^ k₀) * (4 * (2 : ℝ) ^ (3 * j)) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = 4 * (L₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (3 * j) := by ring
  have hratio_nn : 0 ≤ (L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j := by positivity
  have hpow4 : ((L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j) ^ 4 ≤ C₀ ^ 4 :=
    pow_le_pow_left₀ hratio_nn hratio_le 4
  have htree := dyadic_tree_decay hℓ hb0 hnn hbase hstep j
  have hu_nn : 0 ≤ u (dyadicScale ℓ j) := hnn _ hLj_pos
  calc
    u (L₀ * (2 : ℝ) ^ k)
        ≤ ((L₀ * (2 : ℝ) ^ k) / dyadicScale ℓ j) ^ 4 * u (dyadicScale ℓ j) := hpad hLj_pos hLj_le
    _ ≤ C₀ ^ 4 * u (dyadicScale ℓ j) := mul_le_mul_of_nonneg_right hpow4 hu_nn
    _ ≤ C₀ ^ 4 * (K_rot⁻¹ * b ^ (2 ^ j)) := mul_le_mul_of_nonneg_left htree (by positivity)
    _ = bound k := by dsimp [bound, j]; ring

theorem smallMean_of_tendsto_zero {d : ℕ → ℝ}
    (_hd : ∀ j, 0 ≤ d j) (h0 : Tendsto d atTop (𝓝 0)) :
    Axis.SmallMean d := by
  have heps : (0 : ℝ) < 1 / (2 * (10 : ℝ) ^ 25) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds heps))
  let S : ℝ := ∑ j ∈ Finset.range N, d j
  obtain ⟨M, hM⟩ := exists_nat_gt (S * (2 * (10 : ℝ) ^ 25))
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  have hNn : N ≤ n := (le_max_left N M).trans hn
  have hMn : M ≤ n := (le_max_right N M).trans hn
  have hsplit : ∑ j ∈ Finset.range n, d j =
      (∑ j ∈ Finset.range N, d j) + ∑ j ∈ Finset.Ico N n, d j := by
    rw [Finset.sum_range_add_sum_Ico d hNn]
  rw [hsplit]
  have htail : ∑ j ∈ Finset.Ico N n, d j ≤ (n : ℝ) / (2 * (10 : ℝ) ^ 25) := by
    have h1 : ∑ j ∈ Finset.Ico N n, d j ≤ ∑ _j ∈ Finset.Ico N n, (1 / (2 * (10 : ℝ) ^ 25)) :=
      Finset.sum_le_sum fun j hj => (hN j (Finset.mem_Ico.mp hj).1).le
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNn] at h1
    have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [h1, heps]
  have hhead : S ≤ (n : ℝ) / (2 * (10 : ℝ) ^ 25) := by
    have hM_le : (M : ℝ) ≤ n := by exact_mod_cast hMn
    have hlt : S * (2 * (10 : ℝ) ^ 25) ≤ (n : ℝ) := hM.le.trans hM_le
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 25)).mpr hlt
  change S + ∑ j ∈ Finset.Ico N n, d j ≤ (n : ℝ) / 10 ^ 25
  linarith

theorem seen_of_opNorm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {d : ℝ} (hA : ‖A‖ ≤ d) :
    ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y, A x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d := by
  intro x y hx hy
  refine ⟨fun _ => ⟪y, A x⟫, ⟨⟨fun _ => ⟪y, A x⟫, fun n => (n : ℝ), 0, 0,
    tendsto_const_nhds, tendsto_natCast_atTop_atTop, Eventually.of_forall fun n => by
      simp⟩⟩, Eventually.frequently (Eventually.of_forall fun _ => ?_)⟩
  calc
    |⟪y, A x⟫| ≤ ‖y‖ * ‖A x‖ := abs_real_inner_le_norm y (A x)
    _ ≤ ‖y‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg y)
    _ = ‖A‖ := by rw [hx, hy]; ring
    _ ≤ d := hA

theorem contraction_lt_one_of_single_scale {A O D : ℝ}
    (h1 : 16 * K_rot * A < 1) : contractionConst A O D < 1 := by
  unfold contractionConst
  have hK : 0 < K_rot := K_rot_pos
  have hle : 16 * K_rot * min A (Real.sqrt (lam_rot * O * (3 * O + D))) ≤ 16 * K_rot * A :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  exact hle.trans_lt h1

theorem contraction_lt_one_of_rotation_pair {A O D : ℝ}
    (hO : 0 ≤ O) (hD : 0 ≤ D)
    (hpair : O * (3 * O + D) < 1 / (lam_rot * (16 * K_rot) ^ 2)) :
    contractionConst A O D < 1 := by
  unfold contractionConst
  have hK : 0 < K_rot := K_rot_pos
  have hlam : 0 < lam_rot := lam_rot_pos
  have hle : 16 * K_rot * min A (Real.sqrt (lam_rot * O * (3 * O + D))) ≤
      16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hsq_lt : (16 * K_rot) ^ 2 * (lam_rot * O * (3 * O + D)) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hpair (show 0 < lam_rot * (16 * K_rot) ^ 2 by positivity)
    have hrhs : lam_rot * (16 * K_rot) ^ 2 * (1 / (lam_rot * (16 * K_rot) ^ 2)) = 1 := by
      field_simp [hlam.ne', hK.ne']
    rw [hrhs] at hmul
    linarith [hmul, show (16 * K_rot) ^ 2 * (lam_rot * O * (3 * O + D)) =
      lam_rot * (16 * K_rot) ^ 2 * (O * (3 * O + D)) by ring]
  have hrad_lt : 16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D)) < 1 := by
    have hnn : 0 ≤ 16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D)) := by positivity
    have hsq : (16 * K_rot * Real.sqrt (lam_rot * O * (3 * O + D))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ lam_rot * O * (3 * O + D))]
      simpa using hsq_lt
    nlinarith
  exact hle.trans_lt hrad_lt

theorem gapped_theory_padded_shear_smallMean
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (hmass : Q.Massive) (S₀ : Q.H →L[ℂ] Q.H)
    (hvac_r : S₀ Q.sector.Ω = 0) (hvac_l : ∀ x : Q.H, inner ℂ Q.sector.Ω (S₀ x) = 0)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    Tendsto (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) ∧
    Axis.SmallMean (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  obtain ⟨m, hdec⟩ := Q.massive_iff_decay.mp hmass
  have hL : Tendsto (fun L : ℝ => ‖paddedOpComplex Q.sector.T S₀ L‖) atTop (𝓝 0) :=
    gapped_paddedOp_tendsto_zero Q.sector hdec S₀ hvac_r hvac_l
  have hscale : Tendsto (fun j : ℕ => L₀ * (2 : ℝ) ^ j) atTop atTop :=
    Tendsto.const_mul_atTop hL₀ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have htend : Tendsto (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) :=
    hL.comp hscale
  exact ⟨htend, smallMean_of_tendsto_zero (fun _ => norm_nonneg _) htend⟩

end YMMassGap.RotationShear
