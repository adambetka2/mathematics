module

public import MassGap.Compensation

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace
open Set Real YMMassGap.Compensation

namespace YMMassGap.ScaleAnomaly

section VariationalSusceptibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E B : H →L[ℝ] H}

def IsGroundBranch (S₀ : Branch (family E B)) : Prop :=
  ∀ (lam : ℝ) (x : H), ‖x‖ = 1 → S₀.level lam ≤ ⟪x, family E B lam x⟫

theorem variational_giveback_upper {S₀ S₁ : Branch (family E B)}
    (hground : IsGroundBranch S₀) (lam : ℝ) {d : ℝ} (hd : 0 < d) :
    mean B (S₀.vec lam) - mean B (S₁.vec lam) ≤
      gap S₀ S₁ lam / d + (mean B (S₀.vec lam) - mean B (S₀.vec (lam + d))) := by
  have hup_raw : S₀.level (lam + d) ≤ ⟪S₁.vec lam, family E B (lam + d) (S₁.vec lam)⟫ :=
    hground (lam + d) (S₁.vec lam) (S₁.unit lam)
  have hup_eval : ⟪S₁.vec lam, family E B (lam + d) (S₁.vec lam)⟫ =
      S₁.level lam + d * mean B (S₁.vec lam) := by
    have happ : family E B (lam + d) (S₁.vec lam) =
        family E B lam (S₁.vec lam) + d • B (S₁.vec lam) := by
      have heq : family E B (lam + d) = family E B lam + d • B := by
        unfold family; rw [add_smul]; abel
      rw [heq]; rfl
    rw [happ, inner_add_right, real_inner_smul_right, ← S₁.level_eq lam]
    rfl
  rw [hup_eval] at hup_raw
  have hlo_raw : S₀.level lam ≤ ⟪S₀.vec (lam + d), family E B lam (S₀.vec (lam + d))⟫ :=
    hground lam (S₀.vec (lam + d)) (S₀.unit (lam + d))
  have hlo_eval : ⟪S₀.vec (lam + d), family E B lam (S₀.vec (lam + d))⟫ =
      S₀.level (lam + d) - d * mean B (S₀.vec (lam + d)) := by
    have happ : family E B lam (S₀.vec (lam + d)) =
        family E B (lam + d) (S₀.vec (lam + d)) - d • B (S₀.vec (lam + d)) := by
      have heq : family E B lam = family E B (lam + d) - d • B := by
        unfold family; rw [add_smul]; abel
      rw [heq]; rfl
    rw [happ, inner_sub_right, real_inner_smul_right, ← S₀.level_eq (lam + d)]
    rfl
  rw [hlo_eval] at hlo_raw
  have hcomb : d * (mean B (S₀.vec (lam + d)) - mean B (S₁.vec lam)) ≤ gap S₀ S₁ lam := by
    unfold gap
    linarith
  have hdiv : mean B (S₀.vec (lam + d)) - mean B (S₁.vec lam) ≤ gap S₀ S₁ lam / d := by
    rwa [le_div_iff₀ hd, mul_comm]
  linarith

theorem variational_giveback_lower {S₀ S₁ : Branch (family E B)}
    (hground : IsGroundBranch S₀) (lam : ℝ) {d : ℝ} (hd : 0 < d) :
    mean B (S₁.vec lam) - mean B (S₀.vec lam) ≤
      gap S₀ S₁ lam / d + (mean B (S₀.vec (lam - d)) - mean B (S₀.vec lam)) := by
  have hup_raw : S₀.level (lam - d) ≤ ⟪S₁.vec lam, family E B (lam - d) (S₁.vec lam)⟫ :=
    hground (lam - d) (S₁.vec lam) (S₁.unit lam)
  have hup_eval : ⟪S₁.vec lam, family E B (lam - d) (S₁.vec lam)⟫ =
      S₁.level lam - d * mean B (S₁.vec lam) := by
    have happ : family E B (lam - d) (S₁.vec lam) =
        family E B lam (S₁.vec lam) - d • B (S₁.vec lam) := by
      have heq : family E B (lam - d) = family E B lam - d • B := by
        unfold family; rw [sub_smul]; abel
      rw [heq]; rfl
    rw [happ, inner_sub_right, real_inner_smul_right, ← S₁.level_eq lam]
    rfl
  rw [hup_eval] at hup_raw
  have hlo_raw : S₀.level lam ≤ ⟪S₀.vec (lam - d), family E B lam (S₀.vec (lam - d))⟫ :=
    hground lam (S₀.vec (lam - d)) (S₀.unit (lam - d))
  have hlo_eval : ⟪S₀.vec (lam - d), family E B lam (S₀.vec (lam - d))⟫ =
      S₀.level (lam - d) + d * mean B (S₀.vec (lam - d)) := by
    have happ : family E B lam (S₀.vec (lam - d)) =
        family E B (lam - d) (S₀.vec (lam - d)) + d • B (S₀.vec (lam - d)) := by
      have heq : family E B lam = family E B (lam - d) + d • B := by
        unfold family; rw [sub_smul]; abel
      rw [heq]; rfl
    rw [happ, inner_add_right, real_inner_smul_right, ← S₀.level_eq (lam - d)]
    rfl
  rw [hlo_eval] at hlo_raw
  have hcomb : d * (mean B (S₁.vec lam) - mean B (S₀.vec (lam - d))) ≤ gap S₀ S₁ lam := by
    unfold gap
    linarith
  have hdiv : mean B (S₁.vec lam) - mean B (S₀.vec (lam - d)) ≤ gap S₀ S₁ lam / d := by
    rwa [le_div_iff₀ hd, mul_comm]
  linarith

theorem variational_slope_sqrt_susceptibility {S₀ S₁ : Branch (family E B)}
    (hground : IsGroundBranch S₀) {lam χ_max : ℝ} {v₀ v₁ : H}
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ lam) (h₁ : HasDerivAt S₁.vec v₁ lam)
    (hgap : 0 < gap S₀ S₁ lam) (hχ : 0 < χ_max)
    (hdrop_pos :
      mean B (S₀.vec lam) - mean B (S₀.vec (lam + Real.sqrt (gap S₀ S₁ lam / χ_max))) ≤
        χ_max * Real.sqrt (gap S₀ S₁ lam / χ_max))
    (hdrop_neg :
      mean B (S₀.vec (lam - Real.sqrt (gap S₀ S₁ lam / χ_max))) - mean B (S₀.vec lam) ≤
        χ_max * Real.sqrt (gap S₀ S₁ lam / χ_max)) :
    |deriv (gap S₀ S₁) lam| ≤ 2 * Real.sqrt (gap S₀ S₁ lam * χ_max) := by
  set f := gap S₀ S₁ lam
  set d := Real.sqrt (f / χ_max)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hgap hχ)
  have hd_sq : d ^ 2 = f / χ_max := Real.sq_sqrt (div_nonneg hgap.le hχ.le)
  have halg : f / d + χ_max * d = 2 * Real.sqrt (f * χ_max) := by
    have hprod : χ_max * d = Real.sqrt (f * χ_max) := by
      have hsq : (χ_max * d) ^ 2 = f * χ_max := by
        calc (χ_max * d) ^ 2 = χ_max ^ 2 * d ^ 2 := by ring
          _ = χ_max ^ 2 * (f / χ_max) := by rw [hd_sq]
          _ = f * χ_max := by field_simp [hχ.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hquot : f / d = χ_max * d := by
      rw [div_eq_iff hd.ne']
      calc f = (f / χ_max) * χ_max := by field_simp [hχ.ne']
        _ = d ^ 2 * χ_max := by rw [hd_sq]
        _ = χ_max * d * d := by ring
    rw [hquot]
    linarith [hprod]
  have hderiv : deriv (gap S₀ S₁) lam = mean B (S₁.vec lam) - mean B (S₀.vec lam) :=
    (gap_deriv S₀ S₁ symE symB h₀ h₁).deriv
  rw [hderiv, abs_le]
  have hu := variational_giveback_upper (S₁ := S₁) hground lam hd
  have hl := variational_giveback_lower (S₁ := S₁) hground lam hd
  constructor
  · linarith
  · linarith

theorem surviving_fraction_of_susceptibility {f f' e lam χ_max : ℝ}
    (hf : 0 < f) (he_pos : 0 < e) (hlam : 0 ≤ lam)
    (he : e = f - lam * f')
    (hslope : -f' ≤ 2 * Real.sqrt (f * χ_max)) :
    1 / (1 + 2 * lam * Real.sqrt (χ_max / f)) ≤ f / e := by
  have hsqrt_rel : Real.sqrt (f * χ_max) = f * Real.sqrt (χ_max / f) := by
    by_cases hχ0 : 0 ≤ χ_max
    · have hsq : (f * Real.sqrt (χ_max / f)) ^ 2 = f * χ_max := by
        calc (f * Real.sqrt (χ_max / f)) ^ 2 = f ^ 2 * (Real.sqrt (χ_max / f)) ^ 2 := by ring
          _ = f ^ 2 * (χ_max / f) := by rw [Real.sq_sqrt (div_nonneg hχ0 hf.le)]
          _ = f * χ_max := by field_simp [hf.ne']
      have hnn : 0 ≤ f * Real.sqrt (χ_max / f) := mul_nonneg hf.le (Real.sqrt_nonneg _)
      rw [← hsq, Real.sqrt_sq hnn]
    · push Not at hχ0
      have h1 : f * χ_max ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf.le hχ0.le
      have h2 : χ_max / f ≤ 0 := div_nonpos_of_nonpos_of_nonneg hχ0.le hf.le
      rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, mul_zero]
  have he_le : e ≤ f * (1 + 2 * lam * Real.sqrt (χ_max / f)) := by
    rw [he]
    have hmul : lam * (-f') ≤ lam * (2 * Real.sqrt (f * χ_max)) :=
      mul_le_mul_of_nonneg_left hslope hlam
    rw [hsqrt_rel] at hmul
    linarith
  have hden_pos : 0 < 1 + 2 * lam * Real.sqrt (χ_max / f) := by
    have : 0 ≤ 2 * lam * Real.sqrt (χ_max / f) :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  rw [div_le_div_iff₀ hden_pos he_pos]
  linarith

end VariationalSusceptibility

section StrainIdentity

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

structure StrainFlow (G : H →L[ℝ] K) where
  D : H →L[ℝ] H
  D_grad : K →L[ℝ] K
  strain : K →L[ℝ] K
  leibniz : ∀ x : H, G (D x) - D_grad (G x) = strain (G x)

theorem strain_hessian_cancellation {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    (F : StrainFlow G) {h : H} {f : ℝ} (heig : L h = f • h) :
    2 * ⟪G h, F.D_grad (G h)⟫ - 2 * f * ⟪h, F.D h⟫ = -(2 * ⟪G h, F.strain (G h)⟫) := by
  have hleib : F.D_grad (G h) = G (F.D h) - F.strain (G h) := by
    have h1 := F.leibniz h
    calc F.D_grad (G h) = G (F.D h) - (G (F.D h) - F.D_grad (G h)) := by abel
      _ = G (F.D h) - F.strain (G h) := by rw [h1]
  have hGD : ⟪G h, G (F.D h)⟫ = f * ⟪h, F.D h⟫ := by
    have hsym : ⟪G h, G (F.D h)⟫ = ⟪L h, F.D h⟫ :=
      calc ⟪G h, G (F.D h)⟫ = ⟪G (F.D h), G h⟫ := real_inner_comm _ _
        _ = ⟪F.D h, L h⟫ := (hDir (F.D h) h).symm
        _ = ⟪L h, F.D h⟫ := real_inner_comm _ _
    rw [hsym, heig, real_inner_smul_left]
  rw [hleib, inner_sub_right, hGD]
  ring

theorem strain_div_free_zero {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    (W : StrainFlow G)
    (hD_skew : ∀ x : H, ⟪x, W.D x⟫ = 0)
    (hDgrad_skew : ∀ y : K, ⟪y, W.D_grad y⟫ = 0)
    {h : H} {f : ℝ} (heig : L h = f • h) :
    ⟪G h, W.strain (G h)⟫ = 0 := by
  have hc := strain_hessian_cancellation hDir W heig
  rw [hD_skew h, hDgrad_skew (G h)] at hc
  linarith

theorem dirichlet_grad_norm_sq {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {h : H} {f : ℝ} (hunit : ‖h‖ = 1) (heig : L h = f • h) :
    ‖G h‖ ^ 2 = f := by
  rw [← real_inner_self_eq_norm_sq, ← hDir h h, heig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hunit]
  ring

theorem intensive_strain_gap_survival
    {G : ℝ → H →L[ℝ] K} {L : ℝ → H →L[ℝ] H}
    {h : ℝ → H} {f Γ c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hDir : ∀ t ∈ Icc a b, ∀ x y : H, ⟪x, L t y⟫ = ⟪G t x, G t y⟫)
    (F : ∀ t, StrainFlow (G t))
    (hunit : ∀ t ∈ Icc a b, ‖h t‖ = 1)
    (heig : ∀ t ∈ Icc a b, L t (h t) = f t • h t)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (-(2 * ⟪G t (h t), (F t).strain (G t (h t))⟫)) t)
    (dΓ : ∀ t ∈ Icc a b, HasDerivAt Γ (c t) t)
    (hstretch : ∀ t ∈ Icc a b, ⟪G t (h t), (F t).strain (G t (h t))⟫ ≤ c t * ‖G t (h t)‖ ^ 2) :
    f a * Real.exp (-(2 * (Γ b - Γ a))) ≤ f b := by
  have d2Γ : ∀ t ∈ Icc a b, HasDerivAt (fun u => 2 * Γ u) (2 * c t) t :=
    fun t ht => (dΓ t ht).const_mul 2
  have hrate : ∀ t ∈ Icc a b, -(2 * c t * f t) ≤ -(2 * ⟪G t (h t), (F t).strain (G t (h t))⟫) := by
    intro t ht
    have hnorm := dirichlet_grad_norm_sq (hDir t ht) (hunit t ht) (heig t ht)
    have hs := hstretch t ht
    rw [hnorm] at hs
    linarith
  have hflow := lower_flow hab df d2Γ hrate
  have hexp : -(2 * Γ b - 2 * Γ a) = -(2 * (Γ b - Γ a)) := by ring
  rwa [hexp] at hflow

end StrainIdentity

section HeatBalance

theorem heat_gap_rate_identity {m B k κ V : ℝ} (hκ : κ ≠ 0)
    (hbal : m ^ 2 = B + k * κ * m + V) :
    V = -(κ ^ 2 / 2) * (2 * k * (m / κ) - 2 * (m / κ) ^ 2 + 2 / κ ^ 2 * B) := by
  have hV : V = m ^ 2 - B - k * κ * m := by linarith
  rw [hV]
  field_simp [hκ]
  ring

theorem connected_vacuum_strain_negative {m B k κ V_mean V_conn : ℝ}
    (hbal : m ^ 2 = B + k * κ * m + (V_mean + V_conn))
    (hB : 0 ≤ B) (hVmean : 0 ≤ V_mean) (hm_pos : 0 < m) (hm_lt : m < k * κ) :
    V_conn ≤ m ^ 2 - k * κ * m ∧ m ^ 2 - k * κ * m < 0 := by
  constructor
  · linarith
  · have hsub : m - k * κ < 0 := by linarith
    have hmul : m * (m - k * κ) < 0 := mul_neg_of_pos_of_neg hm_pos hsub
    linarith

end HeatBalance

end YMMassGap.ScaleAnomaly
