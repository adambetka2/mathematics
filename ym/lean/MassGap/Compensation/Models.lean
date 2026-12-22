module

public import MassGap.Compensation.Strain
public import MassGap.Compensation.Controls
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset

namespace YMMassGap.Compensation

theorem strain_integral_diverges_at_critical_point {f Γ c S : ℝ → ℝ} {lam₀ lam_c : ℝ}
    (hlt : lam₀ < lam_c) (hpos : 0 < f lam₀)
    (hclose : Tendsto f (𝓝[<] lam_c) (𝓝 0))
    (df : ∀ t ∈ Ico lam₀ lam_c, HasDerivAt f (-2 * S t) t)
    (dΓ : ∀ t ∈ Ico lam₀ lam_c, HasDerivAt Γ (c t) t)
    (hstretch : ∀ t ∈ Ico lam₀ lam_c, S t ≤ c t * f t) :
    Tendsto Γ (𝓝[<] lam_c) atTop := by
  rw [tendsto_atTop]
  intro M
  have hε : 0 < f lam₀ * Real.exp (-2 * (M - Γ lam₀)) :=
    mul_pos hpos (Real.exp_pos _)
  have hev_f : ∀ᶠ lam in 𝓝[<] lam_c, f lam < f lam₀ * Real.exp (-2 * (M - Γ lam₀)) :=
    hclose.eventually (gt_mem_nhds hε)
  have hev_mem : ∀ᶠ lam in 𝓝[<] lam_c, lam ∈ Ico lam₀ lam_c := Ico_mem_nhdsLT hlt
  filter_upwards [hev_mem, hev_f] with lam hmem hf_lt
  have hsub : Icc lam₀ lam ⊆ Ico lam₀ lam_c := fun t ht => ⟨ht.1, ht.2.trans_lt hmem.2⟩
  have hlow := LieFrame.strain_gap_lower_bound hmem.1
    (fun t ht => df t (hsub ht))
    (fun t ht => dΓ t (hsub ht))
    (fun t ht => hstretch t (hsub ht))
  have hexp_lt : Real.exp (-2 * (Γ lam - Γ lam₀)) < Real.exp (-2 * (M - Γ lam₀)) :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hlow hf_lt) hpos.le
  have harg_lt : -2 * (Γ lam - Γ lam₀) < -2 * (M - Γ lam₀) :=
    Real.exp_lt_exp.mp hexp_lt
  linarith

theorem no_bounded_strain_at_critical_point {f Γ c S : ℝ → ℝ} {lam₀ lam_c : ℝ}
    (hlt : lam₀ < lam_c) (hpos : 0 < f lam₀)
    (hclose : Tendsto f (𝓝[<] lam_c) (𝓝 0))
    (df : ∀ t ∈ Ico lam₀ lam_c, HasDerivAt f (-2 * S t) t)
    (dΓ : ∀ t ∈ Ico lam₀ lam_c, HasDerivAt Γ (c t) t)
    (hstretch : ∀ t ∈ Ico lam₀ lam_c, S t ≤ c t * f t) :
    ¬ ∃ C : ℝ, ∀ t ∈ Ico lam₀ lam_c, c t ≤ C := by
  rintro ⟨C, hC⟩
  have hdiv := strain_integral_diverges_at_critical_point hlt hpos hclose df dΓ hstretch
  let B : ℝ := Γ lam₀ + max C 0 * (lam_c - lam₀) + 1
  have hev_big : ∀ᶠ lam in 𝓝[<] lam_c, B ≤ Γ lam :=
    hdiv.eventually (eventually_ge_atTop B)
  have hev_mem : ∀ᶠ lam in 𝓝[<] lam_c, lam ∈ Ico lam₀ lam_c := Ico_mem_nhdsLT hlt
  obtain ⟨lam, hmem, hbig⟩ := (hev_mem.and hev_big).exists
  have hsub : Icc lam₀ lam ⊆ Ico lam₀ lam_c := fun t ht => ⟨ht.1, ht.2.trans_lt hmem.2⟩
  have hg_deriv : ∀ t ∈ Icc lam₀ lam, HasDerivAt (fun u => Γ u - C * u) (c t - C) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ => C * u) C t := by
      simpa using (hasDerivAt_id' t).const_mul C
    exact (dΓ t (hsub ht)).sub hlin
  have hanti : AntitoneOn (fun u => Γ u - C * u) (Icc lam₀ lam) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc lam₀ lam)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_deriv t (interior_subset ht)).deriv]
      linarith [hC t (hsub (interior_subset ht))]
  have hle : Γ lam - C * lam ≤ Γ lam₀ - C * lam₀ :=
    hanti (left_mem_Icc.mpr hmem.1) (right_mem_Icc.mpr hmem.1) hmem.1
  have hC_le : C * (lam - lam₀) ≤ max C 0 * (lam_c - lam₀) := by
    calc C * (lam - lam₀)
        ≤ max C 0 * (lam - lam₀) := mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith [hmem.1])
      _ ≤ max C 0 * (lam_c - lam₀) := mul_le_mul_of_nonneg_left (by linarith [hmem.2]) (le_max_right C 0)
  dsimp only [B] at hbig
  linarith

theorem gaussian_continuity_exact {d : ℕ} {β Q ρ : ℝ} (hβ : β ≠ 0)
    (x dQ : Fin d → ℝ) (heuler : ∑ i : Fin d, x i * dQ i = 2 * Q) :
    ((d : ℝ) / (2 * β) - Q / 2) * ρ +
      ∑ i : Fin d, ((-(β / 2) * dQ i * ρ) * (-x i / (2 * β)) + ρ * (-(1 / (2 * β)))) = 0 := by
  have hterm : ∀ i : Fin d,
      (-(β / 2) * dQ i * ρ) * (-x i / (2 * β)) + ρ * (-(1 / (2 * β))) =
        (ρ / 4) * (x i * dQ i) - ρ / (2 * β) := by
    intro i; field_simp [hβ]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, heuler, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hβ]
  ring

theorem gaussian_pointwise_strain_exact {d : ℕ} (β : ℝ) (g : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, g i * g j * (if i = j then -(1 / (2 * β)) else 0) =
      -(1 / (2 * β)) * ∑ i : Fin d, g i ^ 2 := by
  have hinner : ∀ i : Fin d,
      ∑ j : Fin d, g i * g j * (if i = j then -(1 / (2 * β)) else 0) =
        -(1 / (2 * β)) * g i ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, ← Finset.mul_sum]

theorem gaussian_flow_strain_exact {f : ℝ → ℝ} {β₀ β₁ : ℝ}
    (hβ₀ : 0 < β₀) (h01 : β₀ ≤ β₁)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * (-(1 / (2 * β)) * f β)) β) :
    f β₁ = (β₁ / β₀) * f β₀ := by
  have hβ₁ : 0 < β₁ := hβ₀.trans_le h01
  have hq : ∀ β ∈ Icc β₀ β₁, HasDerivAt (fun u => f u / u) 0 β := by
    intro β hβ
    have hβ_pos : 0 < β := hβ₀.trans_le hβ.1
    have hd := (df β hβ).div (hasDerivAt_id' β) hβ_pos.ne'
    refine hd.congr_deriv ?_
    field_simp [hβ_pos.ne']
    ring
  have hmono : MonotoneOn (fun u => f u / u) (Icc β₀ β₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc β₀ β₁)
    · exact fun β hβ => (hq β hβ).continuousAt.continuousWithinAt
    · exact fun β hβ => (hq β (interior_subset hβ)).differentiableAt.differentiableWithinAt
    · intro β hβ; rw [(hq β (interior_subset hβ)).deriv]
  have hanti : AntitoneOn (fun u => f u / u) (Icc β₀ β₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc β₀ β₁)
    · exact fun β hβ => (hq β hβ).continuousAt.continuousWithinAt
    · exact fun β hβ => (hq β (interior_subset hβ)).differentiableAt.differentiableWithinAt
    · intro β hβ; rw [(hq β (interior_subset hβ)).deriv]
  have heq : f β₁ / β₁ = f β₀ / β₀ :=
    le_antisymm (hanti (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) h01)
      (hmono (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) h01)
  calc f β₁ = β₁ * (f β₁ / β₁) := by field_simp [hβ₁.ne']
    _ = β₁ * (f β₀ / β₀) := by rw [heq]
    _ = (β₁ / β₀) * f β₀ := by ring

def onRotorDispSq (m k : ℝ) : ℝ := m ^ 2 + 4 * Real.sin (k / 2) ^ 2

def onRotorStrain (m r k : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((m ^ 2 / onRotorDispSq m k) * r - 1)

theorem on_rotor_mode_strain_exact {m : ℝ → ℝ} {r t : ℝ} (hm : m t ≠ 0) (ht : t ≠ 0)
    (dm : HasDerivAt m (r * m t / t) t) :
    onRotorStrain (m t) r 0 = (r - 1) / 2 ∧
    HasDerivAt (fun u => m u / u) (2 * onRotorStrain (m t) r 0 * (m t / t) / t) t := by
  have h0 : onRotorStrain (m t) r 0 = (r - 1) / 2 := by
    unfold onRotorStrain onRotorDispSq
    simp only [zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, div_self (pow_ne_zero 2 hm)]
    ring
  refine ⟨h0, ?_⟩
  have hd := dm.div (hasDerivAt_id' t) ht
  refine hd.congr_deriv ?_
  rw [h0]
  field_simp [ht]

theorem on_rotor_sup_strain_uniform {m r : ℝ} (hm : m ≠ 0) (hr : 0 ≤ r) (k : ℝ) :
    onRotorStrain m r k ≤ (r - 1) / 2 := by
  unfold onRotorStrain onRotorDispSq
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hden : m ^ 2 ≤ m ^ 2 + 4 * Real.sin (k / 2) ^ 2 := by
    linarith [sq_nonneg (Real.sin (k / 2))]
  have hfrac : m ^ 2 / (m ^ 2 + 4 * Real.sin (k / 2) ^ 2) ≤ 1 :=
    (div_le_one (by linarith)).mpr hden
  nlinarith

theorem on_rotor_uv_compression {m r k : ℝ} (hm : m ≠ 0)
    (huv : (r - 1) * m ^ 2 ≤ 4 * Real.sin (k / 2) ^ 2) :
    onRotorStrain m r k ≤ 0 := by
  unfold onRotorStrain onRotorDispSq
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hden : 0 < m ^ 2 + 4 * Real.sin (k / 2) ^ 2 := by
    linarith [sq_nonneg (Real.sin (k / 2))]
  have hkey : (m ^ 2 / (m ^ 2 + 4 * Real.sin (k / 2) ^ 2)) * r ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hden]
    nlinarith
  linarith

theorem on_rotor_asymptotic_freedom_fraction {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => 8 * Real.exp (-2 * Real.pi / u))
      ((2 * Real.pi / t) * (8 * Real.exp (-2 * Real.pi / t)) / t) t ∧
    2 / (1 + 2 * Real.pi / t) = 2 * t / (t + 2 * Real.pi) ∧
    0 < 2 / (1 + 2 * Real.pi / t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, by positivity⟩
  · have hinv : HasDerivAt (fun u : ℝ => -2 * Real.pi / u) (2 * Real.pi / t ^ 2) t := by
      have h := (hasDerivAt_inv ht.ne').const_mul (-2 * Real.pi)
      have heq : (fun u : ℝ => -2 * Real.pi / u) = fun u => -2 * Real.pi * u⁻¹ := by
        funext u; rw [div_eq_mul_inv]
      rw [heq]
      refine h.congr_deriv ?_
      field_simp [ht.ne']
    refine (hinv.exp.const_mul 8).congr_deriv ?_
    field_simp [ht.ne']
  · field_simp [ht.ne']

def su2CharE (N : ℕ) (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  ((i : ℕ) * ((i : ℕ) + 2) : ℝ) * x i

def su2CharBQuad (N : ℕ) (x : Fin (N + 1) → ℝ) : ℝ :=
  4 * (∑ i : Fin (N + 1), x i ^ 2) - 4 * (∑ i : Fin N, x i.castSucc * x i.succ)

theorem su2_one_plaquette_B_sos :
    ∀ (N : ℕ) (x : Fin (N + 1) → ℝ),
      su2CharBQuad N x =
        2 * x 0 ^ 2 + 2 * x (Fin.last N) ^ 2 +
          2 * ∑ i : Fin N, (x i.succ - x i.castSucc) ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro x
    unfold su2CharBQuad
    simp [Fin.last]
    ring
  | succ N ih =>
    intro x
    let y : Fin (N + 1) → ℝ := fun i => x i.castSucc
    have hy := ih y
    unfold su2CharBQuad at hy ⊢
    have hA : ∑ i : Fin (N + 2), x i ^ 2 =
        (∑ i : Fin (N + 1), y i ^ 2) + x (Fin.last (N + 1)) ^ 2 :=
      Fin.sum_univ_castSucc (n := N + 1) (fun i => x i ^ 2)
    have hB : ∑ i : Fin (N + 1), x i.castSucc * x i.succ =
        (∑ i : Fin N, y i.castSucc * y i.succ) + x (Fin.last N).castSucc * x (Fin.last N).succ :=
      Fin.sum_univ_castSucc (n := N) (fun i => x i.castSucc * x i.succ)
    have hC : ∑ i : Fin (N + 1), (x i.succ - x i.castSucc) ^ 2 =
        (∑ i : Fin N, (y i.succ - y i.castSucc) ^ 2) +
          (x (Fin.last N).succ - x (Fin.last N).castSucc) ^ 2 :=
      Fin.sum_univ_castSucc (n := N) (fun i => (x i.succ - x i.castSucc) ^ 2)
    have h0 : y 0 = x 0 := rfl
    have hlast : y (Fin.last N) = x (Fin.last N).castSucc := rfl
    have hlast_succ : (Fin.last N).succ = Fin.last (N + 1) := by
      ext; simp [Fin.last]
    rw [hA, hB, hC, hlast_succ]
    rw [h0, hlast] at hy
    linarith

theorem su2_one_plaquette_B_pos_def (N : ℕ) (x : Fin (N + 1) → ℝ) :
    0 ≤ su2CharBQuad N x ∧ (su2CharBQuad N x = 0 ↔ x = 0) := by
  rw [su2_one_plaquette_B_sos]
  have hsum_nn : 0 ≤ ∑ i : Fin N, (x i.succ - x i.castSucc) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last N))], ?_⟩
  constructor
  · intro hz
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x (Fin.last N))]
    have hsum0 : ∑ i : Fin N, (x i.succ - x i.castSucc) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last N))]
    have hstep : ∀ i : Fin N, x i.succ = x i.castSucc := by
      intro i
      have hi : (x i.succ - x i.castSucc) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hsub : x i.succ - x i.castSucc = 0 := sq_eq_zero_iff.mp hi
      linarith
    funext k
    rcases k with ⟨m, hm⟩
    induction m with
    | zero => exact hx0
    | succ m ihm =>
      have hm' : m < N := by omega
      have hs := hstep ⟨m, hm'⟩
      have hcast : (⟨m, hm'⟩ : Fin N).castSucc = ⟨m, by omega⟩ := rfl
      have hsucc : (⟨m, hm'⟩ : Fin N).succ = ⟨m + 1, hm⟩ := rfl
      rw [hsucc, hcast] at hs
      rw [hs]
      exact ihm (by omega)
  · intro hx
    subst hx
    simp

theorem su2_one_plaquette_E_strong_gap (N : ℕ) (x : Fin (N + 1) → ℝ) (hx0 : x 0 = 0) :
    3 * (∑ i : Fin (N + 1), x i ^ 2) ≤ ∑ i : Fin (N + 1), x i * su2CharE N x i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold su2CharE
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hine
  · have hi_eq : i = 0 := Fin.ext hi0
    rw [hi_eq, hx0]; simp
  · have hge1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr hine
    have hcas : (3 : ℝ) ≤ ((i : ℕ) * ((i : ℕ) + 2) : ℝ) := by
      have hnat : 3 ≤ (i : ℕ) * ((i : ℕ) + 2) := by nlinarith
      exact_mod_cast hnat
    have hrew : x i * (((i : ℕ) * ((i : ℕ) + 2) : ℝ) * x i) =
        ((i : ℕ) * ((i : ℕ) + 2) : ℝ) * x i ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcas (sq_nonneg _)

section OnePlaquetteTwoLevel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def su2PlaqE (e₁ : H) : H →L[ℝ] H := (3 : ℝ) • rankOne e₁

def su2PlaqB (e₀ e₁ : H) : H →L[ℝ] H :=
  (4 : ℝ) • (rankOne e₀ + rankOne e₁) -
    (2 : ℝ) • ((innerSL ℝ e₀).smulRight e₁ + (innerSL ℝ e₁).smulRight e₀)

def su2PlaqAngle (lam : ℝ) : ℝ := (1 / 2 : ℝ) * Real.arctan (4 * lam / 3)

lemma su2PlaqE_symm (e₁ : H) (x y : H) : ⟪su2PlaqE e₁ x, y⟫ = ⟪x, su2PlaqE e₁ y⟫ := by
  change ⟪(3 : ℝ) • rankOne e₁ x, y⟫ = ⟪x, (3 : ℝ) • rankOne e₁ y⟫
  rw [real_inner_smul_left, real_inner_smul_right, rankOne_symm]

lemma su2PlaqB_symm (e₀ e₁ : H) (x y : H) :
    ⟪su2PlaqB e₀ e₁ x, y⟫ = ⟪x, su2PlaqB e₀ e₁ y⟫ := by
  change ⟪(4 : ℝ) • (rankOne e₀ x + rankOne e₁ x) -
      (2 : ℝ) • (⟪e₀, x⟫ • e₁ + ⟪e₁, x⟫ • e₀), y⟫ =
    ⟪x, (4 : ℝ) • (rankOne e₀ y + rankOne e₁ y) -
      (2 : ℝ) • (⟪e₀, y⟫ • e₁ + ⟪e₁, y⟫ • e₀)⟫
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, rankOne_symm]
  rw [real_inner_comm x e₀, real_inner_comm x e₁]
  ring

lemma su2Plaq_cos_sin_two_angle (lam : ℝ) :
    Real.cos (2 * su2PlaqAngle lam) = 3 / Real.sqrt (9 + 16 * lam ^ 2) ∧
    Real.sin (2 * su2PlaqAngle lam) = 4 * lam / Real.sqrt (9 + 16 * lam ^ 2) := by
  have h2 : 2 * su2PlaqAngle lam = Real.arctan (4 * lam / 3) := by
    unfold su2PlaqAngle; ring
  have hrad : Real.sqrt (1 + (4 * lam / 3) ^ 2) = Real.sqrt (9 + 16 * lam ^ 2) / 3 := by
    have h1 : 1 + (4 * lam / 3) ^ 2 = (9 + 16 * lam ^ 2) / 9 := by ring
    rw [h1, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 9 + 16 * lam ^ 2),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpos : 0 < Real.sqrt (9 + 16 * lam ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [h2, Real.cos_arctan, Real.sin_arctan, hrad]
  exact ⟨by field_simp [hpos.ne'], by field_simp [hpos.ne']⟩

lemma su2PlaqAngle_deriv (lam : ℝ) :
    HasDerivAt su2PlaqAngle (6 / (9 + 16 * lam ^ 2)) lam := by
  have hlin : HasDerivAt (fun u : ℝ => 4 * u / 3) (4 / 3) lam := by
    simpa using ((hasDerivAt_id' lam).const_mul (4 : ℝ)).div_const (3 : ℝ)
  have hatan : HasDerivAt (fun u : ℝ => Real.arctan (4 * u / 3))
      ((1 / (1 + (4 * lam / 3) ^ 2)) * (4 / 3)) lam := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (4 * lam / 3)).comp lam hlin
  have hhalf := hatan.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_deriv ?_
  have hden1 : 1 + (4 * lam / 3) ^ 2 ≠ 0 := by positivity
  have hden2 : 9 + 16 * lam ^ 2 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

lemma su2PlaqE_apply_combo {e₀ e₁ : H} (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) (a b : ℝ) :
    su2PlaqE e₁ (a • e₀ + b • e₁) = (3 * b) • e₁ := by
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact orth
  change (3 : ℝ) • (⟪e₁, a • e₀ + b • e₁⟫ • e₁) = (3 * b) • e₁
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h10,
    real_inner_self_eq_norm_sq, h₁, smul_smul]
  congr 1; ring

lemma su2PlaqB_apply_combo {e₀ e₁ : H} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0)
    (a b : ℝ) :
    su2PlaqB e₀ e₁ (a • e₀ + b • e₁) = (4 * a - 2 * b) • e₀ + (4 * b - 2 * a) • e₁ := by
  have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀]; norm_num
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁]; norm_num
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact orth
  change (4 : ℝ) • (⟪e₀, a • e₀ + b • e₁⟫ • e₀ + ⟪e₁, a • e₀ + b • e₁⟫ • e₁) -
      (2 : ℝ) • (⟪e₀, a • e₀ + b • e₁⟫ • e₁ + ⟪e₁, a • e₀ + b • e₁⟫ • e₀) =
    (4 * a - 2 * b) • e₀ + (4 * b - 2 * a) • e₁
  simp only [inner_add_right, real_inner_smul_right, h00, h11, orth, h10, mul_one, mul_zero,
    add_zero, zero_add]
  module

lemma orth_combo_norm {e₀ e₁ : H} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • e₀ + b • e₁‖ = 1 := by
  have hsq : ‖a • e₀ + b • e₁‖ ^ 2 = 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h₀, h₁,
      real_inner_smul_left, real_inner_smul_right, orth]
    simp only [mul_one, sq_abs, mul_zero, add_zero, one_pow]
    exact hab
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

def su2PlaqLower {e₀ e₁ : H} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    Branch (family (su2PlaqE e₁) (su2PlaqB e₀ e₁)) where
  vec := fun lam => Real.cos (su2PlaqAngle lam) • e₀ + Real.sin (su2PlaqAngle lam) • e₁
  level := fun lam => 4 * lam + 3 / 2 - (1 / 2) * Real.sqrt (9 + 16 * lam ^ 2)
  unit := fun lam => orth_combo_norm h₀ h₁ orth (Real.cos_sq_add_sin_sq _)
  eigen := fun lam => by
    let θ := su2PlaqAngle lam
    let r := Real.sqrt (9 + 16 * lam ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨hcos2, hsin2⟩ := su2Plaq_cos_sin_two_angle lam
    have h3 : 3 = r * Real.cos (2 * θ) := by
      dsimp only [r, θ]; rw [hcos2]; field_simp [hr.ne']
    have h4 : 4 * lam = r * Real.sin (2 * θ) := by
      dsimp only [r, θ]; rw [hsin2]; field_simp [hr.ne']
    have hc0 : 4 * lam * Real.cos θ - 2 * lam * Real.sin θ =
        (4 * lam + 3 / 2 - (1 / 2) * r) * Real.cos θ := by
      have hsub : Real.cos (2 * θ) * Real.cos θ + Real.sin (2 * θ) * Real.sin θ = Real.cos θ := by
        rw [← Real.cos_sub, show 2 * θ - θ = θ by ring]
      linear_combination -(1 / 2 : ℝ) * r * hsub - (1 / 2 : ℝ) * Real.cos θ * h3 -
        (1 / 2 : ℝ) * Real.sin θ * h4
    have hc1 : 3 * Real.sin θ + lam * (4 * Real.sin θ - 2 * Real.cos θ) =
        (4 * lam + 3 / 2 - (1 / 2) * r) * Real.sin θ := by
      have hsub : Real.sin (2 * θ) * Real.cos θ - Real.cos (2 * θ) * Real.sin θ = Real.sin θ := by
        rw [← Real.sin_sub, show 2 * θ - θ = θ by ring]
      linear_combination -(1 / 2 : ℝ) * r * hsub + (1 / 2 : ℝ) * Real.sin θ * h3 -
        (1 / 2 : ℝ) * Real.cos θ * h4
    change su2PlaqE e₁ (Real.cos θ • e₀ + Real.sin θ • e₁) +
        lam • su2PlaqB e₀ e₁ (Real.cos θ • e₀ + Real.sin θ • e₁) =
      (4 * lam + 3 / 2 - (1 / 2) * r) • (Real.cos θ • e₀ + Real.sin θ • e₁)
    rw [su2PlaqE_apply_combo h₁ orth, su2PlaqB_apply_combo h₀ h₁ orth]
    rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
    have hrew : (3 * Real.sin θ) • e₁ +
        ((lam * (4 * Real.cos θ - 2 * Real.sin θ)) • e₀ +
          (lam * (4 * Real.sin θ - 2 * Real.cos θ)) • e₁) =
        (4 * lam * Real.cos θ - 2 * lam * Real.sin θ) • e₀ +
          (3 * Real.sin θ + lam * (4 * Real.sin θ - 2 * Real.cos θ)) • e₁ := by
      module
    rw [hrew, hc0, hc1]

def su2PlaqUpper {e₀ e₁ : H} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    Branch (family (su2PlaqE e₁) (su2PlaqB e₀ e₁)) where
  vec := fun lam => (-Real.sin (su2PlaqAngle lam)) • e₀ + Real.cos (su2PlaqAngle lam) • e₁
  level := fun lam => 4 * lam + 3 / 2 + (1 / 2) * Real.sqrt (9 + 16 * lam ^ 2)
  unit := fun lam => orth_combo_norm h₀ h₁ orth (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _)
  eigen := fun lam => by
    let θ := su2PlaqAngle lam
    let r := Real.sqrt (9 + 16 * lam ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨hcos2, hsin2⟩ := su2Plaq_cos_sin_two_angle lam
    have h3 : 3 = r * Real.cos (2 * θ) := by
      dsimp only [r, θ]; rw [hcos2]; field_simp [hr.ne']
    have h4 : 4 * lam = r * Real.sin (2 * θ) := by
      dsimp only [r, θ]; rw [hsin2]; field_simp [hr.ne']
    have hc0 : lam * (4 * (-Real.sin θ) - 2 * Real.cos θ) =
        (4 * lam + 3 / 2 + (1 / 2) * r) * (-Real.sin θ) := by
      have hsub : Real.sin (2 * θ) * Real.cos θ - Real.cos (2 * θ) * Real.sin θ = Real.sin θ := by
        rw [← Real.sin_sub, show 2 * θ - θ = θ by ring]
      linear_combination -(1 / 2 : ℝ) * r * hsub + (1 / 2 : ℝ) * Real.sin θ * h3 -
        (1 / 2 : ℝ) * Real.cos θ * h4
    have hc1 : 3 * Real.cos θ + lam * (4 * Real.cos θ - 2 * (-Real.sin θ)) =
        (4 * lam + 3 / 2 + (1 / 2) * r) * Real.cos θ := by
      have hsub : Real.cos (2 * θ) * Real.cos θ + Real.sin (2 * θ) * Real.sin θ = Real.cos θ := by
        rw [← Real.cos_sub, show 2 * θ - θ = θ by ring]
      linear_combination (1 / 2 : ℝ) * r * hsub + (1 / 2 : ℝ) * Real.cos θ * h3 +
        (1 / 2 : ℝ) * Real.sin θ * h4
    change su2PlaqE e₁ ((-Real.sin θ) • e₀ + Real.cos θ • e₁) +
        lam • su2PlaqB e₀ e₁ ((-Real.sin θ) • e₀ + Real.cos θ • e₁) =
      (4 * lam + 3 / 2 + (1 / 2) * r) • ((-Real.sin θ) • e₀ + Real.cos θ • e₁)
    rw [su2PlaqE_apply_combo h₁ orth, su2PlaqB_apply_combo h₀ h₁ orth]
    rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
    have hrew : (3 * Real.cos θ) • e₁ +
        ((lam * (4 * -Real.sin θ - 2 * Real.cos θ)) • e₀ +
          (lam * (4 * Real.cos θ - 2 * -Real.sin θ)) • e₁) =
        (lam * (4 * -Real.sin θ - 2 * Real.cos θ)) • e₀ +
          (3 * Real.cos θ + lam * (4 * Real.cos θ - 2 * -Real.sin θ)) • e₁ := by
      module
    rw [hrew, hc0, hc1]

theorem su2_one_plaquette_2level_exact {e₀ e₁ : H}
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    su2PlaqE e₁ (su2PlaqB e₀ e₁ e₀) ≠ su2PlaqB e₀ e₁ (su2PlaqE e₁ e₀) ∧
    (∀ lam : ℝ,
      gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        Real.sqrt (9 + 16 * lam ^ 2) ∧
      HasDerivAt (gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth))
        (16 * lam / Real.sqrt (9 + 16 * lam ^ 2)) lam ∧
      electric (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        9 / Real.sqrt (9 + 16 * lam ^ 2) ∧
      magnetic (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        16 * lam ^ 2 / Real.sqrt (9 + 16 * lam ^ 2) ∧
      (lam ≠ 0 → 0 < magnetic (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam)) ∧
    (∀ s : ℝ, 0 < s →
      2 * Real.sqrt 3 ≤ mass (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) s) := by
  have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀]; norm_num
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁]; norm_num
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact orth
  refine ⟨?_, ?_, ?_⟩
  ·
    intro heq
    have hBe0 : su2PlaqB e₀ e₁ e₀ = (4 : ℝ) • e₀ + (-2 : ℝ) • e₁ := by
      have h := su2PlaqB_apply_combo h₀ h₁ orth 1 0
      simpa using h
    have hEe0 : su2PlaqE e₁ e₀ = 0 := by
      have h := su2PlaqE_apply_combo h₁ orth 1 0
      simpa using h
    have hlhs : su2PlaqE e₁ (su2PlaqB e₀ e₁ e₀) = (-6 : ℝ) • e₁ := by
      rw [hBe0, su2PlaqE_apply_combo h₁ orth]; norm_num
    have hrhs : su2PlaqB e₀ e₁ (su2PlaqE e₁ e₀) = 0 := by
      rw [hEe0, map_zero]
    rw [hlhs, hrhs] at heq
    have hnorm : ‖(-6 : ℝ) • e₁‖ = ‖(0 : H)‖ := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, h₁, norm_zero] at hnorm
    norm_num at hnorm
  · intro lam
    let θ := su2PlaqAngle lam
    obtain ⟨hcos2, hsin2⟩ := su2Plaq_cos_sin_two_angle lam
    have hgap : gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        Real.sqrt (9 + 16 * lam ^ 2) := by
      unfold gap su2PlaqLower su2PlaqUpper
      dsimp only
      ring

    have hθ' := su2PlaqAngle_deriv lam
    have hdv0 : HasDerivAt (su2PlaqLower h₀ h₁ orth).vec
        ((-Real.sin θ * (6 / (9 + 16 * lam ^ 2))) • e₀ +
          (Real.cos θ * (6 / (9 + 16 * lam ^ 2))) • e₁) lam := by
      change HasDerivAt (fun u => Real.cos (su2PlaqAngle u) • e₀ + Real.sin (su2PlaqAngle u) • e₁) _ lam
      exact ((Real.hasDerivAt_cos θ).comp lam hθ' |>.smul_const e₀).add
        ((Real.hasDerivAt_sin θ).comp lam hθ' |>.smul_const e₁)
    have hdv1 : HasDerivAt (su2PlaqUpper h₀ h₁ orth).vec
        ((-(Real.cos θ * (6 / (9 + 16 * lam ^ 2)))) • e₀ +
          (-Real.sin θ * (6 / (9 + 16 * lam ^ 2))) • e₁) lam := by
      change HasDerivAt
        (fun u => (-Real.sin (su2PlaqAngle u)) • e₀ + Real.cos (su2PlaqAngle u) • e₁) _ lam
      exact (((Real.hasDerivAt_sin θ).comp lam hθ').neg.smul_const e₀).add
        ((Real.hasDerivAt_cos θ).comp lam hθ' |>.smul_const e₁)
    have hHF := gap_deriv (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth)
      (su2PlaqE_symm e₁) (su2PlaqB_symm e₀ e₁) hdv0 hdv1

    have hBmean : ∀ a b : ℝ,
        mean (su2PlaqB e₀ e₁) (a • e₀ + b • e₁) = 4 * (a ^ 2 + b ^ 2) - 4 * a * b := by
      intro a b
      unfold mean
      rw [su2PlaqB_apply_combo h₀ h₁ orth]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, orth, h10]
      ring
    have hBdiff : mean (su2PlaqB e₀ e₁) ((su2PlaqUpper h₀ h₁ orth).vec lam) -
        mean (su2PlaqB e₀ e₁) ((su2PlaqLower h₀ h₁ orth).vec lam) =
        16 * lam / Real.sqrt (9 + 16 * lam ^ 2) := by
      change mean (su2PlaqB e₀ e₁) ((-Real.sin θ) • e₀ + Real.cos θ • e₁) -
          mean (su2PlaqB e₀ e₁) (Real.cos θ • e₀ + Real.sin θ • e₁) = _
      rw [hBmean, hBmean]
      have hsin_dbl : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
      have hlin : 4 * ((-Real.sin θ) ^ 2 + Real.cos θ ^ 2) - 4 * -Real.sin θ * Real.cos θ -
          (4 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 4 * Real.cos θ * Real.sin θ) =
          4 * (2 * Real.sin θ * Real.cos θ) := by ring
      rw [hlin, hsin_dbl, hsin2]
      ring
    have hd_gap : HasDerivAt (gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth))
        (16 * lam / Real.sqrt (9 + 16 * lam ^ 2)) lam := hHF.congr_deriv hBdiff
    have hmag : magnetic (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        16 * lam ^ 2 / Real.sqrt (9 + 16 * lam ^ 2) := by
      unfold magnetic
      rw [hBdiff]
      ring

    have hEmean : ∀ a b : ℝ, mean (su2PlaqE e₁) (a • e₀ + b • e₁) = 3 * b ^ 2 := by
      intro a b
      unfold mean
      rw [su2PlaqE_apply_combo h₁ orth]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, h11, orth]
      ring
    have helec : electric (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        9 / Real.sqrt (9 + 16 * lam ^ 2) := by
      unfold electric
      change mean (su2PlaqE e₁) ((-Real.sin θ) • e₀ + Real.cos θ • e₁) -
          mean (su2PlaqE e₁) (Real.cos θ • e₀ + Real.sin θ • e₁) = _
      rw [hEmean, hEmean]
      have hcos_dbl : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) :=
        (Real.cos_two_mul' θ).symm
      rw [show 3 * Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2 =
          3 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) by ring, hcos_dbl, hcos2]
      ring
    refine ⟨hgap, hd_gap, helec, hmag, fun hne => ?_⟩
    rw [hmag]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hne))
      (Real.sqrt_pos.mpr (by positivity))
  · intro s hs
    unfold mass
    have hgap_s : gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) (2 / s ^ 2) =
        Real.sqrt (9 + 16 * (2 / s ^ 2) ^ 2) := by
      unfold gap su2PlaqLower su2PlaqUpper; dsimp only; ring
    rw [hgap_s]
    have hsq : (2 * Real.sqrt 3) ^ 2 ≤ (s / 2 * Real.sqrt (9 + 16 * (2 / s ^ 2) ^ 2)) ^ 2 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, mul_pow, hsq3, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 9 + 16 * (2 / s ^ 2) ^ 2)]
      have hdiff : (s / 2) ^ 2 * (9 + 16 * (2 / s ^ 2) ^ 2) - 2 ^ 2 * 3 =
          ((3 / 2) * s - 4 / s) ^ 2 := by
        field_simp [hs.ne']
        ring
      linarith [sq_nonneg ((3 / 2) * s - 4 / s)]
    exact le_of_sq_le_sq hsq (by positivity)

end OnePlaquetteTwoLevel

end YMMassGap.Compensation
