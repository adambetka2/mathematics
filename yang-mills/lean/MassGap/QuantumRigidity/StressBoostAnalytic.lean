module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open Finset MeasureTheory Filter Topology Real ComplexConjugate

namespace YMMassGap.StressBoostAnalytic

abbrev V3 := EuclideanSpace ℝ (Fin 3)

theorem shifted_four_moments_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T_neg T_pos : V3 → H) (C : V3 → ℂ) (e₁ h_vec : V3)
    (hC : ∀ a b : V3, ⟪T_neg a, T_pos b⟫_ℂ = C (b - a))
    (F τF : H) (hnorm : ‖τF‖ = ‖F‖) :
    ⟪T_neg 0 - T_neg e₁, T_pos h_vec - T_pos (h_vec + e₁)⟫_ℂ =
      2 * C h_vec - C (h_vec + e₁) - C (h_vec - e₁) ∧
    ‖τF - F‖ ^ 2 = 2 * (‖F‖ ^ 2 - (⟪F, τF⟫_ℂ).re) := by
  refine ⟨?_, ?_⟩
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, hC, hC, hC, hC]
    have h1 : h_vec - (0 : V3) = h_vec := sub_zero h_vec
    have h2 : h_vec + e₁ - (0 : V3) = h_vec + e₁ := sub_zero _
    have h3 : h_vec + e₁ - e₁ = h_vec := add_sub_cancel_right h_vec e₁
    rw [h1, h2, h3]; ring
  · rw [norm_sub_sq (𝕜 := ℂ) τF F, hnorm]
    have hsymm : (⟪τF, F⟫_ℂ).re = (⟪F, τF⟫_ℂ).re := by
      rw [← inner_conj_symm F τF, Complex.conj_re]
    simp only [RCLike.re_to_complex]
    rw [hsymm]; ring

theorem spectral_matrix_measure_construction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q I : Type*} [Fintype Q] [Fintype I]
    (u_g0 : I → Q → H)
    (g0Hat : Q → ℂ) (hg0 : ∀ q, g0Hat q ≠ 0) :
    let M : I → I → Q → ℂ := fun a b q =>
      ((Complex.normSq (g0Hat q) : ℂ)⁻¹) * ⟪u_g0 a q, u_g0 b q⟫_ℂ

    (∀ (fHat gHat : Q → ℂ) (a b : I),
      ∑ q : Q, ⟪(fHat q / g0Hat q) • u_g0 a q, (gHat q / g0Hat q) • u_g0 b q⟫_ℂ =
        ∑ q : Q, conj (fHat q) * gHat q * M a b q) ∧

    (∀ (q : Q) (c : I → ℂ),
      0 ≤ (∑ a : I, ∑ b : I, conj (c a) * c b * M a b q).re ∧
      (∑ a : I, ∑ b : I, conj (c a) * c b * M a b q).im = 0) := by
  intro M
  refine ⟨fun fHat gHat a b => ?_, fun q c => ?_⟩
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_left, inner_smul_right]
    dsimp [M]
    have hns : conj (g0Hat q) * g0Hat q = (Complex.normSq (g0Hat q) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hne : (Complex.normSq (g0Hat q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hg0 q)).ne'
    have hconj_div : conj (fHat q / g0Hat q) = conj (fHat q) / conj (g0Hat q) := map_div₀ _ _ _
    rw [hconj_div]
    have h1 : (conj (fHat q) / conj (g0Hat q)) * (gHat q / g0Hat q) =
        conj (fHat q) * gHat q * (Complex.normSq (g0Hat q) : ℂ)⁻¹ := by
      rw [div_mul_div_comm, hns, div_eq_mul_inv]
    calc (conj (fHat q) / conj (g0Hat q)) * ((gHat q / g0Hat q) * ⟪u_g0 a q, u_g0 b q⟫_ℂ)
        = ((conj (fHat q) / conj (g0Hat q)) * (gHat q / g0Hat q)) * ⟪u_g0 a q, u_g0 b q⟫_ℂ := by ring
      _ = (conj (fHat q) * gHat q * (Complex.normSq (g0Hat q) : ℂ)⁻¹) * ⟪u_g0 a q, u_g0 b q⟫_ℂ := by rw [h1]
      _ = conj (fHat q) * gHat q * ((Complex.normSq (g0Hat q) : ℂ)⁻¹ * ⟪u_g0 a q, u_g0 b q⟫_ℂ) := by ring
  · set w := ∑ a : I, c a • u_g0 a q
    have hquad : ∑ a : I, ∑ b : I, conj (c a) * c b * M a b q =
        ((Complex.normSq (g0Hat q) : ℂ)⁻¹) * ⟪w, w⟫_ℂ := by
      dsimp [w, M]
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; ring
    rw [hquad, inner_self_eq_norm_sq_to_K]
    have hns_nn : 0 ≤ (Complex.normSq (g0Hat q))⁻¹ := inv_nonneg.mpr (Complex.normSq_nonneg _)
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg hns_nn (sq_nonneg _), rfl⟩

theorem continuation_ode_uniqueness
    {W : ℝ → ℂ} {ω : ℝ} {W₀ : ℂ}
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt W (-(ω : ℂ) * W t) t)
    (hlim : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 W₀)) :
    ∀ t : ℝ, 0 < t → W t = Complex.exp ((-(t * ω : ℝ) : ℂ)) * W₀ := by
  let G : ℝ → ℂ := fun t => Complex.exp ((t * ω : ℝ) : ℂ) * W t
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => ((s * ω : ℝ) : ℂ)) (ω : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ => s * ω) ω t := by
        simpa using (hasDerivAt_id t).mul_const ω
      exact hr.ofReal_comp
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s * ω : ℝ) : ℂ))
        (Complex.exp ((t * ω : ℝ) : ℂ) * (ω : ℂ)) t := h1.cexp
    exact (hexp.mul (hderiv t ht)).congr_deriv (by ring)

  have hG_const : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ → G t₁ = G t₂ := by
    intro t₁ t₂ ht₁ ht₂
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hG_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hf := (hasDerivAt_iff_hasFDerivAt.mp (hG_deriv t ht)).hasFDerivWithinAt (s := Set.Ioi 0)
        rw [hf.fderivWithin (uniqueDiffOn_Ioi 0 t ht)]
        ext; simp)
      ht₁ ht₂

  have hG_lim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 W₀) := by
    have hexp0 : Tendsto (fun t : ℝ => Complex.exp ((t * ω : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => Complex.exp ((t * ω : ℝ) : ℂ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using hexp0.mul hlim
  intro t ht
  have hG_eq : G t = W₀ := by
    have hconst_lim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hG_const t s ht hs
    exact tendsto_nhds_unique hconst_lim hG_lim
  have hmul : Complex.exp ((-(t * ω : ℝ) : ℂ)) * G t = W t := by
    dsimp [G]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ((-(t * ω : ℝ) : ℂ)) + ((t * ω : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [← hmul, hG_eq]

theorem euclidean_kernel_continuous
    {μ : Measure (ℝ × V3)}
    (hE_nn : ∀ᵐ q ∂μ, 0 ≤ q.1)
    (hint : ∀ t₀ : ℝ, 0 < t₀ → Integrable (fun q : ℝ × V3 => Real.exp (-t₀ * q.1)) μ) :
    ContinuousOn
      (fun tx : ℝ × V3 => ∫ q : ℝ × V3,
        Complex.exp ((-(tx.1 * q.1) : ℝ) + Complex.I * ((inner ℝ q.2 tx.2 : ℝ) : ℂ)) ∂μ)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro tx₀ htx₀
  have ht₀ : 0 < tx₀.1 := htx₀.1
  set t_lo := tx₀.1 / 2
  have ht_lo : 0 < t_lo := by dsimp [t_lo]; linarith
  have hcontAt : ContinuousAt
      (fun tx : ℝ × V3 => ∫ q : ℝ × V3,
        Complex.exp ((-(tx.1 * q.1) : ℝ) + Complex.I * ((inner ℝ q.2 tx.2 : ℝ) : ℂ)) ∂μ) tx₀ := by
    refine continuousAt_of_dominated
      (bound := fun q : ℝ × V3 => Real.exp (-t_lo * q.1)) ?_ ?_ (hint t_lo ht_lo) ?_
    · exact Eventually.of_forall fun tx => by fun_prop
    · have hnbd : {tx : ℝ × V3 | t_lo < tx.1} ∈ 𝓝 tx₀ :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by dsimp [t_lo]; linarith)
      filter_upwards [hnbd] with tx htx
      filter_upwards [hE_nn] with q hqE
      rw [Complex.norm_exp]
      have hre : ((-(tx.1 * q.1) : ℝ) + Complex.I * ((inner ℝ q.2 tx.2 : ℝ) : ℂ)).re = -(tx.1 * q.1) := by
        simp
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [show t_lo < tx.1 from htx])
    · filter_upwards with q
      have hc : Continuous (fun tx : ℝ × V3 =>
          Complex.exp ((-(tx.1 * q.1) : ℝ) + Complex.I * ((inner ℝ q.2 tx.2 : ℝ) : ℂ))) := by
        fun_prop
      exact hc.continuousAt
  exact hcontAt.continuousWithinAt

def rot180Fun (p x : V3) : V3 := (2 * inner ℝ p x / ‖p‖ ^ 2) • p - x

lemma rot180_norm_map (p : V3) (hp : p ≠ 0) (x : V3) : ‖rot180Fun p x‖ = ‖x‖ := by
  set a : ℝ := 2 * inner ℝ p x / ‖p‖ ^ 2
  set y : V3 := rot180Fun p x
  have hp2 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have ha_mul : a * ‖p‖ ^ 2 = 2 * inner ℝ p x := div_mul_cancel₀ _ hp2
  have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖a • p - x‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, RCLike.conj_to_real]
    linear_combination a * ha_mul
  have hnn1 : 0 ≤ ‖y‖ := norm_nonneg y
  have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

def rot180 (p : V3) (hp : p ≠ 0) : V3 ≃ₗᵢ[ℝ] V3 where
  toFun := rot180Fun p
  invFun := rot180Fun p
  map_add' x y := by
    dsimp [rot180Fun]; rw [inner_add_right, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    dsimp [rot180Fun]; rw [inner_smul_right, smul_sub, smul_smul]
    congr 2; ring
  left_inv x := by
    dsimp [rot180Fun]
    have hp2 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : 2 * (2 * inner ℝ p x / ‖p‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p x) / ‖p‖ ^ 2 =
        2 * inner ℝ p x / ‖p‖ ^ 2 := by field_simp [hp2]; ring
    rw [h1]; abel
  right_inv x := by
    dsimp [rot180Fun]
    have hp2 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : 2 * (2 * inner ℝ p x / ‖p‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p x) / ‖p‖ ^ 2 =
        2 * inner ℝ p x / ‖p‖ ^ 2 := by field_simp [hp2]; ring
    rw [h1]; abel
  norm_map' x := rot180_norm_map p hp x

theorem stabilizer_forces_parallel {p : V3} (hp : p ≠ 0) :
    rot180 p hp p = p ∧
    (∀ w : V3, inner ℝ p w = 0 → rot180 p hp w = -w) ∧
    (∀ v : V3, rot180 p hp v = v → v = (inner ℝ p v / ‖p‖ ^ 2) • p) := by
  have hp2 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  refine ⟨?_, ?_, ?_⟩
  · change (2 * inner ℝ p p / ‖p‖ ^ 2) • p - p = p
    rw [real_inner_self_eq_norm_sq, show 2 * ‖p‖ ^ 2 / ‖p‖ ^ 2 = (2 : ℝ) by field_simp [hp2]]
    rw [two_smul, add_sub_cancel_right]
  · intro w hw
    change (2 * inner ℝ p w / ‖p‖ ^ 2) • p - w = -w
    rw [hw, mul_zero, zero_div, zero_smul, zero_sub]
  · intro v hv
    change (2 * inner ℝ p v / ‖p‖ ^ 2) • p - v = v at hv
    have h2v : (2 : ℝ) • v = (2 * inner ℝ p v / ‖p‖ ^ 2) • p := by
      rw [two_smul]; exact (sub_eq_iff_eq_add.mp hv).symm
    have hhalf := congrArg ((1 / 2 : ℝ) • ·) h2v
    rw [smul_smul, smul_smul] at hhalf
    norm_num at hhalf
    convert hhalf using 2; ring

theorem parallel_mixed_measure_eq4
    (I_ν : Fin 3 → ((ℝ × V3 → ℝ) →ₗ[ℝ] ℝ))
    (I_μ : (ℝ × V3 → ℝ) →ₗ[ℝ] ℝ)
    (htrans : ∀ ξ : ℝ × V3 → Fin 3 → ℝ,
      (∀ q : ℝ × V3, ∑ i : Fin 3, q.2 i * ξ q i = 0) →
      ∑ i : Fin 3, I_ν i (fun q => ξ q i) = 0)
    (hcons : ∀ φ : ℝ × V3 → ℝ,
      ∑ i : Fin 3, I_ν i (fun q => φ q * q.2 i) = I_μ (fun q => φ q * q.1))
    (ψ : ℝ × V3 → ℝ) :
    I_ν 1 (fun q => ψ q * q.2 1) =
      I_μ (fun q => ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1) := by

  let ξ : ℝ × V3 → Fin 3 → ℝ := fun q i =>
    (if i = 1 then ψ q * q.2 1 else 0) - (ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i
  have hperp : ∀ q : ℝ × V3, ∑ i : Fin 3, q.2 i * ξ q i = 0 := by
    intro q
    by_cases hp : q.2 = 0
    · simp [ξ, hp]
    · have hnorm_sq : ∑ i : Fin 3, q.2 i * q.2 i = ‖q.2‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      have hne : ‖q.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
      have h1 : ∑ i : Fin 3, q.2 i * (if i = 1 then ψ q * q.2 1 else 0) = ψ q * (q.2 1) ^ 2 := by
        simp; ring
      have h2 : ∑ i : Fin 3, q.2 i * ((ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i) =
          ψ q * (q.2 1) ^ 2 := by
        calc ∑ i : Fin 3, q.2 i * ((ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i)
            = (ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * ∑ i : Fin 3, q.2 i * q.2 i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = (ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * ‖q.2‖ ^ 2 := by rw [hnorm_sq]
          _ = ψ q * (q.2 1) ^ 2 := by field_simp [hne]
      calc ∑ i : Fin 3, q.2 i * ξ q i
          = (∑ i : Fin 3, q.2 i * (if i = 1 then ψ q * q.2 1 else 0)) -
            (∑ i : Fin 3, q.2 i * ((ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by dsimp [ξ]; ring
        _ = ψ q * (q.2 1) ^ 2 - ψ q * (q.2 1) ^ 2 := by rw [h1, h2]
        _ = 0 := sub_self _
  have hzero := htrans ξ hperp

  have hsplit : ∑ i : Fin 3, I_ν i (fun q => ξ q i) =
      I_ν 1 (fun q => ψ q * q.2 1) -
      ∑ i : Fin 3, I_ν i (fun q => (ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i) := by
    have hterm : ∀ i : Fin 3, I_ν i (fun q => ξ q i) =
        I_ν i (fun q => if i = 1 then ψ q * q.2 1 else 0) -
        I_ν i (fun q => (ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i) := fun i => by
      have hfun : (fun q => ξ q i) =
          (fun q => if i = 1 then ψ q * q.2 1 else 0) -
          (fun q => (ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.2 i) := rfl
      rw [hfun, map_sub]
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    have h0 : I_ν 0 (fun _ => (0 : ℝ)) = 0 := map_zero _
    have h2 : I_ν 2 (fun _ => (0 : ℝ)) = 0 := map_zero _
    simp only [Fin.sum_univ_three]
    simp [h0, h2]
  rw [hsplit, hcons (fun q => ψ q * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2))] at hzero
  linarith

theorem boost_generator_deriv (E p₂ dE dp₂ : ℝ) (φ : ℝ → ℝ → ℝ)
    (hφ : HasFDerivAt (Function.uncurry φ)
      (dE • ContinuousLinearMap.fst ℝ ℝ ℝ + dp₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (E, p₂)) :
    HasDerivAt (fun s : ℝ => φ (E * Real.cosh s + p₂ * Real.sinh s)
      (E * Real.sinh s + p₂ * Real.cosh s)) (p₂ * dE + E * dp₂) 0 := by
  have hc1 : HasDerivAt (fun s : ℝ => E * Real.cosh s + p₂ * Real.sinh s) p₂ 0 := by
    have h1 := (Real.hasDerivAt_cosh 0).const_mul E
    have h2 := (Real.hasDerivAt_sinh 0).const_mul p₂
    simpa [Real.sinh_zero, Real.cosh_zero] using h1.fun_add h2
  have hc2 : HasDerivAt (fun s : ℝ => E * Real.sinh s + p₂ * Real.cosh s) E 0 := by
    have h1 := (Real.hasDerivAt_sinh 0).const_mul E
    have h2 := (Real.hasDerivAt_cosh 0).const_mul p₂
    simpa [Real.sinh_zero, Real.cosh_zero] using h1.fun_add h2
  have hcurve : HasDerivAt (fun s : ℝ => (E * Real.cosh s + p₂ * Real.sinh s,
      E * Real.sinh s + p₂ * Real.cosh s)) (p₂, E) 0 := hc1.prodMk hc2
  have hpt : (E * Real.cosh 0 + p₂ * Real.sinh 0, E * Real.sinh 0 + p₂ * Real.cosh 0) = (E, p₂) := by
    simp [Real.cosh_zero, Real.sinh_zero]
  have hφ' : HasFDerivAt (Function.uncurry φ)
      (dE • ContinuousLinearMap.fst ℝ ℝ ℝ + dp₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (E * Real.cosh 0 + p₂ * Real.sinh 0, E * Real.sinh 0 + p₂ * Real.cosh 0) := by
    rwa [hpt]
  have hcomp := hφ'.comp_hasDerivAt (0 : ℝ) hcurve
  refine hcomp.congr_deriv ?_
  simp [smul_eq_mul]; ring

theorem boost_identity_eq5 {g : ℝ → ℝ} {A B : ℝ}
    (hconst : ∀ s, g s = g 0)
    (hderiv : HasDerivAt g (A + 4 * B) 0) :
    A = -4 * B := by
  have hfun : g = fun _ => g 0 := funext hconst
  rw [hfun] at hderiv
  have h0 : A + 4 * B = 0 := hderiv.unique (hasDerivAt_const (0 : ℝ) (g 0))
  linarith

theorem boost_cutoff_removal_eq6
    {μ : Measure (ℝ × V3)} {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M)
    (χ χ' : ℝ → ℝ)
    (hχ_meas : Measurable χ) (hχ'_meas : Measurable χ')
    (hχ_one : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → χ u = 1)
    (hχ_bd : ∀ u : ℝ, |χ u| ≤ 1)
    (hχ'_bd : ∀ u : ℝ, |χ' u| ≤ M)
    (hcone : ∀ᵐ q ∂μ, ‖q.2‖ ≤ q.1)
    (hint_dom : Integrable (fun q : ℝ × V3 => (q.1 + q.1 ^ 2) * Real.exp (-t * q.1)) μ)
    (hEq54_R : ∀ R : ℝ, 1 ≤ R →
      ∫ q : ℝ × V3,
        (χ (q.1 / R) * (q.1 - t * (q.2 1) ^ 2) + R⁻¹ * χ' (q.1 / R) * (q.2 1) ^ 2) *
          (2 - 2 * Real.cos (q.2 0)) * Real.exp (-t * q.1) ∂μ =
      -4 * ∫ q : ℝ × V3,
        χ (q.1 / R) * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 *
          (2 - 2 * Real.cos (q.2 0)) * Real.exp (-t * q.1) ∂μ) :
    let w : V3 → ℝ := fun p => 2 - 2 * Real.cos (p 0)
    (t * ∫ q : ℝ × V3, (q.2 1) ^ 2 * w q.2 * Real.exp (-t * q.1) ∂μ =
      ∫ q : ℝ × V3, (1 + 4 * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) ∧
    ((∫ q : ℝ × V3, ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ =
      ∫ q : ℝ × V3, ((q.2 2) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) →
      t * ∫ q : ℝ × V3, (q.2 1) ^ 2 * w q.2 * Real.exp (-t * q.1) ∂μ ≤
        3 * ∫ q : ℝ × V3, q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) := by
  intro w
  have hw_nn : ∀ p : V3, 0 ≤ w p := fun p => by dsimp [w]; linarith [Real.cos_le_one (p 0)]
  have hw_le : ∀ p : V3, w p ≤ 4 := fun p => by dsimp [w]; linarith [Real.neg_one_le_cos (p 0)]
  have hcoord_sq : ∀ (p : V3) (i : Fin 3), (p i) ^ 2 ≤ ‖p‖ ^ 2 := fun p i => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hmem : i ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ i
    have h1 := Finset.single_le_sum (f := fun j : Fin 3 => ‖p j‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hfrac_le : ∀ (p : V3) (i : Fin 3), (p i) ^ 2 / ‖p‖ ^ 2 ≤ 1 := fun p i => by
    by_cases hp : ‖p‖ = 0
    · simp [hp]
    · exact (div_le_one (sq_pos_of_ne_zero hp)).mpr (hcoord_sq p i)
  have hfrac_nn : ∀ (p : V3) (i : Fin 3), 0 ≤ (p i) ^ 2 / ‖p‖ ^ 2 := fun p i => by positivity

  have hm_E : Measurable (fun q : ℝ × V3 => q.1) := measurable_fst
  have hm_p : ∀ i : Fin 3, Measurable (fun q : ℝ × V3 => q.2 i) := fun i =>
    (EuclideanSpace.proj i).continuous.measurable.comp measurable_snd
  have hm_w : Measurable (fun q : ℝ × V3 => w q.2) :=
    measurable_const.sub (measurable_const.mul (Real.continuous_cos.measurable.comp (hm_p 0)))
  have hm_exp : Measurable (fun q : ℝ × V3 => Real.exp (-t * q.1)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hm_E)
  have hm_norm2 : Measurable (fun q : ℝ × V3 => ‖q.2‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp measurable_snd

  have hint_E : Integrable (fun q : ℝ × V3 => q.1 * w q.2 * Real.exp (-t * q.1)) μ := by
    refine (hint_dom.const_mul 4).mono' ((hm_E.mul hm_w).mul hm_exp).aestronglyMeasurable ?_
    filter_upwards [hcone] with q hq
    have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hE0 (hw_nn q.2)) (Real.exp_pos _).le)]
    have h1 : q.1 * w q.2 ≤ 4 * (q.1 + q.1 ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hw_le q.2) hE0
      nlinarith [sq_nonneg q.1]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t * q.1)).le
    linarith [show 4 * (q.1 + q.1 ^ 2) * Real.exp (-t * q.1) =
      4 * ((q.1 + q.1 ^ 2) * Real.exp (-t * q.1)) by ring]
  have hint_p2 : Integrable (fun q : ℝ × V3 => (q.2 1) ^ 2 * w q.2 * Real.exp (-t * q.1)) μ := by
    refine (hint_dom.const_mul 4).mono' (((hm_p 1).pow_const 2 |>.mul hm_w).mul hm_exp).aestronglyMeasurable ?_
    filter_upwards [hcone] with q hq
    have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
    have hp2 : (q.2 1) ^ 2 ≤ q.1 ^ 2 :=
      (hcoord_sq q.2 1).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn q.2)) (Real.exp_pos _).le)]
    have h1 : (q.2 1) ^ 2 * w q.2 ≤ 4 * (q.1 + q.1 ^ 2) := by
      have := mul_le_mul hp2 (hw_le q.2) (hw_nn q.2) (sq_nonneg q.1)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t * q.1)).le
    linarith [show 4 * (q.1 + q.1 ^ 2) * Real.exp (-t * q.1) =
      4 * ((q.1 + q.1 ^ 2) * Real.exp (-t * q.1)) by ring]
  have hint_frac : ∀ i : Fin 3,
      Integrable (fun q : ℝ × V3 => ((q.2 i) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1)) μ := by
    intro i
    refine hint_E.mono'
      (((((hm_p i).pow_const 2 |>.div hm_norm2).mul hm_E).mul hm_w).mul hm_exp).aestronglyMeasurable ?_
    filter_upwards [hcone] with q hq
    have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hfrac_nn q.2 i) hE0) (hw_nn q.2)) (Real.exp_pos _).le)]
    have h1 := mul_le_mul_of_nonneg_right (hfrac_le q.2 i)
      (mul_nonneg (mul_nonneg hE0 (hw_nn q.2)) (Real.exp_pos (-t * q.1)).le)
    linarith [show ((q.2 i) ^ 2 / ‖q.2‖ ^ 2) * (q.1 * w q.2 * Real.exp (-t * q.1)) =
      ((q.2 i) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) by ring]

  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRn_ge1 : ∀ n : ℕ, 1 ≤ Rn n := fun n => by dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hRn_pos : ∀ n : ℕ, 0 < Rn n := fun n => by linarith [hRn_ge1 n]

  have hLHS_lim : Tendsto
      (fun n : ℕ => ∫ q : ℝ × V3,
        (χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2) + (Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2) *
          w q.2 * Real.exp (-t * q.1) ∂μ)
      atTop
      (𝓝 (∫ q : ℝ × V3, (q.1 - t * (q.2 1) ^ 2) * w q.2 * Real.exp (-t * q.1) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun q : ℝ × V3 => (4 * (1 + t + M)) * ((q.1 + q.1 ^ 2) * Real.exp (-t * q.1)))
      ?_ (hint_dom.const_mul _) ?_ ?_
    · intro n
      have hχn : Measurable (fun q : ℝ × V3 => χ (q.1 / Rn n)) :=
        hχ_meas.comp (hm_E.div_const _)
      have hχ'n : Measurable (fun q : ℝ × V3 => χ' (q.1 / Rn n)) :=
        hχ'_meas.comp (hm_E.div_const _)
      exact (((hχn.mul (hm_E.sub (measurable_const.mul ((hm_p 1).pow_const 2)))).add
        ((measurable_const.mul hχ'n).mul ((hm_p 1).pow_const 2))).mul hm_w |>.mul hm_exp).aestronglyMeasurable
    · intro n
      filter_upwards [hcone] with q hq
      have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
      have hp2 : (q.2 1) ^ 2 ≤ q.1 ^ 2 :=
        (hcoord_sq q.2 1).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)
      have hinv1 : (Rn n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hRn_ge1 n)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn q.2),
        abs_of_pos (Real.exp_pos (-t * q.1))]
      have hbrack : |χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2) +
          (Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2| ≤ (1 + t + M) * (q.1 + q.1 ^ 2) := by
        have ha : |χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2)| ≤ q.1 + t * q.1 ^ 2 := by
          rw [abs_mul]
          have h1 : |q.1 - t * (q.2 1) ^ 2| ≤ q.1 + t * q.1 ^ 2 := by
            calc |q.1 - t * (q.2 1) ^ 2|
                ≤ |q.1| + |t * (q.2 1) ^ 2| := abs_sub ..
              _ = q.1 + t * (q.2 1) ^ 2 := by
                  rw [abs_of_nonneg hE0, abs_of_nonneg (mul_nonneg ht.le (sq_nonneg _))]
              _ ≤ q.1 + t * q.1 ^ 2 := by linarith [mul_le_mul_of_nonneg_left hp2 ht.le]
          calc |χ (q.1 / Rn n)| * |q.1 - t * (q.2 1) ^ 2|
              ≤ 1 * (q.1 + t * q.1 ^ 2) := mul_le_mul (hχ_bd _) h1 (abs_nonneg _) zero_le_one
            _ = q.1 + t * q.1 ^ 2 := one_mul _
        have hb : |(Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2| ≤ M * q.1 ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hRn_pos n)), abs_of_nonneg (sq_nonneg (q.2 1))]
          have h1 : (Rn n)⁻¹ * |χ' (q.1 / Rn n)| ≤ 1 * M :=
            mul_le_mul hinv1 (hχ'_bd _) (abs_nonneg _) zero_le_one
          calc (Rn n)⁻¹ * |χ' (q.1 / Rn n)| * (q.2 1) ^ 2
              ≤ (1 * M) * q.1 ^ 2 := mul_le_mul h1 hp2 (sq_nonneg _) (by positivity)
            _ = M * q.1 ^ 2 := by ring
        calc |χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2) + (Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2|
            ≤ |χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2)| +
              |(Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2| := abs_add_le ..
          _ ≤ (q.1 + t * q.1 ^ 2) + M * q.1 ^ 2 := add_le_add ha hb
          _ ≤ (1 + t + M) * (q.1 + q.1 ^ 2) := by nlinarith [sq_nonneg q.1]
      have hmul := mul_le_mul hbrack (hw_le q.2) (hw_nn q.2) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-t * q.1)).le
      linarith [show (1 + t + M) * (q.1 + q.1 ^ 2) * 4 * Real.exp (-t * q.1) =
        4 * (1 + t + M) * ((q.1 + q.1 ^ 2) * Real.exp (-t * q.1)) by ring]
    · filter_upwards [hcone] with q hq
      have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
      have hχ_ev : ∀ᶠ n : ℕ in atTop, χ (q.1 / Rn n) = 1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt q.1
        filter_upwards [eventually_ge_atTop N] with n hn
        refine hχ_one _ (div_nonneg hE0 (hRn_pos n).le) ?_
        rw [div_le_one (hRn_pos n)]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [Rn]; linarith
      have hterm1 : Tendsto (fun n : ℕ => χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2))
          atTop (𝓝 (q.1 - t * (q.2 1) ^ 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ_ev] with n hn; rw [hn, one_mul]
      have hterm2 : Tendsto (fun n : ℕ => (Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2)
          atTop (𝓝 0) := by
        have hinv0 : Tendsto (fun n : ℕ => (Rn n)⁻¹ * (M * (q.2 1) ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using h1.mul_const (M * (q.2 1) ^ 2)
        refine squeeze_zero_norm (fun n => ?_) hinv0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hRn_pos n)),
          abs_of_nonneg (sq_nonneg (q.2 1))]
        have h1 := mul_le_mul_of_nonneg_left (hχ'_bd (q.1 / Rn n)) (inv_pos.mpr (hRn_pos n)).le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (q.2 1))
        linarith [show (Rn n)⁻¹ * M * (q.2 1) ^ 2 = (Rn n)⁻¹ * (M * (q.2 1) ^ 2) by ring]
      have hsum := hterm1.add hterm2
      rw [add_zero] at hsum
      exact (hsum.mul_const (w q.2)).mul_const (Real.exp (-t * q.1))

  have hRHS_lim : Tendsto
      (fun n : ℕ => -4 * ∫ q : ℝ × V3,
        χ (q.1 / Rn n) * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ)
      atTop
      (𝓝 (-4 * ∫ q : ℝ × V3,
        ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ)) := by
    refine Tendsto.const_mul (-4 : ℝ) ?_
    refine tendsto_integral_of_dominated_convergence
      (bound := fun q : ℝ × V3 => q.1 * w q.2 * Real.exp (-t * q.1))
      ?_ hint_E ?_ ?_
    · intro n
      have hχn : Measurable (fun q : ℝ × V3 => χ (q.1 / Rn n)) := hχ_meas.comp (hm_E.div_const _)
      exact ((((hχn.mul (((hm_p 1).pow_const 2).div hm_norm2)).mul hm_E).mul hm_w).mul hm_exp).aestronglyMeasurable
    · intro n
      filter_upwards [hcone] with q hq
      have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hfrac_nn q.2 1), abs_of_nonneg hE0, abs_of_nonneg (hw_nn q.2),
        abs_of_pos (Real.exp_pos (-t * q.1))]
      have h1 : |χ (q.1 / Rn n)| * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) ≤ 1 := by
        calc |χ (q.1 / Rn n)| * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)
            ≤ 1 * 1 := mul_le_mul (hχ_bd _) (hfrac_le q.2 1) (hfrac_nn q.2 1) zero_le_one
          _ = 1 := one_mul 1
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (mul_nonneg hE0 (hw_nn q.2)) (Real.exp_pos (-t * q.1)).le)
      linarith [show |χ (q.1 / Rn n)| * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * (q.1 * w q.2 * Real.exp (-t * q.1)) =
        |χ (q.1 / Rn n)| * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) by ring]
    · filter_upwards [hcone] with q hq
      have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
      obtain ⟨N, hN⟩ := exists_nat_gt q.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : χ (q.1 / Rn n) = 1 := hχ_one _ (div_nonneg hE0 (hRn_pos n).le) (by
        rw [div_le_one (hRn_pos n)]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [Rn]; linarith)
      rw [h1, one_mul]

  have heq_lim : ∫ q : ℝ × V3, (q.1 - t * (q.2 1) ^ 2) * w q.2 * Real.exp (-t * q.1) ∂μ =
      -4 * ∫ q : ℝ × V3, ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ := by
    have hfun : (fun n : ℕ => ∫ q : ℝ × V3,
        (χ (q.1 / Rn n) * (q.1 - t * (q.2 1) ^ 2) + (Rn n)⁻¹ * χ' (q.1 / Rn n) * (q.2 1) ^ 2) *
          w q.2 * Real.exp (-t * q.1) ∂μ) =
        fun n : ℕ => -4 * ∫ q : ℝ × V3,
          χ (q.1 / Rn n) * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ :=
      funext fun n => hEq54_R (Rn n) (hRn_ge1 n)
    rw [hfun] at hLHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim

  have hsplit_lhs : ∫ q : ℝ × V3, (q.1 - t * (q.2 1) ^ 2) * w q.2 * Real.exp (-t * q.1) ∂μ =
      (∫ q : ℝ × V3, q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) -
      t * ∫ q : ℝ × V3, (q.2 1) ^ 2 * w q.2 * Real.exp (-t * q.1) ∂μ := by
    have hrew : (fun q : ℝ × V3 => (q.1 - t * (q.2 1) ^ 2) * w q.2 * Real.exp (-t * q.1)) =
        fun q => q.1 * w q.2 * Real.exp (-t * q.1) -
          t * ((q.2 1) ^ 2 * w q.2 * Real.exp (-t * q.1)) := by ext q; ring
    rw [hrew, integral_sub hint_E (hint_p2.const_mul t), integral_const_mul]
  have hsplit_rhs : ∫ q : ℝ × V3, (1 + 4 * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ =
      (∫ q : ℝ × V3, q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) +
      4 * ∫ q : ℝ × V3, ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ := by
    have hrew : (fun q : ℝ × V3 => (1 + 4 * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.1 * w q.2 * Real.exp (-t * q.1)) =
        fun q => q.1 * w q.2 * Real.exp (-t * q.1) +
          4 * (((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1)) := by ext q; ring
    rw [hrew, integral_add hint_E ((hint_frac 1).const_mul 4), integral_const_mul]
  have hEq6 : t * ∫ q : ℝ × V3, (q.2 1) ^ 2 * w q.2 * Real.exp (-t * q.1) ∂μ =
      ∫ q : ℝ × V3, (1 + 4 * ((q.2 1) ^ 2 / ‖q.2‖ ^ 2)) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ := by
    rw [hsplit_rhs]; linarith [hsplit_lhs, heq_lim]
  refine ⟨hEq6, fun hsymm => ?_⟩

  have hsum_le : (∫ q : ℝ × V3, ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) +
      (∫ q : ℝ × V3, ((q.2 2) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) ∂μ) ≤
      ∫ q : ℝ × V3, q.1 * w q.2 * Real.exp (-t * q.1) ∂μ := by
    rw [← integral_add (hint_frac 1) (hint_frac 2)]
    refine integral_mono_ae ((hint_frac 1).add (hint_frac 2)) hint_E ?_
    filter_upwards [hcone] with q hq
    have hE0 : 0 ≤ q.1 := le_trans (norm_nonneg _) hq
    have h12 : (q.2 1) ^ 2 / ‖q.2‖ ^ 2 + (q.2 2) ^ 2 / ‖q.2‖ ^ 2 ≤ 1 := by
      by_cases hp : ‖q.2‖ = 0
      · simp [hp]
      · rw [← add_div, div_le_one (sq_pos_of_ne_zero hp)]
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (q.2 0)]
    have hmul := mul_le_mul_of_nonneg_right h12
      (mul_nonneg (mul_nonneg hE0 (hw_nn q.2)) (Real.exp_pos (-t * q.1)).le)
    linarith [show ((q.2 1) ^ 2 / ‖q.2‖ ^ 2 + (q.2 2) ^ 2 / ‖q.2‖ ^ 2) * (q.1 * w q.2 * Real.exp (-t * q.1)) =
      ((q.2 1) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) +
      ((q.2 2) ^ 2 / ‖q.2‖ ^ 2) * q.1 * w q.2 * Real.exp (-t * q.1) by ring]
  rw [hEq6, hsplit_rhs]
  linarith

end YMMassGap.StressBoostAnalytic
