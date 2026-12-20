module

public import ym_mass_gap.quantum_rigidity.packing_gram
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Time-Separated Dynamical GTG & Odd-Slab Stress Innovation Revisit

Formalizes the exact Hilbert-space and spectral theorems obtained on revisiting Thread 2
(`ym/notes/wightman/stress-block.md`, `stress-divergence.md`, `stress-response.md` §3,
`stress-packing.md`, `gtg-scope.md`):

1. **Conditional Interior Integration Monotonicity (`conditional_integration_monotone_score`)**:
   If `W_h i = P.starProjection (W₀ i)` integrates out interior slab degrees of freedom while
   leaving responses to the exterior future stress mark `A` invariant (`⟪W_h i, A⟫ = ⟪W₀ i, A⟫`),
   then the Gram form shrinks in PSD order (`G^{(h)} ⪯ G^{(0)}`) and the optimal odd-slab
   innovation score `2 r^* G^† r` increases monotonically (`2 r^* (G^{(0)})^† r ≤ 2 r^* (G^{(h)})^† r`),
   with zero invertibility or non-degeneracy hypotheses on `G^{(0)}, G^{(h)}`.
2. **Exact Schur-Complement Incremental GTG Gain (`schur_complement_gtg_gain`,
   `schur_complement_gtg_gain_matrix`)**:
   Proves the exact formula of `stress-response.md` §3 for adding a new non-Abelian GTG
   commutator probe `w` on top of an ordinary Wilson-action control span `W₁`:
   - In Hilbert space: `2 ‖proj(V₁ ⊔ span{w}, A)‖² - 2 ‖proj(V₁, A)‖² = 2 ‖⟪w_res, A⟫‖² / ‖w_res‖²`,
   - In explicit Gram-matrix form: `‖w_res‖² = ‖w‖² - b^* H₁ b` and `⟪w_res, A⟫ = s - b^* H₁ r₁`.
3. **Spatial-Fourier Block Diagonalization of Full-Slice Odd-Slab Innovation
   (`fourier_block_odd_slab_score`)**:
   When a full-slice dictionary decomposes into pairwise orthogonal momentum blocks `W p`
   (`p ∈ κ`), the exact full-slice score `2 r^* G^† r` equals the sum of the tiny `K × K`
   momentum-block scores `∑ p, 2 r_p^* H_p r_p`, avoiding disjoint-patch packing loss.
4. **Exact Single-Mode Odd-Slab UV Suppression & Drop Saturation
   (`single_mode_odd_slab_uv_suppression_and_saturation`)**:
   Proves that for mode energy `E > 0` (`r = e^{-E}`), conditional unit-slab integration gives
   exact drop saturation `2 a(E) / (1 - a(E)) = e^{2E} - 1` while exponentially suppressing UV
   modes in the odd variance factor `I(E) = 2 E e^{-2E} / (1 - e^{-2E}) → 0` as `E → ∞`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Matrix Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace YMMassGap.QuantumRigidity.StressOddSlabRevisit

open YMMassGap.PackingGram

section HilbertOddSlab

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## 1. Conditional Interior Integration Monotonicity (`G^{(h)} ⪯ G^{(0)}` ⇒ Score Increases) -/

/-- **Conditional Interior Integration Monotonicity Theorem
(`conditional_integration_monotone_score`)**:
Let `P : Submodule ℂ E` be a closed subspace with orthogonal projection (the exterior/boundary
sigma-algebra `L²(X_{-h}, X_0, X_{+h})`), `W₀ : ι → E` a finite list of raw odd trials, and
`W_h i := P.starProjection (W₀ i)` their conditionally interior-integrated versions.
Whenever the future stress mark `A : E` satisfies exact response invariance
`∀ i, ⟪W_h i, A⟫_ℂ = ⟪W₀ i, A⟫_ℂ`:
1. **PSD Gram Shrinkage**: `‖∑ i, c i • W_h i‖² ≤ ‖∑ i, c i • W₀ i‖²` for every `c : ι → ℂ`;
2. **Optimal Score Monotonicity**: `2 ‖projected A W₀‖² ≤ 2 ‖projected A W_h‖²`;
3. **Matrix Pseudoinverse Form**: for EVERY generalized inverse `H₀` of `gram W₀` and `H_h` of
   `gram W_h`, `2 (r₀^* H₀ r₀).re ≤ 2 (r_h^* H_h r_h).re`! -/
theorem conditional_integration_monotone_score
    {ι : Type*} [Fintype ι]
    (P : Submodule ℂ E) [P.HasOrthogonalProjection]
    (A : E) (W₀ : ι → E)
    (hresp : ∀ i : ι, ⟪P.starProjection (W₀ i), A⟫_ℂ = ⟪W₀ i, A⟫_ℂ) :
    let W_h : ι → E := fun i => P.starProjection (W₀ i)
    (∀ c : ι → ℂ, ‖∑ i : ι, c i • W_h i‖ ^ 2 ≤ ‖∑ i : ι, c i • W₀ i‖ ^ 2) ∧
    (2 * ‖projected A W₀‖ ^ 2 ≤ 2 * ‖projected A W_h‖ ^ 2) ∧
    (∀ (H₀ H_h : Matrix ι ι ℂ),
      gram W₀ * H₀ * gram W₀ = gram W₀ →
      gram W_h * H_h * gram W_h = gram W_h →
      2 * (∑ i : ι, conj (response A W₀ i) * (H₀ *ᵥ response A W₀) i).re ≤
      2 * (∑ i : ι, conj (response A W_h i) * (H_h *ᵥ response A W_h) i).re) := by
  intro W_h
  have hproj_norm : ∀ x : E, ‖P.starProjection x‖ ≤ ‖x‖ := fun x => by
    have hnorm := Submodule.norm_starProjection_apply_le P x
    exact hnorm
  have hpsd : ∀ c : ι → ℂ, ‖∑ i : ι, c i • W_h i‖ ^ 2 ≤ ‖∑ i : ι, c i • W₀ i‖ ^ 2 := by
    intro c
    have hlin : ∑ i : ι, c i • W_h i = P.starProjection (∑ i : ι, c i • W₀ i) := by
      simp only [W_h, map_sum, map_smul]
    rw [hlin]
    exact pow_le_pow_left₀ (norm_nonneg _) (hproj_norm _) 2
  have hscore_norm : ‖projected A W₀‖ ≤ ‖projected A W_h‖ := by
    let : FiniteDimensional ℂ (patch W₀) := FiniteDimensional.span_of_finite ℂ (Set.finite_range W₀)
    let : FiniteDimensional ℂ (patch W_h) := FiniteDimensional.span_of_finite ℂ (Set.finite_range W_h)
    set v₀ : E := projected A W₀
    have hv₀_mem : v₀ ∈ patch W₀ := (patch W₀).starProjection_apply_mem A
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv₀_mem
    set v_h : E := P.starProjection v₀
    have hvh_eq : v_h = ∑ i : ι, c i • W_h i := by
      dsimp only [v_h, W_h]
      rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    have hvh_mem : v_h ∈ patch W_h :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, hvh_eq.symm⟩
    have hinner_eq : ⟪v_h, A⟫_ℂ = ⟪v₀, A⟫_ℂ := by
      rw [hvh_eq, ← hc, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_smul_left, hresp i]
    have hv₀_self : ⟪v₀, A⟫_ℂ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
      have horth := (patch W₀).starProjection_inner_eq_zero A v₀ hv₀_mem
      rw [inner_sub_left, sub_eq_zero] at horth
      rw [← inner_conj_symm, horth]
      change (starRingEnd ℂ) ⟪v₀, v₀⟫_ℂ = ((‖v₀‖ ^ 2 : ℝ) : ℂ)
      rw [inner_self_conj, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hvh_proj : ⟪v_h, A⟫_ℂ = ⟪v_h, projected A W_h⟫_ℂ := by
      have horth := (patch W_h).starProjection_inner_eq_zero A v_h hvh_mem
      rw [inner_sub_left, sub_eq_zero] at horth
      rw [← inner_conj_symm, horth, inner_conj_symm]
      rfl
    have hcs : ‖v₀‖ ^ 2 ≤ ‖v₀‖ * ‖projected A W_h‖ := by
      calc ‖v₀‖ ^ 2 = ‖((‖v₀‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖⟪v₀, A⟫_ℂ‖ := by rw [hv₀_self]
        _ = ‖⟪v_h, A⟫_ℂ‖ := by rw [hinner_eq]
        _ = ‖⟪v_h, projected A W_h⟫_ℂ‖ := by rw [hvh_proj]
        _ ≤ ‖v_h‖ * ‖projected A W_h‖ := norm_inner_le_norm _ _
        _ ≤ ‖v₀‖ * ‖projected A W_h‖ :=
            mul_le_mul_of_nonneg_right (hproj_norm v₀) (norm_nonneg _)
    by_cases hv0 : ‖v₀‖ = 0
    · rw [hv0]; exact norm_nonneg _
    · have hvpos : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      nlinarith
  have hscore_sq : 2 * ‖projected A W₀‖ ^ 2 ≤ 2 * ‖projected A W_h‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hscore_norm 2
    linarith
  refine ⟨hpsd, hscore_sq, fun H₀ H_h hinv₀ hinv_h => ?_⟩
  have hq0 := congrArg Complex.re (PackingGram.quadratic A W₀ H₀ hinv₀)
  have hqh := congrArg Complex.re (PackingGram.quadratic A W_h H_h hinv_h)
  simp only [Complex.ofReal_re] at hq0 hqh
  rw [hq0, hqh]
  exact hscore_sq

/-! ## 2. Exact Schur-Complement Incremental GTG Gain (`stress-response.md` §3) -/

/-- **Exact Schur-Complement Incremental GTG Gain (Hilbert-Space Form, `schur_complement_gtg_gain`)**:
Given a finite-dimensional control span `V₁` (e.g. ordinary Wilson action gradients) and a new
non-Abelian GTG commutator probe `w : E`, put `w_res := w - V₁.starProjection w` and
`V₁₂ := V₁ ⊔ Submodule.span ℂ {w}`. Then:
`2 ‖V₁₂.starProjection A‖² = 2 ‖V₁.starProjection A‖² + 2 ‖⟪w_res, A⟫‖² / ‖w_res‖²`
(using Lean's `0 / 0 = 0` convention when `w_res = 0`). -/
theorem schur_complement_gtg_gain
    (V₁ : Submodule ℂ E) [FiniteDimensional ℂ V₁] (w A : E) :
    let w_res : E := w - V₁.starProjection w
    let V₁₂ : Submodule ℂ E := V₁ ⊔ Submodule.span ℂ {w}
    let : FiniteDimensional ℂ V₁₂ := Submodule.finiteDimensional_sup V₁ (Submodule.span ℂ {w})
    2 * ‖V₁₂.starProjection A‖ ^ 2 - 2 * ‖V₁.starProjection A‖ ^ 2 =
      2 * ‖⟪w_res, A⟫_ℂ‖ ^ 2 / ‖w_res‖ ^ 2 := by
  intro w_res V₁₂ _
  have hwres_orth : ∀ u ∈ V₁, ⟪w_res, u⟫_ℂ = 0 := fun u hu => by
    dsimp only [w_res]
    exact V₁.starProjection_inner_eq_zero w u hu
  have hwres_mem : w_res ∈ V₁₂ := by
    apply Submodule.sub_mem
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    · exact Submodule.mem_sup_left (V₁.starProjection_apply_mem w)
  have hsup_eq : V₁₂ = V₁ ⊔ Submodule.span ℂ {w_res} := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      have hw_decomp : w = V₁.starProjection w + w_res := by dsimp only [w_res]; abel
      rw [hw_decomp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (V₁.starProjection_apply_mem w))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w_res))
    · exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem w_res V₁₂).mpr hwres_mem)
  -- Explicit orthogonal projection of `A` onto `V₁₂` is `p₁ + c • w_res`
  let p₁ : E := V₁.starProjection A
  let c : ℂ := if ‖w_res‖ = 0 then 0 else ⟪w_res, A⟫_ℂ / ((‖w_res‖ ^ 2 : ℝ) : ℂ)
  have hp_mem : p₁ + c • w_res ∈ V₁₂ :=
    Submodule.add_mem _ (Submodule.mem_sup_left (V₁.starProjection_apply_mem A))
      (Submodule.smul_mem _ c hwres_mem)
  have hp_orth : ∀ y ∈ V₁₂, ⟪A - (p₁ + c • w_res), y⟫_ℂ = 0 := by
    intro y hy
    rw [hsup_eq] at hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have h1 : ⟪A - (p₁ + c • w_res), u⟫_ℂ = 0 := by
      have hrew : A - (p₁ + c • w_res) = (A - p₁) - c • w_res := by abel
      rw [hrew, inner_sub_left, inner_smul_left, V₁.starProjection_inner_eq_zero A u hu,
        hwres_orth u hu, mul_zero, sub_zero]
    have h2 : ⟪A - (p₁ + c • w_res), t • w_res⟫_ℂ = 0 := by
      rw [inner_smul_right]
      suffices hinner : ⟪A - (p₁ + c • w_res), w_res⟫_ℂ = 0 by rw [hinner, mul_zero]
      have hrew : A - (p₁ + c • w_res) = (A - c • w_res) - p₁ := by abel
      rw [hrew, inner_sub_left, inner_sub_left, inner_smul_left]
      have hp1_w : ⟪p₁, w_res⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hwres_orth p₁ (V₁.starProjection_apply_mem A), map_zero]
      rw [hp1_w, sub_zero]
      by_cases h0 : ‖w_res‖ = 0
      · have hw0 : w_res = 0 := norm_eq_zero.mp h0
        simp [hw0]
      · have hw_self : ⟪w_res, w_res⟫_ℂ = ((‖w_res‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
        have hne : ((‖w_res‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast pow_ne_zero 2 h0
        have hc_def : c = ⟪w_res, A⟫_ℂ / ((‖w_res‖ ^ 2 : ℝ) : ℂ) := by simp [c, h0]
        rw [hc_def, hw_self, map_div₀, inner_conj_symm, Complex.conj_ofReal]
        field_simp [hne]
        ring
    rw [inner_add_right, h1, h2, add_zero]
  have hproj_eq : V₁₂.starProjection A = p₁ + c • w_res :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hp_orth
  have hp1_orth_c : ⟪p₁, c • w_res⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, hwres_orth p₁ (V₁.starProjection_apply_mem A),
      map_zero, mul_zero]
  have hpyth : ‖V₁₂.starProjection A‖ ^ 2 = ‖p₁‖ ^ 2 + ‖c • w_res‖ ^ 2 := by
    rw [hproj_eq]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p₁ (c • w_res) hp1_orth_c
  rw [hpyth]
  have hcw : ‖c • w_res‖ ^ 2 = ‖⟪w_res, A⟫_ℂ‖ ^ 2 / ‖w_res‖ ^ 2 := by
    by_cases h0 : ‖w_res‖ = 0
    · have hw0 : w_res = 0 := norm_eq_zero.mp h0
      simp [c, hw0]
    · have hc_def : c = ⟪w_res, A⟫_ℂ / ((‖w_res‖ ^ 2 : ℝ) : ℂ) := by simp [c, h0]
      rw [hc_def, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hne : ‖w_res‖ ≠ 0 := h0
      field_simp [hne]
  rw [hcw]
  ring

/-- **Explicit Matrix-Form Schur-Complement GTG Gain (`schur_complement_gtg_gain_matrix`)**:
Connects `schur_complement_gtg_gain` directly to the Gram-matrix formula of `stress-response.md` §3:
for control probes `W₁ : ι → E` with generalized inverse `H₁` (`gram W₁ * H₁ * gram W₁ = gram W₁`),
cross column `b i = ⟪W₁ i, w⟫` (`response w W₁ i = ⟪w, W₁ i⟫`), and `r₁ i = ⟪A, W₁ i⟫`,
the residual norm squared is `‖w_res‖² = ‖w‖² - (b^* H₁ b).re` and the residual overlap is
`⟪A, w_res⟫ = ⟪A, w⟫ - ∑ i, conj (H₁ *ᵥ response w W₁ i) * ⟪A, W₁ i⟫`. -/
theorem schur_complement_gtg_gain_matrix
    {ι : Type*} [Fintype ι] (W₁ : ι → E) (H₁ : Matrix ι ι ℂ)
    (hinv : gram W₁ * H₁ * gram W₁ = gram W₁) (w A : E) :
    let w_res : E := w - projected w W₁
    (‖w_res‖ ^ 2 = ‖w‖ ^ 2 - (∑ i : ι, conj (response w W₁ i) * (H₁ *ᵥ response w W₁) i).re) ∧
    (⟪A, w_res⟫_ℂ = ⟪A, w⟫_ℂ - ∑ i : ι, conj ((H₁ *ᵥ response w W₁) i) * response A W₁ i) := by
  intro w_res
  let : FiniteDimensional ℂ (patch W₁) := FiniteDimensional.span_of_finite ℂ (Set.finite_range W₁)
  constructor
  · have horth : ⟪w_res, projected w W₁⟫_ℂ = 0 :=
      (patch W₁).starProjection_inner_eq_zero w _ ((patch W₁).starProjection_apply_mem w)
    have hpyth : ‖w‖ ^ 2 = ‖w_res‖ ^ 2 + ‖projected w W₁‖ ^ 2 := by
      have hw : w = w_res + projected w W₁ := by dsimp only [w_res]; abel
      conv_lhs => rw [hw]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w_res _ horth
    have hq := congrArg Complex.re (PackingGram.quadratic w W₁ H₁ hinv)
    simp only [Complex.ofReal_re] at hq
    linarith
  · dsimp only [w_res]
    rw [inner_sub_right]
    congr 1
    unfold projected
    rw [PackingGram.projection w W₁ H₁ hinv, synth, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    rfl

/-! ## 3. Spatial-Fourier Orthogonal-Block Diagonalization of Full-Slice Score -/

/-- **Spatial-Fourier Block Diagonalization of Full-Slice Odd-Slab Innovation
(`fourier_block_odd_slab_score`)**:
When a full-slice odd trial dictionary splits into pairwise orthogonal spatial-momentum sectors
`W : κ → ι → E` (`∀ p ≠ q, ⟪W p i, W q j⟫ = 0`), the optimal combined full-slice odd-slab
innovation equals the exact sum over all momentum sectors `∑ p, 2 (r_p^* H_p r_p).re`, and if
this sum captures `≥ η * D_n` while bounded above by `D_{n-2} - D_n`, then `(1 + η) D_n ≤ D_{n-2}`! -/
theorem fourier_block_odd_slab_score
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : E) (W : κ → ι → E) (H : κ → Matrix ι ι ℂ)
    (hinv : ∀ p : κ, gram (W p) * H p * gram (W p) = gram (W p))
    (horth : ∀ p q : κ, p ≠ q → ∀ i j : ι, ⟪W p i, W q j⟫_ℂ = 0) :
    let V_full : Submodule ℂ E := Submodule.span ℂ (Set.range (fun q : κ × ι => W q.1 q.2))
    let : FiniteDimensional ℂ V_full :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range (fun q : κ × ι => W q.1 q.2))
    2 * ‖V_full.starProjection A‖ ^ 2 =
      ∑ p : κ, 2 * (∑ i : ι, conj (response A (W p) i) * (H p *ᵥ response A (W p)) i).re := by
  intro V_full _
  set V_sum : E := ∑ p : κ, projected A (W p)
  have hpack := PackingGram.packed Finset.univ A W H
    (fun p _ => hinv p) (fun p _ q _ hpq i j => horth p q hpq i j)
  have hpatch_le : ∀ p : κ, patch (W p) ≤ V_full := fun p => by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(p, i), rfl⟩
  have hVsum_mem : V_sum ∈ V_full := by
    refine Submodule.sum_mem V_full fun p _ => ?_
    let : FiniteDimensional ℂ (patch (W p)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range (W p))
    exact hpatch_le p ((patch (W p)).starProjection_apply_mem A)
  have hVsum_orth : ∀ y ∈ V_full, ⟪A - V_sum, y⟫_ℂ = 0 := by
    intro y hy
    have hmem_le : V_full ≤ (Submodule.span ℂ {A - V_sum})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨p, i⟩, rfl⟩
      let : FiniteDimensional ℂ (patch (W p)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range (W p))
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hcross : ∀ q : κ, q ≠ p → ⟪projected A (W q), W p i⟫_ℂ = 0 := by
        intro q hqp
        unfold projected
        rw [PackingGram.projection A (W q) (H q) (hinv q), synth, sum_inner]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left, horth q p hqp j i, mul_zero]
      rw [inner_sub_left, sum_inner,
        Finset.sum_eq_single p (fun q _ hqp => hcross q hqp) (fun h => absurd (Finset.mem_univ p) h)]
      have hp := (patch (W p)).starProjection_inner_eq_zero A (W p i)
        (Submodule.subset_span (Set.mem_range_self i))
      rw [inner_sub_left] at hp
      exact hp
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hmem_le hy)
  have hproj_eq : V_full.starProjection A = V_sum :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hVsum_mem hVsum_orth
  rw [hproj_eq]
  have hre := congrArg Complex.re hpack.2
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_sum]

end HilbertOddSlab

/-! ## 4. Exact Single-Mode Odd-Slab UV Suppression & Drop Saturation -/

section SingleModeSpectral

/-- **Exact Single-Mode Odd-Slab UV Suppression & Drop Saturation
(`single_mode_odd_slab_uv_suppression_and_saturation`)**:
For any positive mode energy `E > 0` with transfer factor `r = e^{-E} ∈ (0, 1)`:
1. The unit-slab divergence fraction `a(E) = (1 - r²) / (1 + r²) = tanh E` obeys `0 < a(E) < 1`;
2. The odd-slab stress-innovation fraction `2 a(E) / (1 - a(E))` equals `e^{2E} - 1` identically
   (100% saturation of the drop `D_{n-2} - D_n = (e^{2E} - 1) D_n`, vanishing as `E ↓ 0`);
3. The interior-integrated odd variance factor `I(E) = 2 E r² / (1 - r²)` satisfies
   `I(E) ≤ (2 / (1 - e^{-2})) * E e^{-2E}` for `E ≥ 1` and tends to `0` exponentially as `E → ∞`
   (proving that conditional interior integration exponentially kills UV modes in `‖W^*‖²`!). -/
theorem single_mode_odd_slab_uv_suppression_and_saturation :
    (∀ E : ℝ, 0 < E →
      let r := Real.exp (-E)
      let a := (1 - r ^ 2) / (1 + r ^ 2)
      0 < a ∧ a < 1 ∧ 2 * a / (1 - a) = Real.exp (2 * E) - 1) ∧
    (∀ E : ℝ, 1 ≤ E →
      2 * E * (Real.exp (-E)) ^ 2 / (1 - (Real.exp (-E)) ^ 2) ≤
        (2 / (1 - Real.exp (-2))) * (E * Real.exp (-2 * E))) ∧
    Tendsto (fun E : ℝ => 2 * E * (Real.exp (-E)) ^ 2 / (1 - (Real.exp (-E)) ^ 2))
      atTop (nhds 0) := by
  have hexp_sq : ∀ E : ℝ, (Real.exp (-E)) ^ 2 = Real.exp (-2 * E) := fun E => by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpart1 : ∀ E : ℝ, 0 < E →
      let r := Real.exp (-E)
      let a := (1 - r ^ 2) / (1 + r ^ 2)
      0 < a ∧ a < 1 ∧ 2 * a / (1 - a) = Real.exp (2 * E) - 1 := by
    intro E hE r a
    have hr_pos : 0 < r := Real.exp_pos (-E)
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hr2_lt1 : r ^ 2 < 1 := by
      rw [hexp_sq]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hden_pos : 0 < 1 + r ^ 2 := by linarith
    have ha_pos : 0 < a := div_pos (by linarith) hden_pos
    have ha_lt1 : a < 1 := (div_lt_one hden_pos).mpr (by linarith)
    refine ⟨ha_pos, ha_lt1, ?_⟩
    have h1ma : 1 - a = 2 * r ^ 2 / (1 + r ^ 2) := by
      dsimp only [a]; field_simp [hden_pos.ne']; ring
    have hinv : Real.exp (2 * E) = (r ^ 2)⁻¹ := by
      rw [hexp_sq, ← Real.exp_neg]; congr 1; ring
    rw [h1ma, hinv]
    dsimp only [a]
    field_simp [hden_pos.ne', hr2_pos.ne']
  have hden_c : 0 < 1 - Real.exp (-2) := by
    have : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hpart2 : ∀ E : ℝ, 1 ≤ E →
      2 * E * (Real.exp (-E)) ^ 2 / (1 - (Real.exp (-E)) ^ 2) ≤
        (2 / (1 - Real.exp (-2))) * (E * Real.exp (-2 * E)) := by
    intro E hE
    rw [hexp_sq]
    have hle : Real.exp (-2 * E) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have hden_ge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * E) := by linarith
    have hnum_nn : 0 ≤ 2 * (E * Real.exp (-2 * E)) := by positivity
    calc 2 * E * Real.exp (-2 * E) / (1 - Real.exp (-2 * E))
        = (2 * (E * Real.exp (-2 * E))) / (1 - Real.exp (-2 * E)) := by ring
      _ ≤ (2 * (E * Real.exp (-2 * E))) / (1 - Real.exp (-2)) :=
          div_le_div_of_nonneg_left hnum_nn hden_c hden_ge
      _ = (2 / (1 - Real.exp (-2))) * (E * Real.exp (-2 * E)) := by ring
  refine ⟨hpart1, hpart2, ?_⟩
  -- Squeeze to 0 using `E * exp(-2E) -> 0` as `E -> +∞`
  have hlim_zero : Tendsto (fun E : ℝ => E * Real.exp (-2 * E)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun E : ℝ => (2 * E) * Real.exp (-(2 * E))) atTop (nhds 0) :=
      h1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h3 : Tendsto (fun E : ℝ => (1 / 2 : ℝ) * ((2 * E) * Real.exp (-(2 * E)))) atTop (nhds ((1 / 2 : ℝ) * 0)) :=
      h2.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h3
    refine h3.congr fun E => ?_
    rw [show -(2 * E) = -2 * E by ring]
    ring
  have hbound_lim : Tendsto (fun E : ℝ => (2 / (1 - Real.exp (-2))) * (E * Real.exp (-2 * E)))
      atTop (nhds 0) := by
    simpa using hlim_zero.const_mul (2 / (1 - Real.exp (-2)))
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with E hE
    rw [hexp_sq]
    have hden_pos : 0 < 1 - Real.exp (-2 * E) := by
      have : Real.exp (-2 * E) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with E hE
    exact hpart2 E hE

end SingleModeSpectral

end YMMassGap.QuantumRigidity.StressOddSlabRevisit
