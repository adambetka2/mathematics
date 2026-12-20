module

public import gromov.local_decomp.flat_germ_one
public import gromov.local_decomp.flat_germ_two
public import gromov.local_decomp.free_flat_germ
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
Local `C^∞` isometric embeddings in Euclidean space `ℝ^q` (Gromov p. 47):
given ANY regular flat smooth isometric germ `f₀ : (Bⁿ, δ) → ℝ^q`, spectral
diagonalization + rescaling + bump cutoff + `Gromov.Nash.localized` yields a
local `C^∞` isometric embedding of EVERY smooth Riemannian metric germ `g` near
`0 ∈ ℝⁿ` — with NO curvature nondegeneracy assumptions (including vanishing or
sign-changing curvature).

Unconditional corollaries:
- `local_isometric_embedding_one`: every 1D smooth metric embeds locally in `ℝ²`.
- `local_isometric_embedding_two`: every 2D smooth metric (including degenerate
  Gaussian curvature) embeds locally in `ℝ⁴` (`s₂ + 1`).
- `local_isometric_embedding_free`: every `n`-D smooth metric embeds locally in
  `ℝ^{s_n + n}` for all `n`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology
open Gromov Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.LocalEmbed

-- ============================================================================
-- Part 1: Spectral diagonalization of a positive-definite symmetric matrix
-- ============================================================================

/-- Spectral congruence: any positive-definite symmetric `n × n` real matrix `M`
admits a continuous linear automorphism `A : R n ≃L[ℝ] R n` pulling `M` back to
the identity matrix `Torus.flatMetric n`. -/
lemma exists_congruence_flat {n : ℕ} {M : Mat n}
    (hSymm : ∀ i j, M i j = M j i)
    (hPos : ∀ v : R n, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j * M i j) :
    ∃ A : R n ≃L[ℝ] R n,
      ∀ i j, ∑ a, ∑ b, A (basisVector i) a * A (basisVector j) b * M a b =
        Torus.flatMetric n i j := by
  let M' : Matrix (Fin n) (Fin n) ℝ := Matrix.of M
  have hHerm : M'.IsHermitian := by
    ext i j
    simp [M', Matrix.conjTranspose_apply, hSymm j i]
  let ev : Fin n → EuclideanSpace ℝ (Fin n) := fun i => hHerm.eigenvectorBasis i
  let lam : Fin n → ℝ := fun i => hHerm.eigenvalues i
  have hev_ne (i : Fin n) : (⇑(ev i) : R n) ≠ 0 := by
    intro h0
    have hnorm : ‖ev i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hev0 : ev i = 0 := by
      ext a
      exact congrFun h0 a
    rw [hev0, norm_zero] at hnorm
    norm_num at hnorm
  have hlam_pos (i : Fin n) : 0 < lam i := by
    have heq := hHerm.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heq
    have hquad : dotProduct (⇑(ev i)) (M' *ᵥ ⇑(ev i)) =
        ∑ a : Fin n, ∑ b : Fin n, (ev i) a * (ev i) b * M a b := by
      simp only [dotProduct, Matrix.mulVec, M', Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    dsimp only [lam]
    rw [heq, hquad]
    exact hPos (⇑(ev i)) (hev_ne i)
  let scale : Fin n → ℝ := fun i => (Real.sqrt (lam i))⁻¹
  have hscale_ne (i : Fin n) : scale i ≠ 0 := by
    unfold scale
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i)))
  let L : R n →ₗ[ℝ] R n :=
    { toFun := fun w a => ∑ i : Fin n, w i * scale i * (ev i) a
      map_add' := fun w₁ w₂ => by
        funext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        funext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hL_basis (i : Fin n) (a : Fin n) : L (basisVector i) a = scale i * (ev i) a := by
    change ∑ k : Fin n, basisVector i k * scale k * (ev k) a = scale i * (ev i) a
    rw [Finset.sum_eq_single i]
    · simp [basisVector]
    · intro k _ hki; simp [basisVector, Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hsum_ev : ∑ i : Fin n, (w i * scale i) • ev i = 0 := by
      ext a
      have ha := congrFun hw a
      change (∑ i : Fin n, w i * scale i * (ev i) a) = 0 at ha
      simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using ha
    have hind := hHerm.eigenvectorBasis.orthonormal.linearIndependent
    have hcoeff : ∀ i : Fin n, w i * scale i = 0 :=
      Fintype.linearIndependent_iff.mp hind (fun i => w i * scale i) hsum_ev
    funext i
    exact (mul_eq_zero.mp (hcoeff i)).resolve_right (hscale_ne i)
  let A : R n ≃L[ℝ] R n := (LinearEquiv.ofInjectiveEndo L hL_inj).toContinuousLinearEquiv
  have hA_basis (i : Fin n) (a : Fin n) : A (basisVector i) a = scale i * (ev i) a := by
    change (LinearEquiv.ofInjectiveEndo L hL_inj) (basisVector i) a = _
    rw [LinearEquiv.coe_ofInjectiveEndo]
    exact hL_basis i a
  refine ⟨A, fun i j => ?_⟩
  simp_rw [hA_basis]
  have hdot : (∑ a : Fin n, ∑ b : Fin n, (scale i * (ev i) a) * (scale j * (ev j) b) * M a b) =
      scale i * scale j * dotProduct (⇑(ev i)) (M' *ᵥ ⇑(ev j)) := by
    simp only [dotProduct, Matrix.mulVec, M', Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hdot]
  have hmulvec : M' *ᵥ ⇑(ev j) = lam j • ⇑(ev j) := hHerm.mulVec_eigenvectorBasis j
  rw [hmulvec, dotProduct_smul, smul_eq_mul]
  have horth : dotProduct (⇑(ev i)) (⇑(ev j)) = if i = j then 1 else 0 := by
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (ev i) (ev j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal i j
    rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    exact dotProduct_comm _ _
  rw [horth]
  by_cases hij : i = j
  · subst hij
    simp only [Torus.flatMetric, ↓reduceIte, mul_one]
    unfold scale
    have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (le_of_lt (hlam_pos i))
    have hne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
    field_simp
    rw [hsq]
  · simp [Torus.flatMetric, hij]

-- ============================================================================
-- Part 2: Bump cutoff + rescaling yields arbitrarily C^s-small compactly supported increments
-- ============================================================================

/-- Given any smooth germ `h : R n → F` at `0` (`Reg h 0`) with `h 0 = 0`, radius `r₀ > 0`,
order `s : ℕ`, and tolerance `η > 0`, there exists `ε > 0` and a globally smooth
cutoff-rescaled increment `e : R n → F` such that:
- `Off (closedBall 0 (r₀ / 2)) e`
- `Small s e η`
- `e y = h (ε • y)` for all `y ∈ closedBall 0 (r₀ / 4)`
- `e y` is a scalar multiple of `h (ε • y)` everywhere (preserving symmetry!). -/
lemma small_bump_rescale {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : R n → F} (hh : Reg h 0) (hh0 : h 0 = 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (e : R n → F), 0 < ε ∧ ContDiff ℝ ∞ e ∧
      Off (closedBall (0 : R n) (r₀ / 2)) e ∧
      Small s e η ∧
      (∀ y ∈ closedBall (0 : R n) (r₀ / 4), e y = h (ε • y)) ∧
      (∀ y, ∃ c : ℝ, e y = c • h (ε • y)) := by
  have hev_sm : ∀ᶠ z in 𝓝 (0 : R n), ContDiffAt ℝ ∞ h z := hh
  obtain ⟨ρ₀, hρ₀, hball_sm⟩ := Metric.mem_nhds_iff.mp hev_sm
  let χ₀ : ContDiffBump (0 : R n) := ⟨ρ₀ / 4, ρ₀ / 2, by linarith, by linarith⟩
  let hG : R n → F := fun z => χ₀ z • h z
  have hhG_sm : ContDiff ℝ ∞ hG := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ closedBall (0 : R n) (ρ₀ / 2)
    · have hz' : z ∈ ball (0 : R n) ρ₀ :=
        Metric.closedBall_subset_ball (by linarith) hz
      exact (χ₀.contDiff.contDiffAt).smul (hball_sm hz')
    · have hzero : hG =ᶠ[𝓝 z] 0 := by
        have hopen : IsOpen ((closedBall (0 : R n) (ρ₀ / 2))ᶜ) := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hnot : w ∉ Function.support χ₀ := by
          rw [χ₀.support_eq]
          intro hmem
          exact hw (Metric.ball_subset_closedBall hmem)
        simp only [Function.mem_support, not_not] at hnot
        simp [hG, hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hhG_eq : ∀ z ∈ closedBall (0 : R n) (ρ₀ / 4), hG z = h z := by
    intro z hz
    simp only [hG, χ₀.one_of_mem_closedBall hz, one_smul]
  have hhG0 : hG 0 = 0 := by
    rw [hhG_eq 0 (Metric.mem_closedBall_self (by linarith)), hh0]
  -- Step 2: outer bump `χ` supported in `ball 0 (r₀ / 2)` and equal to `1` on `closedBall 0 (r₀ / 4)`.
  let χ : ContDiffBump (0 : R n) := ⟨r₀ / 4, r₀ / 2, by linarith, by linarith⟩
  have hK_comp : IsCompact (closedBall (0 : R n) (r₀ / 2)) := isCompact_closedBall 0 (r₀ / 2)
  obtain ⟨Bχ, hBχ1, hBχ⟩ := compact_control hK_comp (fun y _ => χ.contDiff.contDiffAt) s
  obtain ⟨Bh, hBh1, hBh⟩ := compact_control (isCompact_closedBall (0 : R n) (ρ₀ / 4))
    (fun z _ => hhG_sm.contDiffAt) s
  let Lmul : Lin ℝ (Lin F F) := ContinuousLinearMap.lsmul ℝ ℝ
  let C_prod : ℝ := (‖Lmul‖ + 1) * 2 ^ s * Bχ
  have hC_pos : 0 < C_prod := by unfold C_prod; positivity
  let δ : ℝ := η / C_prod
  have hδ_pos : 0 < δ := div_pos hη hC_pos
  -- Choose `ρ₁ > 0` so `‖hG z‖ ≤ δ` for `‖z‖ ≤ ρ₁`.
  have hcont0 : ContinuousAt hG 0 := hhG_sm.continuous.continuousAt
  obtain ⟨ρ₁, hρ₁, hρ₁_bound⟩ := Metric.continuousAt_iff.mp hcont0 δ hδ_pos
  -- Choose `ε > 0` small enough that:
  -- (a) `ε ≤ 1`, (b) `ε * (r₀ / 2) < min (ρ₀ / 4) ρ₁`, (c) `ε * Bh ≤ δ`.
  let ε : ℝ := min 1 (min (min (ρ₀ / 4) ρ₁ / (r₀ + 1)) (δ / (Bh + 1)))
  have hε_pos : 0 < ε := by
    unfold ε
    have h1 : 0 < min (ρ₀ / 4) ρ₁ := lt_min (by linarith) hρ₁
    have h2 : 0 < r₀ + 1 := by linarith
    have h3 : 0 < Bh + 1 := by linarith
    positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_rad : ε * (r₀ / 2) < min (ρ₀ / 4) ρ₁ := by
    have h1 : ε ≤ min (ρ₀ / 4) ρ₁ / (r₀ + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 0 < min (ρ₀ / 4) ρ₁ := lt_min (by linarith) hρ₁
    calc
      ε * (r₀ / 2) ≤ (min (ρ₀ / 4) ρ₁ / (r₀ + 1)) * (r₀ / 2) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      _ < (min (ρ₀ / 4) ρ₁ / (r₀ + 1)) * (r₀ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos h2 (by linarith))
      _ = min (ρ₀ / 4) ρ₁ := div_mul_cancel₀ _ (by linarith)
  have hε_deriv : ε * Bh ≤ δ := by
    have h1 : ε ≤ δ / (Bh + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      ε * Bh ≤ (δ / (Bh + 1)) * Bh := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ (δ / (Bh + 1)) * (Bh + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ := div_mul_cancel₀ _ (by linarith)
  let S_lin : R n →L[ℝ] R n := ε • ContinuousLinearMap.id ℝ (R n)
  let e : R n → F := fun y => χ y • hG (S_lin y)
  have he_sm : ContDiff ℝ ∞ e := χ.contDiff.smul (hhG_sm.comp S_lin.contDiff)
  have he_off : Off (closedBall (0 : R n) (r₀ / 2)) e := by
    intro y hy
    have hnot : y ∉ Function.support χ := by
      rw [χ.support_eq]
      intro hmem
      exact hy (Metric.ball_subset_closedBall hmem)
    simp only [Function.mem_support, not_not] at hnot
    simp [e, hnot]
  have hSy_mem (y : R n) (hy : y ∈ closedBall (0 : R n) (r₀ / 2)) :
      ‖S_lin y‖ < min (ρ₀ / 4) ρ₁ := by
    have hy' : ‖y‖ ≤ r₀ / 2 := by simpa [mem_closedBall_zero_iff] using hy
    have hnorm : ‖S_lin y‖ = ε * ‖y‖ := by
      simp [S_lin, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hy' (le_of_lt hε_pos)).trans_lt hε_rad
  have hctrl_hG (y : R n) (hy : y ∈ closedBall (0 : R n) (r₀ / 2)) :
      Control s (hG ∘ S_lin) y δ := by
    intro i hi
    have hSy := hSy_mem y hy
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
      have hdist : dist (S_lin y) 0 < ρ₁ := by
        simpa [dist_zero_right] using lt_of_lt_of_le hSy (min_le_right _ _)
      have hlt := hρ₁_bound hdist
      simpa [hhG0, dist_zero_right] using le_of_lt hlt
    · rw [S_lin.iteratedFDeriv_comp_right hhG_sm y (by simp)]
      have hle1 := (iteratedFDeriv ℝ (i + 1) hG (S_lin y)).norm_compContinuousLinearMap_le
        (fun _ => S_lin)
      have hSn : ‖S_lin‖ ≤ ε := by
        have hid : ‖ContinuousLinearMap.id ℝ (R n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        calc
          ‖S_lin‖ = |ε| * ‖ContinuousLinearMap.id ℝ (R n)‖ := by
            simp [S_lin, norm_smul, Real.norm_eq_abs]
          _ = ε * ‖ContinuousLinearMap.id ℝ (R n)‖ := by rw [abs_of_pos hε_pos]
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hid (le_of_lt hε_pos)
          _ = ε := mul_one ε
      have hprod_le : (∏ _ : Fin (i + 1), ‖S_lin‖) ≤ ε := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc
          ‖S_lin‖ ^ (i + 1) ≤ ε ^ (i + 1) := pow_le_pow_left₀ (norm_nonneg _) hSn _
          _ ≤ ε ^ 1 := pow_le_pow_of_le_one (le_of_lt hε_pos) hε_le1 (by omega)
          _ = ε := pow_one ε
      have hSy_closed : S_lin y ∈ closedBall (0 : R n) (ρ₀ / 4) := by
        rw [mem_closedBall_zero_iff]
        exact le_of_lt (lt_of_lt_of_le hSy (min_le_left _ _))
      have hBh_i : ‖iteratedFDeriv ℝ (i + 1) hG (S_lin y)‖ ≤ Bh :=
        hBh (S_lin y) hSy_closed (i + 1) hi
      calc
        ‖(iteratedFDeriv ℝ (i + 1) hG (S_lin y)).compContinuousLinearMap fun _ => S_lin‖
          ≤ ‖iteratedFDeriv ℝ (i + 1) hG (S_lin y)‖ * ∏ _ : Fin (i + 1), ‖S_lin‖ := hle1
        _ ≤ Bh * ε := mul_le_mul hBh_i hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (by linarith)
        _ = ε * Bh := mul_comm _ _
        _ ≤ δ := hε_deriv
  have he_small : Small s e η := by
    intro y
    by_cases hy : y ∈ closedBall (0 : R n) (r₀ / 2)
    · have hprod := ((hBχ y hy).growth (j := 0) (t := 1) le_rfl).bilin
        ((hctrl_hG y hy).growth (j := 0) le_rfl) le_rfl
        (Reg.of_global χ.contDiff) (Reg.of_global (hhG_sm.comp S_lin.contDiff)) Lmul
      have hle_eta : ‖Lmul‖ * 2 ^ (s + 0) * Bχ * δ ≤ η := by
        rw [Nat.add_zero]
        have hstep : ‖Lmul‖ * 2 ^ s * Bχ * δ ≤ C_prod * δ := by
          unfold C_prod
          have : 0 ≤ 2 ^ s * Bχ * δ := by positivity
          nlinarith [norm_nonneg Lmul]
        have hcd : C_prod * δ = η := mul_div_cancel₀ η (ne_of_gt hC_pos)
        linarith
      exact hprod.low.mono le_rfl hle_eta
    · rw [control_iff, jet_zero (he_off.near isClosed_closedBall hy), norm_zero]
      exact le_of_lt hη
  refine ⟨ε, e, hε_pos, he_sm, he_off, he_small, ?_, ?_⟩
  · intro y hy
    have hy2 : y ∈ closedBall (0 : R n) (r₀ / 2) :=
      Metric.closedBall_subset_closedBall (by linarith) hy
    have hSy_closed : S_lin y ∈ closedBall (0 : R n) (ρ₀ / 4) := by
      rw [mem_closedBall_zero_iff]
      exact le_of_lt (lt_of_lt_of_le (hSy_mem y hy2) (min_le_left _ _))
    have h1 : χ y = 1 := χ.one_of_mem_closedBall hy
    have h2 : hG (S_lin y) = h (ε • y) := hhG_eq (S_lin y) hSy_closed
    simp [e, h1, h2]
  · intro y
    by_cases hy : y ∈ closedBall (0 : R n) (r₀ / 2)
    · refine ⟨χ y * χ₀ (ε • y), ?_⟩
      change χ y • (χ₀ (ε • y) • h (ε • y)) = (χ y * χ₀ (ε • y)) • h (ε • y)
      rw [mul_smul]
    · refine ⟨0, ?_⟩
      rw [he_off y hy, zero_smul]

-- ============================================================================
-- Part 3: Local injectivity & immersion from injectivity of `fderiv F 0`
-- ============================================================================

/-- Any globally smooth map `F : R n → R q` whose differential at `0` is injective
is an injective smooth immersion on some ball `ball 0 r` (`r > 0`). -/
lemma local_inj_immersion_of_fderiv_inj {n q : ℕ} {F : R n → R q}
    (hF : ContDiff ℝ ∞ F) (hinj0 : Function.Injective (fderiv ℝ F 0)) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn F (ball (0 : R n) r) ∧
      ∀ x ∈ ball (0 : R n) r, Function.Injective (fderiv ℝ F x) := by
  let L₀ : R n →L[ℝ] R q := fderiv ℝ F 0
  -- Finite-dimensional injective linear map `L₀` is bounded below: `∃ c > 0, c * ‖v‖ ≤ ‖L₀ v‖`.
  have hlower : ∃ c : ℝ, 0 < c ∧ ∀ v : R n, c * ‖v‖ ≤ ‖L₀ v‖ := by
    by_cases htriv : Subsingleton (R n)
    · refine ⟨1, zero_lt_one, fun v => ?_⟩
      have hv : v = 0 := Subsingleton.elim v 0
      simp [hv]
    · have hne : (Metric.sphere (0 : R n) 1).Nonempty := by
        rw [not_subsingleton_iff_nontrivial] at htriv
        obtain ⟨v, hv⟩ := exists_ne (0 : R n)
        refine ⟨‖v‖⁻¹ • v, ?_⟩
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hcomp : IsCompact (Metric.sphere (0 : R n) 1) := isCompact_sphere 0 1
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn hne (L₀.continuous.norm.continuousOn)
      have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
      have hv₀_ne : v₀ ≠ 0 := fun h => by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
      have hc_pos : 0 < ‖L₀ v₀‖ := norm_pos_iff.mpr fun h =>
        hv₀_ne (hinj0 (h.trans (map_zero L₀).symm))
      refine ⟨‖L₀ v₀‖, hc_pos, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : R n) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hnv)]
        have hle : ‖L₀ v₀‖ ≤ ‖L₀ (‖v‖⁻¹ • v)‖ := hv₀_min hunit
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv)] at hle
        calc
          ‖L₀ v₀‖ * ‖v‖ ≤ (‖v‖⁻¹ * ‖L₀ v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle (le_of_lt hnv)
          _ = ‖L₀ v‖ := by field_simp
  obtain ⟨c, hc_pos, hc_le⟩ := hlower
  have hcont : ContinuousAt (fderiv ℝ F) 0 :=
    (hF.continuous_fderiv (by simp)).continuousAt
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (by linarith)
  have hdiff_bound (x : R n) (hx : x ∈ ball (0 : R n) r) : ‖fderiv ℝ F x - L₀‖ ≤ c / 2 := by
    have hlt := hr_bound (by simpa [mem_ball] using hx)
    exact le_of_lt (by simpa [L₀, dist_eq_norm] using hlt)
  refine ⟨r, hr_pos, ?_, ?_⟩
  · intro x hx y hy hxy
    let G : R n → R q := fun z => F z - L₀ z
    have hG_diff (z : R n) : DifferentiableAt ℝ G z :=
      (hF.differentiable (by simp) z).sub L₀.differentiableAt
    have hG_fderiv (z : R n) : fderiv ℝ G z = fderiv ℝ F z - L₀ := by
      have h := ((hF.differentiable (by simp) z).hasFDerivAt.sub L₀.hasFDerivAt).fderiv
      exact h
    have hmvt : ‖G y - G x‖ ≤ (c / 2) * ‖y - x‖ := by
      apply (convex_ball (0 : R n) r).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hG_diff z) (fun z hz => by rw [hG_fderiv z]; exact hdiff_bound z hz) hx hy
    have hG_sub : G y - G x = -L₀ (y - x) := by
      simp only [G, hxy, map_sub]
      abel
    rw [hG_sub, norm_neg] at hmvt
    have hlow : c * ‖y - x‖ ≤ ‖L₀ (y - x)‖ := hc_le (y - x)
    have hnorm0 : ‖y - x‖ = 0 := by
      have hnn : 0 ≤ ‖y - x‖ := norm_nonneg _
      nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · intro x hx
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ‖L₀ v‖ = ‖(fderiv ℝ F x - L₀) v‖ := by
      have : (fderiv ℝ F x - L₀) v = -L₀ v := by simp [hv]
      rw [this, norm_neg]
    have h2 : ‖(fderiv ℝ F x - L₀) v‖ ≤ (c / 2) * ‖v‖ :=
      ((fderiv ℝ F x - L₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hdiff_bound x hx) (norm_nonneg v))
    have h3 : c * ‖v‖ ≤ ‖L₀ v‖ := hc_le v
    have hnorm0 : ‖v‖ = 0 := by
      have hnn : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith
    exact norm_eq_zero.mp hnorm0

-- ============================================================================
-- Part 4: Pullback identity under linear rescaling `F x = ε • f₁ (ε⁻¹ • A⁻¹ x)`
-- ============================================================================

/-- Basis expansion of a vector `v : R n` as `∑ k, v k • basisVector k`. -/
lemma eq_sum_basisVector {n : ℕ} (v : R n) :
    v = ∑ k : Fin n, v k • basisVector k := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector]
  rw [Finset.sum_eq_single a]
  · simp
  · intro k _ hka; simp [Ne.symm hka]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- Coordinate expansion of a linear map `L : R n →L[ℝ] R q` applied to `v`. -/
lemma clm_apply_coord_sum {n q : ℕ} (L : R n →L[ℝ] R q) (v : R n) (r : Fin q) :
    L v r = ∑ a : Fin n, v a * L (basisVector a) r := by
  conv_lhs => rw [eq_sum_basisVector v]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Pullback of `phi` under the rescaled linear change of variables
`F x = ε • f₁ (ε⁻¹ • A.symm x)` (`ε ≠ 0`). -/
lemma phi_rescale_linear {n q : ℕ} {f₁ : R n → R q} (hf₁ : ContDiff ℝ ∞ f₁)
    (A : R n ≃L[ℝ] R n) {ε : ℝ} (hε : ε ≠ 0) (x : R n) (i j : Fin n) :
    phi (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x i j =
      ∑ a : Fin n, ∑ b : Fin n,
        A.symm (basisVector i) a * A.symm (basisVector j) b *
          phi f₁ (ε⁻¹ • A.symm x) a b := by
  let L_in : R n →L[ℝ] R n := ε⁻¹ • (A.symm : R n →L[ℝ] R n)
  let L_out : R q →L[ℝ] R q := ε • ContinuousLinearMap.id ℝ (R q)
  have hcomp : (fun z => ε • f₁ (ε⁻¹ • A.symm z)) = L_out ∘ f₁ ∘ L_in := rfl
  have hfd : fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x =
      L_out.comp ((fderiv ℝ f₁ (L_in x)).comp L_in) := by
    rw [hcomp]
    have h1 := (hf₁.differentiable (by simp) (L_in x)).hasFDerivAt.comp x L_in.hasFDerivAt
    exact (L_out.hasFDerivAt.comp x h1).fderiv
  have hvec (k : Fin n) (r : Fin q) :
      fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x (basisVector k) r =
        fderiv ℝ f₁ (ε⁻¹ • A.symm x) (A.symm (basisVector k)) r := by
    rw [hfd]
    change ε * fderiv ℝ f₁ (ε⁻¹ • A.symm x) (ε⁻¹ • A.symm (basisVector k)) r = _
    rw [map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  change ∑ r : Fin q,
    fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x (basisVector i) r *
    fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x (basisVector j) r = _
  simp_rw [hvec]
  trans ∑ r : Fin q, ∑ a : Fin n, ∑ b : Fin n,
      (A.symm (basisVector i) a * A.symm (basisVector j) b) *
        (fderiv ℝ f₁ (ε⁻¹ • A.symm x) (basisVector a) r *
          fderiv ℝ f₁ (ε⁻¹ • A.symm x) (basisVector b) r)
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [clm_apply_coord_sum (fderiv ℝ f₁ (ε⁻¹ • A.symm x)) (A.symm (basisVector i)) r,
      clm_apply_coord_sum (fderiv ℝ f₁ (ε⁻¹ • A.symm x)) (A.symm (basisVector j)) r,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    rfl

-- ============================================================================
-- Part 5: Main Local Isometric Embedding Theorem & Unconditional Corollaries
-- ============================================================================

/-- Gromov (p. 47): if a regular flat smooth isometric germ `f₀ : (Bⁿ, δ) → ℝ^q`
exists, then EVERY smooth Riemannian metric germ `g` near `0 ∈ ℝⁿ` (with no
curvature nondegeneracy assumption) admits a local `C^∞` isometric embedding
into `ℝ^q`. -/
theorem local_isometric_embedding_of_flat_germ {n q : ℕ}
    (hf : RegularFlatGerm n q) {g : R n → Mat n} (hg : RiemannianAt g 0) :
    LocalIsometricEmbedding g q := by
  obtain ⟨f₀, r₀, hr₀, hf₀_sm, hf₀_flat, k, S, hdom⟩ := hf
  have hg_symm0 : ∀ i j, g 0 i j = g 0 j i := hg.1.2.self_of_nhds
  obtain ⟨A, hA_diag⟩ := exists_congruence_flat hg_symm0 hg.2
  let g₁ : R n → Mat n := fun y i j =>
    ∑ a : Fin n, ∑ b : Fin n, A (basisVector i) a * A (basisVector j) b * g (A y) a b
  obtain ⟨Ug, hUg_open, hUg_0, hUg_cd⟩ := hg.1.1
  let U₁ : Set (R n) := (fun y => A y) ⁻¹' Ug
  have hU₁_open : IsOpen U₁ := hUg_open.preimage A.continuous
  have hU₁_0 : (0 : R n) ∈ U₁ := by simpa [U₁, map_zero] using hUg_0
  have hg₁_reg : Reg g₁ 0 := by
    have hcd : ContDiffOn ℝ ∞ g₁ U₁ := by
      refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
      refine contDiffOn_const.mul ?_
      have hcomp : ContDiffOn ℝ ∞ (fun y => g (A y)) U₁ :=
        hUg_cd.comp A.contDiff.contDiffOn (fun y hy => hy)
      have hcomp_a : ContDiffOn ℝ ∞ (fun y => g (A y) a) U₁ :=
        (contDiff_apply ℝ (fun _ : Fin n => R n) a).contDiffOn.comp hcomp (Set.mapsTo_univ _ _)
      exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) b).contDiffOn.comp hcomp_a (Set.mapsTo_univ _ _)
    filter_upwards [hU₁_open.mem_nhds hU₁_0] with y hy
    exact hcd.contDiffAt (hU₁_open.mem_nhds hy)
  have hg₁_0 : g₁ 0 = Torus.flatMetric n := by
    funext i j
    simp only [g₁, map_zero]
    exact hA_diag i j
  have hg₁_symm : ∀ᶠ y in 𝓝 (0 : R n), ∀ i j, g₁ y i j = g₁ y j i := by
    have hcont : ContinuousAt (fun y : R n => A y) 0 := A.continuous.continuousAt
    have hpre : ∀ᶠ y in 𝓝 (0 : R n), ∀ a b, g (A y) a b = g (A y) b a := by
      have hmem : (fun y : R n => A y) ⁻¹' {z | ∀ a b, g z a b = g z b a} ∈ 𝓝 0 := by
        apply hcont.preimage_mem_nhds
        rw [map_zero]
        exact hg.1.2
      exact hmem
    filter_upwards [hpre] with y hy i j
    simp only [g₁]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hy a b]; ring
  let K : Set (R n) := closedBall (0 : R n) (r₀ / 2)
  let L : Set (R n) := closedBall (0 : R n) r₀
  have hK : IsCompact K := isCompact_closedBall 0 (r₀ / 2)
  have hL : IsCompact L := isCompact_closedBall 0 r₀
  have hKL : K ⊆ interior L := by
    intro y hy
    have hball : ball (0 : R n) r₀ ⊆ L := Metric.ball_subset_closedBall
    exact interior_maximal hball isOpen_ball (Metric.closedBall_subset_ball (by linarith) hy)
  obtain ⟨η, hη, hloc⟩ := localized S (m := k + 1) le_rfl hK hL hKL
    (fun _ _ => Reg.of_global hf₀_sm) hdom (r := 1) zero_lt_one
  obtain ⟨ρs, hρs, hsymm_ball⟩ := Metric.mem_nhds_iff.mp hg₁_symm
  let χs : ContDiffBump (0 : R n) := ⟨ρs / 4, ρs / 2, by linarith, by linarith⟩
  let h : R n → Mat n := fun y => χs y • (g₁ y - Torus.flatMetric n)
  have hh_reg : Reg h 0 := by
    filter_upwards [hg₁_reg] with y hy
    exact χs.contDiff.contDiffAt.smul (hy.sub contDiffAt_const)
  have hh0 : h 0 = 0 := by simp [h, hg₁_0]
  have hh_symm (y : R n) (i j : Fin n) : h y i j = h y j i := by
    by_cases hy : y ∈ ball (0 : R n) ρs
    · have h1 := hsymm_ball hy i j
      have h2 : Torus.flatMetric n i j = Torus.flatMetric n j i := by
        simp [Torus.flatMetric, eq_comm]
      change χs y * (g₁ y i j - Torus.flatMetric n i j) =
        χs y * (g₁ y j i - Torus.flatMetric n j i)
      rw [h1, h2]
    · have hnot : y ∉ Function.support χs := by
        rw [χs.support_eq]
        intro hm
        dsimp only [χs] at hm
        exact hy (Metric.ball_subset_ball (by linarith) hm)
      simp only [Function.mem_support, not_not] at hnot
      simp [h, hnot]
  obtain ⟨ε, e, hε_pos, he_sm, he_off, he_small, he_eq, he_mult⟩ :=
    small_bump_rescale hh_reg hh0 hr₀ (loss (k + 1)) hη
  have he_symm (y : R n) (i j : Fin n) : e y i j = e y j i := by
    obtain ⟨c, hc⟩ := he_mult y
    rw [hc]
    change c * h (ε • y) i j = c * h (ε • y) j i
    rw [hh_symm]
  have hzero_ctrl : ∀ y ∈ L, Control (loss (k + 1)) (f₀ - f₀) y η := by
    intro y _
    rw [sub_self, control_iff, jet_zero (Eventually.of_forall fun _ => rfl), norm_zero]
    exact le_of_lt hη
  obtain ⟨u, hu_sm, _, _, hphi_eq⟩ :=
    hloc (fun _ _ => Reg.of_global hf₀_sm) hzero_ctrl he_sm he_symm he_off he_small
  let f₁ : R n → R q := f₀ + u
  have hf₁_sm : ContDiff ℝ ∞ f₁ := hf₀_sm.add hu_sm
  let F : R n → R q := fun x => ε • f₁ (ε⁻¹ • A.symm x)
  have hF_sm : ContDiff ℝ ∞ F :=
    (ε • ContinuousLinearMap.id ℝ (R q)).contDiff.comp
      (hf₁_sm.comp (ε⁻¹ • (A.symm : R n →L[ℝ] R n)).contDiff)
  let r₁ : ℝ := min (ε * (r₀ / 4)) (ρs / 4) / (‖(A.symm : R n →L[ℝ] R n)‖ + 1)
  have hr₁_pos : 0 < r₁ := by
    unfold r₁
    have h1 : 0 < min (ε * (r₀ / 4)) (ρs / 4) := lt_min (by positivity) (by linarith)
    have h2 : 0 < ‖(A.symm : R n →L[ℝ] R n)‖ + 1 := by positivity
    exact div_pos h1 h2
  have hphi_F (x : R n) (hx : x ∈ ball (0 : R n) r₁) : phi F x = g x := by
    have hx_norm : ‖x‖ < r₁ := by simpa [mem_ball_zero_iff] using hx
    have hAx_lt : ‖A.symm x‖ < min (ε * (r₀ / 4)) (ρs / 4) := by
      have h1 : ‖A.symm x‖ ≤ ‖(A.symm : R n →L[ℝ] R n)‖ * ‖x‖ :=
        (A.symm : R n →L[ℝ] R n).le_opNorm x
      have h2 : ‖(A.symm : R n →L[ℝ] R n)‖ * ‖x‖ < (‖(A.symm : R n →L[ℝ] R n)‖ + 1) * r₁ := by
        calc
          ‖(A.symm : R n →L[ℝ] R n)‖ * ‖x‖
            ≤ (‖(A.symm : R n →L[ℝ] R n)‖ + 1) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
          _ < (‖(A.symm : R n →L[ℝ] R n)‖ + 1) * r₁ :=
              mul_lt_mul_of_pos_left hx_norm (by positivity)
      have h3 : (‖(A.symm : R n →L[ℝ] R n)‖ + 1) * r₁ = min (ε * (r₀ / 4)) (ρs / 4) :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    have hy_mem4 : ε⁻¹ • A.symm x ∈ closedBall (0 : R n) (r₀ / 4) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos)]
      have hle : ‖A.symm x‖ ≤ ε * (r₀ / 4) := le_of_lt (lt_of_lt_of_le hAx_lt (min_le_left _ _))
      calc
        ε⁻¹ * ‖A.symm x‖ ≤ ε⁻¹ * (ε * (r₀ / 4)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr hε_pos))
        _ = r₀ / 4 := by field_simp
    have hy_mem0 : ε⁻¹ • A.symm x ∈ closedBall (0 : R n) r₀ :=
      Metric.closedBall_subset_closedBall (by linarith) hy_mem4
    have hAx_mem_s : A.symm x ∈ closedBall (0 : R n) (ρs / 4) := by
      rw [mem_closedBall_zero_iff]
      exact le_of_lt (lt_of_lt_of_le hAx_lt (min_le_right _ _))
    have hphi_y : phi f₁ (ε⁻¹ • A.symm x) = g₁ (A.symm x) := by
      have h1 := congrFun hphi_eq (ε⁻¹ • A.symm x)
      simp only [Pi.add_apply] at h1
      rw [hf₀_flat _ hy_mem0, he_eq _ hy_mem4, smul_inv_smul₀ (ne_of_gt hε_pos)] at h1
      have hχ1 : χs (A.symm x) = 1 := χs.one_of_mem_closedBall hAx_mem_s
      simp only [h, hχ1, one_smul, add_sub_cancel] at h1
      exact h1
    funext i j
    rw [phi_rescale_linear hf₁_sm A (ne_of_gt hε_pos) x i j, hphi_y]
    have hAA (k : Fin n) (c : Fin n) :
        ∑ a : Fin n, A.symm (basisVector k) a * A (basisVector a) c = if c = k then 1 else 0 := by
      have hsum : (∑ a : Fin n, A.symm (basisVector k) a * A (basisVector a) c) =
          A (A.symm (basisVector k)) c :=
        (clm_apply_coord_sum (A : R n →L[ℝ] R n) (A.symm (basisVector k)) c).symm
      rw [hsum, A.apply_symm_apply]
      simp [basisVector, Pi.single_apply]
    simp only [g₁, A.apply_symm_apply]
    calc
      ∑ a : Fin n, ∑ b : Fin n, A.symm (basisVector i) a * A.symm (basisVector j) b *
          ∑ c : Fin n, ∑ d : Fin n, A (basisVector a) c * A (basisVector b) d * g x c d
        = ∑ c : Fin n, ∑ d : Fin n,
            (∑ a : Fin n, A.symm (basisVector i) a * A (basisVector a) c) *
            (∑ b : Fin n, A.symm (basisVector j) b * A (basisVector b) d) * g x c d := by
            trans ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
                (A.symm (basisVector i) a * A (basisVector a) c) *
                (A.symm (basisVector j) b * A (basisVector b) d) * g x c d
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun d _ => by ring
            · trans ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                  (A.symm (basisVector i) a * A (basisVector a) c) *
                  (A.symm (basisVector j) b * A (basisVector b) d) * g x c d
              · calc
                  ∑ a, ∑ b, ∑ c, ∑ d,
                      (A.symm (basisVector i) a * A (basisVector a) c) *
                      (A.symm (basisVector j) b * A (basisVector b) d) * g x c d
                    = ∑ a, ∑ c, ∑ b, ∑ d,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ c, ∑ a, ∑ b, ∑ d,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_comm
                  _ = ∑ c, ∑ a, ∑ d, ∑ b,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_congr rfl fun c _ =>
                          Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ c, ∑ d, ∑ a, ∑ b,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_congr rfl fun c _ => Finset.sum_comm
              · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ c : Fin n, ∑ d : Fin n, (if c = i then (1 : ℝ) else 0) *
            (if d = j then (1 : ℝ) else 0) * g x c d := by
            simp_rw [hAA]
      _ = g x i j := by
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro d _ hdj; simp [hdj]
              · intro hj; exact (hj (Finset.mem_univ _)).elim
            · intro c _ hci
              refine Finset.sum_eq_zero fun d _ => by simp [hci]
            · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hinj0 : Function.Injective (fderiv ℝ F 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have hpos := hg.2 v hv_ne
    have hphi0 : phi F 0 = g 0 := hphi_F 0 (Metric.mem_ball_self hr₁_pos)
    have hnorm_sq : ∑ i : Fin n, ∑ j : Fin n, v i * v j * g 0 i j =
        ∑ r : Fin q, (fderiv ℝ F 0 v r) ^ 2 := by
      rw [← hphi0]
      trans ∑ r : Fin q, (∑ i : Fin n, v i * fderiv ℝ F 0 (basisVector i) r) *
          (∑ j : Fin n, v j * fderiv ℝ F 0 (basisVector j) r)
      · trans ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
            (v i * fderiv ℝ F 0 (basisVector i) r) * (v j * fderiv ℝ F 0 (basisVector j) r)
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          change v i * v j * (∑ r : Fin q, fderiv ℝ F 0 (basisVector i) r *
            fderiv ℝ F 0 (basisVector j) r) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        · trans ∑ r : Fin q, ∑ i : Fin n, ∑ j : Fin n,
              (v i * fderiv ℝ F 0 (basisVector i) r) * (v j * fderiv ℝ F 0 (basisVector j) r)
          · calc
              ∑ i, ∑ j, ∑ r, (v i * fderiv ℝ F 0 (basisVector i) r) *
                  (v j * fderiv ℝ F 0 (basisVector j) r)
                = ∑ i, ∑ r, ∑ j, (v i * fderiv ℝ F 0 (basisVector i) r) *
                    (v j * fderiv ℝ F 0 (basisVector j) r) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ r, ∑ i, ∑ j, (v i * fderiv ℝ F 0 (basisVector i) r) *
                    (v j * fderiv ℝ F 0 (basisVector j) r) := Finset.sum_comm
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [clm_apply_coord_sum (fderiv ℝ F 0) v r, sq]
    rw [hv] at hnorm_sq
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hnorm_sq
    linarith
  obtain ⟨r₂, hr₂_pos, hInj, hImm⟩ := local_inj_immersion_of_fderiv_inj hF_sm hinj0
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, F, hF_sm,
    hInj.mono (Metric.ball_subset_ball (min_le_right _ _)),
    fun x hx => hImm x (Metric.ball_subset_ball (min_le_right _ _) hx),
    fun x hx => hphi_F x (Metric.ball_subset_ball (min_le_left _ _) hx)⟩

/-- Unconditional 1D local `C^∞` isometric embedding in `ℝ²` (`s₁ + 1`). -/
theorem local_isometric_embedding_one {g : R 1 → Mat 1} (hg : RiemannianAt g 0) :
    LocalIsometricEmbedding g 2 :=
  local_isometric_embedding_of_flat_germ regularFlatGerm_one hg

/-- Unconditional 2D local `C^∞` isometric embedding in `ℝ⁴` (`s₂ + 1`),
including metrics with degenerate, vanishing, or sign-changing Gaussian curvature. -/
theorem local_isometric_embedding_two {g : R 2 → Mat 2} (hg : RiemannianAt g 0) :
    LocalIsometricEmbedding g 4 :=
  local_isometric_embedding_of_flat_germ FlatGermTwo.regularFlatGerm_two hg

/-- Unconditional `n`-D local `C^∞` isometric embedding in `ℝ^{s_n + n}` for all `n`. -/
theorem local_isometric_embedding_free {n : ℕ} {g : R n → Mat n} (hg : RiemannianAt g 0) :
    LocalIsometricEmbedding g (slots n + n) :=
  local_isometric_embedding_of_flat_germ (FreeFlatGerm.regularFlatGerm_free n) hg

end Gromov.LocalDecomp.LocalEmbed
end
