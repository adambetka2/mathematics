module

public import ym_mass_gap.quantum_rigidity.stress_odd_slab_revisit

/-!
# Multichannel Symmetry-Sector Odd Slabs, Physical-Width Continuum Scaling, & 3-Point Non-Gaussianity

Formalizes the Phase 5 Hilbert-space and spectral theorems extending `stress_odd_slab_revisit.lean`:

1. **Symmetry-Sector Orthogonality (`symmetry_sector_odd_slab_split`)**:
   Given a self-adjoint unitary involution `U : E →ₗ[ℂ] E` (`U (U x) = x`, `⟪U x, y⟫ = ⟪x, U y⟫`)
   — realizing spatial axis swap `x₁ ↔ x₂` separating scalar `0++` (`U x = x`) from spin-2 traceless
   shear `2++` (`U x = -x`) — every `0++` trial is strictly orthogonal to every `2++` stress
   insertion (`⟪W_+, A_-⟫ = 0`), and the combined odd-slab innovation score of `(W_+, W_-)` on a
   mixed insertion `A_+ + A_-` splits additively with zero cross-terms!
2. **Sign-Parity Non-Gaussianity Certificate (`sign_parity_kills_quadratic_odd_slab`)**:
   Under field negation `θ : E →ₗ[ℂ] E` (`θ² = I`, `⟪θ x, y⟫ = ⟪x, θ y⟫`) on any centered Gaussian
   completion of the stress field, every linear trial `W` is `θ`-odd (`θ W = -W`) while every
   centered quadratic / 3-point stress insertion `A^{(3pt)}` is `θ`-even (`θ A = A`), forcing
   **identically zero** response and **identically zero** odd-slab score `2 r^* H r = 0`.
   Consequently, any strictly positive 3-point odd-slab score is an exact certificate of
   non-Gaussianity (defeating all Gaussian stress twins of `moment-twins.md`).
3. **Physical-Width Slab Continuum Scaling (`physical_width_slab_scaling_and_uv_suppression`)**:
   For arbitrary slab half-width `H > 0` (`H = D_N` lattice layers for physical width `2`) and mode
   energy `E > 0`, the saturation fraction `2 a_H(E) / (1 - a_H(E)) = exp(2 H E) - 1` and the
   interior-integrated odd variance factor `I_H(E) = 2 (H E) exp(-2 H E) / (1 - exp(-2 H E))` depend
   ONLY on the dimensionless physical product `x = H E`:
   - Lattice-cutoff UV modes (`H E = D_N → ∞`) vanish super-exponentially (`O(D_N e^{-2 D_N}) → 0`),
   - Physical IR glueball modes (`H E = m > 0`) retain a strictly positive finite factor `I(m) > 0`,
   - Capturing a fixed fraction `η > 0` across slab width `H` certifies per-unit-width decay rate
     `(1 / (2 H)) * log (1 + η) ≤ (1 / (2 H)) * log (B_in / B_out)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Matrix Finset Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

namespace YMMassGap.QuantumRigidity.StressOddSlabRevisit

open YMMassGap.PackingGram

/-! ## 1. Symmetry-Sector Orthogonality (`0++` vs. `2++` Shear) & Non-Gaussianity Certificate -/

section SymmetrySectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Any two vectors of opposite parity under a self-adjoint involution `U` (`⟪U x, y⟫ = ⟪x, U y⟫`)
are strictly orthogonal: `U x = x` and `U y = -y` imply `⟪x, y⟫_ℂ = 0`. -/
lemma inner_zero_of_opposite_parity
    (U : E →ₗ[ℂ] E) (hsa : ∀ x y : E, ⟪U x, y⟫_ℂ = ⟪x, U y⟫_ℂ)
    {x y : E} (hx : U x = x) (hy : U y = -y) :
    ⟪x, y⟫_ℂ = 0 := by
  have h1 : ⟪x, y⟫_ℂ = -⟪x, y⟫_ℂ := by
    calc ⟪x, y⟫_ℂ = ⟪U x, y⟫_ℂ := by rw [hx]
      _ = ⟪x, U y⟫_ℂ := hsa x y
      _ = ⟪x, -y⟫_ℂ := by rw [hy]
      _ = -⟪x, y⟫_ℂ := inner_neg_right x y
  have h2 : (2 : ℂ) * ⟪x, y⟫_ℂ = 0 := by
    calc (2 : ℂ) * ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ + ⟪x, y⟫_ℂ := by ring
      _ = ⟪x, y⟫_ℂ + (-⟪x, y⟫_ℂ) := by conv_rhs => rw [← h1]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Sign-Parity Non-Gaussianity Certificate (`sign_parity_kills_quadratic_odd_slab`)**:
If `θ` is a self-adjoint involution (such as field sign flip `φ ↦ -φ` on any centered Gaussian
stress completion) under which every linear trial `W i` is odd (`θ (W i) = -W i`) and the 3-point
quadratic stress observable `A` is even (`θ A = A`), then every response vanishes identically
(`response A W i = 0`) and the odd-slab score `2 (r^* H r).re = 0` for EVERY generalized inverse `H`! -/
theorem sign_parity_kills_quadratic_odd_slab
    {ι : Type*} [Fintype ι]
    (θ : E →ₗ[ℂ] E) (hsa : ∀ x y : E, ⟪θ x, y⟫_ℂ = ⟪x, θ y⟫_ℂ)
    (W : ι → E) (A : E)
    (hW_odd : ∀ i : ι, θ (W i) = -(W i))
    (hA_even : θ A = A)
    (H : Matrix ι ι ℂ) :
    (∀ i : ι, response A W i = 0) ∧
    2 * (∑ i : ι, conj (response A W i) * (H *ᵥ response A W) i).re = 0 := by
  have hresp : ∀ i : ι, response A W i = 0 := fun i => by
    unfold response
    exact inner_zero_of_opposite_parity θ hsa hA_even (hW_odd i)
  refine ⟨hresp, ?_⟩
  simp [hresp]

/-- **Symmetry-Sector Additive Split of Odd-Slab Innovation (`symmetry_sector_odd_slab_split`)**:
Given a self-adjoint involution `U` separating `0++` even vectors (`U x = x`) from `2++` shear-odd
vectors (`U x = -x`), even trials `W_even : ι₁ → E`, odd trials `W_odd : ι₂ → E`, and a mixed
stress insertion `A = A_even + A_odd`:
1. Zero cross-sector response: `response A_odd W_even = 0` and `response A_even W_odd = 0`;
2. Exact additive full-span odd-slab innovation score:
   `2 ‖proj(V_even ⊔ V_odd, A_even + A_odd)‖² = 2 (r_even^* H_even r_even).re + 2 (r_odd^* H_odd r_odd).re`! -/
theorem symmetry_sector_odd_slab_split
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : E →ₗ[ℂ] E) (hsa : ∀ x y : E, ⟪U x, y⟫_ℂ = ⟪x, U y⟫_ℂ)
    (W_even : ι₁ → E) (W_odd : ι₂ → E)
    (H_even : Matrix ι₁ ι₁ ℂ) (H_odd : Matrix ι₂ ι₂ ℂ)
    (hinv_e : gram W_even * H_even * gram W_even = gram W_even)
    (hinv_o : gram W_odd * H_odd * gram W_odd = gram W_odd)
    (hWe : ∀ i : ι₁, U (W_even i) = W_even i)
    (hWo : ∀ j : ι₂, U (W_odd j) = -(W_odd j))
    (A_even A_odd : E)
    (hAe : U A_even = A_even) (hAo : U A_odd = -A_odd) :
    let V_tot : Submodule ℂ E := patch W_even ⊔ patch W_odd
    let : FiniteDimensional ℂ (patch W_even) := FiniteDimensional.span_of_finite ℂ (Set.finite_range W_even)
    let : FiniteDimensional ℂ (patch W_odd) := FiniteDimensional.span_of_finite ℂ (Set.finite_range W_odd)
    let : FiniteDimensional ℂ V_tot := Submodule.finiteDimensional_sup (patch W_even) (patch W_odd)
    (∀ i : ι₁, response A_odd W_even i = 0) ∧
    (∀ j : ι₂, response A_even W_odd j = 0) ∧
    (2 * ‖V_tot.starProjection (A_even + A_odd)‖ ^ 2 =
      2 * (∑ i : ι₁, conj (response A_even W_even i) * (H_even *ᵥ response A_even W_even) i).re +
      2 * (∑ j : ι₂, conj (response A_odd W_odd j) * (H_odd *ᵥ response A_odd W_odd) j).re) := by
  intro V_tot _ _ _
  have hcross_W : ∀ (i : ι₁) (j : ι₂), ⟪W_even i, W_odd j⟫_ℂ = 0 := fun i j =>
    inner_zero_of_opposite_parity U hsa (hWe i) (hWo j)
  have hcross_Ae : ∀ j : ι₂, response A_even W_odd j = 0 := fun j =>
    inner_zero_of_opposite_parity U hsa hAe (hWo j)
  have hcross_Ao : ∀ i : ι₁, response A_odd W_even i = 0 := fun i => by
    unfold response
    rw [← inner_conj_symm, inner_zero_of_opposite_parity U hsa (hWe i) hAo, map_zero]
  refine ⟨hcross_Ao, hcross_Ae, ?_⟩
  set p_e : E := projected A_even W_even
  set p_o : E := projected A_odd W_odd
  have hp_e_mem : p_e ∈ patch W_even := (patch W_even).starProjection_apply_mem A_even
  have hp_o_mem : p_o ∈ patch W_odd := (patch W_odd).starProjection_apply_mem A_odd
  have hsum_mem : p_e + p_o ∈ V_tot :=
    Submodule.add_mem V_tot (Submodule.mem_sup_left hp_e_mem) (Submodule.mem_sup_right hp_o_mem)
  -- Check `p_e` is orthogonal to `patch W_odd` and `p_o` is orthogonal to `patch W_even`
  have hpe_orth_odd : ∀ y ∈ patch W_odd, ⟪p_e, y⟫_ℂ = 0 := by
    intro y hy
    have hle : patch W_odd ≤ (Submodule.span ℂ {p_e})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only [p_e]; unfold projected
      rw [PackingGram.projection A_even W_even H_even hinv_e, synth, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_left, hcross_W i j, mul_zero]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hy)
  have hpo_orth_even : ∀ y ∈ patch W_even, ⟪p_o, y⟫_ℂ = 0 := by
    intro y hy
    have hle : patch W_even ≤ (Submodule.span ℂ {p_o})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only [p_o]; unfold projected
      rw [PackingGram.projection A_odd W_odd H_odd hinv_o, synth, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, ← inner_conj_symm, hcross_W i j, map_zero, mul_zero]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hy)
  have hAe_orth_odd : ∀ y ∈ patch W_odd, ⟪A_even, y⟫_ℂ = 0 := by
    intro y hy
    have hle : patch W_odd ≤ (Submodule.span ℂ {A_even})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hcross_Ae j
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hy)
  have hAo_orth_even : ∀ y ∈ patch W_even, ⟪A_odd, y⟫_ℂ = 0 := by
    intro y hy
    have hle : patch W_even ≤ (Submodule.span ℂ {A_odd})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hcross_Ao i
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hy)
  have htot_orth : ∀ y ∈ V_tot, ⟪(A_even + A_odd) - (p_e + p_o), y⟫_ℂ = 0 := by
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    have hrew : (A_even + A_odd) - (p_e + p_o) = (A_even - p_e) + (A_odd - p_o) := by abel
    rw [hrew, inner_add_right, inner_add_left, inner_add_left]
    have h1 : ⟪A_even - p_e, u⟫_ℂ = 0 := (patch W_even).starProjection_inner_eq_zero A_even u hu
    have h2 : ⟪A_odd - p_o, u⟫_ℂ = 0 := by
      rw [inner_sub_left, hAo_orth_even u hu, hpo_orth_even u hu, sub_self]
    have h3 : ⟪A_even - p_e, v⟫_ℂ = 0 := by
      rw [inner_sub_left, hAe_orth_odd v hv, hpe_orth_odd v hv, sub_self]
    have h4 : ⟪A_odd - p_o, v⟫_ℂ = 0 := (patch W_odd).starProjection_inner_eq_zero A_odd v hv
    rw [h1, h2, h3, h4]; ring
  have hproj_eq : V_tot.starProjection (A_even + A_odd) = p_e + p_o :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hsum_mem htot_orth
  have hpe_po_orth : ⟪p_e, p_o⟫_ℂ = 0 := hpe_orth_odd p_o hp_o_mem
  have hpyth : ‖V_tot.starProjection (A_even + A_odd)‖ ^ 2 = ‖p_e‖ ^ 2 + ‖p_o‖ ^ 2 := by
    rw [hproj_eq]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p_e p_o hpe_po_orth
  have hqe := congrArg Complex.re (PackingGram.quadratic A_even W_even H_even hinv_e)
  have hqo := congrArg Complex.re (PackingGram.quadratic A_odd W_odd H_odd hinv_o)
  simp only [Complex.ofReal_re] at hqe hqo
  rw [hpyth, mul_add]
  linarith

end SymmetrySectors

/-! ## 2. Physical-Width Slab Continuum Scaling & UV Suppression (`H = D_N`) -/

section PhysicalWidthSlab

/-- **Physical-Width Slab Continuum Scaling & UV Suppression
(`physical_width_slab_scaling_and_uv_suppression`)**:
For arbitrary slab half-width `H > 0` (`H = D_N` lattice steps for a physical slab `[-1, 1]`) and
mode energy `E > 0`, let `x = H * E` be the dimensionless physical energy-width product:
1. Exact physical-width drop saturation: `2 a_H(E) / (1 - a_H(E)) = exp(2 H E) - 1`;
2. Exact UV cutoff suppression: for `1 ≤ H * E`,
   `2 (H E) exp(-2 H E) / (1 - exp(-2 H E)) ≤ (2 / (1 - exp(-2))) * (H E) * exp(-2 H E)`,
   driving lattice-cutoff modes (`H E = D_N → ∞`) super-exponentially to `0`;
3. Strictly positive IR retention: for every physical IR mass `m = H E > 0`,
   `0 < 2 m exp(-2 m) / (1 - exp(-2 m))`;
4. Per-unit-width mass gap recovery: if `(1 + η) * B_out ≤ B_in` with `0 < B_out` and `0 < η`,
   then `Real.log (1 + η) / (2 * H) ≤ Real.log (B_in / B_out) / (2 * H)`. -/
theorem physical_width_slab_scaling_and_uv_suppression :
    (∀ H E : ℝ, 0 < H → 0 < E →
      let r := Real.exp (-(H * E))
      let a := (1 - r ^ 2) / (1 + r ^ 2)
      0 < a ∧ a < 1 ∧ 2 * a / (1 - a) = Real.exp (2 * H * E) - 1) ∧
    (∀ H E : ℝ, 1 ≤ H * E →
      2 * (H * E) * (Real.exp (-(H * E))) ^ 2 / (1 - (Real.exp (-(H * E))) ^ 2) ≤
        (2 / (1 - Real.exp (-2))) * ((H * E) * Real.exp (-2 * (H * E)))) ∧
    (∀ m : ℝ, 0 < m →
      0 < 2 * m * (Real.exp (-m)) ^ 2 / (1 - (Real.exp (-m)) ^ 2)) ∧
    (∀ H η B_in B_out : ℝ, 0 < H → 0 < η → 0 < B_out → (1 + η) * B_out ≤ B_in →
      Real.log (1 + η) / (2 * H) ≤ Real.log (B_in / B_out) / (2 * H)) := by
  have hbase := single_mode_odd_slab_uv_suppression_and_saturation
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H E hH hE
    have h := hbase.1 (H * E) (mul_pos hH hE)
    simpa [mul_assoc] using h
  · intro H E hHE
    exact hbase.2.1 (H * E) hHE
  · intro m hm
    have hsq : (Real.exp (-m)) ^ 2 = Real.exp (-2 * m) := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hlt1 : Real.exp (-2 * m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden : 0 < 1 - Real.exp (-2 * m) := by linarith
    positivity
  · intro H η B_in B_out hH hη hBout hle
    have hdiv : 1 + η ≤ B_in / B_out := (le_div_iff₀ hBout).mpr hle
    have hlog : Real.log (1 + η) ≤ Real.log (B_in / B_out) :=
      Real.log_le_log (by linarith) hdiv
    exact div_le_div_of_nonneg_right hlog (by positivity)

end PhysicalWidthSlab

end YMMassGap.QuantumRigidity.StressOddSlabRevisit
