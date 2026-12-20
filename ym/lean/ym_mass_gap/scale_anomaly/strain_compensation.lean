module

public import ym_mass_gap.compensation

/-!
# Formalizing the Coupling-Flow Strain Identity, Variational Susceptibility Bound,
# and Heat-Flow Balance Decomposition (`ym/notes/compensation.md` §§3, 8, 9)

In `ym_mass_gap.compensation` (`split.lean`, `flow.lean`), only §§1 and 4 of
`ym/notes/compensation.md` were formalized in Lean; the geometric and variational core of the note
(§§3, 8, and 9) remained paper derivations:

1. **§8 (`variational_giveback_upper`, `variational_slope_sqrt_susceptibility`,
   `surviving_fraction_of_susceptibility`)**:
   Using the excited eigenstate at `λ` as a variational trial state for the vacuum at `λ ± d`
   (`d > 0`) yields the all-volume model-independent inequality:
   ```
     ⟨B⟩₀(λ) - ⟨B⟩₁(λ) ≤ f(λ) / d + (⟨B⟩₀(λ) - ⟨B⟩₀(λ + d))
   ```
   and optimizing `d = √(f(λ) / χ_max)` bounds `|f'(λ)| ≤ 2 √(f(λ) χ_max)`. Because bulk magnetic
   susceptibility `χ_max ∝ L³` is extensive in volume, this single-step variational bound loses two
   powers of `L` (`9⁻ᵏ` summable steps along `3ᵏ` boxes) — the exact Hamiltonian counterpart of the
   `O(L²)` complex-disc bulk-variance wall in `VarianceShield`.

2. **§3 (`StrainFlow`, `strain_hessian_cancellation`, `strain_div_free_zero`,
   `intensive_strain_gap_survival`, `intensive_strain_scaling_mass`)**:
   Factorizing the Dirichlet operator as `L = G^* G` (`⟪x, L y⟫ = ⟪G x, G y⟫` for a gradient map
   `G : H →L[ℝ] K`) and introducing a **Covariant Leibniz Flow-Strain Triple** `(D, D_grad, Σ)`
   satisfying `G (D x) - D_grad (G x) = Σ (G x)`, the second-derivative Hessian terms cancel
   **identically** on every eigenmode `L h = f • h`:
   ```
     2 ⟪G h, D_grad (G h)⟫ - 2 f ⟪h, D h⟫ = -2 ⟪G h, Σ (G h)⟫
   ```
   - Divergence-free / measure-preserving isometric flows (`⟪x, D x⟫ = 0`, `⟪y, D_grad y⟫ = 0`)
     contribute **zero** strain (`⟪G h, Σ (G h)⟫ = 0`), proving §3 Consequence 2 (flow gauge freedom).
   - Because `‖G h‖² = ⟪h, L h⟫ = f` on a unit eigenmode `‖h‖ = 1`, a one-sided **intensive**
     operator bound `⟪y, Σ(λ) y⟫ ≤ c(λ) ‖y‖²` immediately yields `f'(λ) ≥ -2 c(λ) f(λ)` with
     **zero volume factor `L³`**, bypassing §8's extensive-susceptibility wall completely!

3. **§9 (`heat_gap_rate_identity`, `connected_vacuum_strain_negative`)**:
   Identifies the vacuum balance term `𝒱` with `-(κ² / 2)` times the Bochner heat-smoothing rate
   `2 k (m / κ) - 2 (m / κ)² + (2 / κ²) ℬ`, and proves that in the mean-Fisher + connected-Hessian
   split `𝒱 = 𝒱_mean + 𝒱_conn` (`𝒱_mean ≥ 0`), whenever `0 < m < k κ` (the weak-coupling /
   continuum regime below the group Ricci curvature scale `k κ`), `𝒱_conn ≤ m² - k κ m < 0`:
   100% of the vacuum cancellation must come from the connected Hessian–gradient correlation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace
open Set Real YMMassGap.Compensation

namespace YMMassGap.ScaleAnomaly

/-! ## 1. All-Volume Variational Give-Back & Susceptibility Bound (`compensation.md` §8) -/

section VariationalSusceptibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E B : H →L[ℝ] H}

/-- Predicate stating that `S₀` is a variational ground-state branch of `family E B`, i.e.,
`S₀.level lam ≤ ⟪x, (E + lam • B) x⟫` for every unit vector `x` and coupling `lam`. -/
def IsGroundBranch (S₀ : Branch (family E B)) : Prop :=
  ∀ (lam : ℝ) (x : H), ‖x‖ = 1 → S₀.level lam ≤ ⟪x, family E B lam x⟫

/-- **Exact All-Volume Variational Give-Back Upper Bound (`compensation.md` §8, eq. 7)**:
Using `S₀.vec (lam + d)` at coupling `lam` and `S₁.vec lam` at coupling `lam + d` as variational
trial states against `IsGroundBranch S₀`, for every `d > 0`:
`mean B (S₀.vec lam) - mean B (S₁.vec lam) ≤ gap S₀ S₁ lam / d + (mean B (S₀.vec lam) - mean B (S₀.vec (lam + d)))`. -/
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

/-- **Mirror All-Volume Variational Give-Back Bound at `lam - d` (`d > 0`)**:
`mean B (S₁.vec lam) - mean B (S₀.vec lam) ≤ gap S₀ S₁ lam / d + (mean B (S₀.vec (lam - d)) - mean B (S₀.vec lam))`. -/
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

/-- **Optimal-Step Susceptibility Slope Bound (`compensation.md` §8, eq. 8a)**:
If `0 < gap S₀ S₁ lam`, `0 < χ_max`, and at the optimal step `d = √(gap S₀ S₁ lam / χ_max)`
the vacuum magnetic susceptibility drop satisfies
`mean B (S₀.vec lam) - mean B (S₀.vec (lam + d)) ≤ χ_max * d` and
`mean B (S₀.vec (lam - d)) - mean B (S₀.vec lam) ≤ χ_max * d`, then:
`|deriv (gap S₀ S₁) lam| ≤ 2 * √(gap S₀ S₁ lam * χ_max)`. -/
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

/-- **Variational Lower Bound on the Surviving Fraction (`compensation.md` §8, eq. 8b)**:
Whenever `0 < f`, `0 < e` (`electric > 0`), `0 ≤ lam`, `0 ≤ χ_max`, and
`-f' ≤ 2 * √(f * χ_max)` with `e = f - lam * f'`, the surviving fraction `f / e` obeys
`1 / (1 + 2 * lam * √(χ_max / f)) ≤ f / e`. -/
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

/-! ## 2. Hilbert-Space Covariant Strain Identity & Intensive Gap Survival (`compensation.md` §3) -/

section StrainIdentity

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- **Covariant Leibniz Flow-Strain Triple (`compensation.md` §3)**:
Given a gradient operator `G : H →L[ℝ] K`, a `StrainFlow G` packages:
- `D : H →L[ℝ] H`: scalar advection along the flow field `v` (`D u = ⟨v, ∇u⟩`),
- `D_grad : K →L[ℝ] K`: covariant advection on gradients (`D_grad X = ∇_v X`),
- `strain : K →L[ℝ] K`: covariant strain tensor (`strain X = ∇_X v`, so `strain + strain^* = ℒ_v g`),
satisfying the covariant commutator / Leibniz identity `G (D x) - D_grad (G x) = strain (G x)`. -/
structure StrainFlow (G : H →L[ℝ] K) where
  D : H →L[ℝ] H
  D_grad : K →L[ℝ] K
  strain : K →L[ℝ] K
  leibniz : ∀ x : H, G (D x) - D_grad (G x) = strain (G x)

/-- **Exact Hessian-Cancellation Strain Identity (`compensation.md` §3, eq. 3)**:
Let `L : H →L[ℝ] H` be the Dirichlet operator of `G` (`∀ x y, ⟪x, L y⟫ = ⟪G x, G y⟫`).
For **every** eigenmode `h : H` with `L h = f • h` and **every** `F : StrainFlow G`, the second-order
Hessian advection `2 ⟪G h, F.D_grad (G h)⟫` and eigenvalue drift `2 f ⟪h, F.D h⟫` cancel down to
minus twice the quadratic strain along `G h`:
`2 * ⟪G h, F.D_grad (G h)⟫ - 2 * f * ⟪h, F.D h⟫ = -(2 * ⟪G h, F.strain (G h)⟫)`. -/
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

/-- **Flow-Field Gauge Freedom / Divergence-Free Killing Neutrality (`compensation.md` §3.2)**:
If `W : StrainFlow G` is measure-preserving and metric-preserving (`∀ x, ⟪x, W.D x⟫ = 0` and
`∀ y, ⟪y, W.D_grad y⟫ = 0`, corresponding to `div(ρ w) = 0` with isometric transport), then its
quadratic strain vanishes identically on **every** Dirichlet eigenmode `L h = f • h`! -/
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

/-- On any unit Dirichlet eigenmode (`‖h‖ = 1`, `L h = f • h`), the squared gradient norm equals
the eigenvalue `f` (`‖G h‖² = f`). -/
theorem dirichlet_grad_norm_sq {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {h : H} {f : ℝ} (hunit : ‖h‖ = 1) (heig : L h = f • h) :
    ‖G h‖ ^ 2 = f := by
  rw [← real_inner_self_eq_norm_sq, ← hDir h h, heig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hunit]
  ring

/-- **Volume-Free Intensive Stretching Survival (`compensation.md` §3.1, eq. 4)**:
Suppose along `t ∈ [a, b]`, unit Dirichlet eigenmodes `h t` (`L t (h t) = f t • h t`, `‖h t‖ = 1`)
evolve under flow-strain triples `F t : StrainFlow (G t)` with gap derivative
`f' t = -2 * ⟪G t (h t), (F t).strain (G t (h t))⟫`.
If the **intensive** operator stretching along `G t (h t)` is bounded above by `c t`
(`⟪G t (h t), (F t).strain (G t (h t))⟫ ≤ c t * ‖G t (h t)‖²`, no lower bound on `strain` and
**zero volume factor `L³`**!), then for any primitive `Γ` of `c`:
`f a * exp (-2 * (Γ b - Γ a)) ≤ f b`. -/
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

/-! ## 3. Heat-Flow Balance Rate & Connected Hessian Decomposition (`compensation.md` §9) -/

section HeatBalance

/-- **Bochner Heat-Smoothing Rate Identity (`compensation.md` §9, eqs. 10–11)**:
In the second-order vacuum balance `m² = B + k * κ * m + V` (`κ ≠ 0`), where `B ≥ 0` is the
mode bending `κ² ∫ ‖∇² f‖² dρ`, `k * κ * m` is the group Ricci curvature contribution, and `V`
is the vacuum strain term, `V` equals `-(κ² / 2)` times the Bochner heat-smoothing rate
`r_heat := 2 * k * (m / κ) - 2 * (m / κ)² + (2 / κ²) * B`. -/
theorem heat_gap_rate_identity {m B k κ V : ℝ} (hκ : κ ≠ 0)
    (hbal : m ^ 2 = B + k * κ * m + V) :
    V = -(κ ^ 2 / 2) * (2 * k * (m / κ) - 2 * (m / κ) ^ 2 + 2 / κ ^ 2 * B) := by
  have hV : V = m ^ 2 - B - k * κ * m := by linarith
  rw [hV]
  field_simp [hκ]
  ring

/-- **Connected Vacuum-Strain Dominance Below the Curvature Scale (`compensation.md` §9, eq. 12)**:
Split the vacuum balance term as `V = V_mean + V_conn`, where `V_mean = 4 κ² tr(F G) ≥ 0` is the
nonnegative average Fisher concavity contribution and `V_conn` is the connected Hessian–gradient
correlation. Whenever `0 ≤ B` (bending is nonnegative), `0 ≤ V_mean`, and `0 < m < k * κ` (the
weak-coupling / continuum regime where the physical mass is smaller than the bare group Ricci
curvature scale `k * κ`), the connected vacuum correlation is **strictly negative**:
`V_conn ≤ m² - k * κ * m < 0`. -/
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
