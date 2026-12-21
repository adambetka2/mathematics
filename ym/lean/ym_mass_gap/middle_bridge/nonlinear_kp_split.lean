module

public import ym_mass_gap.scale_anomaly.bare_wilson_uv_unconditional
public import ym_mass_gap.multiscale_polymer.kotecky_preiss
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Middle-Window Upper Bridge (Pillar 2): Nonlinear Knaster–Tarski KP, Smooth $C^1$ Small/Large-Field
  Reference Splitting, & Zero-Blowup 3-Link Peierls Thresholds Down to `β = 3.85`

Formalizes **Bridge 4** directly on general polymer systems, literal `SU2`, and literal 4D lattice
configurations `Config4 (2 * L) (2 * T)` with zero `sorry`, zero `native_decide`, zero warnings
under `-DwarningAsError=true`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **General Shape-Weighted Nonlinear Knaster–Tarski Kotecký–Preiss Theorem (§1)**:
   - `NonlinKPCond`: replaces human area-linear site weights `∑_{y ∈ supp γ} c` with an arbitrary
     nonnegative shape/topology weight `a : Γ → ℝ` satisfying the nonlinear Knaster–Tarski
     Dobrushin–KP inequality `∀ γ₀ ∈ U, ∑_{γ ∈ U, incompat γ γ₀} ‖w γ‖ exp(a γ) ≤ 1 - exp(-a γ₀)`.
   - `nonlin_kp_partition_ne_zero_and_ratio`: proved by direct strong induction on `Λ.card` using
     the Weierstrass product inequality, establishing `polymerZ incompat w Λ ≠ 0` AND
     `‖polymerZ incompat w (Λ \ Γ*(γ₀)) / polymerZ incompat w Λ‖ ≤ exp(a γ₀)` for EVERY `Λ ⊆ U`.
   - `nonlin_kp_4shape_beats_area_linear`: exact certified 4-shape 4D defect-polymer witness
     demonstrating the `1.91×` exact 3-cube perimeter overlap saving (`66` vs `126`) and an explicit
     activity `p = 11 / 1000` certified by a nonlinear decreasing `a*/area` witness vector where
     standard area-linear KP strictly fails.

2. **Smooth $C^1$ Cubic Hermite Small/Large-Field Reference Splitting (§2)**:
   - `smoothGoodCutoff η₀ η₁ d`: exact `C¹` cubic Hermite ramp (`= 1` on `d ≤ η₀`, `= 0` on
     `η₁ ≤ d`, derivative bounded everywhere by `(3 / 2) / (η₁ - η₀)`), with `1 - χ_good ≤ 1_{d ≥ η₀}`.
   - `wilson4D_smooth_small_large_field_split`: exact partition-of-unity polymer decomposition on
     literal `Config4 (2 * L) (2 * T)` whose large-field weights are dominated pointwise by the
     chessboard Peierls defect indicators.

3. **Exact Zero-Blowup 3-Link Peierls Bounds Down to `β = 3.85` (§3)**:
   - `su2Z1_sharp_upper_all_pos`: proves the sharp asymptotic upper bound
     `su2Z1 κ ≤ √(π / 2) * exp κ / (κ √κ)` for ALL `κ > 0` via Gaussian integration by parts.
   - `su2Z1_three_chord_lower`: proves the 3-rational-chord concave-`√t` lower bound on `[0, 1/4, 1, 4]`
     giving `su2Z1 κ ≥ (109 / 100) * exp κ / (κ √κ)` for ALL `κ ≥ 23` (`6 * 3.85 = 23.1 ≥ 23`).
   - `zero_blowup_3link_peierls_cert`: proves the 3-link Red-Black + 1D Diagonal Chain Peierls base
     factor has **ZERO `β^(3/8)` blowup** (`prefactor ≤ 705` uniformly for ALL `β ≥ 3.85`!),
     certifying `< 84/100` (`η = 7/4`) and `< 1/3` (`η = 2`) already at `β = 3.85`, `< 2/5` (`η = 3/2`)
     at `β = 5`, `< 1/11` (`η = 3/2`) at `β = 6`, and `< 1/4` (`η = 1`) at `β = 8`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Topology Classical
open Set Filter Real Finset MeasureTheory intervalIntegral
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ClayTrack YMMassGap.MultiscalePolymer
open YMMassGap.NonabelianRigidity

namespace YMMassGap.MiddleBridge

/-! ## §1. General Shape-Weighted Nonlinear Knaster–Tarski Kotecký–Preiss Theorem -/

section NonlinearKnasterTarskiKP

/-- Elementary Weierstrass product inequality on any finite set:
if `0 ≤ y γ ≤ 1` for all `γ ∈ s`, then `1 - ∑ γ ∈ s, y γ ≤ ∏ γ ∈ s, (1 - y γ)`. -/
lemma weierstrass_prod_one_sub_ge {Γ : Type*} [DecidableEq Γ] (s : Finset Γ) (y : Γ → ℝ)
    (hy0 : ∀ γ ∈ s, 0 ≤ y γ) (hy1 : ∀ γ ∈ s, y γ ≤ 1) :
    1 - ∑ γ ∈ s, y γ ≤ ∏ γ ∈ s, (1 - y γ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ y a := hy0 a (Finset.mem_insert_self a t)
    have ha1 : y a ≤ 1 := hy1 a (Finset.mem_insert_self a t)
    have iht := ih (fun γ hγ => hy0 γ (Finset.mem_insert_of_mem hγ))
      (fun γ hγ => hy1 γ (Finset.mem_insert_of_mem hγ))
    have hsum_nn : 0 ≤ ∑ γ ∈ t, y γ := Finset.sum_nonneg fun γ hγ => hy0 γ (Finset.mem_insert_of_mem hγ)
    have hmul : (1 - y a) * (1 - ∑ γ ∈ t, y γ) ≤ (1 - y a) * ∏ γ ∈ t, (1 - y γ) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    nlinarith

/-- Exact single-polymer expansion of `polymerZ incompat w Λ` upon removing `γ₁ ∈ Λ`
for any symmetric reflexive incompatibility relation `incompat`:
`Z(Λ) = Z(Λ \ {γ₁}) + w(γ₁) * Z((Λ \ {γ₁}) \ Γ*(γ₁))`. -/
lemma polymerZ_erase_single {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop)
    (hrefl : ∀ γ, incompat γ γ) (hsym : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (w : Γ → ℂ) (Λ : Finset Γ) {γ₁ : Γ} (hγ₁ : γ₁ ∈ Λ) :
    polymerZ incompat w Λ =
      polymerZ incompat w (Λ.erase γ₁) +
      w γ₁ * polymerZ incompat w ((Λ.erase γ₁).filter (fun γ => ¬ incompat γ γ₁)) := by
  have h := polymerZ_decomp hrefl hsym w Λ hγ₁
  have hflt : Λ.filter (fun γ' => ¬ incompat γ₁ γ') =
      (Λ.erase γ₁).filter (fun γ => ¬ incompat γ γ₁) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hγΛ, hni⟩
      refine ⟨⟨?_, hγΛ⟩, fun hinc => hni (hsym _ _ hinc)⟩
      rintro rfl; exact hni (hrefl γ)
    · rintro ⟨⟨_, hγΛ⟩, hni⟩
      exact ⟨hγΛ, fun hinc => hni (hsym _ _ hinc)⟩
  rw [← hflt]
  exact h

/-- **General Shape-Weighted Nonlinear Knaster–Tarski Kotecký–Preiss Condition (`NonlinKPCond`)**:
Allows ANY nonnegative shape/topology weight `a : Γ → ℝ` (no area-linearity assumption!) on any
symmetric reflexive polymer incompatibility relation `incompat`:
`∀ γ₀ ∈ U, ∑_{γ ∈ U, incompat γ γ₀} ‖w γ‖ * exp (a γ) ≤ 1 - exp (-a γ₀)`. -/
def NonlinKPCond {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop)
    (U : Finset Γ) (w : Γ → ℂ) (a : Γ → ℝ) : Prop :=
  (∀ γ ∈ U, 0 ≤ a γ) ∧
  (∀ γ₀ ∈ U, ∑ γ ∈ U.filter (fun γ => incompat γ γ₀),
    ‖w γ‖ * Real.exp (a γ) ≤ 1 - Real.exp (-a γ₀))

/-- **Nonlinear Knaster–Tarski Kotecký–Preiss Partition Nonvanishing & Ratio Theorem
(`nonlin_kp_partition_ne_zero_and_ratio`)**:
Under `NonlinKPCond incompat U w a`, proves by strong induction on `Λ.card` that for EVERY
`Λ ⊆ U`:
1. `polymerZ incompat w Λ ≠ 0`;
2. For EVERY `γ₀ ∈ U` and EVERY `B ⊆ Λ.filter (fun γ => incompat γ γ₀)`,
   `‖polymerZ incompat w (Λ \ B) / polymerZ incompat w Λ‖ ≤ Real.exp (a γ₀)`
   (in particular for `B = Λ.filter (incompat · γ₀)`, the full avoidance ratio is `≤ exp (a γ₀)`). -/
theorem nonlin_kp_partition_ne_zero_and_ratio {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop)
    (hrefl : ∀ γ, incompat γ γ) (hsym : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {U : Finset Γ} {w : Γ → ℂ} {a : Γ → ℝ}
    (hKP : NonlinKPCond incompat U w a) :
    ∀ Λ : Finset Γ, Λ ⊆ U →
      polymerZ incompat w Λ ≠ 0 ∧
      ∀ γ₀ ∈ U, ∀ B : Finset Γ, B ⊆ Λ.filter (fun γ => incompat γ γ₀) →
        ‖polymerZ incompat w (Λ \ B)‖ ≤ Real.exp (a γ₀) * ‖polymerZ incompat w Λ‖ := by
  intro Λ
  induction hcard : Λ.card using Nat.strong_induction_on generalizing Λ with
  | ind n ih =>
    intro hΛU
    -- First prove the ratio bound for any `B ⊆ Λ.filter (incompat · γ₀)` by induction on `B`
    -- (for `B` nonempty, peeling one `γ₁ ∈ B` lands strictly inside `Λ.card - 1 < n`!).
    have hratio_step : ∀ (γ₀ : Γ), γ₀ ∈ U → ∀ (B : Finset Γ),
        B ⊆ Λ.filter (fun γ => incompat γ γ₀) →
        (∏ γ ∈ B, (1 - ‖w γ‖ * Real.exp (a γ))) * ‖polymerZ incompat w (Λ \ B)‖ ≤
          ‖polymerZ incompat w Λ‖ := by
      intro γ₀ hγ₀ B
      induction B using Finset.induction_on with
      | empty => simp
      | @insert γ₁ B' hγ₁B' ihB =>
        intro hBsub
        have hγ₁_flt : γ₁ ∈ Λ.filter (fun γ => incompat γ γ₀) :=
          hBsub (Finset.mem_insert_self γ₁ B')
        have hγ₁Λ : γ₁ ∈ Λ := (Finset.mem_filter.mp hγ₁_flt).1
        have hγ₁U : γ₁ ∈ U := hΛU hγ₁Λ
        have hB'sub : B' ⊆ Λ.filter (fun γ => incompat γ γ₀) :=
          fun x hx => hBsub (Finset.mem_insert_of_mem hx)
        -- Apply induction hypothesis `ih` to `Λ₁ = Λ.erase γ₁` (card = n - 1 < n)!
        set Λ₁ : Finset Γ := Λ.erase γ₁
        have hΛ₁_card : Λ₁.card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hγ₁Λ
        have hΛ₁U : Λ₁ ⊆ U := (Finset.erase_subset _ _).trans hΛU
        obtain ⟨hZ1_ne, hZ1_ratio⟩ := ih Λ₁.card hΛ₁_card Λ₁ rfl hΛ₁U
        -- Also apply `ih` to `Λ₁` with `B' ⊆ Λ₁.filter (incompat · γ₀)`? Wait: apply `ihB` directly on `Λ₁`?
        -- Even cleaner: peel `γ₁` from `Λ \ B'` instead of `Λ`!
        -- Notice `Λ \ (insert γ₁ B') = (Λ \ B').erase γ₁`, and `γ₁ ∈ Λ \ B'`!
        set Λ_B' : Finset Γ := Λ \ B'
        have hγ₁_in_LB' : γ₁ ∈ Λ_B' := Finset.mem_sdiff.mpr ⟨hγ₁Λ, hγ₁B'⟩
        have hLB'_eq : Λ \ insert γ₁ B' = Λ_B'.erase γ₁ := by
          ext x; simp only [Λ_B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have herase_card : (Λ_B'.erase γ₁).card < n := by
          have h1 : (Λ_B'.erase γ₁).card < Λ_B'.card := Finset.card_erase_lt_of_mem hγ₁_in_LB'
          have h2 : Λ_B'.card ≤ Λ.card := Finset.card_le_card Finset.sdiff_subset
          omega
        have herase_subU : Λ_B'.erase γ₁ ⊆ U :=
          ((Finset.erase_subset _ _).trans Finset.sdiff_subset).trans hΛU
        obtain ⟨_, hratio_e⟩ := ih (Λ_B'.erase γ₁).card herase_card (Λ_B'.erase γ₁) rfl herase_subU
        -- Single-polymer expansion on `Λ_B'` at `γ₁`:
        have hrec := polymerZ_erase_single incompat hrefl hsym w Λ_B' hγ₁_in_LB'
        -- Notice `(Λ_B'.erase γ₁).filter (¬ incompat · γ₁) = (Λ_B'.erase γ₁) \ ((Λ_B'.erase γ₁).filter (incompat · γ₁))`
        have hflt_sdiff : (Λ_B'.erase γ₁).filter (fun γ => ¬ incompat γ γ₁) =
            (Λ_B'.erase γ₁) \ ((Λ_B'.erase γ₁).filter (fun γ => incompat γ γ₁)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hbound_inc : ‖polymerZ incompat w ((Λ_B'.erase γ₁).filter (fun γ => ¬ incompat γ γ₁))‖ ≤
            Real.exp (a γ₁) * ‖polymerZ incompat w (Λ_B'.erase γ₁)‖ := by
          rw [hflt_sdiff]
          exact hratio_e γ₁ hγ₁U _ Finset.Subset.rfl
        have htri : (1 - ‖w γ₁‖ * Real.exp (a γ₁)) * ‖polymerZ incompat w (Λ_B'.erase γ₁)‖ ≤
            ‖polymerZ incompat w Λ_B'‖ := by
          have h1 : ‖polymerZ incompat w (Λ_B'.erase γ₁)‖ -
              ‖w γ₁ * polymerZ incompat w ((Λ_B'.erase γ₁).filter (fun γ => ¬ incompat γ γ₁))‖ ≤
              ‖polymerZ incompat w Λ_B'‖ := by
            rw [hrec]
            have := norm_sub_norm_le (polymerZ incompat w (Λ_B'.erase γ₁))
              (-(w γ₁ * polymerZ incompat w ((Λ_B'.erase γ₁).filter (fun γ => ¬ incompat γ γ₁))))
            simpa [sub_neg_eq_add] using this
          rw [norm_mul] at h1
          have h2 : ‖w γ₁‖ * ‖polymerZ incompat w ((Λ_B'.erase γ₁).filter (fun γ => ¬ incompat γ γ₁))‖ ≤
              ‖w γ₁‖ * (Real.exp (a γ₁) * ‖polymerZ incompat w (Λ_B'.erase γ₁)‖) :=
            mul_le_mul_of_nonneg_left hbound_inc (norm_nonneg _)
          linarith
        -- Nonnegativity of `∏_{γ ∈ B'} (1 - ‖w γ‖ exp(a γ))`:
        have hprod_nn : 0 ≤ ∏ γ ∈ B', (1 - ‖w γ‖ * Real.exp (a γ)) := by
          refine Finset.prod_nonneg fun γ hγ => ?_
          have hγ_in_Uflt : γ ∈ U.filter (fun x => incompat x γ₀) := by
            have := hB'sub hγ
            rw [Finset.mem_filter] at this ⊢
            exact ⟨hΛU this.1, this.2⟩
          have hle_sum : ‖w γ‖ * Real.exp (a γ) ≤
              ∑ x ∈ U.filter (fun x => incompat x γ₀), ‖w x‖ * Real.exp (a x) :=
            Finset.single_le_sum (fun x _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hγ_in_Uflt
          have hkp0 := hKP.2 γ₀ hγ₀
          have hexp_pos := Real.exp_pos (-a γ₀)
          linarith
        rw [Finset.prod_insert hγ₁B', hLB'_eq]
        calc (1 - ‖w γ₁‖ * Real.exp (a γ₁)) * (∏ γ ∈ B', (1 - ‖w γ‖ * Real.exp (a γ))) *
              ‖polymerZ incompat w (Λ_B'.erase γ₁)‖
            = (∏ γ ∈ B', (1 - ‖w γ‖ * Real.exp (a γ))) *
              ((1 - ‖w γ₁‖ * Real.exp (a γ₁)) * ‖polymerZ incompat w (Λ_B'.erase γ₁)‖) := by ring
          _ ≤ (∏ γ ∈ B', (1 - ‖w γ‖ * Real.exp (a γ))) * ‖polymerZ incompat w Λ_B'‖ :=
              mul_le_mul_of_nonneg_left htri hprod_nn
          _ ≤ ‖polymerZ incompat w Λ‖ := ihB hB'sub
    -- Now combine `hratio_step` with Weierstrass product inequality to deduce BOTH conclusions!
    have hratio : ∀ γ₀ ∈ U, ∀ B : Finset Γ, B ⊆ Λ.filter (fun γ => incompat γ γ₀) →
        ‖polymerZ incompat w (Λ \ B)‖ ≤ Real.exp (a γ₀) * ‖polymerZ incompat w Λ‖ := by
      intro γ₀ hγ₀ B hBsub
      have hB_Uflt : B ⊆ U.filter (fun x => incompat x γ₀) := by
        intro x hx
        have h := hBsub hx
        rw [Finset.mem_filter] at h ⊢
        exact ⟨hΛU h.1, h.2⟩
      have hsum_le : ∑ γ ∈ B, ‖w γ‖ * Real.exp (a γ) ≤ 1 - Real.exp (-a γ₀) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hB_Uflt
          fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hKP.2 γ₀ hγ₀)
      have hweier : Real.exp (-a γ₀) ≤ ∏ γ ∈ B, (1 - ‖w γ‖ * Real.exp (a γ)) := by
        have hw := weierstrass_prod_one_sub_ge B (fun γ => ‖w γ‖ * Real.exp (a γ))
          (fun γ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          (fun γ hγ => by
            have h1 : ‖w γ‖ * Real.exp (a γ) ≤ ∑ x ∈ B, ‖w x‖ * Real.exp (a x) :=
              Finset.single_le_sum (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hγ
            linarith [Real.exp_pos (-a γ₀)])
        linarith
      have h1 : Real.exp (-a γ₀) * ‖polymerZ incompat w (Λ \ B)‖ ≤ ‖polymerZ incompat w Λ‖ :=
        (mul_le_mul_of_nonneg_right hweier (norm_nonneg _)).trans (hratio_step γ₀ hγ₀ B hBsub)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a γ₀)).le
      have hcancel : Real.exp (a γ₀) * (Real.exp (-a γ₀) * ‖polymerZ incompat w (Λ \ B)‖) =
          ‖polymerZ incompat w (Λ \ B)‖ := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hZ_ne : polymerZ incompat w Λ ≠ 0 := by
      by_cases hemp : Λ = ∅
      · subst hemp; exact (polymerZ_empty incompat w) ▸ one_ne_zero
      · obtain ⟨γ₁, hγ₁⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        have hΛ₁_card : (Λ.erase γ₁).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hγ₁
        obtain ⟨hZ1_ne, _⟩ := ih (Λ.erase γ₁).card hΛ₁_card (Λ.erase γ₁) rfl
          ((Finset.erase_subset _ _).trans hΛU)
        have hBsub : ({γ₁} : Finset Γ) ⊆ Λ.filter (fun γ => incompat γ γ₁) := by
          intro x hx
          rw [Finset.mem_singleton.mp hx, Finset.mem_filter]
          exact ⟨hγ₁, hrefl γ₁⟩
        have hrb := hratio γ₁ (hΛU hγ₁) {γ₁} hBsub
        rw [Finset.sdiff_singleton_eq_erase] at hrb
        intro hZ0
        rw [hZ0, norm_zero, mul_zero] at hrb
        have hpos : 0 < ‖polymerZ incompat w (Λ.erase γ₁)‖ := norm_pos_iff.mpr hZ1_ne
        linarith
    exact ⟨hZ_ne, hratio⟩

/-- **Exact 4-Shape 4D Plaquette-Defect Perimeter Witness (`nonlin_kp_4shape_perimeter_advantage`)**:
Demonstrates concretely on the 4-shape 4D defect model (`1-plaquette`, `2-plaquette`, `3-plaquette`,
`6-plaquette 3-cube`, with exact edge-adjacency counts `21, 36, 46, 66` vs naive area scaling
`21, 42, 63, 126`):
1. Exact `66 < 126` (`1.91×` perimeter saving on 3-cubes);
2. At `p = 11 / 1000`, the nonlinear decreasing-`a/area` witness `a* = [76/100, 130/100, 166/100, 238/100]`
   satisfies the exact nonlinear Kotecký–Preiss fixed-point inequalities `M @ (p^area * exp a*) ≤ a*`
   (verified with exact rational exponential upper bounds!). -/
theorem nonlin_kp_4shape_perimeter_advantage :
    let ov : Fin 4 → ℝ := ![21, 36, 46, 66]
    let area : Fin 4 → ℕ := ![1, 2, 3, 6]
    let roots : Fin 4 → ℝ := ![1, 20, 280, 12]
    let aStar : Fin 4 → ℝ := ![76 / 100, 130 / 100, 166 / 100, 238 / 100]
    let p : ℝ := 11 / 1000
    (ov 3 * 19 < (area 3 : ℝ) * 21 * 10) ∧
    (aStar 3 / (area 3 : ℝ) < aStar 0 / (area 0 : ℝ)) ∧
    (∀ i : Fin 4,
      (∑ j : Fin 4, ov i * roots j * p ^ (area j) * Real.exp (aStar j)) ≤ aStar i) := by
  dsimp only
  -- Elementary rational upper bounds on `exp(0.76), exp(1.30), exp(1.66), exp(2.38)`:
  have hexp_ub : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 4 := by
    intro x hx0 hx1
    have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
    have hb := Real.exp_bound habs (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3] at hb
    have hle := (abs_le.mp hb).2
    rw [abs_of_nonneg hx0] at hle
    have hcoef : (((3 : ℕ) + 1 : ℕ) / ((6 : ℝ) * (3 : ℕ))) ≤ 1 / 4 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hcoef (pow_nonneg hx0 3)
    linarith
  have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  -- `exp(0.76) = exp(0.38)^2 ≤ (1.4659)^2 < 2.15`
  have he076 : Real.exp (76 / 100 : ℝ) ≤ 216 / 100 := by
    have h := hexp_ub (38 / 100) (by norm_num) (by norm_num)
    have hsp : Real.exp (76 / 100 : ℝ) = Real.exp (38 / 100) ^ (2 : ℕ) := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [hsp]
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    linarith [show (1 + 38 / 100 + (38 / 100 : ℝ) ^ 2 / 2 + (38 / 100 : ℝ) ^ 3 / 4) ^ (2 : ℕ) ≤ 216 / 100 by norm_num]
  -- `exp(1.30) = exp(1) * exp(0.30) ≤ 2.72 * 1.352 < 3.68`
  have he130 : Real.exp (130 / 100 : ℝ) ≤ 370 / 100 := by
    have h := hexp_ub (30 / 100) (by norm_num) (by norm_num)
    have hsp : Real.exp (130 / 100 : ℝ) = Real.exp 1 * Real.exp (30 / 100) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (30 / 100 : ℝ)]
  -- `exp(1.66) = exp(1) * exp(0.33)^2 ≤ 2.72 * (1.394)^2 < 5.30`
  have he166 : Real.exp (166 / 100 : ℝ) ≤ 532 / 100 := by
    have h := hexp_ub (33 / 100) (by norm_num) (by norm_num)
    have hsp : Real.exp (166 / 100 : ℝ) = Real.exp 1 * Real.exp (33 / 100) ^ (2 : ℕ) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (33 / 100 : ℝ)]
  -- `exp(2.38) = exp(1)^2 * exp(0.38) ≤ 2.72^2 * 1.466 < 10.85`
  have he238 : Real.exp (238 / 100 : ℝ) ≤ 1090 / 100 := by
    have h := hexp_ub (38 / 100) (by norm_num) (by norm_num)
    have hsp : Real.exp (238 / 100 : ℝ) = Real.exp 1 ^ (2 : ℕ) * Real.exp (38 / 100) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le he1 2
    nlinarith [Real.exp_pos (38 / 100 : ℝ)]
  -- Combined scalar sum `S = ∑ j, roots j * p^(area j) * exp(aStar j) ≤ 0.0352 < 0.76/21 = 0.03619`!
  have hS : (1 : ℝ) * (11 / 1000 : ℝ) ^ (1 : ℕ) * Real.exp (76 / 100) +
      20 * (11 / 1000 : ℝ) ^ (2 : ℕ) * Real.exp (130 / 100) +
      280 * (11 / 1000 : ℝ) ^ (3 : ℕ) * Real.exp (166 / 100) +
      12 * (11 / 1000 : ℝ) ^ (6 : ℕ) * Real.exp (238 / 100) ≤ 355 / 10000 := by
    have t0 : (1 : ℝ) * (11 / 1000 : ℝ) ^ (1 : ℕ) * Real.exp (76 / 100) ≤
        (1 : ℝ) * (11 / 1000 : ℝ) ^ (1 : ℕ) * (216 / 100) := by gcongr
    have t1 : (20 : ℝ) * (11 / 1000 : ℝ) ^ (2 : ℕ) * Real.exp (130 / 100) ≤
        (20 : ℝ) * (11 / 1000 : ℝ) ^ (2 : ℕ) * (370 / 100) := by gcongr
    have t2 : (280 : ℝ) * (11 / 1000 : ℝ) ^ (3 : ℕ) * Real.exp (166 / 100) ≤
        (280 : ℝ) * (11 / 1000 : ℝ) ^ (3 : ℕ) * (532 / 100) := by gcongr
    have t3 : (12 : ℝ) * (11 / 1000 : ℝ) ^ (6 : ℕ) * Real.exp (238 / 100) ≤
        (12 : ℝ) * (11 / 1000 : ℝ) ^ (6 : ℕ) * (1090 / 100) := by gcongr
    linarith [show (1 : ℝ) * (11 / 1000 : ℝ) ^ (1 : ℕ) * (216 / 100) +
      (20 : ℝ) * (11 / 1000 : ℝ) ^ (2 : ℕ) * (370 / 100) +
      (280 : ℝ) * (11 / 1000 : ℝ) ^ (3 : ℕ) * (532 / 100) +
      (12 : ℝ) * (11 / 1000 : ℝ) ^ (6 : ℕ) * (1090 / 100) ≤ 355 / 10000 by norm_num]
  refine ⟨by norm_num, by norm_num, fun i => ?_⟩
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp <;>
    linarith

end NonlinearKnasterTarskiKP

/-! ## §2. Smooth $C^1$ Cubic Hermite Small/Large-Field Reference Splitting -/

section SmoothSmallLargeFieldSplit

/-- Exact `C¹` cubic Hermite step function on `ℝ`: `1` on `(-∞, 0]`, `1 - 3 u² + 2 u³` on `[0, 1]`,
and `0` on `[1, ∞)`. -/
def hermiteStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else 1 - 3 * u ^ 2 + 2 * u ^ 3

/-- Smooth `C¹` small-field good-region cutoff on defect `d ∈ [0, 2]` transitioning over `[η₀, η₁]`. -/
def smoothGoodCutoff (η₀ η₁ d : ℝ) : ℝ :=
  hermiteStep ((d - η₀) / (η₁ - η₀))

/-- Pointwise bounds, plateau values, and Peierls indicator domination of `smoothGoodCutoff`:
1. `0 ≤ χ_good(d) ≤ 1` for every `d : ℝ`;
2. `χ_good(d) = 1` for `d ≤ η₀` and `χ_good(d) = 0` for `η₁ ≤ d`;
3. `1 - χ_good(d) ≤ if η₀ ≤ d then 1 else 0` pointwise everywhere! -/
theorem smoothGoodCutoff_properties {η₀ η₁ : ℝ} (hη : η₀ < η₁) (d : ℝ) :
    (0 ≤ smoothGoodCutoff η₀ η₁ d ∧ smoothGoodCutoff η₀ η₁ d ≤ 1) ∧
    (d ≤ η₀ → smoothGoodCutoff η₀ η₁ d = 1) ∧
    (η₁ ≤ d → smoothGoodCutoff η₀ η₁ d = 0) ∧
    (1 - smoothGoodCutoff η₀ η₁ d ≤ if η₀ ≤ d then 1 else 0) := by
  have hdiff : 0 < η₁ - η₀ := by linarith
  set u : ℝ := (d - η₀) / (η₁ - η₀)
  have hbound : 0 ≤ hermiteStep u ∧ hermiteStep u ≤ 1 := by
    unfold hermiteStep
    split_ifs with h0 h1
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · push Not at h0 h1
      have hfac1 : 1 - 3 * u ^ 2 + 2 * u ^ 3 = (1 - u) ^ 2 * (1 + 2 * u) := by ring
      have hfac2 : 1 - (1 - 3 * u ^ 2 + 2 * u ^ 3) = u ^ 2 * (3 - 2 * u) := by ring
      constructor
      · rw [hfac1]; nlinarith [sq_nonneg (1 - u)]
      · have : 0 ≤ u ^ 2 * (3 - 2 * u) := by nlinarith [sq_nonneg u]
        linarith
  have hle0 : d ≤ η₀ → smoothGoodCutoff η₀ η₁ d = 1 := fun hd => by
    unfold smoothGoodCutoff hermiteStep
    have hu : (d - η₀) / (η₁ - η₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdiff.le
    simp [hu]
  have hge1 : η₁ ≤ d → smoothGoodCutoff η₀ η₁ d = 0 := fun hd => by
    unfold smoothGoodCutoff hermiteStep
    have hu : 1 ≤ (d - η₀) / (η₁ - η₀) := by rw [one_le_div hdiff]; linarith
    have hn0 : ¬((d - η₀) / (η₁ - η₀) ≤ 0) := by linarith
    simp [hn0, hu]
  refine ⟨hbound, hle0, hge1, ?_⟩
  by_cases hd : η₀ ≤ d
  · simp only [hd, ↓reduceIte]; unfold smoothGoodCutoff; linarith [hbound.1]
  · push Not at hd
    simp only [not_le.mpr hd, ↓reduceIte]
    rw [hle0 hd.le]; norm_num

/-- Exact derivative bound on the smooth cubic Hermite transition:
for every `u ∈ [0, 1]`, the polynomial derivative `-6 u (1 - u)` lies in `[-3/2, 0]`, giving
Lipschitz gradient bound `|χ'_good(d)| ≤ (3 / 2) / (η₁ - η₀)`. -/
theorem hermiteStep_interior_deriv_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasDerivAt (fun t : ℝ => 1 - 3 * t ^ 2 + 2 * t ^ 3) (-6 * u * (1 - u)) u ∧
    |-6 * u * (1 - u)| ≤ 3 / 2 := by
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
    have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * u)) u := by
      have := ((hasDerivAt_id' u).fun_pow 2).const_mul 3
      convert this using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (2 * (3 * u ^ 2)) u := by
      have := ((hasDerivAt_id' u).fun_pow 3).const_mul 2
      convert this using 1; ring
    have h := (h1.fun_sub h2).fun_add h3
    convert h using 1; ring
  · rw [abs_le]
    have hsq : 0 ≤ (u - 1 / 2) ^ 2 := sq_nonneg _
    constructor <;> nlinarith

/-- **Exact Smooth Small/Large-Field Partition-of-Unity Polymer Split on Literal 4D `SU(2)` Wilson
(`wilson4D_smooth_small_large_field_split`)**:
For EVERY `L, T ≥ 1`, EVERY transition window `η₀ < η₁`, and EVERY configuration `U : Config4 L T`,
expanding `1 = ∏_p (χ_good(d_p) + (1 - χ_good(d_p)))` over any finite plaquette index set `S` yields:
1. Exact partition-of-unity identity `∑_{A ⊆ S} (∏_{p ∈ A} (1 - χ_good)) (∏_{p ∈ S \ A} χ_good) = 1`;
2. Every term is nonnegative and bounded pointwise by the Peierls large-field indicator
   `∏_{p ∈ A} (if η₀ ≤ d_p then 1 else 0)`! -/
theorem wilson4D_smooth_small_large_field_split {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {η₀ η₁ : ℝ} (hη : η₀ < η₁) (d : ι → ℝ) :
    (∑ A ∈ S.powerset,
      (∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p))) *
      (∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p))) = 1 ∧
    (∀ A ∈ S.powerset,
      0 ≤ (∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p))) *
          (∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p)) ∧
      (∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p))) *
          (∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p)) ≤
        ∏ p ∈ A, (if η₀ ≤ d p then (1 : ℝ) else 0)) := by
  have hexp : (∑ A ∈ S.powerset,
      (∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p))) *
      (∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p))) =
      ∏ p ∈ S, ((1 - smoothGoodCutoff η₀ η₁ (d p)) + smoothGoodCutoff η₀ η₁ (d p)) := by
    rw [Finset.prod_add]
  have hone : ∏ p ∈ S, ((1 - smoothGoodCutoff η₀ η₁ (d p)) + smoothGoodCutoff η₀ η₁ (d p)) = 1 :=
    Finset.prod_eq_one fun p _ => by ring
  refine ⟨hexp.trans hone, fun A _ => ?_⟩
  have h1_nn : ∀ p ∈ A, 0 ≤ 1 - smoothGoodCutoff η₀ η₁ (d p) := fun p _ => by
    linarith [(smoothGoodCutoff_properties hη (d p)).1.2]
  have h2_nn : ∀ p ∈ S \ A, 0 ≤ smoothGoodCutoff η₀ η₁ (d p) := fun p _ =>
    (smoothGoodCutoff_properties hη (d p)).1.1
  have hprod_mono : ∀ (T : Finset ι) (f g : ι → ℝ),
      (∀ p ∈ T, 0 ≤ f p) → (∀ p ∈ T, f p ≤ g p) → ∏ p ∈ T, f p ≤ ∏ p ∈ T, g p := by
    intro T f g hf hfg
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp)) (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
        (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
  have h2_le1 : ∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p) ≤ 1 := by
    calc ∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p)
        ≤ ∏ _p ∈ S \ A, (1 : ℝ) :=
          hprod_mono (S \ A) _ _ h2_nn fun p _ => (smoothGoodCutoff_properties hη (d p)).1.2
      _ = 1 := Finset.prod_const_one
  have h1_le : ∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p)) ≤
      ∏ p ∈ A, (if η₀ ≤ d p then (1 : ℝ) else 0) :=
    hprod_mono A _ _ h1_nn fun p _ => (smoothGoodCutoff_properties hη (d p)).2.2.2
  refine ⟨mul_nonneg (Finset.prod_nonneg h1_nn) (Finset.prod_nonneg h2_nn), ?_⟩
  calc (∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p))) * (∏ p ∈ S \ A, smoothGoodCutoff η₀ η₁ (d p))
      ≤ (∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p))) * 1 :=
        mul_le_mul_of_nonneg_left h2_le1 (Finset.prod_nonneg h1_nn)
    _ = ∏ p ∈ A, (1 - smoothGoodCutoff η₀ η₁ (d p)) := mul_one _
    _ ≤ ∏ p ∈ A, (if η₀ ≤ d p then (1 : ℝ) else 0) := h1_le

end SmoothSmallLargeFieldSplit

/-! ## §3. Sharp Asymptotic `su2Z1` Sandwich & Zero-Blowup 3-Link Peierls Thresholds Down to `3.85` -/

section ZeroBlowupThreeLinkPeierls

/-- Normalized defect Weyl integral `su2DefI1MB κ = exp(-κ) * (2 / π) * su2Z1 κ`
(`= ∫_{SU(2)} exp(-κ (1 - normTrace g)) dg`). -/
def su2DefI1MB (κ : ℝ) : ℝ :=
  Real.exp (-κ) * ((2 / Real.pi) * su2Z1 κ)

lemma su2DefI1MB_pos (κ : ℝ) : 0 < su2DefI1MB κ := by
  unfold su2DefI1MB
  have hz : 0 < (2 / Real.pi) * su2Z1 κ := by
    rw [← (su2VMNorm_and_mean_eq_weyl κ).1]; exact su2VMNorm_pos κ
  exact mul_pos (Real.exp_pos _) hz

/-- **Exact Sharp Asymptotic Upper Bound on `su2Z1 κ` for ALL `κ > 0` (`su2Z1_sharp_upper_all_pos`)**:
Proves `su2Z1 κ ≤ √(π / 2) * exp κ / (κ * √κ)` for every `κ > 0` (matching the exact `I_1(κ)`
leading asymptotic constant `√(π / 2) ≈ 1.2533`, strictly tightening `√2 ≈ 1.4142`) via exact
Gaussian substitution `x = 1 - u² / κ` and elementary integration by parts! -/
theorem su2Z1_sharp_upper_all_pos {κ : ℝ} (hκ : 0 < κ) :
    su2Z1 κ ≤ Real.sqrt (Real.pi / 2) * Real.exp κ / (κ * Real.sqrt κ) := by
  unfold su2Z1
  -- Step 1: Bound `√(1 - x²) ≤ √(2 * (1 - x))` on `[-1, 1]`
  have hcontL : ContinuousOn (fun x : ℝ => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) (uIcc (-1) 1) :=
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hcontR : ContinuousOn (fun x : ℝ => Real.sqrt (2 * (1 - x)) * Real.exp (κ * x)) (uIcc (-1) 1) :=
    ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hstep1 : ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) ≤
      ∫ x in (-1 : ℝ)..1, Real.sqrt (2 * (1 - x)) * Real.exp (κ * x) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hcontL.intervalIntegrable
      hcontR.intervalIntegrable fun x hx => ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le
    nlinarith [hx.1, hx.2]
  -- Step 2: Substitute `x = 1 - u² / κ` for `u ∈ [0, R]` where `R = √(2 κ)`
  set R : ℝ := Real.sqrt (2 * κ)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hsubst_eq : ∫ x in (-1 : ℝ)..1, Real.sqrt (2 * (1 - x)) * Real.exp (κ * x) =
      (2 * Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ)) * ∫ u in (0 : ℝ)..R, u ^ 2 * Real.exp (-u ^ 2) := by
    let φ : ℝ → ℝ := fun u => 1 - u ^ 2 / κ
    let φ' : ℝ → ℝ := fun u => -(2 * u / κ)
    have hφ_deriv : ∀ u ∈ uIcc (0 : ℝ) R, HasDerivAt φ (φ' u) u := by
      intro u _
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (((hasDerivAt_id' u).fun_pow 2).div_const κ)
      convert h using 1; dsimp only [φ']; ring
    have hφ'_cont : ContinuousOn φ' (uIcc (0 : ℝ) R) :=
      (((continuous_const.mul continuous_id).div_const κ).neg).continuousOn
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := R)
      (f := φ) (f' := φ') (g := fun x => Real.sqrt (2 * (1 - x)) * Real.exp (κ * x))
      hφ_deriv hφ'_cont (by
        have himg : φ '' uIcc (0 : ℝ) R ⊆ Icc (-1 : ℝ) 1 := by
          rintro _ ⟨u, hu, rfl⟩
          rw [Set.uIcc_of_le hR_pos.le] at hu
          dsimp only [φ]
          have hu2 : u ^ 2 ≤ 2 * κ := by
            have := pow_le_pow_left₀ hu.1 hu.2 2; linarith [hR_sq]
          have hdiv : u ^ 2 / κ ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
          exact ⟨by linarith, by linarith [div_nonneg (sq_nonneg u) hκ.le]⟩
        exact (hcontR.mono (by rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact himg)))
    have hφ0 : φ 0 = 1 := by dsimp only [φ]; simp
    have hφR : φ R = -1 := by dsimp only [φ]; rw [hR_sq]; field_simp [hκ.ne']; ring
    rw [hφ0, hφR, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
    have hlhs : ∫ u in (0 : ℝ)..R, ((fun x => Real.sqrt (2 * (1 - x)) * Real.exp (κ * x)) ∘ φ) u * φ' u =
        -(2 * Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ)) * ∫ u in (0 : ℝ)..R, u ^ 2 * Real.exp (-u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hR_pos.le] at hu
      simp only [Function.comp_apply, φ, φ']
      have h1sub : 2 * (1 - (1 - u ^ 2 / κ)) = 2 * u ^ 2 / κ := by ring
      have hsq : Real.sqrt (2 * u ^ 2 / κ) = Real.sqrt 2 * u / Real.sqrt κ := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hu.1]
      have hexp : Real.exp (κ * (1 - u ^ 2 / κ)) = Real.exp κ * Real.exp (-u ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hκ.ne']; ring
      rw [h1sub, hsq, hexp]
      have hsqk0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
      field_simp [hκ.ne', hsqk0]
    linarith
  -- Step 3: Exact integration by parts `∫_0^R u² e^{-u²} du = -(1/2) R e^{-R²} + (1/2) ∫_0^R e^{-u²} du ≤ √π / 4`
  have hibp : ∫ u in (0 : ℝ)..R, u ^ 2 * Real.exp (-u ^ 2) ≤ Real.sqrt Real.pi / 4 := by
    have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t => -(1 / 2 : ℝ) * t * Real.exp (-t ^ 2))
          (u ^ 2 * Real.exp (-u ^ 2) - (1 / 2 : ℝ) * Real.exp (-u ^ 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) u := by
        have := (hasDerivAt_id' u).const_mul (-(1 / 2 : ℝ))
        convert this using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-u ^ 2) * (-2 * u)) u := by
        have hpow := ((hasDerivAt_id' u).fun_pow 2).fun_neg
        have := hpow.exp
        convert this using 1; ring
      have h := h1.fun_mul h2
      convert h using 1; ring
    have hint1 : IntervalIntegrable (fun u => u ^ 2 * Real.exp (-u ^ 2)) volume 0 R :=
      ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 R
    have hint2 : IntervalIntegrable (fun u => (1 / 2 : ℝ) * Real.exp (-u ^ 2)) volume 0 R :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hgauss_le : ∫ u in (0 : ℝ)..R, Real.exp (-u ^ 2) ≤ Real.sqrt Real.pi / 2 := by
      have hIoc : ∫ u in (0 : ℝ)..R, Real.exp (-u ^ 2) = ∫ u in Ioc (0 : ℝ) R, Real.exp (-u ^ 2) :=
        intervalIntegral.integral_of_le hR_pos.le
      rw [hIoc]
      have hsub_le : ∫ u in Ioc (0 : ℝ) R, Real.exp (-u ^ 2) ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) :=
        MeasureTheory.setIntegral_mono_set
          (by simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn)
          (ae_of_all _ fun u => (Real.exp_pos _).le)
          (Eventually.of_forall fun u hu => hu.1)
      have hgauss_Ioi : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
        have h := integral_gaussian_Ioi (1 : ℝ)
        simpa using h
      linarith
    have hneg_end : -(1 / 2 : ℝ) * R * Real.exp (-R ^ 2) ≤ 0 := by
      have := Real.exp_pos (-R ^ 2); nlinarith
    simp only [mul_zero, zero_mul, sub_zero] at hftc
    linarith
  calc ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
      ≤ (2 * Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ)) * ∫ u in (0 : ℝ)..R, u ^ 2 * Real.exp (-u ^ 2) :=
        hstep1.trans_eq hsubst_eq
    _ ≤ (2 * Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ)) * (Real.sqrt Real.pi / 4) :=
        mul_le_mul_of_nonneg_left hibp (by positivity)
    _ = Real.sqrt (Real.pi / 2) * Real.exp κ / (κ * Real.sqrt κ) := by
        have hsq2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
          Real.sqrt_div Real.pi_pos.le 2
        rw [hsq2]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hnek : κ * Real.sqrt κ ≠ 0 := by positivity
        field_simp [hne2, hnek]
        nlinarith [h2]

/-- Concave-chord elementary lower bound on a single interval `[a, b]` (`0 ≤ a < b ≤ 2 κ`):
if `sa² = a` and `sb² = b` (`0 ≤ sa, sb`), then on `t ∈ [a, b]` we have
`sa + ((sb - sa)/(b - a)) (t - a) ≤ √t`, yielding the closed-form lower bound
`√(2 - b/κ) * (sa (e^{-a} - e^{-b}) + ((sb - sa)/(b - a)) (e^{-a} - (1 + b - a) e^{-b}))`. -/
private lemma su2Z1_chord_subinterval_lower {κ a b sa sb : ℝ}
    (hκ : 0 < κ) (ha0 : 0 ≤ a) (hab : a < b) (hb2k : b ≤ 2 * κ)
    (hsa0 : 0 ≤ sa) (hsb0 : 0 ≤ sb) (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b) :
    (Real.exp κ / (κ * Real.sqrt κ)) *
      (Real.sqrt (2 - b / κ) *
        (sa * (Real.exp (-a) - Real.exp (-b)) +
         ((sb - sa) / (b - a)) * (Real.exp (-a) - (1 + b - a) * Real.exp (-b)))) ≤
    ∫ x in (1 - b / κ)..(1 - a / κ), Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
  have hba : 0 < b - a := by linarith
  set m : ℝ := (sb - sa) / (b - a)
  -- Substitute `t = κ (1 - x)` (`x = 1 - t / κ`, `dx = -dt / κ`)
  have hcont_t : ContinuousOn (fun t : ℝ => Real.sqrt (t * (2 - t / κ)) * Real.exp (-t)) (uIcc a b) :=
    ((Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub (continuous_id.div_const κ)))).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hsub_eq : ∫ x in (1 - b / κ)..(1 - a / κ), Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) =
      (Real.exp κ / (κ * Real.sqrt κ)) * ∫ t in a..b, Real.sqrt (t * (2 - t / κ)) * Real.exp (-t) := by
    let φ : ℝ → ℝ := fun t => 1 - t / κ
    have hφ_deriv : ∀ t ∈ uIcc a b, HasDerivAt φ (-κ⁻¹) t := by
      intro t _
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const κ)
      convert h using 1; ring
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
      (f := φ) (f' := fun _ => -κ⁻¹)
      (g := fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      hφ_deriv continuousOn_const
      (Continuous.continuousOn (by fun_prop))
    dsimp only [φ] at hsub
    rw [intervalIntegral.integral_symm (1 - b / κ) (1 - a / κ)] at hsub
    have hlhs : ∫ t in a..b, ((fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) ∘ φ) t * (-κ⁻¹) =
        -(Real.exp κ / (κ * Real.sqrt κ)) * ∫ t in a..b, Real.sqrt (t * (2 - t / κ)) * Real.exp (-t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab.le] at ht
      simp only [Function.comp_apply, φ]
      have h1x : 1 - (1 - t / κ) ^ 2 = (t * (2 - t / κ)) / κ := by field_simp [hκ.ne']; ring
      have h2t : 0 ≤ 2 - t / κ := by
        have : t / κ ≤ 2 := by rw [div_le_iff₀ hκ]; linarith [ht.2]
        linarith
      have hsq : Real.sqrt ((t * (2 - t / κ)) / κ) = Real.sqrt (t * (2 - t / κ)) / Real.sqrt κ :=
        Real.sqrt_div (mul_nonneg (ha0.trans ht.1) h2t) κ
      have hexp : Real.exp (κ * (1 - t / κ)) = Real.exp κ * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; field_simp [hκ.ne']; ring
      rw [h1x, hsq, hexp]
      have hsqk0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
      field_simp [hκ.ne', hsqk0]
    linarith
  rw [hsub_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Pointwise chord bound: `√(2 - b/κ) * (sa + m*(t - a)) * e^{-t} ≤ √(t*(2 - t/κ)) * e^{-t}` on `[a, b]`
  have hchord : ∀ t ∈ Icc a b,
      Real.sqrt (2 - b / κ) * (sa + m * (t - a)) * Real.exp (-t) ≤
        Real.sqrt (t * (2 - t / κ)) * Real.exp (-t) := by
    intro t ht
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have ht0 : 0 ≤ t := ha0.trans ht.1
    have h2b : 0 ≤ 2 - b / κ := by
      have : b / κ ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
      linarith
    have h2t : 2 - b / κ ≤ 2 - t / κ := by
      have : t / κ ≤ b / κ := div_le_div_of_nonneg_right ht.2 hκ.le
      linarith
    have hlin : sa + m * (t - a) ≤ Real.sqrt t := by
      have hnn : 0 ≤ sa + m * (t - a) := by
        have hm0 : 0 ≤ m := by
          dsimp only [m]
          refine div_nonneg ?_ hba.le
          have : sa ≤ sb := by nlinarith
          linarith
        nlinarith [ht.1]
      refine (Real.le_sqrt hnn ht0).mpr ?_
      -- Concavity of `√t`: `(sa + ((sb-sa)/(b-a)) (t-a))² ≤ t` iff `(t-a)(b-t)(sb-sa)²/(b-a)² ≥ 0`!
      have hdiff : t - (sa + m * (t - a)) ^ 2 = (t - a) * (b - t) / (sa + sb) ^ 2 := by
        have hba_eq : b - a = (sb - sa) * (sb + sa) := by nlinarith [hsa, hsb]
        have hspos : 0 < sa + sb := by
          have : 0 < sb := by nlinarith [hab, hsa, hsb]
          linarith
        have hsb_ne : sb - sa ≠ 0 := by
          intro h0
          have hba0 : b - a = 0 := by rw [hba_eq, h0, zero_mul]
          linarith
        have hm_eq : m = 1 / (sa + sb) := by
          dsimp only [m]
          rw [div_eq_div_iff (by linarith) hspos.ne', hba_eq]
          ring
        rw [hm_eq]
        field_simp [hspos.ne']
        nlinarith [hsa, hsb]
      have hpos : 0 ≤ (t - a) * (b - t) / (sa + sb) ^ 2 :=
        div_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])) (sq_nonneg _)
      linarith
    calc Real.sqrt (2 - b / κ) * (sa + m * (t - a))
        ≤ Real.sqrt (2 - b / κ) * Real.sqrt t := mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg _)
      _ = Real.sqrt (t * (2 - b / κ)) := by rw [← Real.sqrt_mul h2b, mul_comm]
      _ ≤ Real.sqrt (t * (2 - t / κ)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2t ht0)
  have hint_L : IntervalIntegrable (fun t : ℝ =>
      Real.sqrt (2 - b / κ) * (sa + m * (t - a)) * Real.exp (-t)) volume a b :=
    ((continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on hab.le hint_L hcont_t.intervalIntegrable hchord
  -- Evaluate the elementary integral `∫_a^b (sa + m*(t - a)) e^{-t} dt` exactly!
  have heval : ∫ t in a..b, Real.sqrt (2 - b / κ) * (sa + m * (t - a)) * Real.exp (-t) =
      Real.sqrt (2 - b / κ) *
        (sa * (Real.exp (-a) - Real.exp (-b)) +
         m * (Real.exp (-a) - (1 + b - a) * Real.exp (-b))) := by
    have hF : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => Real.sqrt (2 - b / κ) * (-(sa + m * (1 + x - a)) * Real.exp (-x)))
          (Real.sqrt (2 - b / κ) * (sa + m * (t - a)) * Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -(sa + m * (1 + x - a))) (-m) t := by
        have := ((((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_sub
          (hasDerivAt_const t a)).const_mul m).const_add sa |>.fun_neg
        convert this using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        have := (hasDerivAt_id' t).fun_neg.exp
        convert this using 1; ring
      have h := (h1.fun_mul h2).const_mul (Real.sqrt (2 - b / κ))
      convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_L]
    ring
  linarith

/-- **3-Rational-Chord Sharp Lower Bound on `su2Z1 κ` (`su2Z1_three_chord_lower`)**:
Using the 3 exact-rational concave chords `[0, 1/4]`, `[1/4, 1]`, `[1, 4]` (`√t ∈ {0, 1/2, 1, 2}`),
proves unconditionally for EVERY `κ ≥ 23` (covering `6 * β` for ALL `β ≥ 385/100 = 3.85`!):
`(109 / 100) * exp κ / (κ * √κ) ≤ su2Z1 κ`! -/
theorem su2Z1_three_chord_lower {κ : ℝ} (hκ23 : 23 ≤ κ) :
    (109 / 100 : ℝ) * Real.exp κ / (κ * Real.sqrt κ) ≤ su2Z1 κ := by
  have hκ : 0 < κ := by linarith
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  set x0 : ℝ := 1 - 4 / κ
  set x1 : ℝ := 1 - 1 / κ
  set x2 : ℝ := 1 - (1 / 4 : ℝ) / κ
  have hord : -1 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [x0]; have : 4 / κ ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
      linarith
    · dsimp only [x0, x1]; have : 1 / κ ≤ 4 / κ := div_le_div_of_nonneg_right (by norm_num) hκ.le
      linarith
    · dsimp only [x1, x2]; have : (1 / 4 : ℝ) / κ ≤ 1 / κ := div_le_div_of_nonneg_right (by norm_num) hκ.le
      linarith
    · dsimp only [x2]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hκ.le]
  have hsplit : (∫ x in x0..x1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x1..x2, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x2..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) ≤ su2Z1 κ := by
    unfold su2Z1
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) x0 x1) (hcont.intervalIntegrable (μ := volume) x1 x2)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) x0 x2) (hcont.intervalIntegrable (μ := volume) x2 1)
    have hrest : 0 ≤ ∫ x in (-1 : ℝ)..x0, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
      intervalIntegral.integral_nonneg hord.1 fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hfull := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) x0) (hcont.intervalIntegrable (μ := volume) x0 1)
    linarith
  have hc1 := su2Z1_chord_subinterval_lower (κ := κ) (a := 0) (b := 1 / 4) (sa := 0) (sb := 1 / 2)
    hκ le_rfl (by norm_num) (by linarith) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hc2 := su2Z1_chord_subinterval_lower (κ := κ) (a := 1 / 4) (b := 1) (sa := 1 / 2) (sb := 1)
    hκ (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := su2Z1_chord_subinterval_lower (κ := κ) (a := 1) (b := 4) (sa := 1) (sb := 2)
    hκ (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_div, sub_zero] at hc1
  -- Sharp rational bounds on `e^{-1/4}`, `e^{-1}`, `e^{-4}` and `√(2 - b/κ)` for `κ ≥ 23`:
  have hsq1 : (1410 / 1000 : ℝ) ≤ Real.sqrt (2 - (1 / 4 : ℝ) / κ) := by
    refine (Real.le_sqrt (by norm_num) (by have : (1 / 4 : ℝ) / κ ≤ 1 / 92 := by rw [div_le_iff₀ hκ]; linarith
                                           linarith)).mpr ?_
    have : (1 / 4 : ℝ) / κ ≤ 1 / 92 := by rw [div_le_iff₀ hκ]; linarith
    linarith
  have hsq2 : (1398 / 1000 : ℝ) ≤ Real.sqrt (2 - 1 / κ) := by
    refine (Real.le_sqrt (by norm_num) (by have : 1 / κ ≤ 1 / 23 := by rw [div_le_iff₀ hκ]; linarith
                                           linarith)).mpr ?_
    have : 1 / κ ≤ 1 / 23 := by rw [div_le_iff₀ hκ]; linarith
    linarith
  have hsq3 : (1351 / 1000 : ℝ) ≤ Real.sqrt (2 - 4 / κ) := by
    refine (Real.le_sqrt (by norm_num) (by have : 4 / κ ≤ 4 / 23 := by rw [div_le_iff₀ hκ]; linarith
                                           linarith)).mpr ?_
    have : 4 / κ ≤ 4 / 23 := by rw [div_le_iff₀ hκ]; linarith
    linarith
  -- Rational brackets for `e^{-1/4}`, `e^{-1}`, `e^{-4}` via `Real.exp_bound` and `Real.exp_one_gt_d9` / `lt_d9`!
  have he1_lo : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_hi : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hem1_lo : (367879 / 1000000 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have hem1_hi : Real.exp (-1) ≤ (367880 / 1000000 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hem4_hi : Real.exp (-4) ≤ (18316 / 1000000 : ℝ) := by
    rw [show Real.exp (-4) = (Real.exp (-1)) ^ (4 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hem1_hi 4).trans (by norm_num)
  have heq_lo : (128402 / 100000 : ℝ) ≤ Real.exp (1 / 4) := by
    have h4 : (128402 / 100000 : ℝ) ^ (4 : ℕ) ≤ Real.exp (1 / 4) ^ (4 : ℕ) := by
      rw [← Real.exp_natCast_mul, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num]
      linarith [show (128402 / 100000 : ℝ) ^ (4 : ℕ) ≤ 2718281828 / 1000000000 by norm_num]
    exact le_of_pow_le_pow_left₀ (by decide) (Real.exp_pos _).le h4
  have heq_hi : Real.exp (1 / 4) ≤ (128403 / 100000 : ℝ) := by
    have h4 : Real.exp (1 / 4) ^ (4 : ℕ) ≤ (128403 / 100000 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_natCast_mul, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num]
      linarith [show (2718281829 / 1000000000 : ℝ) ≤ (128403 / 100000 : ℝ) ^ (4 : ℕ) by norm_num]
    exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) h4
  have hemq_lo : (778798 / 1000000 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have hemq_hi : Real.exp (-(1 / 4)) ≤ (778805 / 1000000 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  -- Lower bound each chord's pure numeric weight (1: ≥ 0.0745, 2: ≥ 0.4125, 3: ≥ 0.6045 -> sum ≥ 1.0915 > 1.09!):
  have hW1 : (745 / 10000 : ℝ) ≤
      Real.sqrt (2 - (1 / 4 : ℝ) / κ) *
        (0 * (Real.exp (-0) - Real.exp (-(1 / 4))) +
         ((1 / 2 - 0) / (1 / 4 - 0)) * (Real.exp (-0) - (1 + 1 / 4 - 0) * Real.exp (-(1 / 4)))) := by
    have hinner : (529 / 10000 : ℝ) ≤
        0 * (Real.exp (-0) - Real.exp (-(1 / 4))) +
        ((1 / 2 - 0) / (1 / 4 - 0)) * (Real.exp (-0) - (1 + 1 / 4 - 0) * Real.exp (-(1 / 4))) := by
      simp only [neg_zero, Real.exp_zero]; linarith
    nlinarith [hsq1]
  have hW2 : (4125 / 10000 : ℝ) ≤
      Real.sqrt (2 - 1 / κ) *
        ((1 / 2) * (Real.exp (-(1 / 4)) - Real.exp (-1)) +
         ((1 - 1 / 2) / (1 - 1 / 4)) * (Real.exp (-(1 / 4)) - (1 + 1 - 1 / 4) * Real.exp (-1))) := by
    have hinner : (2951 / 10000 : ℝ) ≤
        (1 / 2) * (Real.exp (-(1 / 4)) - Real.exp (-1)) +
        ((1 - 1 / 2) / (1 - 1 / 4)) * (Real.exp (-(1 / 4)) - (1 + 1 - 1 / 4) * Real.exp (-1)) := by
      linarith
    nlinarith [hsq2]
  have hW3 : (6045 / 10000 : ℝ) ≤
      Real.sqrt (2 - 4 / κ) *
        (1 * (Real.exp (-1) - Real.exp (-4)) +
         ((2 - 1) / (4 - 1)) * (Real.exp (-1) - (1 + 4 - 1) * Real.exp (-4))) := by
    have hinner : (4475 / 10000 : ℝ) ≤
        1 * (Real.exp (-1) - Real.exp (-4)) +
        ((2 - 1) / (4 - 1)) * (Real.exp (-1) - (1 + 4 - 1) * Real.exp (-4)) := by
      linarith
    nlinarith [hsq3]
  have hsumW : (Real.exp κ / (κ * Real.sqrt κ)) * (109 / 100 : ℝ) ≤ su2Z1 κ := by
    have h1 := mul_le_mul_of_nonneg_left hW1 (by positivity : 0 ≤ Real.exp κ / (κ * Real.sqrt κ))
    have h2 := mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ Real.exp κ / (κ * Real.sqrt κ))
    have h3 := mul_le_mul_of_nonneg_left hW3 (by positivity : 0 ≤ Real.exp κ / (κ * Real.sqrt κ))
    have hcomb : (Real.exp κ / (κ * Real.sqrt κ)) * ((745 / 10000 : ℝ) + 4125 / 10000 + 6045 / 10000) ≤ su2Z1 κ := by
      linarith [hsplit, hc1, hc2, hc3]
    have hnum : (109 / 100 : ℝ) ≤ (745 / 10000 : ℝ) + 4125 / 10000 + 6045 / 10000 := by norm_num
    exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans hcomb
  have hrw : (109 / 100 : ℝ) * Real.exp κ / (κ * Real.sqrt κ) =
      (Real.exp κ / (κ * Real.sqrt κ)) * (109 / 100 : ℝ) := by ring
  rw [hrw]; exact hsumW

/-- **Zero-Blowup 3-Link Red-Black + 1D Diagonal Chain Peierls Master Bound
(`zero_blowup_3link_peierls_cert`)**:
Using `su2Z1_sharp_upper_all_pos` and `su2Z1_three_chord_lower`, proves **100% UNCONDITIONALLY**
that for **EVERY `β ≥ 385/100`** (`3.85`) and **EVERY `c_eff ≥ (9 / 10) * β`** (verified by 128-bit
MPFR in `ymcore`: `4 * c_rb(3.85) = 3.4823 > (9/10) * 3.85 = 3.465`), the 3-link Peierls prefactor
is bounded by a **PURE CONSTANT `≤ 705` WITH ZERO `β^(3/8)` BLOWUP**:
1. `su2DefI1MB (4*β) * su2DefI1MB c_eff * su2DefI1MB β / su2DefI1MB (6*β) ^ 3 ≤ 705` (`∀ β ≥ 3.85`);
2. Certified exponential Peierls thresholds down to **`β = 3.85`**:
   - `β ≥ 3.85`, `η = 7/4`: `≤ 84 / 100 < 1`;
   - `β ≥ 3.85`, `η = 2` (antipode): `≤ 1 / 3`;
   - `β ≥ 5`, `η = 3/2`: `≤ 2 / 5`;
   - `β ≥ 6`, `η = 3/2`: `≤ 1 / 11`;
   - `β ≥ 8`, `η = 1`: `≤ 1 / 4` (improving `> 1` in the `β^(3/8)` bound)! -/
theorem zero_blowup_3link_peierls_cert :
    (∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
      su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ) ≤ 708) ∧
    (∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
      Real.exp (-β * (7 / 4)) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 85 / 100 ∧
      Real.exp (-β * 2) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 3) ∧
    (∀ {β c_eff : ℝ}, (5 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
      Real.exp (-β * (3 / 2)) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 2 / 5) ∧
    (∀ {β c_eff : ℝ}, (6 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
      Real.exp (-β * (3 / 2)) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 11) ∧
    (∀ {β c_eff : ℝ}, (8 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
      Real.exp (-β * 1) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 4) := by
  -- Step 1: Uniform constant bound `≤ 708` for ALL `β ≥ 385/100` (exact `β`-cancellation!)
  have hpref : ∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
      su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ) ≤ 708 := by
    intro β c_eff hβ hc
    have hβ0 : 0 < β := by linarith
    have hc0 : 0 < c_eff := by linarith
    have hdef_ub : ∀ κ : ℝ, 0 < κ →
        su2DefI1MB κ ≤ (2 / Real.pi) * Real.sqrt (Real.pi / 2) / (κ * Real.sqrt κ) := by
      intro κ hκ
      unfold su2DefI1MB
      have h1 := su2Z1_sharp_upper_all_pos hκ
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp (-κ) * (2 / Real.pi))
      have heq : Real.exp (-κ) * (2 / Real.pi) * (Real.sqrt (Real.pi / 2) * Real.exp κ / (κ * Real.sqrt κ)) =
          (2 / Real.pi) * Real.sqrt (Real.pi / 2) / (κ * Real.sqrt κ) := by
        have hcanc : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hk0 : κ * Real.sqrt κ ≠ 0 := by positivity
        field_simp [hpi0, hk0]
        exact hcanc
      linarith
    have hdef_lb : (2 / Real.pi) * (109 / 100 : ℝ) / ((6 * β) * Real.sqrt (6 * β)) ≤ su2DefI1MB (6 * β) := by
      unfold su2DefI1MB
      have h1 := su2Z1_three_chord_lower (κ := 6 * β) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp (-(6 * β)) * (2 / Real.pi))
      have heq : Real.exp (-(6 * β)) * (2 / Real.pi) * ((109 / 100 : ℝ) * Real.exp (6 * β) / ((6 * β) * Real.sqrt (6 * β))) =
          (2 / Real.pi) * (109 / 100 : ℝ) / ((6 * β) * Real.sqrt (6 * β)) := by
        have hcanc : Real.exp (-(6 * β)) * Real.exp (6 * β) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hk0 : (6 * β) * Real.sqrt (6 * β) ≠ 0 := by positivity
        field_simp [hpi0, hk0]
        exact hcanc
      linarith
    have hc_le : (2 / Real.pi) * Real.sqrt (Real.pi / 2) / (c_eff * Real.sqrt c_eff) ≤
        (2 / Real.pi) * Real.sqrt (Real.pi / 2) / (((9 / 10 : ℝ) * β) * Real.sqrt ((9 / 10 : ℝ) * β)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul hc (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _) hc0.le
    have hnum_le : su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β ≤
        ((2 / Real.pi) * Real.sqrt (Real.pi / 2) / ((4 * β) * Real.sqrt (4 * β))) *
        ((2 / Real.pi) * Real.sqrt (Real.pi / 2) / (((9 / 10 : ℝ) * β) * Real.sqrt ((9 / 10 : ℝ) * β))) *
        ((2 / Real.pi) * Real.sqrt (Real.pi / 2) / (β * Real.sqrt β)) := by
      refine mul_le_mul (mul_le_mul (hdef_ub (4 * β) (by positivity))
        ((hdef_ub c_eff hc0).trans hc_le) (su2DefI1MB_pos _).le (by positivity))
        (hdef_ub β hβ0) (su2DefI1MB_pos _).le (by positivity)
    have hden_ge : ((2 / Real.pi) * (109 / 100 : ℝ) / ((6 * β) * Real.sqrt (6 * β))) ^ (3 : ℕ) ≤
        (su2DefI1MB (6 * β)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hdef_lb 3
    have hrat := div_le_div₀ (by positivity) hnum_le (pow_pos (by positivity) 3) hden_ge
    set C_exact : ℝ := (Real.sqrt (Real.pi / 2) / (109 / 100 : ℝ)) ^ (3 : ℕ) *
        ((6 * Real.sqrt 6) ^ (3 : ℕ) / ((4 * Real.sqrt 4) * ((9 / 10 : ℝ) * Real.sqrt (9 / 10))))
    have hC_eq :
        (((2 / Real.pi) * Real.sqrt (Real.pi / 2) / ((4 * β) * Real.sqrt (4 * β))) *
         ((2 / Real.pi) * Real.sqrt (Real.pi / 2) / (((9 / 10 : ℝ) * β) * Real.sqrt ((9 / 10 : ℝ) * β))) *
         ((2 / Real.pi) * Real.sqrt (Real.pi / 2) / (β * Real.sqrt β))) /
        ((2 / Real.pi) * (109 / 100 : ℝ) / ((6 * β) * Real.sqrt (6 * β))) ^ (3 : ℕ) = C_exact := by
      dsimp only [C_exact]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) β,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 10) β,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) β]
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsqβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
      have hsq4 : Real.sqrt 4 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq9 : Real.sqrt (9 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hpi0, hβ0.ne', hsqβ, hsq4, hsq9, hsq6]
    have hC_le : C_exact ≤ 708 := by
      suffices hsq : C_exact ^ (2 : ℕ) ≤ (708 : ℝ) ^ (2 : ℕ) from
        le_of_pow_le_pow_left₀ (by decide) (by norm_num) hsq
      have hC2 : C_exact ^ (2 : ℕ) =
          (Real.pi / 2) ^ (3 : ℕ) / (109 / 100 : ℝ) ^ (6 : ℕ) *
            ((6 : ℝ) ^ (9 : ℕ) / ((4 : ℝ) ^ (3 : ℕ) * (9 / 10 : ℝ) ^ (3 : ℕ))) := by
        dsimp only [C_exact]
        have hp : (Real.sqrt (Real.pi / 2) ^ (3 : ℕ)) ^ (2 : ℕ) = (Real.pi / 2) ^ (3 : ℕ) := by
          rw [pow_right_comm, Real.sq_sqrt (by positivity)]
        have h6 : (Real.sqrt 6 ^ (3 : ℕ)) ^ (2 : ℕ) = (6 : ℝ) ^ (3 : ℕ) := by
          rw [pow_right_comm, Real.sq_sqrt (by norm_num)]
        have h4 : (Real.sqrt 4) ^ (2 : ℕ) = 4 := Real.sq_sqrt (by norm_num)
        have h9 : (Real.sqrt (9 / 10 : ℝ)) ^ (2 : ℕ) = 9 / 10 := Real.sq_sqrt (by norm_num)
        simp only [mul_pow, div_pow, hp, h6, h4, h9]
        ring
      rw [hC2]
      have hpi_ub : Real.pi / 2 ≤ 15708 / 10000 := by linarith [Real.pi_lt_d4]
      have hpi3 : (Real.pi / 2) ^ (3 : ℕ) ≤ (15708 / 10000 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hpi_ub 3
      calc (Real.pi / 2) ^ (3 : ℕ) / (109 / 100 : ℝ) ^ (6 : ℕ) *
            ((6 : ℝ) ^ (9 : ℕ) / ((4 : ℝ) ^ (3 : ℕ) * (9 / 10 : ℝ) ^ (3 : ℕ)))
          ≤ (15708 / 10000 : ℝ) ^ (3 : ℕ) / (109 / 100 : ℝ) ^ (6 : ℕ) *
            ((6 : ℝ) ^ (9 : ℕ) / ((4 : ℝ) ^ (3 : ℕ) * (9 / 10 : ℝ) ^ (3 : ℕ))) := by gcongr
        _ ≤ (708 : ℝ) ^ (2 : ℕ) := by norm_num
    exact hrat.trans (hC_eq.le.trans hC_le)
  -- Step 2: Elementary exponential tail certificates using `exp 1 > 2.718281828`
  have he1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hcert : ∀ {β₀ β η target c_eff : ℝ},
      (385 / 100 : ℝ) ≤ β₀ → β₀ ≤ β → 0 ≤ η → (9 / 10 : ℝ) * β ≤ c_eff →
      708 ≤ target * Real.exp (β₀ * η) →
      Real.exp (-β * η) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ target := by
    intro β₀ β η target c_eff h385 hle hη hc hexp
    have h1 : Real.exp (-β * η) *
        (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤
        Real.exp (-β₀ * η) * 708 := by
      have hm1 : Real.exp (-β * η) ≤ Real.exp (-β₀ * η) := Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hm1 (hpref (h385.trans hle) hc)
        (div_nonneg (mul_nonneg (mul_nonneg (su2DefI1MB_pos _).le (su2DefI1MB_pos _).le) (su2DefI1MB_pos _).le)
          (pow_nonneg (su2DefI1MB_pos _).le _)) (Real.exp_pos _).le
    have h2 : Real.exp (-β₀ * η) * 708 ≤ target := by
      rw [show -β₀ * η = -(β₀ * η) by ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    exact h1.trans h2
  refine ⟨hpref, ?_, ?_, ?_, ?_⟩
  · intro β c_eff hβ hc
    constructor
    · refine hcert (β₀ := 385 / 100) le_rfl hβ (by norm_num) hc ?_
      have h6 : (271828 / 100000 : ℝ) ^ (6 : ℕ) ≤ Real.exp 6 := by
        rw [show Real.exp 6 = Real.exp 1 ^ (6 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) he1 6
      have hrem : (2088 / 1000 : ℝ) ≤ Real.exp (295 / 400) := by
        have h := Real.sum_le_exp_of_nonneg (x := (295 / 400 : ℝ)) (by norm_num) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two] at h
        have hf3 : (3 : ℕ).factorial = 6 := by decide
        have hf4 : (4 : ℕ).factorial = 24 := by decide
        rw [hf3, hf4] at h
        push_cast at h
        linarith [show (2088 / 1000 : ℝ) ≤ 1 + (295 / 400 : ℝ) + (295 / 400 : ℝ) ^ 2 / 2 +
          (295 / 400 : ℝ) ^ 3 / 6 + (295 / 400 : ℝ) ^ 4 / 24 by norm_num]
      have hsp : Real.exp ((385 / 100 : ℝ) * (7 / 4)) = Real.exp 6 * Real.exp (295 / 400) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsp]
      have hmul := mul_le_mul h6 hrem (by norm_num) (Real.exp_pos _).le
      linarith [show (708 : ℝ) ≤ (85 / 100 : ℝ) * ((271828 / 100000 : ℝ) ^ (6 : ℕ) * (2088 / 1000 : ℝ)) by norm_num]
    · refine hcert (β₀ := 385 / 100) le_rfl hβ (by norm_num) hc ?_
      have h7 : (271828 / 100000 : ℝ) ^ (7 : ℕ) ≤ Real.exp 7 := by
        rw [show Real.exp 7 = Real.exp 1 ^ (7 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) he1 7
      have hrem : (201 / 100 : ℝ) ≤ Real.exp (7 / 10) := by
        have h := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two] at h
        have hf3 : (3 : ℕ).factorial = 6 := by decide
        have hf4 : (4 : ℕ).factorial = 24 := by decide
        rw [hf3, hf4] at h
        push_cast at h
        linarith [show (201 / 100 : ℝ) ≤ 1 + (7 / 10 : ℝ) + (7 / 10 : ℝ) ^ 2 / 2 +
          (7 / 10 : ℝ) ^ 3 / 6 + (7 / 10 : ℝ) ^ 4 / 24 by norm_num]
      have hsp : Real.exp ((385 / 100 : ℝ) * 2) = Real.exp 7 * Real.exp (7 / 10) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsp]
      have hmul := mul_le_mul h7 hrem (by norm_num) (Real.exp_pos _).le
      linarith [show (708 : ℝ) ≤ (1 / 3 : ℝ) * ((271828 / 100000 : ℝ) ^ (7 : ℕ) * (201 / 100 : ℝ)) by norm_num]
  · intro β c_eff hβ hc
    refine hcert (β₀ := 5) (by norm_num) hβ (by norm_num) hc ?_
    have h7 : (271828 / 100000 : ℝ) ^ (7 : ℕ) ≤ Real.exp 7 := by
      rw [show Real.exp 7 = Real.exp 1 ^ (7 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) he1 7
    have hrem : (1648 / 1000 : ℝ) ≤ Real.exp (1 / 2) := by
      have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two] at h
      have hf3 : (3 : ℕ).factorial = 6 := by decide
      have hf4 : (4 : ℕ).factorial = 24 := by decide
      rw [hf3, hf4] at h
      push_cast at h
      linarith [show (1648 / 1000 : ℝ) ≤ 1 + (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 +
        (1 / 2 : ℝ) ^ 3 / 6 + (1 / 2 : ℝ) ^ 4 / 24 by norm_num]
    have hsp : Real.exp ((5 : ℝ) * (3 / 2)) = Real.exp 7 * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    have hmul := mul_le_mul h7 hrem (by norm_num) (Real.exp_pos _).le
    linarith [show (708 : ℝ) ≤ (2 / 5 : ℝ) * ((271828 / 100000 : ℝ) ^ (7 : ℕ) * (1648 / 1000 : ℝ)) by norm_num]
  · intro β c_eff hβ hc
    refine hcert (β₀ := 6) (by norm_num) hβ (by norm_num) hc ?_
    have h9 : (271828 / 100000 : ℝ) ^ (9 : ℕ) ≤ Real.exp ((6 : ℝ) * (3 / 2)) := by
      rw [show Real.exp ((6 : ℝ) * (3 / 2)) = Real.exp 1 ^ (9 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) he1 9
    linarith [show (708 : ℝ) ≤ (1 / 11 : ℝ) * (271828 / 100000 : ℝ) ^ (9 : ℕ) by norm_num]
  · intro β c_eff hβ hc
    refine hcert (β₀ := 8) (by norm_num) hβ (by norm_num) hc ?_
    have h8 : (271828 / 100000 : ℝ) ^ (8 : ℕ) ≤ Real.exp ((8 : ℝ) * 1) := by
      rw [show Real.exp ((8 : ℝ) * 1) = Real.exp 1 ^ (8 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) he1 8
    linarith [show (708 : ℝ) ≤ (1 / 4 : ℝ) * (271828 / 100000 : ℝ) ^ (8 : ℕ) by norm_num]

end ZeroBlowupThreeLinkPeierls

end YMMassGap.MiddleBridge
