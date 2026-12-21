module

public import ym_mass_gap.multiscale_polymer.closed_surface_bridge

/-!
# Multi-Plaquette Non-Local Stability & Middle-Window Closed-Surface KP Budget

Extends `closed_surface_bridge.lean` from pure single-plaquette actions to **general non-local
multi-plaquette blocked effective actions** (containing `1×2` rectangles, 6-link chairs, 3D twists,
adjoint plaquettes, and `2×2` squares — the exact operators extracted by `middle_window_sd6_rg_solver.py`):

1. **`kpMargin_of_nonlocal_perturbation`**:
   For ANY closed-2-surface polymer system (`s_min ≤ |supp γ|`, with `s_min = 6` in 4D pure Yang–Mills),
   perturbing every activity by a multiplicative non-local factor `‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖`
   preserves `KPMargin` at the shifted mass margin `μ = μ₀ - log (1 + ε_nl) / s_min`.
   Because `s_min = 6`, a 100% (`ε_nl = 1`) non-local perturbation costs only `(log 2) / 6 ≈ 0.1155`!
2. **`one_scale_4d_multiplaquette_middle_window_kp`** & **`one_scale_4d_area_multiplaquette_kp`**:
   Exact 4D `2^4`-blocking contraction criteria in the presence of non-local multi-plaquette weights:
   - Linear support scaling (`α = 2, s_min = 6`): contracts whenever
     `c + Real.log 16 / 3 + Real.log (1 + ε_nl) / 6 ≤ μ₀`;
   - Area support scaling (`α = 4, s_min = 6`): contracts whenever
     `c / 3 + (2 / 9) * Real.log 16 + Real.log (1 + ε_nl) / 6 ≤ μ₀`.
3. **`additive_multiplaquette_kp_stability`**:
   Additive Kotecký–Preiss budget for splitting a blocked polymer gas into fundamental local surfaces
   plus arbitrary non-local multi-plaquette polymers (`B_loc + B_nl ≤ exp c - 1`).
4. **`multiplaquette_budget_numerical_slack`**:
   Explicit verified numerical slack: at `ε_nl ≤ 1` (100% non-local tolerance) on closed surfaces
   (`s_min = 6`), the required margin overhead `log 16 / 3 + log 2 / 6` stays strictly below `1.05`
   (still more than `2.6×` sharper than the naive `log 16 ≈ 2.773` single-scale threshold!).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped Classical BigOperators
open Real Finset

namespace YMMassGap.MultiscalePolymer

/-! ## 1. Closed-Surface Multiplicative Non-Local Multi-Plaquette Stability -/

section MultiPlaquetteKP

variable {V Vf Vc Γ : Type*} [DecidableEq V]
  [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc]

/-- **Multiplicative Non-Local Perturbation Stability on Closed Surfaces
(`kpMargin_of_nonlocal_perturbation`)**:
If `w_loc` satisfies `KPMargin supp U w_loc c μ₀` on a family of polymers of minimum area
`s_min > 0` (`∀ γ ∈ U, s_min ≤ (supp γ).card`), and the full non-local blocked weight satisfies
`∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖` (`0 ≤ ε_nl`), then `w_full` satisfies
`KPMargin supp U w_full c μ` at ANY shifted margin `0 ≤ μ` obeying
`μ + Real.log (1 + ε_nl) / (s_min : ℝ) ≤ μ₀`! -/
theorem kpMargin_of_nonlocal_perturbation
    {supp : Γ → Finset V} {U : Finset Γ} {w_loc w_full : Γ → ℂ} {c μ₀ μ ε_nl : ℝ} {s_min : ℕ}
    (hs_pos : 0 < s_min) (hε : 0 ≤ ε_nl) (hμ_pos : 0 < μ)
    (hM : KPMargin supp U w_loc c μ₀)
    (harea : ∀ γ ∈ U, s_min ≤ (supp γ).card)
    (hpert : ∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖)
    (hshift : μ + Real.log (1 + ε_nl) / (s_min : ℝ) ≤ μ₀) :
    KPMargin supp U w_full c μ := by
  have hs_r : (0 : ℝ) < (s_min : ℝ) := Nat.cast_pos.mpr hs_pos
  have h1ε : 0 < 1 + ε_nl := by linarith
  refine ⟨hM.1, hμ_pos, hM.2.2.mono_weight fun γ hγU => ?_⟩
  have hcard : (s_min : ℝ) ≤ ((supp γ).card : ℝ) := Nat.cast_le.mpr (harea γ hγU)
  have hlog_le : Real.log (1 + ε_nl) ≤ (μ₀ - μ) * ((supp γ).card : ℝ) := by
    have h1 : Real.log (1 + ε_nl) / (s_min : ℝ) ≤ μ₀ - μ := by linarith
    have h2 : Real.log (1 + ε_nl) ≤ (μ₀ - μ) * (s_min : ℝ) := (div_le_iff₀ hs_r).mp h1
    have hμ_diff : 0 ≤ μ₀ - μ := by
      have hlog_nn : 0 ≤ Real.log (1 + ε_nl) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (1 + ε_nl) / (s_min : ℝ) := div_nonneg hlog_nn hs_r.le
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hcard hμ_diff)
  have hexp_le : Real.exp (μ * ((supp γ).card : ℝ)) * (1 + ε_nl) ≤
      Real.exp (μ₀ * ((supp γ).card : ℝ)) := by
    rw [← Real.exp_log h1ε, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (μ * ((supp γ).card : ℝ)) * ‖w_full γ‖
      ≤ Real.exp (μ * ((supp γ).card : ℝ)) * ((1 + ε_nl) * ‖w_loc γ‖) :=
        mul_le_mul_of_nonneg_left (hpert γ hγU) (Real.exp_pos _).le
    _ = (Real.exp (μ * ((supp γ).card : ℝ)) * (1 + ε_nl)) * ‖w_loc γ‖ := by ring
    _ ≤ Real.exp (μ₀ * ((supp γ).card : ℝ)) * ‖w_loc γ‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)

/-- **4D Middle-Window Multi-Plaquette Closed-Surface KP Contraction (`α = 2, s_min = 6`)
(`one_scale_4d_multiplaquette_middle_window_kp`)**:
If the local closed-surface polymer weight satisfies `KPMargin` at margin `μ₀` (`s_min = 6`) and
blocking-induced non-local multi-plaquette terms obey `‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖`,
then `2 × 2 × 2 × 2` coarse blocking STILL contracts self-reproducingly whenever
`c + Real.log 16 / 3 + Real.log (1 + ε_nl) / 6 ≤ μ₀`! -/
theorem one_scale_4d_multiplaquette_middle_window_kp
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w_loc w_full : Γ → ℂ} {c μ₀ ε_nl : ℝ}
    (proj : Vf → Vc)
    (hε : 0 ≤ ε_nl)
    (hM : KPMargin supp U w_loc c μ₀) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hclosed_U : ∀ γ ∈ U, 6 ≤ (supp γ).card)
    (hpert : ∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖)
    (hthresh : c + Real.log 16 / 3 + Real.log (1 + ε_nl) / 6 ≤ μ₀) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ)
      (renormActivity supp proj Λ w_full) c (μ₀ - Real.log (1 + ε_nl) / 6) := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hμ_pos : 0 < μ₀ - Real.log (1 + ε_nl) / 6 := by linarith [hM.1]
  have hM_full : KPMargin supp U w_full c (μ₀ - Real.log (1 + ε_nl) / 6) :=
    kpMargin_of_nonlocal_perturbation (s_min := 6) (by norm_num) hε hμ_pos hM hclosed_U hpert
      (by push_cast; linarith)
  have hclosed_inter : ∀ γ ∈ interBlock supp proj Λ, 6 ≤ (supp γ).card := fun γ hγ =>
    hclosed_U γ (hΛ (interBlock_subset supp proj Λ hγ))
  exact one_scale_4d_closed_surface_kp proj hM_full hΛ hfiber hscale hclosed_inter (by linarith)

/-- **Area-Scaling 4D Multi-Plaquette Middle-Window KP Contraction (`α = 4, s_min = 6`)
(`one_scale_4d_area_multiplaquette_kp`)**:
Under 2D surface area scaling (`4 * |coarseSupp γ| ≤ |supp γ|`, `6 ≤ |supp γ|`), non-local
multi-plaquette perturbations up to `ε_nl` contract self-reproducingly whenever
`c / 3 + (2 / 9) * Real.log 16 + Real.log (1 + ε_nl) / 6 ≤ μ₀`! -/
theorem one_scale_4d_area_multiplaquette_kp
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w_loc w_full : Γ → ℂ} {c μ₀ ε_nl : ℝ}
    (proj : Vf → Vc)
    (hε : 0 ≤ ε_nl)
    (hM : KPMargin supp U w_loc c μ₀) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 4 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hclosed_U : ∀ γ ∈ U, 6 ≤ (supp γ).card)
    (hpert : ∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖)
    (hthresh : c / 3 + (2 / 9) * Real.log 16 + Real.log (1 + ε_nl) / 6 ≤ μ₀) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ)
      (renormActivity supp proj Λ w_full) c (μ₀ - Real.log (1 + ε_nl) / 6) := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hμ_pos : 0 < μ₀ - Real.log (1 + ε_nl) / 6 := by linarith [hM.1]
  have hM_full : KPMargin supp U w_full c (μ₀ - Real.log (1 + ε_nl) / 6) :=
    kpMargin_of_nonlocal_perturbation (s_min := 6) (by norm_num) hε hμ_pos hM hclosed_U hpert
      (by push_cast; linarith)
  have hclosed_inter : ∀ γ ∈ interBlock supp proj Λ, 6 ≤ (supp γ).card := fun γ hγ =>
    hclosed_U γ (hΛ (interBlock_subset supp proj Λ hγ))
  exact one_scale_4d_area_scaling_surface_kp proj hM_full hΛ hfiber hscale hclosed_inter
    (by linarith)

/-- **Additive Multi-Plaquette Polymer Budget (`additive_multiplaquette_kp_stability`)**:
When a blocked effective action decomposes as a union `U_loc ∪ U_nl` (e.g. fundamental `1×1`
closed surfaces plus arbitrary non-local `1×2` rectangle / chair / twist / `2×2` polymers),
if their site-pinned exponential sums obey `∑_{loc ∋ x} ≤ B_loc` and `∑_{nl ∋ x} ≤ B_nl`
with `B_loc + B_nl ≤ exp c - 1`, then the combined polymer system satisfies `KPMargin`! -/
theorem additive_multiplaquette_kp_stability [DecidableEq Γ]
    {supp : Γ → Finset V} {U_loc U_nl : Finset Γ} {w : Γ → ℂ} {c μ B_loc B_nl : ℝ}
    (hc : 0 ≤ c) (hμ : 0 < μ)
    (hnonempty : ∀ γ ∈ U_loc ∪ U_nl, (supp γ).Nonempty)
    (hloc : ∀ x : V, ∑ γ ∈ U_loc.filter (fun γ => x ∈ supp γ),
      ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)) ≤ B_loc)
    (hnl : ∀ x : V, ∑ γ ∈ U_nl.filter (fun γ => x ∈ supp γ),
      ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)) ≤ B_nl)
    (hsum : B_loc + B_nl ≤ Real.exp c - 1) :
    KPMargin supp (U_loc ∪ U_nl) w c μ := by
  refine ⟨hc, hμ, hnonempty, fun _ => hc, fun x => ?_⟩
  have hterm_eq : ∀ γ : Γ,
      ‖((Real.exp (μ * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ‖ *
        Real.exp (∑ _y ∈ supp γ, c) =
      ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)) := fun γ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (Real.exp (μ * ((supp γ).card : ℝ))) ‖w γ‖, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hterm_eq]
  have hfilt : (U_loc ∪ U_nl).filter (fun γ => x ∈ supp γ) =
      U_loc.filter (fun γ => x ∈ supp γ) ∪ U_nl.filter (fun γ => x ∈ supp γ) :=
    Finset.filter_union _ _ _
  rw [hfilt]
  have hunion_eq := Finset.sum_union_inter
    (s₁ := U_loc.filter (fun γ => x ∈ supp γ))
    (s₂ := U_nl.filter (fun γ => x ∈ supp γ))
    (f := fun γ => ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)))
  have hinter_nn : 0 ≤ ∑ γ ∈ U_loc.filter (fun γ => x ∈ supp γ) ∩ U_nl.filter (fun γ => x ∈ supp γ),
      ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  linarith [hunion_eq, hinter_nn, hloc x, hnl x]

/-- **Verified Quantitative Middle-Window Slack (`multiplaquette_budget_numerical_slack`)**:
Even allowing a full `100%` non-local multi-plaquette perturbation (`ε_nl = 1`), the closed-surface
4D threshold `log 16 / 3 + log 2 / 6 ≈ 1.0397` remains strictly below `1.05` (and under area scaling
`(2/9) log 16 + log 2 / 6 ≈ 0.7317 < 0.75`), still more than `2.6×` sharper than `log 16 ≈ 2.773`! -/
theorem multiplaquette_budget_numerical_slack :
    Real.log 16 / 3 + Real.log 2 / 6 < (21 / 20 : ℝ) ∧
    (2 / 9 : ℝ) * Real.log 16 + Real.log 2 / 6 < (3 / 4 : ℝ) ∧
    (21 / 20 : ℝ) * (5 / 2 : ℝ) < Real.log 16 := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h16]
  refine ⟨by linarith, by linarith, by linarith⟩

end MultiPlaquetteKP

end YMMassGap.MultiscalePolymer
