module

public import MassGap.MultiscalePolymer.ClosedSurface

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped Classical BigOperators
open Real Finset

namespace YMMassGap.MultiscalePolymer

section MultiPlaquetteKP

variable {V Vf Vc Γ : Type*} [DecidableEq V]
  [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc]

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
