module

public import SU2U1Separation.Characters
public import SU2U1Separation.Peeling
public import SU2U1Separation.Geometry
public import SU2U1Separation.Wigner6j
public import MassGap.MultiscalePolymer.KoteckyPreiss
public import MassGap.MultiscalePolymer.MiddleWindowMultiplaquette

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped Classical BigOperators
open Real Finset Metric YMMassGap.ClayTrack YMMassGap.MultiscalePolymer

namespace SU2Separation

inductive VertType : Type
  | k4
  | k3
  | k2
  | k1
  deriving DecidableEq, Repr

def typedCredit (c4 c3 c2 : ℝ) : VertType → ℝ
  | .k4 => c4
  | .k3 => c3
  | .k2 => c2
  | .k1 => 0

lemma typedCredit_nonneg {c4 c3 c2 : ℝ} (h4 : 0 ≤ c4) (h3 : 0 ≤ c3) (h2 : 0 ≤ c2)
    (t : VertType) : 0 ≤ typedCredit c4 c3 c2 t := by
  cases t <;> simp [typedCredit, h4, h3, h2]

def certC4 : ℝ := 1128 / 1000
def certC3 : ℝ := 1075 / 1000
def certC2 : ℝ := 395 / 1000
def certAKP : ℝ := 1 / 5000

lemma cert_params_pos :
    0 < certC4 ∧ 0 < certC3 ∧ 0 < certC2 ∧ 0 < certAKP := by
  unfold certC4 certC3 certC2 certAKP
  norm_num

theorem typed_credit_kp_of_contraction
    {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ)
    (τ : V → VertType) {c4 c3 c2 a_kp ρ_max : ℝ}
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2)
    (_ha : 0 < a_kp) (hρ : ρ_max ≤ 1)
    (hne : ∀ γ ∈ U, (supp γ).Nonempty)
    (hcontract : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w γ‖ * Real.exp (∑ y ∈ supp γ, (typedCredit c4 c3 c2 (τ y) + a_kp)) ≤
        ρ_max * (Real.exp (typedCredit c4 c3 c2 (τ x)) - 1)) :
    let cV : V → ℝ := fun x => typedCredit c4 c3 c2 (τ x)
    let w_a : Γ → ℂ := fun γ => ((Real.exp (a_kp * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ
    KPCond supp U w_a cV ∧
    (∀ Λ ⊆ U, polymerZ (overlap supp) w_a Λ ≠ 0) ∧
    (∀ Λ ⊆ U, ∀ A : Finset V,
      ‖polymerZ (overlap supp) w_a (avoid supp Λ A) / polymerZ (overlap supp) w_a Λ‖ ≤
        Real.exp (∑ y ∈ A, cV y)) := by
  intro cV w_a
  have hcV_nn : ∀ x : V, 0 ≤ cV x := fun x => typedCredit_nonneg hc4 hc3 hc2 (τ x)
  have hKP : KPCond supp U w_a cV := by
    refine ⟨hne, hcV_nn, fun x => ?_⟩
    have hterm : ∀ γ : Γ,
        ‖w_a γ‖ * Real.exp (∑ y ∈ supp γ, cV y) =
        ‖w γ‖ * Real.exp (∑ y ∈ supp γ, (cV y + a_kp)) := fun γ => by
      dsimp only [w_a]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Real.exp_add]
      ring
    simp_rw [hterm]
    have hexp_nn : 0 ≤ Real.exp (cV x) - 1 := by linarith [Real.one_le_exp (hcV_nn x)]
    calc ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
            ‖w γ‖ * Real.exp (∑ y ∈ supp γ, (cV y + a_kp))
        ≤ ρ_max * (Real.exp (cV x) - 1) := hcontract x
      _ ≤ 1 * (Real.exp (cV x) - 1) := mul_le_mul_of_nonneg_right hρ hexp_nn
      _ = Real.exp (cV x) - 1 := one_mul _
  refine ⟨hKP, fun Λ hΛ => kp_ne_zero hKP hΛ, fun Λ hΛ A => kp_avoid_ratio_le hKP hΛ A⟩

theorem typed_credit_holomorphic_free_energy
    {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U Λ : Finset Γ) (w : ℂ → Γ → ℂ)
    (τ : V → VertType) {b : ℂ} {r c4 c3 c2 ρ_max : ℝ}
    (hΛ : Λ ⊆ U)
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2) (hρ : ρ_max ≤ 1)
    (hne : ∀ γ ∈ U, (supp γ).Nonempty)
    (hw : ∀ γ ∈ U, DifferentiableOn ℂ (fun z => w z γ) (ball b r))
    (hcontract : ∀ z ∈ ball b r, ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w z γ‖ * Real.exp (∑ y ∈ supp γ, typedCredit c4 c3 c2 (τ y)) ≤
        ρ_max * (Real.exp (typedCredit c4 c3 c2 (τ x)) - 1)) :
    DifferentiableOn ℂ (fun z => kpLog supp (w z) Λ) (ball b r) := by
  let cV : V → ℝ := fun x => typedCredit c4 c3 c2 (τ x)
  have hcV_nn : ∀ x : V, 0 ≤ cV x := fun x => typedCredit_nonneg hc4 hc3 hc2 (τ x)
  have hKP : ∀ z ∈ ball b r, KPCond supp U (w z) cV := fun z hz => by
    refine ⟨hne, hcV_nn, fun x => ?_⟩
    have hexp_nn : 0 ≤ Real.exp (cV x) - 1 := by linarith [Real.one_le_exp (hcV_nn x)]
    exact (hcontract z hz x).trans (by nlinarith)
  exact differentiableOn_kpLog isOpen_ball hw hKP hΛ

theorem typed_credit_slack_stability
    {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w₀ w_pert : Γ → ℂ)
    (τ : V → VertType) {c4 c3 c2 a_kp ρ_max ε : ℝ}
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2)
    (ha : 0 < a_kp) (hε : 0 ≤ ε) (hprod : (1 + ε) * ρ_max ≤ 1)
    (hne : ∀ γ ∈ U, (supp γ).Nonempty)
    (hpert : ∀ γ ∈ U, ‖w_pert γ‖ ≤ (1 + ε) * ‖w₀ γ‖)
    (hcontract : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w₀ γ‖ * Real.exp (∑ y ∈ supp γ, (typedCredit c4 c3 c2 (τ y) + a_kp)) ≤
        ρ_max * (Real.exp (typedCredit c4 c3 c2 (τ x)) - 1)) :
    let cV : V → ℝ := fun x => typedCredit c4 c3 c2 (τ x)
    let w_a : Γ → ℂ := fun γ => ((Real.exp (a_kp * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w_pert γ
    KPCond supp U w_a cV := by
  have h1ε : 0 ≤ 1 + ε := by linarith
  have hbound : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, (typedCredit c4 c3 c2 (τ y) + a_kp)) ≤
        ((1 + ε) * ρ_max) * (Real.exp (typedCredit c4 c3 c2 (τ x)) - 1) := fun x => by
    calc ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
            ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, (typedCredit c4 c3 c2 (τ y) + a_kp))
        ≤ ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
            ((1 + ε) * ‖w₀ γ‖) * Real.exp (∑ y ∈ supp γ, (typedCredit c4 c3 c2 (τ y) + a_kp)) := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          exact mul_le_mul_of_nonneg_right (hpert γ (Finset.mem_filter.mp hγ).1) (Real.exp_pos _).le
      _ = (1 + ε) * ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
            ‖w₀ γ‖ * Real.exp (∑ y ∈ supp γ, (typedCredit c4 c3 c2 (τ y) + a_kp)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => by ring
      _ ≤ (1 + ε) * (ρ_max * (Real.exp (typedCredit c4 c3 c2 (τ x)) - 1)) :=
          mul_le_mul_of_nonneg_left (hcontract x) h1ε
      _ = ((1 + ε) * ρ_max) * (Real.exp (typedCredit c4 c3 c2 (τ x)) - 1) := by ring
  exact (typed_credit_kp_of_contraction supp U w_pert τ hc4 hc3 hc2 ha hprod hne hbound).1

theorem uniform_credit_exp_decay
    {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]
    {supp : Γ → Finset V} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (hc : 0 ≤ c) (hμ : 0 < μ) (hΛ : Λ ⊆ U)
    (hne : ∀ γ ∈ U, (supp γ).Nonempty)
    (hsum : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)) ≤ Real.exp c - 1) :
    KPMargin supp U w c μ ∧
    polymerZ (overlap supp) w Λ ≠ 0 ∧
    ‖kpLog supp w Λ‖ ≤ (Fintype.card V : ℝ) * c := by
  have hM : KPMargin supp U w c μ := by
    refine ⟨hc, hμ, hne, fun _ => hc, fun x => ?_⟩
    have hterm : ∀ γ : Γ,
        ‖((Real.exp (μ * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ‖ * Real.exp (∑ _y ∈ supp γ, c) =
        ‖w γ‖ * Real.exp ((c + μ) * ((supp γ).card : ℝ)) := fun γ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm (Real.exp (μ * ((supp γ).card : ℝ))) ‖w γ‖, mul_assoc, ← Real.exp_add]
      congr 2; ring
    simp_rw [hterm]
    exact hsum x
  have hKP1 : KPCond supp U w (fun _ => c) := hM.kpCond_one
  have hlog : ‖kpLog supp w Λ‖ ≤ (Fintype.card V : ℝ) * c := by
    have h := norm_kpLog_le hKP1 hΛ
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  exact ⟨hM, kp_ne_zero hKP1 hΛ, hlog⟩

theorem su2_102_separation :
    ((51 / 50 : ℚ) > 1011133 / 1000000) ∧
    ((Finset.univ.filter (fun v : BoxVert => inJumpGraph v = true)).card = 176) ∧
    (∀ (cf vf : Fin 4) (a0 a1 a2 : Fin 3), isQ3Subcube cf vf a0 a1 a2 = false) ∧
    (pwOpNormSq [2] [2] 4 = 729 ∧ pwOpNormSq [2] [4] 4 = 1944) ∧
    (∀ (k : ℕ) (θ : ℝ), |((2 * k : ℕ) : ℝ) * chi (2 * k) θ| ≤ (k : ℝ) ^ 2 * |2 * chi 2 θ|) ∧
    (∀ su sv : ℕ, ratFull su sv ^ 2 ≤ rFull su * rFull sv) ∧
    (∀ t q : ℕ, 1 ≤ t → q ≤ 4 → p4State t q ≤ (85 / 4 : ℚ) ^ q) ∧
    (∀ a b c d e f : Fin 5,
      ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 0) →
      wigner6jSq a.val b.val c.val d.val e.val f.val ≤ 1 / 2) := by
  refine ⟨by norm_num, jump_graph_card, jump_graph_q3_free,
    ⟨exact_om1_table.2.2.2.2, refutation_sqrt_three_halves.1⟩,
    abs_dim_chi_even_le, universal_s3_peeling_full,
    fun t q ht hq => p4State_le_asymp ht hq, wigner6j_strict_suppression⟩

end SU2Separation
