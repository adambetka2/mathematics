module

public import MassGap.NonabelianRigidity.Wilson4DGap
public import MassGap.NonabelianRigidity.IRCFTObstruction
public import MassGap.Lattice.Survival

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open scoped RealInnerProductSpace

namespace YMMassGap.NonabelianRigidity

theorem su2Rate4D_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : β₂ < Real.sqrt 3 / 9)
    (hle : β₁ ≤ β₂) :
    su2Rate4D β₂ ≤ su2Rate4D β₁ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hg₁ := (su2Coeff_good_iff β₁).mpr ⟨hβ₁, hlt.trans hβ₂⟩
    have hg₂ := (su2Coeff_good_iff β₂).mpr ⟨hβ₁.trans hlt, hβ₂⟩
    have hc_lt : su2Coeff β₁ < su2Coeff β₂ := by
      unfold su2Coeff
      exact div_lt_div_of_pos_right hlt (by positivity)
    exact (gap_strictMono hg₂.pos (stiffness_strictAnti hg₁ hg₂ hc_lt)).le

lemma transfer_sq_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (vac : H)
    (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    {q : ℝ} (hq : 0 ≤ q)
    (h2 : ∀ x, ⟪x, vac⟫ = 0 → ⟪x, T (T x)⟫ ≤ q ^ 2 * ‖x‖ ^ 2) :
    ∀ x, ⟪x, vac⟫ = 0 → ⟪x, T x⟫ ≤ q * ‖x‖ ^ 2 := by
  intro x hx
  have hnorm_Tx : ‖T x‖ ^ 2 = ⟪x, T (T x)⟫ := by
    rw [← real_inner_self_eq_norm_sq, h_symm]
  have hcs : ⟪x, T x⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖T x‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm x (T x)
    have h2' := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2'
    exact h2'
  have hsq : ⟪x, T x⟫ ^ 2 ≤ (q * ‖x‖ ^ 2) ^ 2 := by
    calc ⟪x, T x⟫ ^ 2
        ≤ ‖x‖ ^ 2 * ‖T x‖ ^ 2 := hcs
      _ = ‖x‖ ^ 2 * ⟪x, T (T x)⟫ := by rw [hnorm_Tx]
      _ ≤ ‖x‖ ^ 2 * (q ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (h2 x hx) (sq_nonneg _)
      _ = (q * ‖x‖ ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hq (sq_nonneg _))

lemma transfer_iter_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) :
    ∀ n x y, ⟪T^[n] x, y⟫ = ⟪x, T^[n] y⟫ := by
  intro n
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, h_symm, ih]

lemma transfer_iter_nonneg_even {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (n : ℕ) (x : H) :
    0 ≤ ⟪x, T^[2 * n] x⟫ := by
  have heq : ⟪x, T^[2 * n] x⟫ = ‖T^[n] x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, transfer_iter_symm T h_symm,
      ← Function.iterate_add_apply, show n + n = 2 * n by omega]
  rw [heq]; exact sq_nonneg _

theorem dyadic_transfer_gap_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : H →L[ℝ] H) (vac : H)
    (h_vac_norm : ‖vac‖ = 1)
    (h_vac_fix : T vac = vac)
    (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (h_nonneg : ∀ x, 0 ≤ ⟪x, T x⟫)
    (h_le_one : ∀ x, ⟪x, T x⟫ ≤ ‖x‖ ^ 2)
    {r : ℕ} {m : ℝ} (hm : 0 < m)
    (hblock : ∀ x, ⟪x, vac⟫ = 0 → ⟪x, T^[2 ^ r] x⟫ ≤ Real.exp (-m) * ‖x‖ ^ 2) :
    HasTransferGap T vac (m / (2 : ℝ) ^ r) := by
  have hgap : ∀ (k : ℕ) (S : H →L[ℝ] H),
      (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) →
      ∀ (m' : ℝ),
      (∀ x, ⟪x, vac⟫ = 0 → ⟪x, S^[2 ^ k] x⟫ ≤ Real.exp (-m') * ‖x‖ ^ 2) →
      ∀ x, ⟪x, vac⟫ = 0 → ⟪x, S x⟫ ≤ Real.exp (-(m' / (2 : ℝ) ^ k)) * ‖x‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro S _ m' hS x hx
      simpa using hS x hx
    | succ k ih =>
      intro S hS_symm m' hS

      let S2 : H →L[ℝ] H := S.comp S
      have hS2_symm : ∀ x y, ⟪S2 x, y⟫ = ⟪x, S2 y⟫ := by
        intro x y; dsimp only [S2, ContinuousLinearMap.comp_apply]; rw [hS_symm, hS_symm]
      have hS2_iter : ∀ n x, S2^[n] x = S^[2 * n] x := by
        intro n
        induction n with
        | zero => intro x; rfl
        | succ n ihn =>
          intro x
          rw [Function.iterate_succ_apply', ihn, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
            Function.iterate_succ_apply', Function.iterate_succ_apply']
          rfl
      have hS2_block : ∀ x, ⟪x, vac⟫ = 0 → ⟪x, S2^[2 ^ k] x⟫ ≤ Real.exp (-m') * ‖x‖ ^ 2 := by
        intro x hx
        rw [hS2_iter, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
        exact hS x hx
      have hS2_bound := ih S2 hS2_symm m' hS2_block
      have hsq_exp : Real.exp (-(m' / (2 : ℝ) ^ k)) =
          (Real.exp (-(m' / (2 : ℝ) ^ (k + 1)))) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        rw [pow_succ]; ring
      refine transfer_sq_descent S vac hS_symm (Real.exp_pos _).le ?_
      intro x hx
      rw [← hsq_exp]
      exact hS2_bound x hx
  exact ⟨div_pos hm (by positivity), h_vac_norm, h_vac_fix, h_symm, h_nonneg, h_le_one,
    hgap r T h_symm m hblock⟩

theorem bare_scale_no_survival_below
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    {β_target : ℝ} (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hβ_pos : ∀ k, 0 < β k) (hβ_le : ∀ k, β k ≤ β_target)
    (hgap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (su2Rate4D (β k))) :
    ¬ Survival.Survives S := by
  intro hSurv
  obtain ⟨C, hC_pos, hbd⟩ := Survival.bounded_rate hScale hgap hSurv
  have hβt_pos : 0 < β_target := lt_of_lt_of_le (hβ_pos 0) (hβ_le 0)
  have hr_pos : 0 < su2Rate4D β_target := su2Rate4D_pos hβt_pos hβt_lt
  have hsmall : ∀ᶠ k in atTop, C * a k < su2Rate4D β_target := by
    have ht : Tendsto (fun k => C * a k) atTop (nhds 0) := by
      simpa using hScale.zero.const_mul C
    exact ht.eventually (gt_mem_nhds hr_pos)
  obtain ⟨k, hk1, hk2⟩ := (hbd.and hsmall).exists
  have hge : su2Rate4D β_target ≤ su2Rate4D (β k) :=
    su2Rate4D_antitone (hβ_pos k) hβt_lt (hβ_le k)
  linarith

def su2BetaSlope1Loop : ℝ := 11 / (3 * Real.pi ^ 2)

lemma su2BetaSlope1Loop_pos : 0 < su2BetaSlope1Loop := by
  unfold su2BetaSlope1Loop; positivity

def betaRunning1Loop (β₀ c₀ a ℓ : ℝ) : ℝ :=
  β₀ - c₀ * Real.log (ℓ / a)

end YMMassGap.NonabelianRigidity
