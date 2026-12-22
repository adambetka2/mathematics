module

public import MassGap.Defs
public import MassGap.Response.Vacuum
public import MassGap.SelfRotor.Lie
public import MassGap.SelfRotor.Charge
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open scoped BigOperators RealInnerProductSpace
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.SelfRotor

namespace YMMassGap.Infrared

theorem killing_first_response {κ : ℝ} {d g U : ℝ → ℝ} {t a b p : ℝ}
    (hd : HasDerivAt d a t) (hg : HasDerivAt g (2 * b) t) (hU : HasDerivAt U p t)
    (hvac : HasDerivAt (fun r => -κ * (d r + g r) + U r) 0 t) :
    κ * (a + 2 * b) = p :=
  YMMassGap.Response.differentiated hd hg hU hvac

theorem killing_second_response {κ : ℝ} {dx gx px : ℝ → ℝ} {t a q c u2 : ℝ}
    (hdx : HasDerivAt dx a t)
    (hgx : HasDerivAt gx (q + c) t)
    (hpx : HasDerivAt px u2 t)
    (hresp : HasDerivAt (fun r => κ * (dx r + 2 * gx r) - px r) 0 t) :
    -κ * (a + 2 * c) = -u2 + 2 * κ * q := by
  have h1 : HasDerivAt (fun r => κ * (dx r + 2 * gx r) - px r)
      (κ * (a + 2 * (q + c)) - u2) t :=
    ((hdx.add (hgx.const_mul 2)).const_mul κ).sub hpx
  have heq := hresp.unique h1
  linarith

theorem charged_site_coercivity {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    (g : Gauge) (y : X → Vec g.d) (u : X → Fin g.d → Fin 6 → Vec g.d) (E : X → ℝ)
    (hlaw : ∀ x, SiteLaw g.alg (y x) (u x))
    (helec : ∀ x, price (u x) ≤ E x)
    (hy : Integrable (fun x => y x ⬝ᵥ y x) ρ)
    (hE : Integrable E ρ) :
    (g.ca / 6) * ∫ x, (y x ⬝ᵥ y x) ∂ρ ≤ ∫ x, E x ∂ρ := by
  rw [← integral_const_mul]
  refine integral_mono (hy.const_mul (g.ca / 6)) hE fun x => ?_
  exact (SelfRotor.gauge g (y x) (hlaw x)).trans (helec x)

theorem charged_response_bounds {κ cA uNorm gradNorm fNorm pairing : ℝ}
    (hκ : 0 < κ) (hcA : 0 < cA)
    (hu : 0 ≤ uNorm) (hgrad : 0 ≤ gradNorm) (hf : 0 ≤ fNorm)
    (hcasimir : cA / 6 * uNorm ^ 2 ≤ gradNorm ^ 2)
    (hweak : κ * gradNorm ^ 2 = -pairing)
    (hcs : |pairing| ≤ uNorm * fNorm) :
    uNorm ≤ 6 / (κ * cA) * fNorm ∧
    gradNorm ≤ Real.sqrt 6 / (κ * Real.sqrt cA) * fNorm := by
  have hpair : κ * gradNorm ^ 2 ≤ uNorm * fNorm := by
    have h1 := (abs_le.mp hcs).1
    linarith
  have hu_bound : uNorm ≤ 6 / (κ * cA) * fNorm := by
    by_cases hu0 : uNorm = 0
    · rw [hu0]; positivity
    have hupos : 0 < uNorm := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : κ * (cA / 6 * uNorm ^ 2) ≤ uNorm * fNorm :=
      (mul_le_mul_of_nonneg_left hcasimir hκ.le).trans hpair
    have h2 : (κ * cA / 6) * uNorm ≤ fNorm := by
      have hmul : (κ * cA / 6 * uNorm) * uNorm ≤ fNorm * uNorm := by linarith
      exact le_of_mul_le_mul_right hmul hupos
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hκ hcA)]
    linarith
  have hgrad_sq : gradNorm ^ 2 ≤ (6 / (κ ^ 2 * cA)) * fNorm ^ 2 := by
    have h1 : κ * gradNorm ^ 2 ≤ (6 / (κ * cA) * fNorm) * fNorm :=
      hpair.trans (mul_le_mul_of_nonneg_right hu_bound hf)
    have h2 : gradNorm ^ 2 ≤ (6 / (κ * cA) * fNorm * fNorm) / κ :=
      (le_div_iff₀ hκ).mpr (by linarith)
    refine h2.trans_eq ?_
    field_simp [hκ.ne', hcA.ne']
  have hgrad_bound : gradNorm ≤ Real.sqrt 6 / (κ * Real.sqrt cA) * fNorm := by
    have hrhs_nonneg : 0 ≤ Real.sqrt 6 / (κ * Real.sqrt cA) * fNorm := by positivity
    apply (sq_le_sq₀ hgrad hrhs_nonneg).mp
    refine hgrad_sq.trans_eq ?_
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt hcA.le]
  exact ⟨hu_bound, hgrad_bound⟩

theorem charged_duhamel_tail {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R)
    {Y F : ℝ → H} {E : ℝ → ℝ}
    (hc : ContinuousOn Y (Icc 0 R))
    (hdY : ∀ s ∈ Ioo 0 R, HasDerivAt Y (-F s) s)
    (hiF : IntervalIntegrable F volume 0 R)
    (hnorm : ∀ s ∈ Ioo 0 R, HasDerivAt (fun t => ‖Y t‖ ^ 2) (-2 * κ * E s) s)
    (hcas : ∀ s ∈ Ioo 0 R, ‖Y s‖ ^ 2 / 3 ≤ E s) :
    ‖Y 0 - ∫ s in (0 : ℝ)..R, F s‖ ≤ Real.exp (-(κ * R / 3)) * ‖Y 0‖ := by
  let g : ℝ → ℝ := fun t => Real.exp (2 * κ * t / 3) * ‖Y t‖ ^ 2
  have hdg : ∀ s ∈ Ioo 0 R, HasDerivAt g
      (Real.exp (2 * κ * s / 3) * (2 * κ / 3) * ‖Y s‖ ^ 2 +
       Real.exp (2 * κ * s / 3) * (-2 * κ * E s)) s := by
    intro s hs
    have hu : HasDerivAt (fun t => 2 * κ * t / 3) (2 * κ / 3) s := by
      simpa [mul_div_assoc] using ((hasDerivAt_id' s).const_mul (2 * κ)).div_const 3
    exact hu.exp.mul (hnorm s hs)
  have hanti : AntitoneOn g (Icc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      ((show ContinuousOn (fun t : ℝ => Real.exp (2 * κ * t / 3)) (Icc 0 R) by fun_prop).mul
        (hc.norm.pow 2))
    · rw [interior_Icc]
      exact fun s hs => (hdg s hs).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      have hle := hcas s hs
      have hexp := (Real.exp_pos (2 * κ * s / 3)).le
      nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hκ.le hexp)]
  have hR_le : g R ≤ g 0 := hanti (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
  simp only [g, mul_zero, zero_div, Real.exp_zero, one_mul] at hR_le
  have hYR : ‖Y R‖ ≤ Real.exp (-(κ * R / 3)) * ‖Y 0‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, ← Real.exp_natCast_mul,
      show (↑(2 : ℕ) : ℝ) * -(κ * R / 3) = -(2 * κ * R / 3) by norm_num; ring,
      Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hR_le
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc
    (f' := fun s => -F s) hdY hiF.neg
  rw [intervalIntegral.integral_neg] at hint
  have hsub : Y 0 - ∫ s in (0 : ℝ)..R, F s = Y R := by
    rw [sub_eq_add_neg, hint, add_sub_cancel]
  rw [hsub]
  exact hYR

theorem hessian_commutator_split {n : ℕ} (D : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ((D i j + D j i) / 2) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, ((D i j - D j i) / 2) ^ 2 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ((D i j + D j i) / 2) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, ((D i j - D j i) / 2) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ((D i j) ^ 2 + (D j i) ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (D j i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 :=
    Finset.sum_comm
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, ((D i j) ^ 2 + (D j i) ^ 2) / 2 =
      (∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 + ∑ i : Fin n, ∑ j : Fin n, (D j i) ^ 2) / 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsplit, hswap]
  ring

theorem virial_second_variation_identity {κ grad2 lapU : ℝ}
    (hκ : 0 < κ) (hvirial : (0 : ℝ) = -lapU + 2 * κ * grad2) :
    grad2 = lapU / (2 * κ) := by
  have h2κ : 2 * κ ≠ 0 := by positivity
  field_simp [h2κ]
  linarith

theorem virial_wilson_su2_bound {κ b hessSq gradLinkSq : ℝ} {P : Fin 4 → ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b)
    (hP : ∀ k, P k ≤ 1)
    (hvirial : 2 * κ * (hessSq + gradLinkSq / 2) = κ * b * ((3 / 4 : ℝ) * ∑ k : Fin 4, P k))
    (hcasimir : gradLinkSq / 3 ≤ hessSq + gradLinkSq / 2) :
    hessSq + gradLinkSq / 2 = (3 / 8 : ℝ) * b * ∑ k : Fin 4, P k ∧
    hessSq + gradLinkSq / 2 ≤ (3 / 2 : ℝ) * b ∧
    gradLinkSq ≤ (9 / 2 : ℝ) * b := by
  have heq : hessSq + gradLinkSq / 2 = (3 / 8 : ℝ) * b * ∑ k : Fin 4, P k := by
    apply mul_left_cancel₀ (show 2 * κ ≠ 0 by positivity)
    linarith
  have hsum : ∑ k : Fin 4, P k ≤ 4 := by
    calc ∑ k : Fin 4, P k ≤ ∑ _k : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun k _ => hP k
      _ = 4 := by norm_num
  have hle : hessSq + gradLinkSq / 2 ≤ (3 / 2 : ℝ) * b := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hsum hb]
  have hgrad : gradLinkSq ≤ (9 / 2 : ℝ) * b := by linarith
  exact ⟨heq, hle, hgrad⟩

lemma symm_pos_cauchy_schwarz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hsymm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (u v : H) :
    ⟪u, A v⟫ ^ 2 ≤ ⟪u, A u⟫ * ⟪v, A v⟫ := by
  by_cases hvv : ⟪v, A v⟫ = 0
  · have hzero : ⟪u, A v⟫ = 0 := by
      by_contra hne
      let t : ℝ := -(⟪u, A u⟫ + 1) / (2 * ⟪u, A v⟫)
      have h0 := hpos (u + t • v)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (A u) v, hsymm u v, hvv, mul_zero, mul_zero, add_zero] at h0
      have hval : ⟪u, A u⟫ + t * ⟪u, A v⟫ + t * ⟪u, A v⟫ = -1 := by
        dsimp only [t]
        field_simp [hne]
        ring
      linarith
    rw [hzero, hvv]; simp
  · have hvv_pos : 0 < ⟪v, A v⟫ := lt_of_le_of_ne (hpos v) (Ne.symm hvv)
    let t : ℝ := -⟪u, A v⟫ / ⟪v, A v⟫
    have h0 := hpos (u + t • v)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (A u) v, hsymm u v] at h0
    have hsimp : ⟪u, A u⟫ + t * ⟪u, A v⟫ + (t * ⟪u, A v⟫ + t * (t * ⟪v, A v⟫)) =
        (⟪u, A u⟫ * ⟪v, A v⟫ - ⟪u, A v⟫ ^ 2) / ⟪v, A v⟫ := by
      dsimp only [t]
      field_simp [hvv_pos.ne']
      ring
    rw [hsimp, le_div_iff₀ hvv_pos, zero_mul] at h0
    linarith

theorem singlet_inverse_iff_rayleigh_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A R : H →L[ℝ] H) {δ : ℝ} (hδ : 0 < δ)
    (hsymm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hinv : ∀ x, A (R x) = x) :
    (∀ x, ‖R x‖ ≤ δ⁻¹ * ‖x‖) ↔ (∀ x, δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) := by
  constructor
  · intro hR x
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcs := symm_pos_cauchy_schwarz A hsymm hpos x (R x)
    rw [hinv x, real_inner_self_eq_norm_sq] at hcs
    have hRx : ⟪R x, x⟫ ≤ δ⁻¹ * ‖x‖ ^ 2 := by
      calc ⟪R x, x⟫ ≤ ‖R x‖ * ‖x‖ := real_inner_le_norm (R x) x
        _ ≤ (δ⁻¹ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (hR x) hxpos.le
        _ = δ⁻¹ * ‖x‖ ^ 2 := by ring
    have h1 : (‖x‖ ^ 2) ^ 2 ≤ ⟪x, A x⟫ * (δ⁻¹ * ‖x‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hRx (hpos x))
    have h2 : ‖x‖ ^ 2 ≤ ⟪x, A x⟫ * δ⁻¹ := by
      have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
      exact le_of_mul_le_mul_right (by linarith) hx2
    rw [← div_eq_mul_inv, le_div_iff₀ hδ] at h2
    linarith
  · intro hgap x
    have h1 := hgap (R x)
    rw [hinv x] at h1
    have h2 : δ * ‖R x‖ ^ 2 ≤ ‖R x‖ * ‖x‖ := h1.trans (real_inner_le_norm (R x) x)
    by_cases hRx : ‖R x‖ = 0
    · rw [hRx]; positivity
    have hRx_pos : 0 < ‖R x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hRx)
    have h3 : δ * ‖R x‖ ≤ ‖x‖ := le_of_mul_le_mul_right (by linarith) hRx_pos
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    linarith

def twoSectorEnergy (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then M else 1 / (((n / 2 : ℕ) : ℝ) + 1)

lemma twoSectorEnergy_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ twoSectorEnergy M n := by
  cases n with
  | zero => simp [twoSectorEnergy]
  | succ k =>
    simp only [twoSectorEnergy]
    split_ifs
    · exact hM
    · positivity

lemma twoSectorEnergy_odd (M : ℝ) (k : ℕ) : twoSectorEnergy M (2 * k + 1) = M := by
  simp [twoSectorEnergy]

lemma twoSectorEnergy_pos_even (M : ℝ) (k : ℕ) :
    twoSectorEnergy M (2 * k + 2) = 1 / ((k : ℝ) + 1) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [twoSectorEnergy, h1, h2]

abbrev TwoSectorH := lp (fun _ : ℕ => ℝ) 2

def twoSectorVac : TwoSectorH := lp.single 2 (0 : ℕ) (1 : ℝ)

def twoSectorSemigroup (M : ℝ) (hM : 0 ≤ M) (t : ℝ) (ht : 0 ≤ t) : TwoSectorH →L[ℝ] TwoSectorH :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        ⟨fun n => Real.exp (-t * twoSectorEnergy M n) * ψ n, by
          refine Memℓp.mono (lp.memℓp ψ).norm fun n => ?_
          have hexp : Real.exp (-t * twoSectorEnergy M n) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by have := twoSectorEnergy_nonneg hM n; nlinarith)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
          nlinarith [abs_nonneg (ψ n)]⟩
      map_add' := fun x y => by ext n; simp [mul_add]
      map_smul' := fun c x => by ext n; simp; ring }
    1
    (fun ψ => by
      rw [one_mul]
      refine lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) fun n => ?_
      have hexp : Real.exp (-t * twoSectorEnergy M n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := twoSectorEnergy_nonneg hM n; nlinarith)
      change ‖Real.exp (-t * twoSectorEnergy M n) * ψ n‖ ≤ ‖ψ n‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      nlinarith [abs_nonneg (ψ n)])

lemma twoSector_inner_diag {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) (ψ : TwoSectorH) :
    ⟪ψ, twoSectorSemigroup M hM t ht ψ⟫ =
      ∑' n : ℕ, Real.exp (-t * twoSectorEnergy M n) * (ψ n) ^ 2 := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (Real.exp (-t * twoSectorEnergy M n) * ψ n) * ψ n = _
  ring

theorem charged_gap_not_singlet_gap (M : ℝ) (hM : 0 < M) :
    let T : ℝ → TwoSectorH →L[ℝ] TwoSectorH :=
      fun t => if ht : 0 ≤ t then twoSectorSemigroup M hM.le t ht else ContinuousLinearMap.id ℝ _
    (∀ t ≥ 0, ∀ ψ : TwoSectorH, (∀ k : ℕ, ψ (2 * k) = 0) →
      ⟪ψ, T t ψ⟫ ≤ Real.exp (-M * t) * ‖ψ‖ ^ 2) ∧
    (∀ Δ : ℝ, ¬ HasContinuousGap T twoSectorVac Δ) := by
  dsimp only
  constructor
  · intro t ht ψ hcharged
    have hnorm_sq : ‖ψ‖ ^ 2 = ∑' n : ℕ, (ψ n) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
      exact tsum_congr fun n => by simp [sq]
    simp only [ht, ↓reduceDIte]
    rw [twoSector_inner_diag hM.le ht, hnorm_sq, ← tsum_mul_left]
    have hsq : Summable (fun n : ℕ => (ψ n) ^ 2) := by
      have h := (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      exact h.congr fun n => by
        simp [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    have hsum1 : Summable (fun n : ℕ => Real.exp (-M * t) * (ψ n) ^ 2) := hsq.mul_left _
    have hsum0 : Summable (fun n : ℕ => Real.exp (-t * twoSectorEnergy M n) * (ψ n) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsq
      have hexp : Real.exp (-t * twoSectorEnergy M n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := twoSectorEnergy_nonneg hM.le n; nlinarith)
      nlinarith [sq_nonneg (ψ n)]
    refine Summable.tsum_le_tsum (fun n => ?_) hsum0 hsum1
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hz : ψ (k + k) = 0 := by rw [← two_mul]; exact hcharged k
      simp [hz]
    · rw [twoSectorEnergy_odd, show -t * M = -M * t by ring]
  · intro Δ hgap
    obtain ⟨hΔ, _, _, _, _, _, _, _, hray⟩ := hgap
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hΔ
    let ψ : TwoSectorH := lp.single 2 (2 * k + 2) (1 : ℝ)
    have horth : ⟪ψ, twoSectorVac⟫ = 0 := by
      rw [lp.inner_eq_tsum]
      have h0 : ∀ n : ℕ, ⟪ψ n, twoSectorVac n⟫ = 0 := by
        intro n
        simp only [RCLike.inner_apply, conj_trivial]
        by_cases hn : n = 0
        · subst hn
          simp [ψ, twoSectorVac, lp.single_apply]
        · simp [twoSectorVac, lp.single_apply, hn]
      simp_rw [h0]
      exact tsum_zero
    have hnorm : ‖ψ‖ = 1 := by
      simp [ψ, lp.norm_single]
    have hle := hray (t := 1) zero_le_one ψ horth
    simp only [zero_le_one, ↓reduceDIte] at hle
    rw [twoSector_inner_diag hM.le zero_le_one, hnorm, one_pow, mul_one] at hle
    have hval : (∑' n : ℕ, Real.exp (-1 * twoSectorEnergy M n) * (ψ n) ^ 2) =
        Real.exp (-(1 / ((k : ℝ) + 1))) := by
      rw [tsum_eq_single (2 * k + 2)]
      · simp [ψ, lp.single_apply, twoSectorEnergy_pos_even]
      · intro n hn
        simp [ψ, lp.single_apply, hn]
    rw [hval, mul_one, Real.exp_le_exp] at hle
    linarith

end YMMassGap.Infrared
