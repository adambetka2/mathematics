module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Real

namespace YMMassGap.StressFilteredOddAnalytic

theorem filtered_mode_algebra {u v : ℂ} {t s z w : ℝ} (hsw : s = z * w) :
    (u - ((t * s : ℝ) : ℂ) * v) - ((z : ℂ) * u - ((t * w : ℝ) : ℂ) * v) =
      ((1 - z : ℝ) : ℂ) * (u + ((t * w : ℝ) : ℂ) * v) ∧
    (1 - t ^ 2) * (1 - s ^ 2) - (1 - s) ^ 2 * (1 + t) ^ 2 =
      2 * (1 - s) * (1 + t) * (s - t) := by
  constructor
  · rw [hsw]; push_cast; ring
  · ring

theorem long_subtraction_triangle {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    |Real.sqrt (‖x‖ ^ 2) - Real.sqrt (‖x - y‖ ^ 2)| ≤ Real.sqrt (‖y‖ ^ 2) := by
  rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg (x - y)),
    Real.sqrt_sq (norm_nonneg y)]
  exact abs_norm_sub_norm_le x (x - y) |>.trans_eq (by rw [sub_sub_cancel])

theorem monotone_diff_tendsto_zero {D : ℕ → ℝ} (hnn : ∀ n, 0 ≤ D n) (hanti : Antitone D) (m : ℕ) :
    Tendsto (fun k : ℕ => 2 * (D (2 * m + 2 * k) - D (2 * m + 2 * k + 2))) atTop (𝓝 0) := by
  have hlim : ∃ L : ℝ, Tendsto D atTop (𝓝 L) :=
    ⟨⨅ n, D n, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩⟩
  obtain ⟨L, hL⟩ := hlim
  have h1 : Tendsto (fun k : ℕ => D (2 * m + 2 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  have h2 : Tendsto (fun k : ℕ => D (2 * m + 2 * k + 2)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  simpa using (h1.sub h2).const_mul 2

theorem long_subtraction_tail_bound {R U₁ U₂ ε : ℕ → ℝ} {D₁ D₂ : ℝ}
    (hR : ∀ n, R n ≤ U₁ n - U₂ n + ε n * U₁ n)
    (hU₁ : Tendsto U₁ atTop (𝓝 (2 * D₁)))
    (hU₂ : Tendsto U₂ atTop (𝓝 (2 * D₂)))
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, R n ≤ 2 * (D₁ - D₂) + δ := by
  intro δ hδ
  have hRHS : Tendsto (fun n => U₁ n - U₂ n + ε n * U₁ n) atTop (𝓝 (2 * (D₁ - D₂))) := by
    have h := (hU₁.sub hU₂).add (hε.mul hU₁)
    convert h using 1; ring
  have hev := (tendsto_order.mp hRHS).2 (2 * (D₁ - D₂) + δ) (by linarith)
  filter_upwards [hev] with n hn
  exact (hR n).trans hn.le

theorem gapless_gaussian_fisher {β r : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ)
    (hj : 1 ≤ j) :
    let σsq : ℕ → ℝ := fun k => (r / β) * ((1 - r ^ (2 * k)) / (1 - r ^ 2))
    let I : ℕ → ℝ := fun k => r ^ (2 * k) / σsq k
    I j = β * r ^ (2 * j - 1) * (1 - r ^ 2) / (1 - r ^ (2 * j)) ∧
    I 1 = β * r ∧
    I 2 = β * r ^ 3 / (1 + r ^ 2) ∧
    I 1 - I 2 = β * (r / (1 + r ^ 2)) := by
  intro σsq I
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1r2j : 1 - r ^ (2 * j) ≠ 0 := by
    have hlt : r ^ (2 * j) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
    linarith
  have h1r4 : 1 - r ^ 4 ≠ 0 := by
    have hlt : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
    linarith
  have h1pr2 : 1 + r ^ 2 ≠ 0 := by positivity
  have hIj : I j = β * r ^ (2 * j - 1) * (1 - r ^ 2) / (1 - r ^ (2 * j)) := by
    dsimp only [I, σsq]
    have hpow : r ^ (2 * j) = r * r ^ (2 * j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    field_simp [hβ.ne', hr0.ne', h1r2, h1r2j]
  have hI1 : I 1 = β * r := by
    dsimp only [I, σsq]
    norm_num
    field_simp [hβ.ne', hr0.ne', h1r2]
  have hI2 : I 2 = β * r ^ 3 / (1 + r ^ 2) := by
    dsimp only [I, σsq]
    norm_num
    have hfac : 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) := by ring
    rw [hfac]
    field_simp [hβ.ne', hr0.ne', h1r2, h1pr2]
  refine ⟨hIj, hI1, hI2, ?_⟩
  rw [hI1, hI2]
  field_simp [h1pr2]
  ring

theorem gapless_gaussian_fisher_limit (β : ℝ) :
    Tendsto (fun r : ℝ => β * (r / (1 + r ^ 2))) (𝓝 1) (𝓝 (β / 2)) := by
  have h1 : Tendsto (fun r : ℝ => 1 + r ^ 2) (𝓝 1) (𝓝 2) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add ((continuous_pow 2).tendsto 1)
    convert this using 1; norm_num
  have hdiv : Tendsto (fun r : ℝ => r / (1 + r ^ 2)) (𝓝 1) (𝓝 (1 / 2)) :=
    tendsto_id.div h1 (by norm_num)
  have hmul := hdiv.const_mul β
  convert hmul using 1; ring

theorem gapless_gaussian_score_trial {β r : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1)
    (a l : ℕ) :
    let varX := r / (β * (1 - r ^ 2))
    let C := 2 * β * r
    let g := r ^ (a + 1) * (1 - r ^ l)
    2 * g ^ 2 / C = ((r ^ a) ^ 2 * varX * (1 - r ^ 2)) * (1 - r ^ l) ^ 2 := by
  intro varX C g
  dsimp only [varX, C, g]
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  rw [pow_succ]
  field_simp [hβ.ne', hr0.ne', h1r2]
  ring

end YMMassGap.StressFilteredOddAnalytic
