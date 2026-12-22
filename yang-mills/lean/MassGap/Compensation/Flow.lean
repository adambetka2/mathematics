module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YMMassGap.Compensation

open Set Filter Topology

theorem rate_of_fraction {μ K U s μ' δ : ℝ} (split : μ = K + U)
    (slope : s * μ' = K - U) (hδ : 0 < δ) (keep : -U ≤ (1-δ) * K) :
    s * μ' ≤ (2-δ)/δ * μ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, slope, split]
  nlinarith

theorem upper_flow {μ μ' Γ c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (dμ : ∀ s ∈ Icc a b, HasDerivAt μ (μ' s) s)
    (dΓ : ∀ s ∈ Icc a b, HasDerivAt Γ (c s) s)
    (rate : ∀ s ∈ Icc a b, μ' s ≤ c s * μ s) :
    μ b * Real.exp (-(Γ b - Γ a)) ≤ μ a := by
  have hg : ∀ s ∈ Icc a b, HasDerivAt (fun u => μ u * Real.exp (-Γ u))
      (μ' s * Real.exp (-Γ s) + μ s * (Real.exp (-Γ s) * (-c s))) s := fun s hs =>
    (dμ s hs).mul ((dΓ s hs).neg.exp)
  have anti : AntitoneOn (fun u => μ u * Real.exp (-Γ u)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hg s hs').deriv]
      have he := Real.exp_pos (-Γ s)
      nlinarith [mul_nonneg he.le (sub_nonneg.2 (rate s hs'))]
  have h : μ b * Real.exp (-Γ b) ≤ μ a * Real.exp (-Γ a) :=
    anti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have e : Real.exp (-(Γ b - Γ a)) = Real.exp (-Γ b) * Real.exp (Γ a) := by
    rw [← Real.exp_add]; congr 1; ring
  have e' : Real.exp (-Γ a) * Real.exp (Γ a) = 1 := by
    rw [← Real.exp_add]; simp
  calc μ b * Real.exp (-(Γ b - Γ a)) = μ b * Real.exp (-Γ b) * Real.exp (Γ a) := by
        rw [e]; ring
    _ ≤ μ a * Real.exp (-Γ a) * Real.exp (Γ a) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = μ a := by rw [mul_assoc, e', mul_one]

theorem lower_flow {f f' Γ c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (dΓ : ∀ t ∈ Icc a b, HasDerivAt Γ (c t) t)
    (rate : ∀ t ∈ Icc a b, -(c t * f t) ≤ f' t) :
    f a * Real.exp (-(Γ b - Γ a)) ≤ f b := by
  have hg : ∀ t ∈ Icc a b, HasDerivAt (fun u => f u * Real.exp (Γ u))
      (f' t * Real.exp (Γ t) + f t * (Real.exp (Γ t) * c t)) t := fun t ht =>
    (df t ht).mul ((dΓ t ht).exp)
  have mono : MonotoneOn (fun u => f u * Real.exp (Γ u)) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg t ht').deriv]
      have he := Real.exp_pos (Γ t)
      nlinarith [mul_nonneg he.le (sub_nonneg.2 (rate t ht'))]
  have h : f a * Real.exp (Γ a) ≤ f b * Real.exp (Γ b) :=
    mono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have e : Real.exp (-(Γ b - Γ a)) = Real.exp (Γ a) * Real.exp (-Γ b) := by
    rw [← Real.exp_add]; congr 1; ring
  have e' : Real.exp (Γ b) * Real.exp (-Γ b) = 1 := by
    rw [← Real.exp_add]; simp
  calc f a * Real.exp (-(Γ b - Γ a)) = f a * Real.exp (Γ a) * Real.exp (-Γ b) := by
        rw [e]; ring
    _ ≤ f b * Real.exp (Γ b) * Real.exp (-Γ b) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = f b := by rw [mul_assoc, e', mul_one]

theorem power_bound {μ μ' : ℝ → ℝ} {s₁ s₀ p : ℝ} (h1 : 0 < s₁) (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (rate : ∀ s ∈ Icc s₁ s₀, s * μ' s ≤ p * μ s) :
    μ s₀ * (s₁/s₀)^p ≤ μ s₁ := by
  have h := upper_flow (Γ := fun s => p * Real.log s) (c := fun s => p / s) h10 dμ
    (fun s hs => by
      have hs0 : s ≠ 0 := (h1.trans_le hs.1).ne'
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hs0).const_mul p)
    (fun s hs => by
      have hs0 : 0 < s := h1.trans_le hs.1
      have := rate s hs
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
      linarith)
  have h0 : 0 < s₀ := h1.trans_le h10
  have e : (s₁/s₀)^p = Real.exp (-(p * Real.log s₀ - p * Real.log s₁)) := by
    rw [Real.rpow_def_of_pos (div_pos h1 h0), Real.log_div h1.ne' h0.ne']
    congr 1; ring
  rw [e]
  exact h

theorem fraction_bound {μ μ' K U : ℝ → ℝ} {s₁ s₀ δ : ℝ} (hδ : 0 < δ) (h1 : 0 < s₁)
    (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Icc s₁ s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Icc s₁ s₀, s * μ' s = K s - U s)
    (keep : ∀ s ∈ Icc s₁ s₀, -U s ≤ (1-δ) * K s) :
    μ s₀ * (s₁/s₀)^((2-δ)/δ) ≤ μ s₁ :=
  power_bound h1 h10 dμ fun s hs =>
    rate_of_fraction (split s hs) (slope s hs) hδ (keep s hs)

def scalingFraction (b₀ s : ℝ) : ℝ := 4*b₀*s/(1+2*b₀*s)

theorem scaling_rate {μ K U s μ' b₀ : ℝ} (hb : 0 < b₀) (hs : 0 < s) (split : μ = K + U)
    (slope : s * μ' = K - U) (keep : -U ≤ (1 - scalingFraction b₀ s) * K) :
    μ' ≤ 1/(2*b₀*s^2) * μ := by
  have hD : 0 < 1 + 2*b₀*s := by positivity
  have hfr : 1 - scalingFraction b₀ s = (1 - 2*b₀*s)/(1+2*b₀*s) := by
    unfold scalingFraction; field_simp; ring
  rw [hfr, div_mul_eq_mul_div, le_div_iff₀ hD] at keep
  have key : 2*b₀*s*(s*μ') ≤ μ := by rw [slope, split]; nlinarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith

theorem scaling_bound {μ μ' K U : ℝ → ℝ} {s₁ s₀ b₀ : ℝ} (hb : 0 < b₀) (h1 : 0 < s₁)
    (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Icc s₁ s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Icc s₁ s₀, s * μ' s = K s - U s)
    (keep : ∀ s ∈ Icc s₁ s₀, -U s ≤ (1 - scalingFraction b₀ s) * K s) :
    μ s₀ * Real.exp (-(1/(2*b₀) * (1/s₁ - 1/s₀))) ≤ μ s₁ := by
  have h := upper_flow (Γ := fun s => -(2*b₀*s)⁻¹) (c := fun s => 1/(2*b₀*s^2)) h10 dμ
    (fun s hs => by
      have hs0 : 0 < s := h1.trans_le hs.1
      have hne : 2*b₀*s ≠ 0 := by positivity
      have hlin : HasDerivAt (fun u : ℝ => 2*b₀*u) (2*b₀) s := by
        simpa using (hasDerivAt_id' s).const_mul (2*b₀)
      have := (hlin.inv hne).neg
      refine this.congr_deriv ?_
      field_simp)
    (fun s hs => scaling_rate hb (h1.trans_le hs.1) (split s hs) (slope s hs) (keep s hs))
  have h0 : 0 < s₀ := h1.trans_le h10
  have e : -(1/(2*b₀) * (1/s₁ - 1/s₀)) = -(-(2*b₀*s₀)⁻¹ - -(2*b₀*s₁)⁻¹) := by
    field_simp; ring
  rw [e]
  exact h

theorem closing {μ μ' K U : ℝ → ℝ} {c s₀ δ : ℝ} (hc : 0 < c) (hcs : c < s₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (dμ : ∀ s ∈ Ioc c s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Ioc c s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Ioc c s₀, s * μ' s = K s - U s)
    (pos : 0 < μ s₀) (closes : Tendsto μ (𝓝[>] c) (𝓝 0)) :
    ∃ s ∈ Ioc c s₀, (1-δ) * K s < -U s := by
  by_contra hno
  push Not at hno
  have hp0 : 0 ≤ (2-δ)/δ := div_nonneg (by linarith) hδ.le
  have h0 : 0 < s₀ := hc.trans hcs
  have floor : ∀ s ∈ Ioc c s₀, μ s₀ * (c/s₀)^((2-δ)/δ) ≤ μ s := by
    intro s hs
    have h := fraction_bound hδ (hc.trans hs.1) hs.2
      (fun u hu => dμ u ⟨hs.1.trans_le hu.1, hu.2⟩)
      (fun u hu => split u ⟨hs.1.trans_le hu.1, hu.2⟩)
      (fun u hu => slope u ⟨hs.1.trans_le hu.1, hu.2⟩)
      (fun u hu => hno u ⟨hs.1.trans_le hu.1, hu.2⟩)
    have mono : (c/s₀)^((2-δ)/δ) ≤ (s/s₀)^((2-δ)/δ) :=
      Real.rpow_le_rpow (div_nonneg hc.le h0.le)
        (div_le_div_of_nonneg_right hs.1.le h0.le) hp0
    calc μ s₀ * (c/s₀)^((2-δ)/δ) ≤ μ s₀ * (s/s₀)^((2-δ)/δ) :=
          mul_le_mul_of_nonneg_left mono pos.le
      _ ≤ μ s := h
  have m : 0 < μ s₀ * (c/s₀)^((2-δ)/δ) :=
    mul_pos pos (Real.rpow_pos_of_pos (div_pos hc h0) _)
  have ev : ∀ᶠ s in 𝓝[>] c, μ s < μ s₀ * (c/s₀)^((2-δ)/δ) :=
    closes.eventually (gt_mem_nhds m)
  have mem : ∀ᶠ s in 𝓝[>] c, s ∈ Ioc c s₀ := Ioc_mem_nhdsGT hcs
  obtain ⟨s, hs, hlt⟩ := (mem.and ev).exists
  exact absurd (floor s hs) (not_le.2 hlt)

end YMMassGap.Compensation
