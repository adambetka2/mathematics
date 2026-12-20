import ym_mass_gap.windows

noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology Polynomial
open YMMassGap.Windows
namespace WindowAudit

/-- Two continuous spectral densities with identical samples through n,
the same leading singularity and opposite answers to the gap question.
Only strictly positive times are used for the singular correlations. -/
example (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → heavy n h (j*h) = light n h (j*h)) ∧
    Tendsto (fun t => t^8 * heavy n h t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => t^8 * light n h t) (𝓝[>] 0) (𝓝 1) ∧
    (∀ t : ℝ, 0 < t → heavy n h t ≤ exp (-t) / t^8) ∧
    (∀ b : ℝ, 0 < b → ∀ C : ℝ, ∀ᶠ t : ℝ in atTop, C * exp (-b*t) < light n h t) := by
  refine ⟨fun _ _ hj => radial_match hh hj,(uv n hh).1,(uv n hh).2,?_,
    fun _ hb C => light_no_gap n hh hb C⟩
  intro t ht
  simpa only [line,neg_one_mul] using (radial_bounds n hh ht).2.1

/-- The window can grow while the macroscopic limits disagree. -/
example {N : ℕ → ℕ} {a : ℕ → ℝ} (ha : ∀ᶠ l in atTop, 0 < a l ∧ a l ≤ 1/2)
    (thin : Tendsto (fun l => (N l:ℝ)^2 * a l) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun l => heavy (N l) (a l) t) atTop (𝓝 (exp (-t) / t^8)) ∧
    Tendsto (fun l => light (N l) (a l) t) atTop (𝓝 (1 / t^8)) :=
  distinct_limits ha thin ht

/-- No normalization by the total mass of either finite measure.
Moment zero includes the damping by the first time step. -/
example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D n : ℕ} {h B : ℝ} (hh : 0 < h) (hs : h ≤ 1/2) (scale : h*D = 1)
    (gain : 2 ≤ cosh (n * √h))
    (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1)
    (gap : ∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) (exp (-h)))
    (growth : ∀ j < D, ((j:ℝ)+1)^8 * h^8 * (∫ z : ℝ, z^j ∂ν) ≤ B)
    (data : ∀ j ≤ 10*n, (∫ z : ℝ, z^j ∂μ) = ∫ z : ℝ, z^j ∂ν) :
    μ.real (Set.Ici (exp (-(h/2)))) * (1 + cosh (n * √h)) ≤ 4 * 48^9 * B :=
  stress_separation hh hs scale gain supp gap growth data

/-- A concrete discrepancy after one hundred exactly equal readings. -/
example :
    (∀ j : ℕ, 1 ≤ j → j ≤ 100 →
      heavy 100 (1/10000) (j*(1/10000:ℝ)) = light 100 (1/10000) (j*(1/10000:ℝ))) ∧
    1024 * heavy 100 (1/10000) 14 ≤ light 100 (1/10000) 14 := by
  refine ⟨fun _ _ hj => radial_match (by norm_num) hj,?_⟩
  have cmp := visible 100 (by norm_num : (0:ℝ) < 1/10000) (by norm_num) (B:=1)
    (by norm_num) (by norm_num : (0:ℝ) < 14)
  have root : √(16*(1:ℝ)) = 4 := by rw [show (16:ℝ)*1 = 4^2 by norm_num,sqrt_sq (by norm_num)]
  rw [root] at cmp
  refine (mul_le_mul_of_nonneg_left cmp.2 (by norm_num : (0:ℝ) ≤ 1024)).trans (le_trans ?_ cmp.1)
  have upper : 1 + (cosh 4 - 1)/2 ≤ exp 4 := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr (by norm_num : (-4:ℝ) ≤ 4),
      one_le_exp (by norm_num : (0:ℝ) ≤ 4)]
  have low : (1024:ℝ) ≤ exp 10 := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1) 10
    rw [← exp_natCast_mul] at e
    norm_num at e
    exact e
  have p := mul_le_mul low upper (by linarith [one_le_cosh 4]) (exp_pos _).le
  rw [← exp_add] at p
  have q := mul_le_mul_of_nonneg_right p (exp_pos (-14)).le
  rw [← exp_add,show (10:ℝ)+4+(-14) = 0 by norm_num,exp_zero] at q
  rw [le_div_iff₀ (by linarith [one_le_cosh 4])]
  simp only [line,neg_one_mul,neg_zero,zero_mul,exp_zero]
  linarith only [q]

end WindowAudit
