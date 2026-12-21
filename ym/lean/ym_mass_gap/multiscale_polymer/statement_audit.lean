import ym_mass_gap.multiscale_polymer

noncomputable section
set_option autoImplicit false
open scoped Classical
open MeasureTheory Set Real Topology Filter Metric Finset BigOperators
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.ClayTrack YMMassGap.MultiscalePolymer

section KoteckyPreissAndSchwarz

example {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]
    {supp : Γ → Finset V} {U Λ : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) (hΛ : Λ ⊆ U) :
    Complex.exp (kpLog supp w Λ) = polymerZ (overlap supp) w Λ ∧
    ‖kpLog supp w Λ‖ ≤ ∑ x : V, c x :=
  ⟨exp_kpLog hKP hΛ, norm_kpLog_le hKP hΛ⟩

example {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : Γ₂ → ℂ}
    {c μ : ℝ} (hM₁ : KPMargin supp₁ U₁ w₁ c μ) (hM₂ : KPMargin supp₂ U₂ w₂ c μ)
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂) (α β : ℂ) {L : ℕ}
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      α * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L),
            kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A =
      β * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L),
            kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A) :
    ‖α * kpLog supp₁ w₁ Λ₁ - β * kpLog supp₂ w₂ Λ₂‖ ≤
      (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c *
        Real.exp (-(μ * (L : ℝ))) :=
  kp_defect_exp_decay hM₁ hM₂ hΛ₁ hΛ₂ α β hmatch

end KoteckyPreissAndSchwarz

section ExactBlockingAndScaleStep

example {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (proj : Vf → Vc) (hM : KPMargin supp U w c μ) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hthresh : c + Real.log 16 ≤ μ) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ :=
  one_scale_4d_self_reproducing proj hM hΛ hfiber hscale hthresh

example {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (proj : Vf → Vc) (hM : KPMargin supp U w c μ) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hclosed : ∀ γ ∈ interBlock supp proj Λ, 6 ≤ (supp γ).card)
    (hthresh : c + Real.log 16 / 3 ≤ μ) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ :=
  one_scale_4d_closed_surface_kp proj hM hΛ hfiber hscale hclosed hthresh

example {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w_loc w_full : Γ → ℂ} {c μ₀ ε_nl : ℝ}
    (proj : Vf → Vc) (hε : 0 ≤ ε_nl) (hM : KPMargin supp U w_loc c μ₀) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hclosed_U : ∀ γ ∈ U, 6 ≤ (supp γ).card)
    (hpert : ∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_loc γ‖)
    (hthresh : c + Real.log 16 / 3 + Real.log (1 + ε_nl) / 6 ≤ μ₀) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ)
      (renormActivity supp proj Λ w_full) c (μ₀ - Real.log (1 + ε_nl) / 6) :=
  one_scale_4d_multiplaquette_middle_window_kp proj hε hM hΛ hfiber hscale hclosed_U hpert hthresh

example (g : Gauge) {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    {β : ℕ → ℝ} (hβ0 : 0 ≤ β 0) (hflow : ∀ k, β (k + 1) ≤ β k - η * (g.ca / 4)) :
    ∃ K : ℕ,
      β K ≤ strongCouplingRadius M ∧
      ((2 : ℝ) ^ K) ≤ 2 * Real.exp ((4 * Real.log 2 / (η * g.ca)) * β 0) :=
  curvature_asymptotic_scaling_length g hM hη hβ0 hflow

end ExactBlockingAndScaleStep

section ClayEndpoint

example (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), MultiscalePolymerCompletion Q) :
    Final.Problem tables :=
  clay_problem_of_multiscale_polymer tables present build

end ClayEndpoint
