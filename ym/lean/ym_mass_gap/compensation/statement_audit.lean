import ym_mass_gap.compensation

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped BigOperators RealInnerProductSpace
open YMMassGap YMMassGap.Compensation YMMassGap.ContinuumTarget
open YMMassGap.NonabelianRigidity YMMassGap.ClayTrack YMMassGap.RotationShear

/-! The definitions are unfolded so that no statement hides an assumption. -/

/-! ## Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- A branch is a unit eigenvector of every member of the family. Nothing else.
example (A : ℝ → H →L[ℝ] H) (S : Branch A) :
    (∀ t, ‖S.vec t‖ = 1) ∧ ∀ t, A t (S.vec t) = S.level t • S.vec t := ⟨S.unit, S.eigen⟩

-- The level moves by the mean of the derivative of the operator.
example (A : ℝ → H →L[ℝ] H) (S : Branch A) {t : ℝ} {A' : H →L[ℝ] H} {v' : H}
    (sym : ∀ x y, ⟪A t x, y⟫ = ⟪x, A t y⟫) (hA : HasDerivAt A A' t)
    (hv : HasDerivAt S.vec v' t) :
    HasDerivAt S.level ⟪S.vec t, A' (S.vec t)⟫ t := S.hellmann_feynman sym hA hv

-- The gap is the electric part plus the magnetic part.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) (lam : ℝ) :
    S₁.level lam - S₀.level lam =
      (⟪S₁.vec lam, E (S₁.vec lam)⟫ - ⟪S₀.vec lam, E (S₀.vec lam)⟫) +
        lam * (⟪S₁.vec lam, B (S₁.vec lam)⟫ - ⟪S₀.vec lam, B (S₀.vec lam)⟫) :=
  split S₀ S₁ lam

-- The gap moves by the difference of the magnetic means.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) {lam : ℝ}
    {v₀ v₁ : H} (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ lam) (h₁ : HasDerivAt S₁.vec v₁ lam) :
    HasDerivAt (fun l => S₁.level l - S₀.level l)
      (⟪S₁.vec lam, B (S₁.vec lam)⟫ - ⟪S₀.vec lam, B (S₀.vec lam)⟫) lam :=
  gap_deriv S₀ S₁ symE symB h₀ h₁

-- Units of the Hamiltonian (s/2) E + (1/s) B. The slope of the mass in the
-- squared coupling is the electric part minus the magnetic part, divided by s.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) {s : ℝ}
    {v₀ v₁ : H} (hs : s ≠ 0)
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ (2/s^2)) (h₁ : HasDerivAt S₁.vec v₁ (2/s^2)) :
    HasDerivAt (fun u : ℝ => u/2 * (S₁.level (2/u^2) - S₀.level (2/u^2)))
      ((s/2 * (⟪S₁.vec (2/s^2), E (S₁.vec (2/s^2))⟫ - ⟪S₀.vec (2/s^2), E (S₀.vec (2/s^2))⟫) -
        s/2 * (2/s^2 * (⟪S₁.vec (2/s^2), B (S₁.vec (2/s^2))⟫ -
          ⟪S₀.vec (2/s^2), B (S₀.vec (2/s^2))⟫))) / s) s :=
  mass_deriv S₀ S₁ hs symE symB h₀ h₁

-- The mass is the sum of the same two parts.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) (s : ℝ) :
    s/2 * (S₁.level (2/s^2) - S₀.level (2/s^2)) =
      s/2 * (⟪S₁.vec (2/s^2), E (S₁.vec (2/s^2))⟫ - ⟪S₀.vec (2/s^2), E (S₀.vec (2/s^2))⟫) +
        s/2 * (2/s^2 * (⟪S₁.vec (2/s^2), B (S₁.vec (2/s^2))⟫ -
          ⟪S₀.vec (2/s^2), B (S₀.vec (2/s^2))⟫)) :=
  mass_split S₀ S₁ s

-- A crossing of two levels. The hypotheses of the theorems above can be met,
-- and the cancellation is complete at lam = 1.
example {e₀ e₁ : H} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    ∃ S₀ S₁ : Branch fun lam : ℝ =>
        (innerSL ℝ e₁).smulRight e₁ + lam • (innerSL ℝ e₀).smulRight e₀,
      (∀ lam, S₁.level lam - S₀.level lam = 1 - lam) ∧
      (∀ lam, HasDerivAt (fun l => S₁.level l - S₀.level l) (-1) lam) ∧
      (∀ lam, ⟪S₁.vec lam, ((innerSL ℝ e₁).smulRight e₁) (S₁.vec lam)⟫ -
        ⟪S₀.vec lam, ((innerSL ℝ e₁).smulRight e₁) (S₀.vec lam)⟫ = 1) ∧
      (∀ lam, lam * (⟪S₁.vec lam, ((innerSL ℝ e₀).smulRight e₀) (S₁.vec lam)⟫ -
        ⟪S₀.vec lam, ((innerSL ℝ e₀).smulRight e₀) (S₀.vec lam)⟫) = -lam) :=
  ⟨lower h₀ orth, upper h₁ orth, crossing_gap h₀ h₁ orth, crossing_slope h₀ h₁ orth,
    crossing_electric h₀ h₁ orth, crossing_magnetic h₀ h₁ orth⟩

end Operators

/-! ## Laws for the mass -/

-- From the fraction to the slope.
example {μ K U s μ' δ : ℝ} (split : μ = K + U) (slope : s * μ' = K - U) (hδ : 0 < δ)
    (keep : -U ≤ (1-δ) * K) : s * μ' ≤ (2-δ)/δ * μ :=
  rate_of_fraction split slope hδ keep

-- A fixed surviving fraction gives a power law.
example {μ μ' K U : ℝ → ℝ} {s₁ s₀ δ : ℝ} (hδ : 0 < δ) (h1 : 0 < s₁) (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Icc s₁ s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Icc s₁ s₀, s * μ' s = K s - U s)
    (keep : ∀ s ∈ Icc s₁ s₀, -U s ≤ (1-δ) * K s) :
    μ s₀ * (s₁/s₀)^((2-δ)/δ) ≤ μ s₁ := fraction_bound hδ h1 h10 dμ split slope keep

-- The scaling fraction gives the scaling law.
example {μ μ' K U : ℝ → ℝ} {s₁ s₀ b₀ : ℝ} (hb : 0 < b₀) (h1 : 0 < s₁) (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Icc s₁ s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Icc s₁ s₀, s * μ' s = K s - U s)
    (keep : ∀ s ∈ Icc s₁ s₀, -U s ≤ (1 - 4*b₀*s/(1+2*b₀*s)) * K s) :
    μ s₀ * Real.exp (-(1/(2*b₀) * (1/s₁ - 1/s₀))) ≤ μ s₁ :=
  scaling_bound hb h1 h10 dμ split slope keep

-- The scaling law has exactly that fraction and meets the bound with equality.
example {μ K U b₀ s : ℝ} (hb : 0 < b₀) (hs : 0 < s) (split : μ = K + U)
    (slope : s * (μ / (2*b₀*s^2)) = K - U) :
    μ = 4*b₀*s/(1+2*b₀*s) * K ∧ -U = (1 - 4*b₀*s/(1+2*b₀*s)) * K :=
  scaling_parts hb hs split slope

example (A : ℝ) {b₀ s : ℝ} (hb : b₀ ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun s => A * Real.exp (-(2*b₀*s)⁻¹))
      (A * Real.exp (-(2*b₀*s)⁻¹) / (2*b₀*s^2)) s := scalingLaw_deriv A hb hs

example (A : ℝ) {b₀ s₁ s₀ : ℝ} (hb : b₀ ≠ 0) (h1 : s₁ ≠ 0) (h0 : s₀ ≠ 0) :
    A * Real.exp (-(2*b₀*s₀)⁻¹) * Real.exp (-(1/(2*b₀) * (1/s₁ - 1/s₀))) =
      A * Real.exp (-(2*b₀*s₁)⁻¹) := scalingLaw_exact A hb h1 h0

-- A gap that closes at a positive coupling defeats every fixed fraction.
example {μ μ' K U : ℝ → ℝ} {c s₀ δ : ℝ} (hc : 0 < c) (hcs : c < s₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (dμ : ∀ s ∈ Ioc c s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Ioc c s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Ioc c s₀, s * μ' s = K s - U s)
    (pos : 0 < μ s₀) (closes : Tendsto μ (𝓝[>] c) (𝓝 0)) :
    ∃ s ∈ Ioc c s₀, (1-δ) * K s < -U s := closing hc hcs hδ hδ1 dμ split slope pos closes

-- The consequence of a bound on the stretching: f' ≥ -c f with c = Γ'.
example {f f' Γ c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (dΓ : ∀ t ∈ Icc a b, HasDerivAt Γ (c t) t)
    (rate : ∀ t ∈ Icc a b, -(c t * f t) ≤ f' t) :
    f a * Real.exp (-(Γ b - Γ a)) ≤ f b := lower_flow hab df dΓ rate

-- Power laws, and the Ising law with its exact gap as a hypothesis.
example {μ K U s q : ℝ} (hs : s ≠ 0) (split : μ = K + U)
    (slope : s * (q * μ / s) = K - U) : K = (1+q)/2 * μ ∧ U = (1-q)/2 * μ :=
  power_parts hs split slope

example {f f' K U lam : ℝ} (hf : f = 2*(1-lam)) (hf' : f' = -2) (split : f = K + U)
    (slope : U = lam * f') : K = 2 ∧ U = -2*lam ∧ f = (1-lam) * K :=
  ising_parts hf hf' split slope

/-! ## Geometric Strain Identity (`strain.lean`) -/

-- Antisymmetric bi-invariant structure constants cancel all Lie-bracket commutators.
example {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℝ)
    (hanti : ∀ i j k, c j i k = -c j k i) (v a : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, v j * c j i k * a i * a k = 0 :=
  antisym_commutator_cancel c hanti v a

-- Non-differentiable level-crossing envelope bounds.
example {f N M₂ m : ℝ → ℝ} {lam₀ S : ℝ}
    (hN0 : N lam₀ = f lam₀) (hM0 : M₂ lam₀ = 1) (hm0 : m lam₀ = 0)
    (hray : ∀ u, 0 < M₂ u - (m u) ^ 2 → f u ≤ N u / (M₂ u - (m u) ^ 2))
    {N' M₂' m' : ℝ}
    (hdN : HasDerivAt N N' lam₀) (hdM : HasDerivAt M₂ M₂' lam₀) (hdm : HasDerivAt m m' lam₀)
    (hstrain : N' - f lam₀ * M₂' = -2 * S) :
    HasDerivAt (fun u => N u / (M₂ u - (m u) ^ 2)) (-2 * S) lam₀ ∧
    (∀ f'_R : ℝ, HasDerivWithinAt f f'_R (Ici lam₀) lam₀ → f'_R ≤ -2 * S) ∧
    (∀ f'_L : ℝ, HasDerivWithinAt f f'_L (Iic lam₀) lam₀ → -2 * S ≤ f'_L) :=
  LieFrame.envelope_strain_bounds hN0 hM0 hm0 hray hdN hdM hdm hstrain

-- Unconditional FTC circle strain identity on S¹ = [0, 2π].
example {ρ ρ' ρdot v v' h h' h'' : ℝ → ℝ} {f : ℝ}
    (hρ : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt ρ (ρ' x) x)
    (hv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt v (v' x) x)
    (hh : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h (h' x) x)
    (hh' : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h' (h'' x) x)
    (hρ'_c : ContinuousOn ρ' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hv'_c : ContinuousOn v' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hh''_c : ContinuousOn h'' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hper_ρ : ρ (2 * Real.pi) = ρ 0) (hper_v : v (2 * Real.pi) = v 0)
    (hper_h : h (2 * Real.pi) = h 0) (hper_h' : h' (2 * Real.pi) = h' 0)
    (hflow : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), ρdot x + (ρ' x * v x + ρ x * v' x) = 0)
    (heig : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), -(ρ' x * h' x + ρ x * h'' x) = f * ρ x * h x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (h' x ^ 2 - f * h x ^ 2) * ρdot x =
      -2 * ∫ x in (0 : ℝ)..(2 * Real.pi), v' x * h' x ^ 2 * ρ x :=
  circle_strain_identity hρ hv hh hh' hρ'_c hv'_c hh''_c hper_ρ hper_v hper_h hper_h' hflow heig

/-! ## Non-Abelian Covariant Dilation & Genuine SU(2) Calculus (`dilation.lean`) -/

-- Connection-independent D-dimensional covariant dilation horizontal strain (1 - D / 2) ‖a‖².
example {D : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X D_op : Fin D → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin D) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin D) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin D) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    (a : Fin D → V) (hhoriz : ∑ μ : Fin D, D_op μ (a μ) = 0) :
    ∑ μ : Fin D, ⟪a μ, ∑ ν : Fin D, X ν (D_op ν (a μ) - D_op μ (a ν))⟫ =
      (1 - (D : ℝ) / 2) * ∑ μ : Fin D, ‖a μ‖ ^ 2 :=
  covariant_dilation_horizontal_strain X D_op hD_anti hX_symm hcomm hhoriz

-- Genuine 4D SU(2) plaquette Laplacian eigenvalue -Δ_{4-link} P = 12 P (Wilson flow = leading Lüscher).
example (u₁ u₂ u₃ u₄ : SU2) :
    -(su2Laplacian (fun x => SU2.normTrace (x * u₂ * u₃⁻¹ * u₄⁻¹)) u₁ +
      su2Laplacian (fun x => SU2.normTrace (u₁ * x * u₃⁻¹ * u₄⁻¹)) u₂ +
      su2Laplacian (fun x => SU2.normTrace (u₁ * u₂ * x⁻¹ * u₄⁻¹)) u₃ +
      su2Laplacian (fun x => SU2.normTrace (u₁ * u₂ * u₃⁻¹ * x⁻¹)) u₄) =
      12 * SU2.normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) :=
  su2_4d_plaquette_laplacian_exact u₁ u₂ u₃ u₄

-- Genuine SU(2) Haar integration by parts.
example (a : Fin 3) (f : SU2 → ℝ) (df : ℝ → SU2 → ℝ) {M : ℝ}
    (hf_cont : Continuous f)
    (hdf_meas : ∀ t : ℝ, AEStronglyMeasurable (df t) su2Haar)
    (hderiv : ∀ (t : ℝ) (u : SU2),
      HasDerivAt (fun s => f (MasterAssembly.SU2SchwingerDyson.rotPath a s * u)) (df t u) t)
    (hbound : ∀ (t : ℝ) (u : SU2), ‖df t u‖ ≤ M) :
    ∫ u : SU2, su2LeftDeriv a f u ∂su2Haar = 0 :=
  su2_haar_ibp a f df hf_cont hdf_meas hderiv hbound

/-! ## Weak-Coupling Wilson Flow Gap & Continuum Bridge (`wilson_flow_gap.lean`) -/

-- Exact equivalence between one-sided stretching rate and Hamiltonian surviving fraction.
example {lam s δ f K_W U_W K U S : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hδ : 0 < δ)
    (hsplit : f = K_W + U_W) (hU_W : U_W = -2 * lam * S)
    (hK : K = (s / 2) * K_W) (hU : U = (s / 2) * U_W) :
    S ≤ ((1 - δ) / (2 * lam * δ)) * f ↔ -U ≤ (1 - δ) * K :=
  strain_iff_surviving_fraction hlam hs hδ hsplit hU_W hK hU

-- 4D SU(2) asymptotic-scaling mass survival from strong-coupling anchor 3(1 - 3√3 β₀) and strain bound.
example {f S : ℝ → ℝ} {q β₀ β₁ a₀ : ℝ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (h01 : β₀ ≤ β₁) (ha₀ : 0 < a₀)
    (hanchor : 3 * (1 - 3 * Real.sqrt 3 * β₀) ≤ f β₀)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * S β) β)
    (hstretch : ∀ β ∈ Icc β₀ β₁, S β ≤ (3 * Real.pi ^ 2 / 11 + q / (2 * β)) * f β) :
    3 * (1 - 3 * Real.sqrt 3 * β₀) * (β₀ / β₁) ^ q *
        Real.exp (-(6 * Real.pi ^ 2 / 11) * (β₁ - β₀)) ≤ f β₁ ∧
    (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) *
        (a₀ * (β₀ / β₁) ^ (q / 2) * Real.exp (-(3 * Real.pi ^ 2 / 11) * (β₁ - β₀))) ≤
      Real.sqrt (f β₁) :=
  su2_asymptotic_scaling_of_strain_bound hβ₀_pos hβ₀_lt h01 ha₀ hanchor df hstretch

-- Universal compact simple gauge group 4D strain-to-continuum-gap & rotation-shear Axis.SmallMean bridge.
example (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_strain : ℝ → ℝ} {κ q β₀ f₀ a₀ : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β₀ ≤ β k)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ k, ∀ u ∈ Icc β₀ (β k), HasDerivAt f (-2 * S_strain u) u)
    (hstretch : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_strain u ≤ (1 / (2 * κ * (11 * g.ca / (48 * Real.pi ^ 2))) + q / (2 * u)) * f u)
    (hTune : ∀ k, a k ≤ a₀ * (β₀ / β k) ^ (q / 2) *
      Real.exp (-(β k - β₀) / (2 * κ * (11 * g.ca / (48 * Real.pi ^ 2)))))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    0 < Real.sqrt f₀ / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt f₀ / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) :=
  strain_flow_to_continuum_gap_and_shear g hScale hTransfer hκ hβ₀ hf₀ ha₀ hβ_ge hanchor df
    hstretch hTune hMass

/-! ## Solvable Controls & Critical-Point Obstructions (`models.lean`) -/

-- Closing gap at a critical point forces unbounded stretching for EVERY flow field.
example {f Γ c S : ℝ → ℝ} {lam₀ lam_c : ℝ}
    (hlt : lam₀ < lam_c) (hpos : 0 < f lam₀)
    (hclose : Tendsto f (𝓝[<] lam_c) (𝓝 0))
    (df : ∀ t ∈ Ico lam₀ lam_c, HasDerivAt f (-2 * S t) t)
    (dΓ : ∀ t ∈ Ico lam₀ lam_c, HasDerivAt Γ (c t) t)
    (hstretch : ∀ t ∈ Ico lam₀ lam_c, S t ≤ c t * f t) :
    Tendsto Γ (𝓝[<] lam_c) atTop ∧ ¬ ∃ C : ℝ, ∀ t ∈ Ico lam₀ lam_c, c t ≤ C :=
  ⟨strain_integral_diverges_at_critical_point hlt hpos hclose df dΓ hstretch,
   no_bounded_strain_at_critical_point hlt hpos hclose df dΓ hstretch⟩

-- Free Gaussian flow exact linearity f(β₁) = (β₁ / β₀) f(β₀).
example {f : ℝ → ℝ} {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (h01 : β₀ ≤ β₁)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * (-(1 / (2 * β)) * f β)) β) :
    f β₁ = (β₁ / β₀) * f β₀ :=
  gaussian_flow_strain_exact hβ₀ h01 df

-- Large-N O(N) rotor chain volume-uniform stretching bound and UV compression.
example {m r k : ℝ} (hm : m ≠ 0) (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * ((m ^ 2 / (m ^ 2 + 4 * Real.sin (k / 2) ^ 2)) * r - 1) ≤ (r - 1) / 2 :=
  on_rotor_sup_strain_uniform hm hr k

-- Exact SU(2) one-plaquette character-basis magnetic SOS and strict positivity.
example (N : ℕ) (x : Fin (N + 1) → ℝ) :
    4 * (∑ i : Fin (N + 1), x i ^ 2) - 4 * (∑ i : Fin N, x i.castSucc * x i.succ) =
      2 * x 0 ^ 2 + 2 * x (Fin.last N) ^ 2 +
        2 * ∑ i : Fin N, (x i.succ - x i.castSucc) ^ 2 :=
  su2_one_plaquette_B_sos N x

-- Exact non-commuting 2-level SU(2) one-plaquette Hilbert-space witness: magnetic > 0 for all lam ≠ 0.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e₀ e₁ : H}
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    su2PlaqE e₁ (su2PlaqB e₀ e₁ e₀) ≠ su2PlaqB e₀ e₁ (su2PlaqE e₁ e₀) ∧
    (∀ lam : ℝ,
      gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        Real.sqrt (9 + 16 * lam ^ 2) ∧
      HasDerivAt (gap (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth))
        (16 * lam / Real.sqrt (9 + 16 * lam ^ 2)) lam ∧
      electric (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        9 / Real.sqrt (9 + 16 * lam ^ 2) ∧
      magnetic (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam =
        16 * lam ^ 2 / Real.sqrt (9 + 16 * lam ^ 2) ∧
      (lam ≠ 0 → 0 < magnetic (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) lam)) ∧
    (∀ s : ℝ, 0 < s →
      2 * Real.sqrt 3 ≤ mass (su2PlaqLower h₀ h₁ orth) (su2PlaqUpper h₀ h₁ orth) s) :=
  su2_one_plaquette_2level_exact h₀ h₁ orth

/-! ## Generalized Diffeomorphism Strain & Stochastic Langevin-Semigroup Flow (`nonlocal_semigroup_flow.lean`) -/

-- Generalized connection-independent covariant diffeomorphism horizontal strain.
example {D : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Ξ D_op : Fin D → V →ₗ[ℝ] V) (J : Fin D → Fin D → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin D) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hΞ_symm : ∀ (ν : Fin D) (u w : V), ⟪Ξ ν u, w⟫ = ⟪u, Ξ ν w⟫)
    (hJ_symm : ∀ (μ ν : Fin D) (u w : V), ⟪J μ ν u, w⟫ = ⟪u, J μ ν w⟫)
    (hcomm : ∀ (μ ν : Fin D) (u : V), D_op μ (Ξ ν u) - Ξ ν (D_op μ u) = J μ ν u)
    {a : Fin D → V} (hhoriz : ∑ μ : Fin D, D_op μ (a μ) = 0) :
    ∑ μ : Fin D, ⟪a μ, ∑ ν : Fin D, Ξ ν (D_op ν (a μ) - D_op μ (a ν))⟫ =
      (∑ μ : Fin D, ∑ ν : Fin D, (1 / 2 : ℝ) * (⟪a μ, J μ ν (a ν)⟫ + ⟪a μ, J ν μ (a ν)⟫)) -
      (1 / 2 : ℝ) * (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, J ν ν (a μ)⟫) :=
  covariant_diffeo_horizontal_strain Ξ D_op J hD_anti hΞ_symm hJ_symm hcomm hhoriz

-- Periodic-torus discrete divergence obstruction (zero mean dilation).
example {D L : ℕ} [NeZero L] (ξ : Fin D → (Fin D → ZMod L) → ℝ) :
    (∑ x : Fin D → ZMod L, ∑ μ : Fin D,
      (ξ μ (Function.update x μ (x μ + 1)) - ξ μ x)) = 0 ∧
    ∀ c : ℝ,
      (∀ x : Fin D → ZMod L,
        (∑ μ : Fin D, (ξ μ (Function.update x μ (x μ + 1)) - ξ μ x)) = c) →
      c = 0 :=
  periodic_torus_diffeo_zero_mean_dilation ξ

-- Exact fourth-moment Dirichlet identities for any eigenmode C.H h = f • h.
example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : YMMassGap.Vacuum.Magnetic.Core (YMMassGap.QuantumRigidity.LieAxis Link d) A)
    {h : A} {f : ℝ} (heig : C.H h = f • h) :
    C.avg ((h * h) * YMMassGap.Vacuum.Magnetic.grad C.X h h) = (f / 3) * C.avg (h * h * h * h) ∧
    C.avg (YMMassGap.Vacuum.Magnetic.grad C.X (h * h) (h * h)) =
      (4 * f / 3) * C.avg (h * h * h * h) :=
  core_eigenmode_fourth_moment_dirichlet C heig

-- Sharp half-compressed logarithmic mixing-time IR closure.
example {f M₄ V_P ε : ℝ} (hf : 0 < f) (hM₄ : 0 < M₄) (hVP : 0 < V_P) (hε : 0 < ε) :
    let T_star := (1 / f) * max (1 / 2) (Real.log (Real.sqrt (M₄ * V_P) / (2 * Real.sqrt 3 * ε)))
    1 / (2 * f) ≤ T_star ∧
    (1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-f * T_star) ≤ ε ∧
    ∀ {S_HF S_Lang : ℝ},
      S_HF ≤ S_Lang + ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ * V_P) * Real.exp (-f * T_star)) * f →
      S_HF ≤ S_Lang + ε * f :=
  logarithmic_mixing_time_ir_closure_sharp hf hM₄ hVP hε

-- End-to-end 4D SU(2) Langevin-semigroup bridge to HasContinuousGap & Axis.SmallMean.
example {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_HF S_Lang M₄ V_P ε : ℝ → ℝ} {q β₀ a₀ : ℝ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β₀ ≤ β k)
    (hanchor : 3 * (1 - 3 * Real.sqrt 3 * β₀) ≤ f β₀)
    (df : ∀ k, ∀ u ∈ Icc β₀ (β k), HasDerivAt f (-2 * S_HF u) u)
    (hf_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < f u)
    (hM₄_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < M₄ u)
    (hVP_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < V_P u)
    (hε_pos : ∀ k, ∀ u ∈ Icc β₀ (β k), 0 < ε u)
    (hsplit : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_HF u ≤ S_Lang u +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ u * V_P u) *
          Real.exp (-f u * langevinMixingTime (f u) (M₄ u) (V_P u) (ε u))) * f u)
    (hlang_bd : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_Lang u + ε u * f u ≤ (3 * Real.pi ^ 2 / 11 + q / (2 * u)) * f u)
    (hTune : ∀ k, a k ≤ a₀ * (β₀ / β k) ^ (q / 2) *
      Real.exp (-(3 * Real.pi ^ 2 / 11) * (β k - β₀)))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    0 < Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S)
      (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) :=
  su2_langevin_semigroup_to_continuum_gap_and_shear hScale hTransfer hβ₀_pos hβ₀_lt ha₀ hβ_ge
    hanchor df hf_pos hM₄_pos hVP_pos hε_pos hsplit hlang_bd hTune hMass

-- All-beta-to-infinity O(1/beta^2) UV-defect absorption across all compact simple gauge groups.
example (g : Gauge)
    {f S_HF S_Lang M₄ V_P ε : ℝ → ℝ} {κ q β₀ f₀ a₀ C_UV : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀) (hC : 0 ≤ C_UV)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ β ∈ Ici β₀, HasDerivAt f (-2 * S_HF β) β)
    (hf_pos : ∀ β ∈ Ici β₀, 0 < f β)
    (hM₄_pos : ∀ β ∈ Ici β₀, 0 < M₄ β)
    (hVP_pos : ∀ β ∈ Ici β₀, 0 < V_P β)
    (hε_pos : ∀ β ∈ Ici β₀, 0 < ε β)
    (hsplit : ∀ β ∈ Ici β₀,
      S_HF β ≤ S_Lang β +
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (M₄ β * V_P β) *
          Real.exp (-f β * langevinMixingTime (f β) (M₄ β) (V_P β) (ε β))) * f β)
    (hlang_bd : ∀ β ∈ Ici β₀,
      S_Lang β + ε β * f β ≤
        (1 / (2 * κ * (11 * g.ca / (48 * Real.pi ^ 2))) + q / (2 * β) + C_UV / β ^ 2) * f β) :
    ∀ β ∈ Ici β₀,
      f₀ * Real.exp (-2 * (C_UV / β₀)) * (β₀ / β) ^ q *
          Real.exp (-(β - β₀) / (κ * (11 * g.ca / (48 * Real.pi ^ 2)))) ≤ f β ∧
      (Real.sqrt f₀ * Real.exp (-(C_UV / β₀)) / a₀) *
          (a₀ * (β₀ / β) ^ (q / 2) *
            Real.exp (-(β - β₀) / (2 * κ * (11 * g.ca / (48 * Real.pi ^ 2))))) ≤
        Real.sqrt (f β) :=
  all_beta_infinity_of_inv_sq_uv_defect g hκ hβ₀ hf₀ ha₀ hC hanchor df hf_pos hM₄_pos hVP_pos
    hε_pos hsplit hlang_bd

-- Non-Abelian Ricci-assisted strain margin (cA > 0 for SU(N) vs 0 for U(1)).
example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    {L : Gromov.Physics.YangMills.MetricLieAlg d} {cA : ℝ}
    {C : YMMassGap.Vacuum.Magnetic.Core (YMMassGap.QuantumRigidity.LieAxis Link d) A}
    (hF : YMMassGap.QuantumRigidity.LieFrame L C)
    (hcas : YMMassGap.HasAdjointCasimir L cA)
    {h P_c P_rem u_T : A} {f η C_crit : ℝ}
    (hcA : 0 ≤ cA) (heig : C.H h = f • h) (hcont : C.H u_T = P_c - P_rem)
    (hcorr : C.avg ((h * h - 1) * (P_c - P_rem)) ≤ -(η * f))
    (hBM : (1 / 2 : ℝ) * (∑ i : YMMassGap.QuantumRigidity.LieAxis Link d,
        ∑ j : YMMassGap.QuantumRigidity.LieAxis Link d,
        C.avg (h * (C.X i (C.X j h) + C.X j (C.X i h)) *
          (C.X i (C.X j u_T) + C.X j (C.X i u_T)))) -
      2 * (∑ i : YMMassGap.QuantumRigidity.LieAxis Link d,
        ∑ j : YMMassGap.QuantumRigidity.LieAxis Link d,
        C.avg (h * (C.X i (C.X j C.ℓ) + C.X j (C.X i C.ℓ)) * (C.X i h * C.X j u_T))) ≤
      (C_crit + (cA / 4) * η) * f) :
    YMMassGap.QuantumRigidity.CouplingFlowStrain.strainForm C (fun i => C.X i u_T) h ≤
      C_crit * f :=
  nonabelian_ricci_assisted_strain_margin hF hcas hcA heig hcont hcorr hBM

/-! ## Pythagorean Fiber-Poisson Two-Scale RG Lift (`two_scale_rg_lift.lean`) -/

-- Pythagorean fiber-Poisson transport lift annihilates covariance error and sqrt loss.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v_horiz v_vert g : E) (Cov_psi : ℝ)
    (horth : ⟪v_horiz, v_vert⟫ = 0) (hcancel : Cov_psi = -⟪v_vert, g⟫) :
    (⟪v_horiz, g⟫ + Cov_psi) ^ 2 ≤ (‖v_horiz‖ ^ 2 + ‖v_vert‖ ^ 2) * ‖g‖ ^ 2 :=
  pythagorean_fiber_poisson_transport_lift.1 v_horiz v_vert g Cov_psi horth hcancel

-- Infinite 4D step-scaling RG ladder to beta_k -> infinity wired into HasContinuousGap & Axis.SmallMean.
example {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m f κ : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {C β₀ Δβ κ₀ a₀ : ℝ}
    (hC : 0 ≤ C) (hβ₀ : 0 < β₀) (hΔβ : 0 < Δβ) (hκ₀ : 0 < κ₀) (ha₀ : 0 < a₀)
    (hf_pos : ∀ k : ℕ, 0 < f k)
    (hκ_ge : ∀ k : ℕ, κ₀ ≤ κ k)
    (hrec : ∀ k : ℕ,
      1 / f (k + 1) ≤ (4 * (1 + C / (β₀ + (k : ℝ) * Δβ) ^ 2)) / f k + 1 / κ k)
    (hTune : ∀ k : ℕ, a k ≤ a₀ / (2 : ℝ) ^ k)
    (hMass : ∀ k : ℕ, Real.sqrt (f k) ≤ m k) :
    let B₁ := C * (1 / β₀ ^ 2 + 1 / (β₀ * Δβ))
    let Δ := Real.exp (-B₁ / 2) / (a₀ * Real.sqrt (1 / f 0 + 1 / (3 * κ₀)))
    0 < Δ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) :=
  two_scale_rg_ladder_to_continuum_gap_and_shear hScale hTransfer hC hβ₀ hΔβ hκ₀ ha₀ hf_pos hκ_ge
    hrec hTune hMass
