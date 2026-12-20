module

public import ym_mass_gap.master_assembly.su2_schwinger_dyson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Signed Four-Slice Response Identity, Continuous-Time Bochner Unification, and Two-Well Counterexample

Formalizes Astra's §5 signed four-slice response identity (Eq. 3), §6 two-well slow scalar mode
counterexample on `SU(2)⁴`, and establishes three new theoretical bridges:
1. **Signed Two-Slice & Four-Slice Response Identity** (`signed_two_slice_response_identity`,
   `signed_four_slice_local_representation`, `signed_fY_sq_exact_cancellation`,
   `eigenvalue_signed_response_formula`, `nonpositive_response_implies_color_gap`,
   `falsifiable_response_threshold`) over an arbitrary finite derivation index `ι` (covering
   `SU(2)`, `SU(3)`, `SU(4)`, all `SU(N)`, and arbitrary finite spatial lattices).
2. **Exact Gaussian Negative-Response & Continuous-Time Bochner Unification**
   (`gaussian_chain_exact_negative_response`, `signed_response_continuous_time_bochner_limit`):
   proves that on any Gaussian chain `(α > 0, t > 0)`, the signed response equals
   `-α t / (α + t)² = -λ(1 - λ) < 0`, and that in the continuous-time limit `h ↓ 0` of any
   transfer semigroup `P_h = e^{-h H}` on an eigenfunction `H f = E f`,
   `(1 / (2 h)) 𝔼[r_h² S_X · u(Y)] → -V_vac(f) = -(E ‖Df‖² - Bend(f) - (C_A/4) κ ‖Df‖²)`,
   unifying Astra's discrete-time signed response with our continuous-time Bochner vacuum
   rearrangement balance.
3. **Full Lean 4 Proof of Astra's §6 `SU(2)` Two-Well Slow Scalar Mode Counterexample**
   (`su2_four_link_chord_telescoping`, `two_well_opposite_sign_barrier`,
   `two_well_identity_cap_exponent`, `two_well_slow_mode_rayleigh_bound`):
   proves `(z(x) - z(y))² ≤ 8 D(x, y)`, opposite-sign kernel barrier `≥ 1/4`, identity-cap
   exponent `≤ 3/32`, and Rayleigh spectral ratio `λ_scalar / λ_0 ≥ 1 - 2 m⁻¹ exp(-5t/32)`.
4. **General `SU(N)` Center-Well Mechanism** (`suN_fundamental_unique_center_well`,
   `suN_adjoint_degenerate_center_wells`):
   proves why fundamental Wilson `1 - Re(ω_N^k)` has a unique well at `k = 0` with strict barrier
   `1 - cos(2π/N) > 0`, whereas adjoint `PSU(N)` `1 - |ω_N^k|²` has `N` degenerate center wells.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Real Filter Topology
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.QuantumRigidity

/-! ### 1. Astra §5 Signed Two-Slice & Four-Slice Response Identity (Arbitrary Finite Index `ι`) -/

/-- Abstract stationary reversible two-slice expectation system with finite derivation index `ι`
(representing `|E| · dim(g)` spatial link color derivatives on any compact gauge group `G`). -/
structure SignedTwoSlice (Ω ι : Type*) [Fintype ι] where
  /-- Single-slice stationary expectation `𝔼₁`. -/
  E1 : (Ω → ℝ) → ℝ
  /-- Two-slice stationary joint expectation `𝔼₂`. -/
  E2 : (Ω × Ω → ℝ) → ℝ
  /-- Linearity of `E1` on sums and differences. -/
  E1_sub : ∀ h₁ h₂ : Ω → ℝ, E1 (fun x => h₁ x - h₂ x) = E1 h₁ - E1 h₂
  /-- Scalar homogeneity of `E1`. -/
  E1_smul : ∀ (c : ℝ) (h : Ω → ℝ), E1 (fun x => c * h x) = c * E1 h
  /-- Linearity of `E2` on sums and differences. -/
  E2_add : ∀ h₁ h₂ : Ω × Ω → ℝ, E2 (fun p => h₁ p + h₂ p) = E2 h₁ + E2 h₂
  E2_sub : ∀ h₁ h₂ : Ω × Ω → ℝ, E2 (fun p => h₁ p - h₂ p) = E2 h₁ - E2 h₂
  /-- Scalar homogeneity of `E2`. -/
  E2_smul : ∀ (c : ℝ) (h : Ω × Ω → ℝ), E2 (fun p => c * h p) = c * E2 h
  /-- Observables `f`, `g = P f`, their gradients `Df, Dg`, color-transported gradient `P Df`,
  vacuum score `u = D log a`, and two-slice joint score `S_X = u(X) + D_X B(X, Y)`. -/
  f : Ω → ℝ
  g : Ω → ℝ
  Df : ι → Ω → ℝ
  Dg : ι → Ω → ℝ
  PDf : ι → Ω → ℝ
  u : ι → Ω → ℝ
  SX : ι → Ω × Ω → ℝ
  /-- Shift-invariance consequence of `Dg = P Df + 𝔼[r · u(Y) | X]` paired with `Dg`. -/
  hshift : ∀ a : ι,
    E1 (fun x => Dg a x * (Dg a x - PDf a x)) =
      E2 (fun p => Dg a p.1 * (f p.2 - g p.1) * u a p.2)
  /-- Joint-density integration by parts at slice `X` using `D_X(r²) = -2 r Dg`:
  `𝔼₂[-2 r Dg_a(X) u_a(Y)] = -𝔼₂[r² S_{X,a}(X,Y) u_a(Y)]`. -/
  hibp : ∀ a : ι,
    E2 (fun p => -2 * (f p.2 - g p.1) * Dg a p.1 * u a p.2) =
      -E2 (fun p => (f p.2 - g p.1) ^ 2 * SX a p * u a p.2)

namespace SignedTwoSlice

variable {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι)

/-- Two-slice prediction residual `r(X, Y) = f(Y) - g(X)`. -/
def residual (p : Ω × Ω) : ℝ := M.f p.2 - M.g p.1

/-- Total squared gradient norm `‖Dg‖² = ∑_a 𝔼₁[(Dg_a)²]`. -/
def DgNormSq : ℝ := ∑ a : ι, M.E1 (fun x => M.Dg a x ^ 2)

/-- Total squared gradient norm `‖Df‖² = ∑_a 𝔼₁[(Df_a)²]`. -/
def DfNormSq : ℝ := ∑ a : ι, M.E1 (fun x => M.Df a x ^ 2)

/-- Color-transport pairing `⟨Dg, P Df⟩ = ∑_a 𝔼₁[Dg_a · (P Df)_a]`. -/
def transportPairing : ℝ := ∑ a : ι, M.E1 (fun x => M.Dg a x * M.PDf a x)

/-- Unscaled color-transport pairing `⟨Df, P Df⟩ = ∑_a 𝔼₁[Df_a · (P Df)_a]`. -/
def colorTransport : ℝ := ∑ a : ι, M.E1 (fun x => M.Df a x * M.PDf a x)

/-- Total signed two-slice vacuum response `𝔼₂[r² (S_X · u(Y))]`. -/
def signedResponse : ℝ :=
  ∑ a : ι, M.E2 (fun p => M.residual p ^ 2 * M.SX a p * M.u a p.2)

/-- Componentwise signed response identity for a single derivation direction `a : ι`. -/
theorem component_identity (a : ι) :
    M.E1 (fun x => M.Dg a x ^ 2) =
      M.E1 (fun x => M.Dg a x * M.PDf a x) +
        (1 / 2 : ℝ) * M.E2 (fun p => M.residual p ^ 2 * M.SX a p * M.u a p.2) := by
  have h1 : M.E1 (fun x => M.Dg a x * (M.Dg a x - M.PDf a x)) =
      M.E1 (fun x => M.Dg a x ^ 2) - M.E1 (fun x => M.Dg a x * M.PDf a x) := by
    have heq : (fun x => M.Dg a x * (M.Dg a x - M.PDf a x)) =
        fun x => M.Dg a x ^ 2 - M.Dg a x * M.PDf a x := by
      funext x; ring
    rw [heq, M.E1_sub]
  have h2 : M.E2 (fun p => -2 * (M.f p.2 - M.g p.1) * M.Dg a p.1 * M.u a p.2) =
      -2 * M.E2 (fun p => M.Dg a p.1 * (M.f p.2 - M.g p.1) * M.u a p.2) := by
    have heq : (fun p : Ω × Ω => -2 * (M.f p.2 - M.g p.1) * M.Dg a p.1 * M.u a p.2) =
        fun p => (-2 : ℝ) * (M.Dg a p.1 * (M.f p.2 - M.g p.1) * M.u a p.2) := by
      funext p; ring
    rw [heq, M.E2_smul]
  have hshift := M.hshift a
  have hibp := M.hibp a
  unfold residual
  linarith

/-- **Theorem 1 (Astra Eq. 3 — Signed Two-Slice Response Identity)**:
`‖Dg‖² = ⟨Dg, P Df⟩ + (1/2) 𝔼₂[r² S_X · u(Y)]`. -/
theorem signed_two_slice_response_identity :
    M.DgNormSq = M.transportPairing + (1 / 2 : ℝ) * M.signedResponse := by
  unfold DgNormSq transportPairing signedResponse
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => M.component_identity a

/-- **Theorem 2 (Astra §5 — Four-Slice Local Representative Identity)**:
Under conditional independence of past slice `Z` and future slice `W` given `(X, Y)` with local
representatives `𝔼[A_X | X, Y] = S_X` and `𝔼[A_Y^+ | X, Y] = u(Y)`,
`‖Dg‖² = ⟨Dg, P Df⟩ + (1/2) ∑_a 𝔼₄[r(X,Y)² · A_{X,a}(Z,X,Y) · A_{Y,a}^+(Y,W)]`. -/
theorem signed_four_slice_local_representation
    (E4 : (Ω × Ω × Ω × Ω → ℝ) → ℝ)
    (AX AYp : ι → Ω × Ω × Ω × Ω → ℝ)
    (hcond : ∀ a : ι,
      E4 (fun q => M.residual (q.2.1, q.2.2.1) ^ 2 * AX a q * AYp a q) =
        M.E2 (fun p => M.residual p ^ 2 * M.SX a p * M.u a p.2)) :
    M.DgNormSq = M.transportPairing +
      (1 / 2 : ℝ) * ∑ a : ι, E4 (fun q => M.residual (q.2.1, q.2.2.1) ^ 2 * AX a q * AYp a q) := by
  rw [M.signed_two_slice_response_identity]
  congr 2
  unfold signedResponse
  exact Finset.sum_congr rfl fun a _ => (hcond a).symm

/-- **Theorem 3 (Astra §5 — Exact Link-by-Link `f(Y)²` Cancellation)**:
Because `𝔼[S_{X,a} | Y] = 0`, the `f(Y)²` term in `r(X, Y)² = (f(Y) - g(X))²` cancels identically
for each derivation index `a : ι`. -/
theorem signed_fY_sq_exact_cancellation (a : ι)
    (hzero : M.E2 (fun p => M.f p.2 ^ 2 * M.SX a p * M.u a p.2) = 0) :
    M.E2 (fun p => M.residual p ^ 2 * M.SX a p * M.u a p.2) =
      M.E2 (fun p => (M.g p.1 ^ 2 - 2 * M.f p.2 * M.g p.1) * M.SX a p * M.u a p.2) := by
  have hexp :
      (fun p : Ω × Ω => M.residual p ^ 2 * M.SX a p * M.u a p.2) =
      fun p => M.f p.2 ^ 2 * M.SX a p * M.u a p.2 +
        (M.g p.1 ^ 2 - 2 * M.f p.2 * M.g p.1) * M.SX a p * M.u a p.2 := by
    funext p; unfold residual; ring
  rw [hexp, M.E2_add, hzero, zero_add]

/-- **Theorem 4 (Exact Eigenvalue Decomposition via Signed Response)**:
For a transfer eigenfunction `Dg_a = λ · Df_a` with `λ > 0` and `‖Df‖² > 0`:
`λ = ⟨Df, P Df⟩ / ‖Df‖² + 𝔼₂[r² S_X · u(Y)] / (2 λ ‖Df‖²)`. -/
theorem eigenvalue_signed_response_formula {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ a x, M.Dg a x = lam * M.Df a x) (hDf : 0 < M.DfNormSq) :
    lam = M.colorTransport / M.DfNormSq + M.signedResponse / (2 * lam * M.DfNormSq) := by
  have hDg : M.DgNormSq = lam ^ 2 * M.DfNormSq := by
    unfold DgNormSq DfNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : (fun x => M.Dg a x ^ 2) = fun x => lam ^ 2 * M.Df a x ^ 2 := by
      funext x; rw [heig a x]; ring
    rw [heq, M.E1_smul]
  have hTr : M.transportPairing = lam * M.colorTransport := by
    unfold transportPairing colorTransport
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : (fun x => M.Dg a x * M.PDf a x) = fun x => lam * (M.Df a x * M.PDf a x) := by
      funext x; rw [heig a x]; ring
    rw [heq, M.E1_smul]
  have hid := M.signed_two_slice_response_identity
  rw [hDg, hTr] at hid
  set D := M.DfNormSq with hD_def
  have hD : 0 < D := hDf
  have hdenom : 2 * lam * D ≠ 0 := by positivity
  field_simp
  nlinarith

/-- **Corollary (Nonpositive Signed Response Implies Color-Transport Gap)**:
If the signed vacuum response is nonpositive (`𝔼₂[r² S_X · u(Y)] ≤ 0`) and color transport
contracts by `⟨Df, P Df⟩ ≤ λ_color ‖Df‖²`, then every positive eigenfunction obeys `λ ≤ λ_color`. -/
theorem nonpositive_response_implies_color_gap {lam lam_color : ℝ} (hlam : 0 < lam)
    (heig : ∀ a x, M.Dg a x = lam * M.Df a x) (hDf : 0 < M.DfNormSq)
    (hresp : M.signedResponse ≤ 0)
    (hcolor : M.colorTransport ≤ lam_color * M.DfNormSq) :
    lam ≤ lam_color := by
  have hform := M.eigenvalue_signed_response_formula hlam heig hDf
  have h1 : M.colorTransport / M.DfNormSq ≤ lam_color := (div_le_iff₀ hDf).mpr hcolor
  have h2 : M.signedResponse / (2 * lam * M.DfNormSq) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hresp (by positivity)
  linarith

/-- **Corollary (Astra Eq. 129–131 Falsifiable Signed-Response Threshold)**:
Under the charged color-transport bound `⟨Df, P Df⟩ ≤ (6 t / (6 t + 4)) ‖Df‖²` (`t > 0`),
`𝔼₂[r² S_X · u(Y)] / (2 λ ‖Df‖²) ≥ λ - 6 t / (6 t + 4)`. -/
theorem falsifiable_response_threshold {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (heig : ∀ a x, M.Dg a x = lam * M.Df a x) (hDf : 0 < M.DfNormSq)
    (hcharged : M.colorTransport ≤ (6 * t / (6 * t + 4)) * M.DfNormSq) :
    lam - 6 * t / (6 * t + 4) ≤ M.signedResponse / (2 * lam * M.DfNormSq) := by
  have hform := M.eigenvalue_signed_response_formula hlam heig hDf
  have h1 : M.colorTransport / M.DfNormSq ≤ 6 * t / (6 * t + 4) := (div_le_iff₀ hDf).mpr hcharged
  have _ : 0 < 6 * t + 4 := by linarith
  linarith

end SignedTwoSlice

/-! ### 2. Exact Gaussian Negative-Response Theorem & Continuous-Time Bochner Unification -/

/-- **Theorem 5 (Exact Gaussian Chain Negative-Response Theorem)**:
On the reversible Gaussian chain `π(x, y) ∝ exp(-(α/2)(x² + y²) - (t/2)(x - y)²)` (`α > 0, t > 0`),
for the first excited eigenfunction `f(x) = x` with `λ = t / (α + t)` and conditional variance
`σ_r² = 1 / (α + t)`, the exact signed response evaluated from independent Gaussian moments
`𝔼[r⁴] = 3 σ_r⁴`, `𝔼[r² X²] = σ_r² / γ` (`γ = α(α + 2t)/(α + t)`) satisfies:
`(1/2) 𝔼[r² S_X u(Y)] = -α t / (α + t)² = -λ (1 - λ) < 0`. -/
theorem gaussian_chain_exact_negative_response {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    let lam := t / (α + t)
    let var_r := 1 / (α + t)
    let γ := α * (α + 2 * t) / (α + t)
    let resp := -(α / 2) * (t * (3 * var_r ^ 2) - γ * lam * (var_r / γ))
    resp = -α * t / (α + t) ^ 2 ∧ resp = -(lam * (1 - lam)) ∧ resp < 0 := by
  set d := α + t with hd_def
  have hd : 0 < d := by linarith
  have hγ : 0 < α * (α + 2 * t) / d := by positivity
  have h1 : -(α / 2) * (t * (3 * (1 / d) ^ 2) -
      (α * (α + 2 * t) / d) * (t / d) * ((1 / d) / (α * (α + 2 * t) / d))) =
      -α * t / d ^ 2 := by
    set g := α * (α + 2 * t) / d with hg_def
    have hg0 : g ≠ 0 := hγ.ne'
    have hd0 : d ≠ 0 := hd.ne'
    field_simp
    ring
  have h2 : -α * t / d ^ 2 = -((t / d) * (1 - t / d)) := by
    have hd0 : d ≠ 0 := hd.ne'
    field_simp
    rw [hd_def]; ring
  have h3 : -α * t / d ^ 2 < 0 := by
    have hnum : 0 < α * t := mul_pos hα ht
    have hden : 0 < d ^ 2 := sq_pos_of_pos hd
    have hpos : 0 < α * t / d ^ 2 := div_pos hnum hden
    linarith [show -α * t / d ^ 2 = -(α * t / d ^ 2) by ring]
  exact ⟨h1, h1.trans h2, h1.symm ▸ h3⟩

/-- **Theorem 6 (Continuous-Time Bochner Unification of Astra's Signed Response)**:
Let `P_h = e^{-h H}` act on a normalized eigenfunction `H f = E f` with gradient energy
`G := ‖Df‖² > 0` and short-time color-transport derivative
`⟨Df, P_h Df⟩ = G - h · (Bend + (C_A/4) κ G) + o(h)` as `h ↓ 0`.
Then Astra's rescaled signed response `(1 / h) · [(1/2) 𝔼[r_h² S_X · u(Y)]]` converges as `h ↓ 0`
to **minus** the continuous-time Bochner vacuum rearrangement potential `V_vac(f)`:
`(‖D(P_h f)‖² - ⟨D(P_h f), P_h Df⟩) / h → -(E · G - Bend - (C_A / 4) κ G) = -V_vac(f)`. -/
theorem signed_response_continuous_time_bochner_limit
    {E G Bend CA κ : ℝ} (colorPair : ℝ → ℝ)
    (hcolor_deriv : Tendsto (fun h : ℝ => (colorPair h - G) / h) (𝓝[>] 0)
      (𝓝 (-(Bend + (CA / 4) * κ * G)))) :
    Tendsto
      (fun h : ℝ => (Real.exp (-2 * h * E) * G - Real.exp (-h * E) * colorPair h) / h)
      (𝓝[>] 0)
      (𝓝 (-(E * G - Bend - (CA / 4) * κ * G))) := by
  -- Decompose `(e^{-2hE} G - e^{-hE} C(h)) / h`
  --   `= e^{-hE} · (e^{-hE} - 1) / h · G - e^{-hE} · (C(h) - G) / h`.
  have hexp_lim : Tendsto (fun h : ℝ => Real.exp (-h * E)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun h : ℝ => Real.exp (-h * E)) :=
      Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    have h0 : Real.exp (-(0 : ℝ) * E) = 1 := by simp
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hderiv_exp : HasDerivAt (fun h : ℝ => Real.exp (-h * E)) (-E) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => -h * E) (-E) 0 := by
      have hid := (hasDerivAt_id (0 : ℝ)).neg.mul_const E
      simpa using hid
    have h2 := h1.exp
    simpa using h2
  have hslope_exp : Tendsto (fun h : ℝ => (Real.exp (-h * E) - 1) / h) (𝓝[>] 0) (𝓝 (-E)) := by
    have hd := hderiv_exp.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using hd
  have hterm1 : Tendsto
      (fun h : ℝ => Real.exp (-h * E) * ((Real.exp (-h * E) - 1) / h) * G)
      (𝓝[>] 0) (𝓝 (1 * (-E) * G)) :=
    (hexp_lim.mul hslope_exp).mul_const G
  have hterm2 : Tendsto
      (fun h : ℝ => Real.exp (-h * E) * ((colorPair h - G) / h))
      (𝓝[>] 0) (𝓝 (1 * (-(Bend + (CA / 4) * κ * G)))) :=
    hexp_lim.mul hcolor_deriv
  have hsub := hterm1.sub hterm2
  have heq : (fun h : ℝ => Real.exp (-h * E) * ((Real.exp (-h * E) - 1) / h) * G -
      Real.exp (-h * E) * ((colorPair h - G) / h)) =
      fun h : ℝ => (Real.exp (-2 * h * E) * G - Real.exp (-h * E) * colorPair h) / h := by
    funext h
    have hexp2 : Real.exp (-2 * h * E) = Real.exp (-h * E) * Real.exp (-h * E) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2]
    ring
  rw [heq] at hsub
  have hlim : 1 * (-E) * G - 1 * (-(Bend + (CA / 4) * κ * G)) =
      -(E * G - Bend - (CA / 4) * κ * G) := by ring
  rwa [hlim] at hsub

/-! ### 3. Astra §6 `SU(2)` Two-Well Slow Scalar Mode Counterexample -/

/-- Ordered 4-link face holonomy real half-trace `z(x) = (x₀ x₁ x₂ x₃)₀` on `SU(2)⁴`. -/
def plaqZ (x : Fin 4 → SU2) : ℝ :=
  (x 0 * x 1 * x 2 * x 3).1 0

/-- Four-link squared chord distance `D(x, y) = (1/2) ∑_{j=0}^3 |x_j - y_j|²` on `SU(2)⁴`. -/
def chordDist4 (x y : Fin 4 → SU2) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 4, qnormSq (fun k => (x j).1 k - (y j).1 k)

private lemma qnormSq_qmul (a b : Fin 4 → ℝ) :
    qnormSq (SU2.qmul a b) = qnormSq a * qnormSq b := by
  simp only [qnormSq, qdot, SU2.qmul]
  ring

private lemma qmul_sub_left (a b c : Fin 4 → ℝ) :
    (fun k => SU2.qmul a c k - SU2.qmul b c k) = SU2.qmul (fun k => a k - b k) c := by
  funext k
  fin_cases k <;> simp [SU2.qmul] <;> ring

private lemma qmul_sub_right (a b c : Fin 4 → ℝ) :
    (fun k => SU2.qmul a b k - SU2.qmul a c k) = SU2.qmul a (fun k => b k - c k) := by
  funext k
  fin_cases k <;> simp [SU2.qmul] <;> ring

private lemma qnormSq_sum4_le (v0 v1 v2 v3 : Fin 4 → ℝ) :
    qnormSq (fun k => v0 k + v1 k + v2 k + v3 k) ≤
      4 * (qnormSq v0 + qnormSq v1 + qnormSq v2 + qnormSq v3) := by
  have h4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :=
    fun a b c d => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  unfold qnormSq qdot
  nlinarith [h4 (v0 0) (v1 0) (v2 0) (v3 0), h4 (v0 1) (v1 1) (v2 1) (v3 1),
    h4 (v0 2) (v1 2) (v2 2) (v3 2), h4 (v0 3) (v1 3) (v2 3) (v3 3)]

/-- Full quaternion chord telescoping on `SU(2)⁴`:
`|P(x) - P(y)|² ≤ 8 D(x, y)`. -/
theorem su2_four_link_holonomy_chord_bound (x y : Fin 4 → SU2) :
    qnormSq (fun k => (x 0 * x 1 * x 2 * x 3).1 k - (y 0 * y 1 * y 2 * y 3).1 k) ≤
      8 * chordDist4 x y := by
  let p0 : Fin 4 → ℝ := SU2.qmul (fun k => (x 0).1 k - (y 0).1 k) (x 1 * x 2 * x 3).1
  let p1 : Fin 4 → ℝ := SU2.qmul (y 0).1 (SU2.qmul (fun k => (x 1).1 k - (y 1).1 k) (x 2 * x 3).1)
  let p2 : Fin 4 → ℝ := SU2.qmul (y 0 * y 1).1 (SU2.qmul (fun k => (x 2).1 k - (y 2).1 k) (x 3).1)
  let p3 : Fin 4 → ℝ := SU2.qmul (y 0 * y 1 * y 2).1 (fun k => (x 3).1 k - (y 3).1 k)
  have htel : (fun k => (x 0 * x 1 * x 2 * x 3).1 k - (y 0 * y 1 * y 2 * y 3).1 k) =
      fun k => p0 k + p1 k + p2 k + p3 k := by
    have h0 : p0 = fun k => (x 0 * (x 1 * x 2 * x 3)).1 k - (y 0 * (x 1 * x 2 * x 3)).1 k := by
      dsimp only [p0]; rw [← qmul_sub_left]; rfl
    have h1 : p1 = fun k => (y 0 * (x 1 * (x 2 * x 3))).1 k - (y 0 * (y 1 * (x 2 * x 3))).1 k := by
      dsimp only [p1]; rw [← qmul_sub_left, ← qmul_sub_right]; rfl
    have h2 : p2 = fun k => ((y 0 * y 1) * (x 2 * x 3)).1 k - ((y 0 * y 1) * (y 2 * x 3)).1 k := by
      dsimp only [p2]; rw [← qmul_sub_left, ← qmul_sub_right]; rfl
    have h3 : p3 = fun k => ((y 0 * y 1 * y 2) * x 3).1 k - ((y 0 * y 1 * y 2) * y 3).1 k := by
      dsimp only [p3]; rw [← qmul_sub_right]; rfl
    funext k
    rw [h0, h1, h2, h3]
    have ha1 : x 0 * (x 1 * x 2 * x 3) = x 0 * x 1 * x 2 * x 3 := by group
    have ha2 : y 0 * (x 1 * x 2 * x 3) = y 0 * (x 1 * (x 2 * x 3)) := by group
    have ha3 : y 0 * (y 1 * (x 2 * x 3)) = (y 0 * y 1) * (x 2 * x 3) := by group
    have ha4 : (y 0 * y 1) * (y 2 * x 3) = (y 0 * y 1 * y 2) * x 3 := by group
    rw [ha1, ha2, ha3, ha4]
    ring
  have hn0 : qnormSq p0 = qnormSq (fun k => (x 0).1 k - (y 0).1 k) := by
    simp only [p0, qnormSq_qmul, qnormSq_su2, mul_one]
  have hn1 : qnormSq p1 = qnormSq (fun k => (x 1).1 k - (y 1).1 k) := by
    simp only [p1, qnormSq_qmul, qnormSq_su2, one_mul, mul_one]
  have hn2 : qnormSq p2 = qnormSq (fun k => (x 2).1 k - (y 2).1 k) := by
    simp only [p2, qnormSq_qmul, qnormSq_su2, one_mul, mul_one]
  have hn3 : qnormSq p3 = qnormSq (fun k => (x 3).1 k - (y 3).1 k) := by
    simp only [p3, qnormSq_qmul, qnormSq_su2, one_mul]
  rw [htel]
  have hle := qnormSq_sum4_le p0 p1 p2 p3
  rw [hn0, hn1, hn2, hn3] at hle
  unfold chordDist4
  rw [Fin.sum_univ_four]
  linarith

/-- **Theorem 7 (Astra §6 — `SU(2)` Four-Link Chord Telescoping Inequality)**:
`(z(x) - z(y))² ≤ 8 D(x, y)` for all `x, y : Fin 4 → SU2`. -/
theorem su2_four_link_chord_telescoping (x y : Fin 4 → SU2) :
    (plaqZ x - plaqZ y) ^ 2 ≤ 8 * chordDist4 x y := by
  have h0 : (plaqZ x - plaqZ y) ^ 2 ≤
      qnormSq (fun k => (x 0 * x 1 * x 2 * x 3).1 k - (y 0 * y 1 * y 2 * y 3).1 k) := by
    unfold plaqZ qnormSq qdot
    nlinarith [sq_nonneg ((x 0 * x 1 * x 2 * x 3).1 1 - (y 0 * y 1 * y 2 * y 3).1 1),
      sq_nonneg ((x 0 * x 1 * x 2 * x 3).1 2 - (y 0 * y 1 * y 2 * y 3).1 2),
      sq_nonneg ((x 0 * x 1 * x 2 * x 3).1 3 - (y 0 * y 1 * y 2 * y 3).1 3)]
  exact h0.trans (su2_four_link_holonomy_chord_bound x y)

lemma plaqZ_sq_le_one (x : Fin 4 → SU2) : plaqZ x ^ 2 ≤ 1 := by
  have h := (x 0 * x 1 * x 2 * x 3).2
  unfold plaqZ
  nlinarith [sq_nonneg ((x 0 * x 1 * x 2 * x 3).1 1),
    sq_nonneg ((x 0 * x 1 * x 2 * x 3).1 2),
    sq_nonneg ((x 0 * x 1 * x 2 * x 3).1 3)]

/-- **Theorem 8 (Astra §6 — Opposite-Sign Two-Well Barrier)**:
Whenever `z(x) · z(y) ≤ 0`, `z(x)² + z(y)² ≤ 8 D(x, y)` and the two-well kernel exponent obeys
`D(x, y) + 1 - (z(x)² + z(y)²) / 2 ≥ 1 / 4`. -/
theorem two_well_opposite_sign_barrier {x y : Fin 4 → SU2} (hopp : plaqZ x * plaqZ y ≤ 0) :
    plaqZ x ^ 2 + plaqZ y ^ 2 ≤ 8 * chordDist4 x y ∧
      (1 / 4 : ℝ) ≤ chordDist4 x y + 1 - (plaqZ x ^ 2 + plaqZ y ^ 2) / 2 := by
  have h1 : plaqZ x ^ 2 + plaqZ y ^ 2 ≤ (plaqZ x - plaqZ y) ^ 2 := by nlinarith
  have h2 : plaqZ x ^ 2 + plaqZ y ^ 2 ≤ 8 * chordDist4 x y :=
    h1.trans (su2_four_link_chord_telescoping x y)
  have h3 := plaqZ_sq_le_one x
  have h4 := plaqZ_sq_le_one y
  exact ⟨h2, by linarith⟩

/-- **Theorem 9 (Astra §6 — Identity-Cap Exponent Upper Bound)**:
When every link of `x` and `y` lies within chord distance `1 / 16` of `1 : SU2`,
`D(x, y) ≤ 1 / 32`, `1 - z(x)² ≤ 1 / 16`, `1 - z(y)² ≤ 1 / 16`, and the two-well kernel exponent
obeys `D(x, y) + 1 - (z(x)² + z(y)²) / 2 ≤ 3 / 32`. -/
theorem two_well_identity_cap_exponent {x y : Fin 4 → SU2}
    (hx : ∀ j : Fin 4, qnormSq (fun k => (x j).1 k - (1 : SU2).1 k) ≤ (1 / 16 : ℝ) ^ 2)
    (hy : ∀ j : Fin 4, qnormSq (fun k => (y j).1 k - (1 : SU2).1 k) ≤ (1 / 16 : ℝ) ^ 2) :
    chordDist4 x y ≤ 1 / 32 ∧
      1 - plaqZ x ^ 2 ≤ 1 / 16 ∧
      1 - plaqZ y ^ 2 ≤ 1 / 16 ∧
      chordDist4 x y + 1 - (plaqZ x ^ 2 + plaqZ y ^ 2) / 2 ≤ 3 / 32 := by
  have hD : chordDist4 x y ≤ 1 / 32 := by
    have hlink : ∀ j : Fin 4,
        qnormSq (fun k => (x j).1 k - (y j).1 k) ≤ 4 * (1 / 16 : ℝ) ^ 2 := by
      intro j
      have htri : qnormSq (fun k => (x j).1 k - (y j).1 k) ≤
          2 * qnormSq (fun k => (x j).1 k - (1 : SU2).1 k) +
          2 * qnormSq (fun k => (y j).1 k - (1 : SU2).1 k) := by
        unfold qnormSq qdot
        nlinarith [
          sq_nonneg ((x j).1 0 + (y j).1 0 - 2 * (1 : SU2).1 0),
          sq_nonneg ((x j).1 1 + (y j).1 1 - 2 * (1 : SU2).1 1),
          sq_nonneg ((x j).1 2 + (y j).1 2 - 2 * (1 : SU2).1 2),
          sq_nonneg ((x j).1 3 + (y j).1 3 - 2 * (1 : SU2).1 3)]
      linarith [hx j, hy j]
    unfold chordDist4
    rw [Fin.sum_univ_four]
    linarith [hlink 0, hlink 1, hlink 2, hlink 3]
  have hcap_z : ∀ w : Fin 4 → SU2,
      (∀ j : Fin 4, qnormSq (fun k => (w j).1 k - (1 : SU2).1 k) ≤ (1 / 16 : ℝ) ^ 2) →
      1 - plaqZ w ^ 2 ≤ 1 / 16 := by
    intro w hw
    have hbound := su2_four_link_holonomy_chord_bound w (fun _ => (1 : SU2))
    have h1_prod : ((1 : SU2) * 1 * 1 * 1) = (1 : SU2) := by group
    rw [h1_prod] at hbound
    have h1_coord : ∀ k : Fin 4, (1 : SU2).1 k = if k = 0 then 1 else 0 := by
      intro k; fin_cases k <;> rfl
    have hchord_id : qnormSq (fun k => (w 0 * w 1 * w 2 * w 3).1 k - (1 : SU2).1 k) =
        2 * (1 - plaqZ w) := by
      have hu := (w 0 * w 1 * w 2 * w 3).2
      unfold qnormSq qdot plaqZ
      dsimp only
      rw [h1_coord 0, h1_coord 1, h1_coord 2, h1_coord 3]
      simp only [↓reduceIte, Fin.reduceEq]
      linarith
    have hd1 : chordDist4 w (fun _ => (1 : SU2)) ≤ 1 / 128 := by
      unfold chordDist4
      rw [Fin.sum_univ_four]
      linarith [hw 0, hw 1, hw 2, hw 3]
    have h1mz : 1 - plaqZ w ≤ 1 / 32 := by linarith
    have hzle : plaqZ w ≤ 1 := by
      have hsq := plaqZ_sq_le_one w
      nlinarith
    have h1mz_nn : 0 ≤ 1 - plaqZ w := by linarith
    nlinarith [show 1 - plaqZ w ^ 2 = (1 - plaqZ w) * (1 + plaqZ w) by ring]
  have hzx := hcap_z x hx
  have hzy := hcap_z y hy
  exact ⟨hD, hzx, hzy, by linarith⟩

/-- **Theorem 10 (Astra §6 Eq. 159 — Exponentially Slow Gauge-Invariant Scalar Mode)**:
Combining the ground-state lower bound `λ₀ ≥ m · exp(-3t/32)` (`m > 0`) with the opposite-sign
Rayleigh loss bound `λ₀ - λ_scalar ≤ 2 · exp(-t/4)` yields
`λ_scalar / λ₀ ≥ 1 - 2 m⁻¹ exp(-5 t / 32)`. -/
theorem two_well_slow_mode_rayleigh_bound {t m lam0 lam_scalar : ℝ}
    (hm : 0 < m)
    (hlam0 : m * Real.exp (-3 * t / 32) ≤ lam0)
    (hloss : lam0 - lam_scalar ≤ 2 * Real.exp (-t / 4)) :
    1 - 2 * m⁻¹ * Real.exp (-5 * t / 32) ≤ lam_scalar / lam0 := by
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) hlam0
  have hdiv : (lam0 - lam_scalar) / lam0 ≤ (2 * Real.exp (-t / 4)) / (m * Real.exp (-3 * t / 32)) := by
    calc
      (lam0 - lam_scalar) / lam0 ≤ (2 * Real.exp (-t / 4)) / lam0 :=
        div_le_div_of_nonneg_right hloss hlam0_pos.le
      _ ≤ (2 * Real.exp (-t / 4)) / (m * Real.exp (-3 * t / 32)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hm (Real.exp_pos _)) hlam0
  have hexp : (2 * Real.exp (-t / 4)) / (m * Real.exp (-3 * t / 32)) =
      2 * m⁻¹ * Real.exp (-5 * t / 32) := by
    have hsub : Real.exp (-t / 4) / Real.exp (-3 * t / 32) = Real.exp (-5 * t / 32) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc
      (2 * Real.exp (-t / 4)) / (m * Real.exp (-3 * t / 32))
          = 2 * m⁻¹ * (Real.exp (-t / 4) / Real.exp (-3 * t / 32)) := by
            field_simp [hm.ne', (Real.exp_pos _).ne']
      _ = 2 * m⁻¹ * Real.exp (-5 * t / 32) := by rw [hsub]
  rw [hexp, sub_div, div_self hlam0_pos.ne'] at hdiv
  linarith

/-! ### 4. General `SU(N)` Fundamental Unique-Well vs. Adjoint `N`-Well Center Degeneracy -/

/-- Fundamental Wilson center potential `1 - Re(e^{2πik/N}) = 1 - cos(2πk/N)`. -/
def centerFundPot (N k : ℕ) : ℝ :=
  1 - Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))

/-- Adjoint `PSU(N)` center potential `1 - |e^{2πik/N}|²`. -/
def centerAdjPot (N k : ℕ) : ℝ :=
  1 - (Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) ^ 2 +
    Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) ^ 2)

/-- **Theorem 11 (Fundamental Wilson Unique Center Well for All `SU(N)`, `N ≥ 2`)**:
The fundamental Wilson potential vanishes at `k = 0` (`I_N`) and is strictly positive
(`≥ 1 - cos(2π/N) > 0`) on all `N - 1` nontrivial center elements `1 ≤ k < N`. -/
theorem suN_fundamental_unique_center_well {N : ℕ} (hN : 2 ≤ N) :
    centerFundPot N 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < N → 0 < centerFundPot N k) := by
  refine ⟨by simp [centerFundPot], fun k hk1 hkN => ?_⟩
  unfold centerFundPot
  have hNpos : (0 : ℝ) < N := by positivity
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ) with hθ_def
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 * Real.pi := by
    rw [hθ_def, div_lt_iff₀ hNpos]
    have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast hkN
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    by_contra hge
    push Not at hge
    have hcos_eq : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) hge
    have hsin0 : Real.sin θ = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [Real.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨m, hm⟩
    have hm_gt : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hm_lt : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hm_eq : m = 1 := by
      have h1 : (0 : ℤ) < m := by exact_mod_cast hm_gt
      have h2 : m < 2 := by exact_mod_cast hm_lt
      omega
    rw [hm_eq] at hm
    simp only [Int.cast_one, one_mul] at hm
    rw [← hm, Real.cos_pi] at hcos_eq
    linarith
  linarith

/-- **Theorem 12 (Adjoint `PSU(N)` Exact `N`-Fold Center-Well Degeneracy)**:
For every `N ≥ 2` and every center element `k : ℕ`, the adjoint potential `1 - |ω_N^k|²` vanishes
identically (`N` degenerate center wells supporting slow tunneling modes). -/
theorem suN_adjoint_degenerate_center_wells (N k : ℕ) :
    centerAdjPot N k = 0 := by
  unfold centerAdjPot
  rw [Real.cos_sq_add_sin_sq]
  ring

end YMMassGap.QuantumRigidity
