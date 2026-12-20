module

public import ym_mass_gap.quantum_rigidity.thermal_vacuum_bridge
public import ym_mass_gap.quantum_rigidity.signed_response
public import ym_mass_gap.quantum_rigidity.continuum_obstruction

/-!
# Minimal Continuum Bridge: Separating Constructive Existence from Physical Mass-Gap Rigidity

Isolates the **smallest constructive slice** (`MinimalRatioSeed`) needed from an external 4D
continuum Yang–Mills existence proof (such as the October/November 2026 Wilson scaling limit),
without importing multi-scale polymer cluster expansions, block-spin RG machinery, perturbative
OPE tables, or any infrared spectral assumptions.

## Core Design Principle
1. **What is borrowed (UV / continuum existence only)**:
   A continuum Hilbert-space sector `S : ContinuumTarget.Sector H` (unit vacuum `Ω`, Euclidean
   contraction semigroup `T(t)`, dense-span family `P : Set H` of separated probes, plus
   nontriviality `∃ x₀, S.center x₀ ≠ 0`) together with **pointwise convergence of bare-lattice
   separated ratios** `D_n(k_n) / D_n(k_{0,n}) → D(u) / D(T)` along integer lattice steps
   `k_n * a_n → u`, `k_{0,n} * a_n → T`. Multiplicative field renormalization constants `Z_n → ∞`
   (required by Astra's §8 obstruction) cancel identically before the limit is taken.
2. **What stays 100% inside our physical hypothesis (IR mass-gap mechanism)**:
   - **Discrete bare-lattice reciprocal rigidity (`DiscreteLatticeLaw`)**: purely from reflection-
     positive bare lattice correlators `D(k)` at spacing `a > 0`, the step flexibility
     `m(k) = (1/a) log(D(k)/D(k+1))` and reciprocal loss `φ(k) = 1/m(k+1) - 1/m(k) ≥ 0` are
     identically renormalization-invariant and telescope directly into
     `D(K) / D(K₀) ≤ exp(-((K - K₀) a) / (1/m₀ + I))` without taking derivatives or knowing `Z_n`.
   - **Discrete signed four-slice response transfer (`minimal_seed_signed_response_gap`)**:
     an `O(a_n)` physical residual `1 - λ_n ≥ δ a_n` in Astra's signed four-slice balance
     transfers directly through `MinimalRatioSeed` to `δ ≤ S.edge`.
   - **Unified minimal-seed certification (`minimal_seed_sector_hasGap`,
     `minimal_seed_to_final_atMass`)**: certifies `S.HasGap δ` and `Final.AtMass Q m` (`m ≥ δ`)
     from any combination of discrete reciprocal rigidity, signed four-slice response, or
     `ℤ_N` paired-flux thermal rigidity across a total probe family.
3. **Formal IR-Neutrality / Anti-Tautology Guarantee (`minimal_seed_gapless_witness`)**:
   Constructs an explicit **gapless** continuum spectrum (`S.edge = 0`, `D(t) = 1/t`,
   `M(t) = 1/t`, `Φ(t) = 1 ∉ L¹`) together with a discrete reflection-positive lattice sequence
   carrying an arbitrary divergent multiplicative renormalization `Z_n → ∞` that satisfies EVERY
   hypothesis of `MinimalRatioSeed`. This formally proves that the minimal constructive seed never
   smuggles in a mass gap: 100% of the gap originates from the physical rigidity input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Real Filter Topology MeasureTheory
open YMMassGap.Bending YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open Gromov.Quantum.FluxPair Gromov.Quantum.RigidityFeedback.FluxPairSharp

namespace YMMassGap.QuantumRigidity.MinimalBridge

/-! ### 1. Pure Bare-Lattice Discrete-Time Reciprocal Rigidity (Zero `Z_n`, Zero Derivatives) -/

/-- A bare-lattice discrete-time reflection-positive autocorrelation sequence `D : ℕ → ℝ`
at lattice spacing `a > 0`. Log-convexity `D(k + 1)² ≤ D(k) D(k + 2)` holds automatically for
any positive transfer operator `T ≥ 0` via Cauchy–Schwarz `⟨v, T^{k+1} v⟩² ≤ ⟨v, T^k v⟩⟨v, T^{k+2} v⟩`. -/
structure DiscreteLatticeLaw where
  /-- Lattice spacing `a > 0`. -/
  a : ℝ
  a_pos : 0 < a
  /-- Bare (unrenormalized) lattice autocorrelation `D(k) = ⟨x, T^k x⟩_lat > 0`. -/
  D : ℕ → ℝ
  D_pos : ∀ k : ℕ, 0 < D k
  /-- Reflection-positivity / transfer-operator log-convexity: `D(k+1)² ≤ D(k) D(k+2)`. -/
  log_convex : ∀ k : ℕ, D (k + 1) ^ 2 ≤ D k * D (k + 2)

namespace DiscreteLatticeLaw

/-- Renormalization-invariant discrete step flexibility `m(k) = (1/a) log(D(k) / D(k+1))`. -/
def stepFlex (L : DiscreteLatticeLaw) (k : ℕ) : ℝ :=
  Real.log (L.D k / L.D (k + 1)) / L.a

/-- Renormalization-invariant discrete reciprocal flexibility loss `φ(k) = 1/m(k+1) - 1/m(k)`. -/
def stepRecipLoss (L : DiscreteLatticeLaw) (k : ℕ) : ℝ :=
  1 / L.stepFlex (k + 1) - 1 / L.stepFlex k

/-- Multiplicatively rescaled lattice law `D_Z(k) = Z · D(k)` (`Z > 0`). -/
def rescale (L : DiscreteLatticeLaw) {Z : ℝ} (hZ : 0 < Z) : DiscreteLatticeLaw where
  a := L.a
  a_pos := L.a_pos
  D := fun k => Z * L.D k
  D_pos := fun k => mul_pos hZ (L.D_pos k)
  log_convex := fun k => by
    have h := mul_le_mul_of_nonneg_left (L.log_convex k) (sq_nonneg Z)
    linarith [show (Z * L.D (k + 1)) ^ 2 = Z ^ 2 * L.D (k + 1) ^ 2 by ring,
      show (Z * L.D k) * (Z * L.D (k + 2)) = Z ^ 2 * (L.D k * L.D (k + 2)) by ring]

/-- **Exact Renormalization Invariance of Discrete Step Flexibility and Reciprocal Loss**:
any positive multiplicative field renormalization `Z > 0` cancels identically from `m(k)` and `φ(k)`. -/
theorem stepFlex_renorm_invariant (L : DiscreteLatticeLaw) {Z : ℝ} (hZ : 0 < Z) (k : ℕ) :
    (L.rescale hZ).stepFlex k = L.stepFlex k ∧
      (L.rescale hZ).stepRecipLoss k = L.stepRecipLoss k := by
  have hm : ∀ j, (L.rescale hZ).stepFlex j = L.stepFlex j := fun j => by
    unfold stepFlex rescale
    simp only
    rw [mul_div_mul_left _ _ hZ.ne']
  exact ⟨hm k, by unfold stepRecipLoss; rw [hm (k + 1), hm k]⟩

/-- **Monotonicity of Discrete Step Flexibility**:
reflection-positivity log-convexity forces `m(k + 1) ≤ m(k)` for every step `k`. -/
theorem stepFlex_antitone (L : DiscreteLatticeLaw) (k : ℕ) :
    L.stepFlex (k + 1) ≤ L.stepFlex k := by
  unfold stepFlex
  apply div_le_div_of_nonneg_right _ L.a_pos.le
  apply Real.log_le_log (div_pos (L.D_pos (k + 1)) (L.D_pos (k + 2)))
  rw [div_le_div_iff₀ (L.D_pos (k + 2)) (L.D_pos (k + 1))]
  have hlc := L.log_convex k
  linarith [show L.D (k + 1) * L.D (k + 1) = L.D (k + 1) ^ 2 by ring]

theorem stepFlex_antitone_le (L : DiscreteLatticeLaw) {j k : ℕ} (hjk : j ≤ k) :
    L.stepFlex k ≤ L.stepFlex j := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact (L.stepFlex_antitone _).trans ih

/-- Nonnegativity of the discrete reciprocal flexibility loss `φ(k) ≥ 0` whenever `m(k+1) > 0`. -/
theorem stepRecipLoss_nonneg (L : DiscreteLatticeLaw) {k : ℕ} (hpos : 0 < L.stepFlex (k + 1)) :
    0 ≤ L.stepRecipLoss k := by
  unfold stepRecipLoss
  have hle := one_div_le_one_div_of_le hpos (L.stepFlex_antitone k)
  linarith

/-- **Exact Discrete Reciprocal Telescoping**:
`1 / m(K) - 1 / m(K₀) = ∑_{k=K₀}^{K-1} φ(k)` for every `K₀ ≤ K`. -/
theorem discrete_reciprocal_telescoping (L : DiscreteLatticeLaw) {K₀ K : ℕ} (hle : K₀ ≤ K) :
    1 / L.stepFlex K - 1 / L.stepFlex K₀ =
      ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k := by
  induction hle with
  | refl => simp
  | @step m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ← ih]
    unfold stepRecipLoss
    ring

/-- **Theorem 1 (Pure Bare-Lattice Discrete Reciprocal Ratio Decay)**:
If `m₀ ≤ m(K₀)` (`m₀ > 0`), `m(k) > 0` for all `k ∈ [K₀, K]`, and the discrete reciprocal
flexibility sum obeys `∑_{k=K₀}^{K-1} φ(k) ≤ I` (`I ≥ 0`), then the bare lattice ratio satisfies
`D(K) / D(K₀) ≤ exp(-((K - K₀) * a) / (1 / m₀ + I))` — with ZERO field renormalization constants
and ZERO derivatives. -/
theorem discrete_reciprocal_ratio_decay (L : DiscreteLatticeLaw) {K₀ K : ℕ} {m₀ I : ℝ}
    (hle : K₀ ≤ K) (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : m₀ ≤ L.stepFlex K₀)
    (hpos : ∀ k, K₀ ≤ k → k ≤ K → 0 < L.stepFlex k)
    (hbud : ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ I) :
    L.D K / L.D K₀ ≤ Real.exp (-(((K - K₀ : ℕ) : ℝ) * L.a) / (1 / m₀ + I)) := by
  set δ : ℝ := (1 / m₀ + I)⁻¹
  have hden_pos : 0 < 1 / m₀ + I := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hden_pos
  -- Step 1: Every step `k ∈ [K₀, K)` obeys `δ ≤ m(k)`.
  have hstep_ge : ∀ k ∈ Finset.Ico K₀ K, δ ≤ L.stepFlex k := by
    intro k hk
    have hk0 : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hkK : k < K := (Finset.mem_Ico.mp hk).2
    have hsub : Finset.Ico K₀ k ⊆ Finset.Ico K₀ K :=
      Finset.Ico_subset_Ico_right hkK.le
    have hnonneg : ∀ j ∈ Finset.Ico K₀ K, 0 ≤ L.stepRecipLoss j := fun j hj =>
      L.stepRecipLoss_nonneg (hpos (j + 1)
        (by have := (Finset.mem_Ico.mp hj).1; omega)
        (by have := (Finset.mem_Ico.mp hj).2; omega))
    have hsum_le : ∑ j ∈ Finset.Ico K₀ k, L.stepRecipLoss j ≤ I :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnonneg j hj).trans hbud
    have htel := L.discrete_reciprocal_telescoping hk0
    have hinv_init : 1 / L.stepFlex K₀ ≤ 1 / m₀ := one_div_le_one_div_of_le hm₀ hinit
    have hinv_k : 1 / L.stepFlex k ≤ 1 / m₀ + I := by linarith
    have hmk_pos : 0 < L.stepFlex k := hpos k hk0 hkK.le
    have hinv_le := one_div_le_one_div_of_le (one_div_pos.mpr hmk_pos) hinv_k
    simpa [δ, one_div] using hinv_le
  -- Step 2: Telescope `log(D(K) / D(K₀)) = -a * ∑_{k=K₀}^{K-1} m(k) ≤ -δ * (K - K₀) * a`.
  have hlog_tel : Real.log (L.D K / L.D K₀) =
      -L.a * ∑ k ∈ Finset.Ico K₀ K, L.stepFlex k := by
    have ha0 : L.a ≠ 0 := L.a_pos.ne'
    have hinner : ∑ k ∈ Finset.Ico K₀ K, L.stepFlex k =
        (Real.log (L.D K₀) - Real.log (L.D K)) / L.a := by
      have hterm : ∀ k ∈ Finset.Ico K₀ K,
          L.stepFlex k = (Real.log (L.D k) - Real.log (L.D (k + 1))) / L.a := fun k _ => by
        unfold stepFlex
        rw [Real.log_div (L.D_pos k).ne' (L.D_pos (k + 1)).ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      clear hterm hstep_ge hbud hpos
      induction hle with
      | refl => simp
      | @step m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    rw [hinner, Real.log_div (L.D_pos K).ne' (L.D_pos K₀).ne']
    field_simp [ha0]
    ring
  have hsum_ge : ((K - K₀ : ℕ) : ℝ) * δ ≤ ∑ k ∈ Finset.Ico K₀ K, L.stepFlex k := by
    calc
      ((K - K₀ : ℕ) : ℝ) * δ = ∑ _k ∈ Finset.Ico K₀ K, δ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico K₀ K, L.stepFlex k := Finset.sum_le_sum hstep_ge
  have hlog_le : Real.log (L.D K / L.D K₀) ≤ -(((K - K₀ : ℕ) : ℝ) * L.a) / (1 / m₀ + I) := by
    rw [hlog_tel]
    have h1 : -L.a * ∑ k ∈ Finset.Ico K₀ K, L.stepFlex k ≤ -L.a * (((K - K₀ : ℕ) : ℝ) * δ) := by
      nlinarith [L.a_pos]
    refine h1.trans_eq ?_
    unfold δ
    field_simp [hden_pos.ne']
  have hratio_pos : 0 < L.D K / L.D K₀ := div_pos (L.D_pos K) (L.D_pos K₀)
  rw [← Real.exp_log hratio_pos]
  exact Real.exp_le_exp.mpr hlog_le

end DiscreteLatticeLaw

/-! ### 2. Continuous-Time Reciprocal Ratio Decay & Spectral Edge Transfer -/

/-- **Continuous-Time Reciprocal Ratio Decay**:
for any excited `S : Spectrum`, `S.cut < T`, `0 < m₀ ≤ S.M T`, and `∫_T^u relFlex S ≤ I`,
`S.D u / S.D T ≤ exp(-(u - T) / (1 / m₀ + I))` for all `u ≥ T`. -/
theorem continuous_reciprocal_ratio_decay {S : Spectrum} (live : S.Excited)
    {T m₀ I : ℝ} (hT : S.cut < T) (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : m₀ ≤ S.M T) (hbud : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    ∀ u ≥ T, S.D u / S.D T ≤ Real.exp (-(u - T) / (1 / m₀ + I)) := by
  intro u hu
  have hedge := (reciprocal_gap_lower live hT hI hbud).2
  have hinv_init : 1 / S.M T ≤ 1 / m₀ := one_div_le_one_div_of_le hm₀ hinit
  have hδ_pos : 0 < (1 / m₀ + I)⁻¹ := by positivity
  have hδ_le_edge : (1 / m₀ + I)⁻¹ ≤ S.edge := by
    have h1 : 1 / S.M T + I ≤ 1 / m₀ + I := by linarith
    have h2 : (1 / m₀ + I)⁻¹ ≤ (1 / S.M T + I)⁻¹ :=
      inv_anti₀ (by have := M_pos_of_excited live hT; positivity) h1
    exact h2.trans hedge
  have hD_le : S.D u ≤ S.D T * Real.exp (-S.edge * (u - T)) := by
    have hsub : 0 ≤ u - T := sub_nonneg.mpr hu
    unfold Spectrum.D
    rw [mul_comm _ (Real.exp _), ← MeasureTheory.integral_const_mul]
    have hpt : ∀ᵐ E ∂S.μ, Real.exp (-u * E) ≤ Real.exp (-S.edge * (u - T)) * Real.exp (-T * E) := by
      filter_upwards [S.lower] with E hE
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hintT : Integrable (fun E => Real.exp (-S.edge * (u - T)) * Real.exp (-T * E)) S.μ :=
      (S.finite T hT).const_mul _
    exact MeasureTheory.integral_mono_ae (S.finite u (lt_of_lt_of_le hT hu)) hintT hpt
  have hDT_pos : 0 < S.D T := S.pos hT
  have hrat : S.D u / S.D T ≤ Real.exp (-S.edge * (u - T)) := by
    rw [div_le_iff₀ hDT_pos]
    linarith
  refine hrat.trans (Real.exp_le_exp.mpr ?_)
  have hsub : 0 ≤ u - T := sub_nonneg.mpr hu
  have h1 : -(u - T) / (1 / m₀ + I) = -(1 / m₀ + I)⁻¹ * (u - T) := by ring
  rw [h1]
  nlinarith

/-- **Exponential Ratio Decay Implies Spectral Edge Lower Bound**:
if `S.D u / S.D T ≤ exp(-δ * (u - T))` for all `u ≥ T` (`S.cut < T`), then `δ ≤ S.edge`. -/
theorem edge_ge_of_ratio_exp_decay {S : Spectrum} {T δ : ℝ} (hT : S.cut < T)
    (hdec : ∀ u ≥ T, S.D u / S.D T ≤ Real.exp (-δ * (u - T))) :
    δ ≤ S.edge := by
  by_contra hlt
  push Not at hlt
  set B : ℝ := (S.edge + δ) / 2
  have hB_gt : S.edge < B := by unfold B; linarith
  have hB_lt : B < δ := by unfold B; linarith
  obtain ⟨c, hc_pos, hfloor⟩ := S.floor hB_gt
  have hDT_pos : 0 < S.D T := S.pos hT
  set C : ℝ := S.D T * Real.exp (δ * T)
  have hC_pos : 0 < C := mul_pos hDT_pos (Real.exp_pos _)
  -- For all `u ≥ max T (S.cut + 1)`, `c ≤ C * exp(-(δ - B) * u) → 0`, contradiction!
  have hbound : ∀ u ≥ max T (S.cut + 1), c ≤ C * Real.exp (-(δ - B) * u) := by
    intro u hu
    have huT : T ≤ u := (le_max_left _ _).trans hu
    have huC : S.cut + 1 ≤ u := (le_max_right _ _).trans hu
    have h1 := hfloor u huC
    have h2 : S.D u ≤ S.D T * Real.exp (-δ * (u - T)) := by
      have hd := (div_le_iff₀ hDT_pos).mp (hdec u huT)
      linarith
    have h3 : c * Real.exp (-u * B) ≤ S.D T * Real.exp (-δ * (u - T)) := h1.trans h2
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (u * B)).le
    have hL : c * Real.exp (-u * B) * Real.exp (u * B) = c := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have hR : S.D T * Real.exp (-δ * (u - T)) * Real.exp (u * B) =
        C * Real.exp (-(δ - B) * u) := by
      unfold C
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    linarith
  have hlim : Tendsto (fun u : ℝ => C * Real.exp (-(δ - B) * u)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ => -(δ - B) * u) atTop atBot := by
      have hneg : -(δ - B) < 0 := by linarith
      exact Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    have hexp := Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.const_mul C
  have hle0 : c ≤ 0 :=
    ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop (max T (S.cut + 1))] with u hu
      exact hbound u hu)
  linarith

/-! ### 3. The Minimal Constructive Seed (`MinimalRatioSeed`) & Physical-Hypothesis Transfers -/

/-- **The Minimal Constructive Slice (`MinimalRatioSeed`)** extracted from a 4D continuum
existence construction (such as OpenAI's Wilson scaling limit):
a sequence of bare-lattice reflection-positive laws `L n` with spacing `a_n → 0` and integer
step approximants `k_n(t) * a_n → t` whose **renormalization-invariant bare ratios** converge
pointwise at separated physical times `u ≥ T > S.cut` to `S.D u / S.D T`.

Zero field renormalization constants `Z_n`, zero polymer expansions, zero perturbative matching
tables, and zero infrared gap assumptions appear in this interface. -/
structure MinimalRatioSeed (S : Spectrum) where
  /-- Fixed positive reference time `T > S.cut`. -/
  T : ℝ
  T_gt_cut : S.cut < T
  /-- Sequence of bare-lattice discrete reflection-positive autocorrelation laws. -/
  L : ℕ → DiscreteLatticeLaw
  /-- Integer lattice step approximants `k_n(t)` for each physical time `t ≥ T`. -/
  steps : ℝ → ℕ → ℕ
  /-- Ordering of lattice steps for `u ≥ T`. -/
  steps_mono : ∀ u ≥ T, ∀ n, steps T n ≤ steps u n
  /-- Physical time convergence `(steps u n - steps T n) * a_n → u - T`. -/
  time_conv : ∀ u ≥ T,
    Tendsto (fun n => (((steps u n - steps T n : ℕ) : ℝ) * (L n).a)) atTop (𝓝 (u - T))
  /-- **The single constructive input**: pointwise convergence of renormalization-invariant bare
  ratios `D_n(steps u n) / D_n(steps T n) → S.D u / S.D T`. -/
  ratio_conv : ∀ u ≥ T,
    Tendsto (fun n => (L n).D (steps u n) / (L n).D (steps T n)) atTop (𝓝 (S.D u / S.D T))

/-- **Theorem 2 (Minimal-Seed Transfer for Bare-Lattice Discrete Reciprocal Rigidity)**:
If a `MinimalRatioSeed S` obeys our bare-lattice discrete reciprocal flexibility budget
(`m₀ ≤ m_n(k_n(T))`, `∑ φ_n ≤ I`, uniformly for eventually all `n`), then:
1. `S.D u / S.D T ≤ exp(-δ (u - T))` for all `u ≥ T` with `δ := (1 / m₀ + I)⁻¹ > 0`;
2. `δ ≤ S.edge` (strictly positive continuum mass gap);
3. For any `live : S.Excited`, the continuum reciprocal flexibility integral obeys
   `∫_T^u relFlex S ≤ 1 / δ - 1 / S.M T` and converges to `1 / S.edge - 1 / S.M T`. -/
theorem minimal_seed_discrete_reciprocal_gap {S : Spectrum} (seed : MinimalRatioSeed S)
    {m₀ I : ℝ} (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : ∀ᶠ n in atTop, m₀ ≤ (seed.L n).stepFlex (seed.steps seed.T n))
    (hpos : ∀ u ≥ seed.T, ∀ᶠ n in atTop,
      ∀ k, seed.steps seed.T n ≤ k → k ≤ seed.steps u n → 0 < (seed.L n).stepFlex k)
    (hbud : ∀ u ≥ seed.T, ∀ᶠ n in atTop,
      ∑ k ∈ Finset.Ico (seed.steps seed.T n) (seed.steps u n), (seed.L n).stepRecipLoss k ≤ I) :
    let δ : ℝ := (1 / m₀ + I)⁻¹
    (∀ u ≥ seed.T, S.D u / S.D seed.T ≤ Real.exp (-δ * (u - seed.T))) ∧
      δ ≤ S.edge ∧
      (S.Excited →
        (∀ u ≥ seed.T, ∫ t in seed.T..u, relFlex S t ≤ 1 / δ - 1 / S.M seed.T) ∧
        Tendsto (fun u => ∫ t in seed.T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M seed.T))) := by
  dsimp only
  set δ : ℝ := (1 / m₀ + I)⁻¹
  have hden_pos : 0 < 1 / m₀ + I := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hden_pos
  have hdec : ∀ u ≥ seed.T, S.D u / S.D seed.T ≤ Real.exp (-δ * (u - seed.T)) := by
    intro u hu
    have hlat : ∀ᶠ n in atTop,
        (seed.L n).D (seed.steps u n) / (seed.L n).D (seed.steps seed.T n) ≤
          Real.exp (-δ * (((seed.steps u n - seed.steps seed.T n : ℕ) : ℝ) * (seed.L n).a)) := by
      filter_upwards [hinit, hpos u hu, hbud u hu] with n hn_init hn_pos hn_bud
      have h := (seed.L n).discrete_reciprocal_ratio_decay (seed.steps_mono u hu n)
        hm₀ hI hn_init hn_pos hn_bud
      refine h.trans_eq ?_
      congr 1; unfold δ; ring
    have hlim_rhs : Tendsto
        (fun n => Real.exp (-δ * (((seed.steps u n - seed.steps seed.T n : ℕ) : ℝ) * (seed.L n).a)))
        atTop (𝓝 (Real.exp (-δ * (u - seed.T)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((seed.time_conv u hu).const_mul (-δ))
    exact le_of_tendsto_of_tendsto (seed.ratio_conv u hu) hlim_rhs hlat
  have hedge : δ ≤ S.edge := edge_ge_of_ratio_exp_decay seed.T_gt_cut hdec
  refine ⟨hdec, hedge, fun live => ?_⟩
  have hedge_pos : 0 < S.edge := lt_of_lt_of_le hδ_pos hedge
  refine ⟨fun u hu => ?_, reciprocal_integral_tendsto live seed.T_gt_cut hedge_pos⟩
  rw [← reciprocal_conservation_law live seed.T_gt_cut hu]
  have hle : δ ≤ S.M u := hedge.trans (S.le_mean (lt_of_lt_of_le seed.T_gt_cut hu))
  have hinv : 1 / S.M u ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos hle
  linarith

/-- **Theorem 3 (Minimal-Seed Transfer for Astra's Signed Four-Slice Response)**:
If on the bare 4D lattice sequence `seed.L n`, the discrete ratio decays at rate `λ_n ≥ 0`
(`D_n(k_u) / D_n(k_T) ≤ λ_n ^ (k_u - k_T)`) and Astra's signed four-slice response balance
leaves an `O(a_n)` physical residual `λ_n = λ_color_n + resp_n ≤ 1 - δ * a_n` (`δ > 0`),
then `δ ≤ S.edge` directly in the continuum! -/
theorem minimal_seed_signed_response_gap {S : Spectrum} (seed : MinimalRatioSeed S)
    {δ : ℝ}
    (lam lam_color resp_frac : ℕ → ℝ)
    (hlam_nn : ∀ᶠ n in atTop, 0 ≤ lam n)
    (hbalance : ∀ᶠ n in atTop, lam n = lam_color n + resp_frac n)
    (hresidual : ∀ᶠ n in atTop, lam_color n + resp_frac n ≤ 1 - δ * (seed.L n).a)
    (hspec : ∀ u ≥ seed.T, ∀ᶠ n in atTop,
      (seed.L n).D (seed.steps u n) / (seed.L n).D (seed.steps seed.T n) ≤
        lam n ^ (seed.steps u n - seed.steps seed.T n)) :
    (∀ u ≥ seed.T, S.D u / S.D seed.T ≤ Real.exp (-δ * (u - seed.T))) ∧
      δ ≤ S.edge := by
  have hdec : ∀ u ≥ seed.T, S.D u / S.D seed.T ≤ Real.exp (-δ * (u - seed.T)) := by
    intro u hu
    have hlat : ∀ᶠ n in atTop,
        (seed.L n).D (seed.steps u n) / (seed.L n).D (seed.steps seed.T n) ≤
          Real.exp (-δ * (((seed.steps u n - seed.steps seed.T n : ℕ) : ℝ) * (seed.L n).a)) := by
      filter_upwards [hlam_nn, hbalance, hresidual, hspec u hu] with n hnn hbal hres hsp
      have hlam_le_exp : lam n ≤ Real.exp (-δ * (seed.L n).a) := by
        have h1 : lam n ≤ 1 - δ * (seed.L n).a := by linarith
        have h2 : (-δ * (seed.L n).a) + 1 ≤ Real.exp (-δ * (seed.L n).a) :=
          Real.add_one_le_exp _
        linarith
      have hpow : lam n ^ (seed.steps u n - seed.steps seed.T n) ≤
          Real.exp (-δ * (seed.L n).a) ^ (seed.steps u n - seed.steps seed.T n) :=
        pow_le_pow_left₀ hnn hlam_le_exp _
      refine hsp.trans (hpow.trans_eq ?_)
      rw [← Real.exp_natCast_mul]
      congr 1; ring
    have hlim_rhs : Tendsto
        (fun n => Real.exp (-δ * (((seed.steps u n - seed.steps seed.T n : ℕ) : ℝ) * (seed.L n).a)))
        atTop (𝓝 (Real.exp (-δ * (u - seed.T)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((seed.time_conv u hu).const_mul (-δ))
    exact le_of_tendsto_of_tendsto (seed.ratio_conv u hu) hlim_rhs hlat
  exact ⟨hdec, edge_ge_of_ratio_exp_decay seed.T_gt_cut hdec⟩

/-! ### 4. Direct Minimal-Seed Certification of `Sector.HasGap` & `Final.AtMass` -/

/-- Minimal probe-level certification via ANY of our three physical-hypothesis lattice mechanisms
over `MinimalRatioSeed` (requiring ZERO `Fields`, `Stress`, `OPE`, `UVMatch`, or `Reference` data):
1. Bare-lattice discrete reciprocal flexibility (`∑ φ_n ≤ I` with `(1/m₀ + I)⁻¹ ≥ δ`);
2. Bare-lattice signed four-slice response residual (`λ_n = λ_color_n + resp_n ≤ 1 - δ a_n`);
3. All-`SU(N)` `ℤ_N` paired-flux sharp convex thermal rigidity (`log(125/32)/τ ≥ δ`). -/
def PhysicalMechanismCertifies (S : Spectrum) (δ : ℝ) : Prop :=
  (∃ (seed : MinimalRatioSeed S) (m₀ I : ℝ),
    0 < m₀ ∧ 0 ≤ I ∧ δ ≤ (1 / m₀ + I)⁻¹ ∧
    (∀ᶠ n in atTop, m₀ ≤ (seed.L n).stepFlex (seed.steps seed.T n)) ∧
    (∀ u ≥ seed.T, ∀ᶠ n in atTop,
      ∀ k, seed.steps seed.T n ≤ k → k ≤ seed.steps u n → 0 < (seed.L n).stepFlex k) ∧
    (∀ u ≥ seed.T, ∀ᶠ n in atTop,
      ∑ k ∈ Finset.Ico (seed.steps seed.T n) (seed.steps u n), (seed.L n).stepRecipLoss k ≤ I)) ∨
  (∃ (seed : MinimalRatioSeed S) (lam lam_color resp_frac : ℕ → ℝ),
    (∀ᶠ n in atTop, 0 ≤ lam n) ∧
    (∀ᶠ n in atTop, lam n = lam_color n + resp_frac n) ∧
    (∀ᶠ n in atTop, lam_color n + resp_frac n ≤ 1 - δ * (seed.L n).a) ∧
    (∀ u ≥ seed.T, ∀ᶠ n in atTop,
      (seed.L n).D (seed.steps u n) / (seed.L n).D (seed.steps seed.T n) ≤
        lam n ^ (seed.steps u n - seed.steps seed.T n))) ∨
  (∃ (Nbox Rbox : Boxes) (c : ℕ → ℕ → ℕ → ℝ) (t₀ m : ℕ) (a τ : ℝ),
    ConvexLaw Nbox Rbox c ∧ 3 ≤ t₀ ∧ 3 * t₀ ≤ m ∧ cost Nbox Rbox t₀ ≤ 1 / 1000 ∧
    0 < a ∧ 0 < τ ∧ t₀ * a ≤ τ ∧
    (∀ s : ℕ, 3 ≤ s → Real.exp (-a * S.edge) ^ s ≤ Nbox m m m s - 1 + Rbox m m m s) ∧
    δ ≤ Real.log (125 / 32) / τ)

theorem edge_ge_of_physical_cert {S : Spectrum} {δ : ℝ}
    (hcert : PhysicalMechanismCertifies S δ) :
    δ ≤ S.edge := by
  rcases hcert with h1 | h2 | h3
  · obtain ⟨seed, m₀, I, hm₀, hI, hδle, hinit, hpos, hbud⟩ := h1
    exact hδle.trans (minimal_seed_discrete_reciprocal_gap seed hm₀ hI hinit hpos hbud).2.1
  · obtain ⟨seed, lam, lam_color, resp_frac, hnn, hbal, hres, hspec⟩ := h2
    exact (minimal_seed_signed_response_gap seed lam lam_color resp_frac hnn hbal hres hspec).2
  · obtain ⟨Nbox, Rbox, c, t₀, m, a, τ, hLaw, ht₀, hm, hcost, ha, hτ, htime, htrace, hδle⟩ := h3
    exact hδle.trans (hLaw.physical_sharp ht₀ hm hcost ha htime S.nonneg htrace)

/-- **Theorem 4 (Minimal-Seed Continuum Sector Mass Gap — Zero Heavy Axioms)**:
On ANY continuum Hilbert sector `S : ContinuumTarget.Sector H` (requiring ONLY the Hilbert space,
vacuum, Euclidean semigroup, and a dense-span set `P : Set H` of probes — e.g., OpenAI's separated
Euclidean point words), if every nontrivial centered probe `x ∈ P` satisfies
`PhysicalMechanismCertifies (detector S hx) δ` (`δ > 0`), then `S.HasGap δ` and `S.OpenGap δ`! -/
theorem minimal_seed_sector_hasGap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H))
    {δ : ℝ} (hδ : 0 < δ)
    (hcert : ∀ x ∈ P, ∀ hx : S.center x ≠ 0,
      PhysicalMechanismCertifies (YMMassGap.Vacuum.detector S hx) δ) :
    S.HasGap δ ∧ S.OpenGap δ := by
  have hhas : S.HasGap δ :=
    (YMMassGap.Vacuum.gap_iff S hd).mpr ⟨hδ, fun x hxP hx0 =>
      edge_ge_of_physical_cert (hcert x hxP hx0)⟩
  exact ⟨hhas, S.gap_iff_open.mp hhas⟩

/-- **Theorem 5 (Minimal-Seed Upgrade to `YMMassGap.Final.AtMass`)**:
On any continuum theory `Q : ContinuumTarget.Theory Ref` with a dense-span probe set `P`,
certifying each centered probe via `PhysicalMechanismCertifies` across `MinimalRatioSeed`
immediately certifies `YMMassGap.Final.AtMass Q m` with `δ ≤ m`. -/
theorem minimal_seed_to_final_atMass
    {g : Gauge} {Ref : Reference g} (Q : Theory Ref)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {δ : ℝ} (hδ : 0 < δ)
    (hcert : ∀ x ∈ P, ∀ hx : Q.sector.center x ≠ 0,
      PhysicalMechanismCertifies (YMMassGap.Vacuum.detector Q.sector hx) δ) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  YMMassGap.Final.lower_bound Q (minimal_seed_sector_hasGap Q.sector hd hδ hcert).2

/-! ### 5. Anti-Tautology / IR-Neutrality Witness (Gapless Spectrum Passes `MinimalRatioSeed`) -/

/-- Explicit **gapless** continuum spectrum `μ = Leb|_{E > 0}` (`S.edge = 0`, `D(t) = 1/t`,
`M(t) = 1/t`, `Φ(t) = 1 ∉ L¹`). -/
def gaplessPowerSpectrum : Spectrum where
  μ := volume.restrict (Ioi (0 : ℝ))
  edge := 0
  cut := 0
  cut_nonneg := le_rfl
  nonneg := le_rfl
  lower := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun E hE => le_of_lt hE
  thick := fun B hB => by
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  finite := fun t ht => by
    have h := integrableOn_exp_mul_Ioi (a := -t) (by linarith) (0 : ℝ)
    simpa [IntegrableOn] using h

lemma gaplessPowerSpectrum_D {t : ℝ} (ht : 0 < t) :
    gaplessPowerSpectrum.D t = 1 / t := by
  unfold Spectrum.D gaplessPowerSpectrum
  dsimp only
  have hderiv : ∀ E ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-t * x) / t) (Real.exp (-t * E)) E := by
    intro E _
    have h1 : HasDerivAt (fun x : ℝ => -t * x) (-t) E := by
      simpa using (hasDerivAt_id E).const_mul (-t)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-t * x)) (Real.exp (-t * E) * (-t)) E := h1.exp
    have h3 := (h2.neg).div_const t
    convert h3 using 1
    field_simp [ht.ne']
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-t * x) / t) atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => -t * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp := Real.tendsto_exp_atBot.comp hlin
    simpa using (hexp.neg).div_const t
  have hint : IntegrableOn (fun E : ℝ => Real.exp (-t * E)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (a := -t) (by linarith) (0 : ℝ)
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg] at heval
  exact heval

/-- Explicit discrete bare-lattice reflection-positive law `D_n(k) = Z_n / ((k + 1) * a_n)`
with **arbitrary divergent multiplicative field renormalization `Z_n > 0`**. -/
def gaplessLatticeLaw (a Z : ℝ) (ha : 0 < a) (hZ : 0 < Z) : DiscreteLatticeLaw where
  a := a
  a_pos := ha
  D := fun k => Z / (((k + 1 : ℕ) : ℝ) * a)
  D_pos := fun k => by positivity
  log_convex := fun k => by
    have h1 : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) * a) := by positivity
    have h2 : (0 : ℝ) < (((k + 2 : ℕ) : ℝ) * a) := by positivity
    have h3 : (0 : ℝ) < (((k + 3 : ℕ) : ℝ) * a) := by positivity
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h3)]
    have hcast : ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hsq : 0 ≤ Z ^ 2 * a ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcast hsq
    nlinarith [show Z ^ 2 * (((k + 1 : ℕ) : ℝ) * a * (((k + 3 : ℕ) : ℝ) * a)) =
        Z ^ 2 * a ^ 2 * (((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) by ring,
      show Z * Z * (((k + 2 : ℕ) : ℝ) * a) ^ 2 =
        Z ^ 2 * a ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2 by ring]

/-- **Theorem 6 (Formal IR-Neutrality / Anti-Tautology Guarantee)**:
For ANY sequence of divergent multiplicative field renormalizations `Z : ℕ → ℝ` (`Z n > 0`,
e.g. `Z n = (n + 1)^8 → ∞`), the **gapless** continuum spectrum `gaplessPowerSpectrum`
(`edge = 0`) admits a concrete `MinimalRatioSeed` built from `gaplessLatticeLaw`.
Therefore `MinimalRatioSeed` is strictly IR-neutral: it supplies ONLY UV/continuum ratio
existence and NEVER smuggles in a mass gap. -/
theorem minimal_seed_gapless_witness (Z : ℕ → ℝ) (hZ : ∀ n, 0 < Z n) :
    ∃ seed : MinimalRatioSeed gaplessPowerSpectrum,
      gaplessPowerSpectrum.edge = 0 ∧
      ∀ n, seed.L n = gaplessLatticeLaw (1 / ((n + 1 : ℕ) : ℝ)) (Z n)
        (by positivity) (hZ n) := by
  let a : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  have ha : ∀ n, 0 < a n := fun n => by unfold a; positivity
  let L : ℕ → DiscreteLatticeLaw := fun n => gaplessLatticeLaw (a n) (Z n) (ha n) (hZ n)
  let steps : ℝ → ℕ → ℕ := fun t n => ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊
  have hstep_pos : ∀ t ≥ (1 : ℝ), ∀ n,
      (((steps t n + 1 : ℕ) : ℝ) * a n) ≥ t ∧
      (((steps t n + 1 : ℕ) : ℝ) * a n) ≤ t + a n := by
    intro t ht n
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : t * ((n + 1 : ℕ) : ℝ) < ((steps t n : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((steps t n : ℕ) : ℝ) ≤ t * ((n + 1 : ℕ) : ℝ) :=
      Nat.floor_le (by positivity)
    have hmul : (((steps t n + 1 : ℕ) : ℝ) * a n) = (((steps t n : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      unfold a; push_cast; ring
    rw [hmul]
    constructor
    · rw [ge_iff_le, le_div_iff₀ hn]; linarith
    · rw [div_le_iff₀ hn]
      have ha1 : a n * ((n + 1 : ℕ) : ℝ) = 1 := by unfold a; field_simp [hn.ne']
      nlinarith
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    simpa [a, one_div, Nat.cast_add, Nat.cast_one] using hinv
  have hcoord_lim : ∀ t ≥ (1 : ℝ),
      Tendsto (fun n => (((steps t n + 1 : ℕ) : ℝ) * a n)) atTop (𝓝 t) := by
    intro t ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha_lim.const_add t)
      (fun n => (hstep_pos t ht n).1) (fun n => (hstep_pos t ht n).2)
  refine ⟨{
    T := 1
    T_gt_cut := by unfold gaplessPowerSpectrum; norm_num
    L := L
    steps := steps
    steps_mono := fun u hu n => Nat.floor_mono (mul_le_mul_of_nonneg_right hu (by positivity))
    time_conv := fun u hu => by
      have hdiff : ∀ n, (((steps u n - steps 1 n : ℕ) : ℝ) * (L n).a) =
          (((steps u n + 1 : ℕ) : ℝ) * a n) - (((steps 1 n + 1 : ℕ) : ℝ) * a n) := by
        intro n
        have hle : steps 1 n ≤ steps u n :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right hu (by positivity))
        have hLa : (L n).a = a n := rfl
        rw [hLa, Nat.cast_sub hle]
        push_cast; ring
      simp_rw [hdiff]
      exact (hcoord_lim u hu).sub (hcoord_lim 1 le_rfl)
    ratio_conv := fun u hu => by
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
      rw [gaplessPowerSpectrum_D hu_pos, gaplessPowerSpectrum_D zero_lt_one]
      have hsimp : (1 / u) / (1 / (1 : ℝ)) = 1 / u := by ring
      rw [hsimp]
      have hrat : ∀ n, (L n).D (steps u n) / (L n).D (steps 1 n) =
          (((steps 1 n + 1 : ℕ) : ℝ) * a n) / (((steps u n + 1 : ℕ) : ℝ) * a n) := by
        intro n
        simp only [L, gaplessLatticeLaw]
        have hZ0 : Z n ≠ 0 := (hZ n).ne'
        have hd1 : (((steps 1 n + 1 : ℕ) : ℝ) * a n) ≠ 0 := by positivity
        have hd2 : (((steps u n + 1 : ℕ) : ℝ) * a n) ≠ 0 := by positivity
        field_simp [hZ0, hd1, hd2]
      simp_rw [hrat]
      exact (hcoord_lim 1 le_rfl).div (hcoord_lim u hu) hu_pos.ne'
  }, rfl, fun _ => rfl⟩

end YMMassGap.QuantumRigidity.MinimalBridge
