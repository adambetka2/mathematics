module

public import ym_mass_gap.quantum_rigidity.su4_reflection_positivity

/-!
# Concrete 4D `SU(4)` Strong-Coupling Dobrushin Decay, Polyakov Confinement & Bare Reciprocal Budget

Establishes unconditional strong-coupling dynamical results directly on the **literal bare 4D `SU(4)`
Wilson Haar–Gibbs measure** (`Config4SU4 L T`, `configHaar4SU4 L T`, `wilsonAction4SU4 β`,
`wilsonExpect4SU4 L T β`), together with the iterated log-convexity upgrade into our bare-lattice
discrete reciprocal flexibility framework (`MinimalBridge.DiscreteLatticeLaw`):

1. **General `SU(4)` Finite-Graph Dobrushin Contraction (`dobrushin_cov_exp_decay_su4`)**:
   Single-link conditional expectation `singleLinkCondSU4`, oscillation update `dobrushinUpdate`,
   Lyapunov monotonicity, and greedy sweep on `(E → SU4, piHaarSU4 E)`.
2. **Unconditional 4D `SU(4)` Strong-Coupling Uniform-in-Volume Exponential Decay
   (`wilson4DSU4_strong_coupling_decay`)**:
   For ALL periodic lattice sizes `L, T ≥ 1`, ALL couplings `0 < β < 1 / 72`, and ALL bounded
   measurable observables `F, G : Config4SU4 L T → ℝ` supported on `A, B : Finset (Link4 L T)`:
   `|wilsonCov4SU4 L T β F G| ≤ (∑ e ∈ A, v e) * oscG * exp(-(-log(72 β)) * dist(A, B))`,
   with volume-independent decay rate `Δ(β) = -log(72 β) > 0`.
3. **Exact `ℤ₄` Center Symmetry & Polyakov-Loop Confinement on 4D `SU(4)`**:
   - `wilson4DSU4_polyakov_zero`: `𝔼[normTrace(P_x)] = 0` for ALL `L, T ≥ 1` and ALL `β : ℝ`
     (proved via the exact `ℤ₄` center flip `su4Center 2 = -I₄ ∈ Z(SU(4))` on time slice `t = 0`);
   - `wilson4DSU4_polyakov_two_point_decay`: uniform-in-volume exponential decay of two-point
     Polyakov-loop correlations at rate `-log(72 β) > 0` for all `0 < β < 1 / 72`.
4. **Iterated Log-Convexity Upgrade & Finite Bare Discrete Reciprocal Flexibility Budget**:
   - `discrete_law_exp_decay_implies_stepFlex_ge`: for ANY `L : MinimalBridge.DiscreteLatticeLaw`,
     any exponential envelope `L.D k ≤ C * exp(-Δ * (k * L.a))` (`C > 0, Δ > 0`) upgrades by
     monotonicity of `stepFlex` to the sharp constant-free one-step bound `Δ ≤ L.stepFlex k` for
     EVERY `k : ℕ`, with exact uniform finite bare reciprocal budget
     `∑_{k=K₀}^{K-1} φ(k) ≤ 1 / Δ - 1 / L.stepFlex K₀ < 1 / Δ`.
   - `su4_strong_coupling_bare_reciprocal_budget`: instantiates this directly on our concrete bare
     4D `SU(4)` transfer-operator law `su4BareDiscreteLatticeLaw`, crossing the `1/1000` thermal
     defect threshold at explicit horizon `t₀ > log 1000 / (-log(72 β))`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators
open MeasureTheory Real Set Filter Topology
open YMMassGap
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.SU4RP
open YMMassGap.QuantumRigidity.MinimalBridge

namespace YMMassGap.QuantumRigidity.SU4StrongCoupling

/-! ### 1. General Finite-Graph Dobrushin Contraction on `(E → SU4, piHaarSU4 E)` -/

/-- Measurable equivalence splitting off a single link coordinate `e` from `E → SU4`. -/
def piUpdateEquivSU4 {E : Type*} [DecidableEq E] (e : E) :
    (E → SU4) ≃ᵐ ({ e' // e' ≠ e } → SU4) × SU4 where
  toFun U := (fun x => U x.1, U e)
  invFun p e' := if h : e' = e then p.2 else p.1 ⟨e', h⟩
  left_inv U := by
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨e', h⟩; simp [h]
    · simp
  measurable_toFun :=
    (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1).prodMk (measurable_pi_apply e)
  measurable_invFun := measurable_pi_iff.mpr fun e' => by
    change Measurable (fun p : ({ e' // e' ≠ e } → SU4) × SU4 =>
      if h : e' = e then p.2 else p.1 ⟨e', h⟩)
    by_cases h : e' = e
    · simp only [h, ↓reduceDIte]
      exact measurable_snd
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e', h⟩ : { e' // e' ≠ e })).comp measurable_fst

lemma piUpdateEquivSU4_symm_update {E : Type*} [DecidableEq E] (e : E)
    (Urest : { e' // e' ≠ e } → SU4) (u v : SU4) :
    Function.update ((piUpdateEquivSU4 e).symm (Urest, u)) e v =
      (piUpdateEquivSU4 e).symm (Urest, v) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [piUpdateEquivSU4]
  · simp [Function.update, piUpdateEquivSU4, h]

lemma measurePreserving_piUpdateEquivSU4 {E : Type*} [Fintype E] [DecidableEq E] (e : E) :
    MeasurePreserving (piUpdateEquivSU4 e) (piHaarSU4 E)
      ((piHaarSU4 { e' // e' ≠ e }).prod haarSU4) := by
  have hsymm : MeasurePreserving (piUpdateEquivSU4 e).symm
      ((piHaarSU4 { e' // e' ≠ e }).prod haarSU4) (piHaarSU4 E) := by
    refine ⟨(piUpdateEquivSU4 e).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piUpdateEquivSU4 e).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (piUpdateEquivSU4 e).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun x : { e' // e' ≠ e } => s x.1)) ×ˢ (s e) := by
      ext ⟨Urest, u⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        piUpdateEquivSU4]
      constructor
      · intro h
        refine ⟨fun ⟨e', he'⟩ => ?_, ?_⟩
        · simpa [he'] using h e'
        · simpa using h e
      · rintro ⟨h1, h2⟩ e'
        by_cases he' : e' = e
        · subst he'; simpa using h2
        · simpa [he'] using h1 ⟨e', he'⟩
    rw [hpre, Measure.prod_prod, piHaarSU4, Measure.pi_pi]
    have hprod : (∏ x : { e' // e' ≠ e }, haarSU4 (s x.1)) * haarSU4 (s e) =
        ∏ e' : E, haarSU4 (s e') := by
      rw [mul_comm]
      exact (Fintype.prod_eq_mul_prod_subtype_ne (fun e' => haarSU4 (s e')) e).symm
    exact hprod
  exact hsymm.symm

lemma integral_piHaarSU4_update {E : Type*} [Fintype E] [DecidableEq E] (e : E)
    {H : (E → SU4) → ℝ} (hH_meas : Measurable H) (hH_bd : ∃ M : ℝ, ∀ U, |H U| ≤ M) :
    ∫ U, H U ∂piHaarSU4 E =
      ∫ Urest, (∫ u, H ((piUpdateEquivSU4 e).symm (Urest, u)) ∂haarSU4)
        ∂piHaarSU4 { e' // e' ≠ e } := by
  have hcomp := (measurePreserving_piUpdateEquivSU4 e).symm.integral_comp' (g := H)
  rw [← hcomp]
  rcases hH_bd with ⟨M, hM⟩
  have hint : Integrable (fun p : ({ e' // e' ≠ e } → SU4) × SU4 =>
      H ((piUpdateEquivSU4 e).symm p)) ((piHaarSU4 { e' // e' ≠ e }).prod haarSU4) :=
    Integrable.of_bound
      (hH_meas.comp (piUpdateEquivSU4 e).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM _)
  exact integral_prod _ hint

/-- Coordinatewise oscillation bound `|F U - F V| ≤ v e` whenever `U, V : E → SU4` differ only at `e`. -/
def IsLinkLipSU4 {E : Type*} (F : (E → SU4) → ℝ) (v : E → ℝ) : Prop :=
  (∀ e, 0 ≤ v e) ∧
  ∀ (U V : E → SU4) (e : E), (∀ e', e' ≠ e → U e' = V e') → |F U - F V| ≤ v e

lemma IsLinkLipSU4.abs_sub_le_finset {E : Type*} [DecidableEq E] {F : (E → SU4) → ℝ} {v : E → ℝ}
    (hF : IsLinkLipSU4 F v) (s : Finset E) :
    ∀ U V : E → SU4, (∀ e, e ∉ s → U e = V e) → |F U - F V| ≤ ∑ e ∈ s, v e := by
  induction s using Finset.induction_on with
  | empty =>
    intro U V hUV
    have heq : U = V := funext fun e => hUV e (Finset.notMem_empty e)
    simp [heq]
  | @insert a s ha ih =>
    intro U V hUV
    let W : E → SU4 := Function.update U a (V a)
    have hUW : |F U - F W| ≤ v a :=
      hF.2 U W a fun e' he' => by simp [W, he']
    have hWV : |F W - F V| ≤ ∑ e ∈ s, v e := by
      refine ih W V fun e he => ?_
      by_cases hea : e = a
      · subst hea; simp [W]
      · simp only [W, Function.update_of_ne hea]
        exact hUV e (by simp [hea, he])
    rw [Finset.sum_insert ha]
    calc
      |F U - F V| = |(F U - F W) + (F W - F V)| := by ring_nf
      _ ≤ |F U - F W| + |F W - F V| := abs_add_le _ _
      _ ≤ v a + ∑ e ∈ s, v e := add_le_add hUW hWV

lemma IsLinkLipSU4.abs_sub_le {E : Type*} [Fintype E] [DecidableEq E] {F : (E → SU4) → ℝ}
    {v : E → ℝ} (hF : IsLinkLipSU4 F v) (U V : E → SU4) :
    |F U - F V| ≤ ∑ e : E, v e :=
  hF.abs_sub_le_finset Finset.univ U V fun e he => (he (Finset.mem_univ e)).elim

lemma IsLinkLipSU4.of_support_bound {E : Type*} [DecidableEq E] {F : (E → SU4) → ℝ}
    (A : Finset E) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ U, |F U| ≤ M)
    (hdep : ∀ U V, (∀ e ∈ A, U e = V e) → F U = F V) :
    IsLinkLipSU4 F (fun e => if e ∈ A then 2 * M else 0) := by
  refine ⟨fun e => by dsimp only; split_ifs <;> linarith, fun U V e hUV => ?_⟩
  by_cases he : e ∈ A
  · simp only [he, ↓reduceIte]
    calc |F U - F V| ≤ |F U| + |F V| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbd U) (hbd V)
      _ = 2 * M := by ring
  · simp only [he, ↓reduceIte]
    have heq : F U = F V := hdep U V fun e' he' => hUV e' (fun h => he (h ▸ he'))
    simp [heq]

/-- General Gibbs weight `exp(S U)` on `E → SU4`. -/
def gibbsWeightSU4 {E : Type*} (S : (E → SU4) → ℝ) (U : E → SU4) : ℝ :=
  Real.exp (S U)

/-- General Gibbs partition function `Z(S) = ∫ exp(S U) dU` on `E → SU4`. -/
def gibbsPartitionSU4 {E : Type*} [Fintype E] (S : (E → SU4) → ℝ) : ℝ :=
  ∫ U, gibbsWeightSU4 S U ∂piHaarSU4 E

/-- General Gibbs expectation `𝔼_S[F]` on `E → SU4`. -/
def gibbsExpectSU4 {E : Type*} [Fintype E] (S : (E → SU4) → ℝ) (F : (E → SU4) → ℝ) : ℝ :=
  (gibbsPartitionSU4 S)⁻¹ * ∫ U, F U * gibbsWeightSU4 S U ∂piHaarSU4 E

/-- General Gibbs covariance `Cov_S(F, G) = 𝔼_S[F G] - 𝔼_S[F] 𝔼_S[G]` on `E → SU4`. -/
def gibbsCovSU4 {E : Type*} [Fintype E] (S : (E → SU4) → ℝ) (F G : (E → SU4) → ℝ) : ℝ :=
  gibbsExpectSU4 S (fun U => F U * G U) - gibbsExpectSU4 S F * gibbsExpectSU4 S G

lemma integrable_gibbsWeightSU4 {E : Type*} [Fintype E] {S : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) :
    Integrable (gibbsWeightSU4 S) (piHaarSU4 E) := by
  rcases hS_bd with ⟨B, hB⟩
  refine Integrable.of_bound (Real.continuous_exp.measurable.comp hS_meas).aestronglyMeasurable
    (Real.exp B) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, gibbsWeightSU4, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U))

lemma integrable_mul_gibbsWeightSU4 {E : Type*} [Fintype E] {S F : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M) :
    Integrable (fun U => F U * gibbsWeightSU4 S U) (piHaarSU4 E) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨M, hM⟩
  refine Integrable.of_bound
    (hF_meas.mul (Real.continuous_exp.measurable.comp hS_meas)).aestronglyMeasurable
    (max M 0 * Real.exp B) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, gibbsWeightSU4, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hM U).trans (le_max_left _ _))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
    (Real.exp_pos _).le (le_max_right _ _)

lemma gibbsPartitionSU4_pos {E : Type*} [Fintype E] {S : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) :
    0 < gibbsPartitionSU4 S := by
  rcases hS_bd with ⟨B, hB⟩
  have hlo : ∀ U, Real.exp (-B) ≤ gibbsWeightSU4 S U := fun U =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (hB U))
  have hint := integrable_gibbsWeightSU4 hS_meas ⟨B, hB⟩
  have hle : ∫ _ : E → SU4, Real.exp (-B) ∂piHaarSU4 E ≤ gibbsPartitionSU4 S :=
    integral_mono (integrable_const _) hint hlo
  have hc : ∫ _ : E → SU4, Real.exp (-B) ∂piHaarSU4 E = Real.exp (-B) := by simp
  rw [hc] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma gibbsExpectSU4_const {E : Type*} [Fintype E] {S : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) (c : ℝ) :
    gibbsExpectSU4 S (fun _ => c) = c := by
  unfold gibbsExpectSU4
  rw [integral_const_mul]
  change (gibbsPartitionSU4 S)⁻¹ * (c * gibbsPartitionSU4 S) = c
  field_simp [ne_of_gt (gibbsPartitionSU4_pos hS_meas hS_bd)]

lemma gibbsExpectSU4_sub {E : Type*} [Fintype E] {S F G : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hG_meas : Measurable G) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M) :
    gibbsExpectSU4 S (fun U => F U - G U) = gibbsExpectSU4 S F - gibbsExpectSU4 S G := by
  unfold gibbsExpectSU4
  have h1 : (fun U => (F U - G U) * gibbsWeightSU4 S U) =
      fun U => F U * gibbsWeightSU4 S U - G U * gibbsWeightSU4 S U := by
    funext U; ring
  rw [h1, integral_sub (integrable_mul_gibbsWeightSU4 hS_meas hS_bd hF_meas hF_bd)
    (integrable_mul_gibbsWeightSU4 hS_meas hS_bd hG_meas hG_bd), mul_sub]

lemma gibbsExpectSU4_const_mul {E : Type*} [Fintype E] {S F : (E → SU4) → ℝ} (c : ℝ) :
    gibbsExpectSU4 S (fun U => c * F U) = c * gibbsExpectSU4 S F := by
  unfold gibbsExpectSU4
  have h1 : (fun U => c * F U * gibbsWeightSU4 S U) =
      fun U => c * (F U * gibbsWeightSU4 S U) := by funext U; ring
  rw [h1, integral_const_mul]; ring

lemma abs_gibbsExpectSU4_le {E : Type*} [Fintype E] {S F : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    |gibbsExpectSU4 S F| ≤ M := by
  have hZ : 0 < gibbsPartitionSU4 S := gibbsPartitionSU4_pos hS_meas hS_bd
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
  unfold gibbsExpectSU4
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  have hint_abs : Integrable (fun U => |F U * gibbsWeightSU4 S U|) (piHaarSU4 E) :=
    (integrable_mul_gibbsWeightSU4 hS_meas hS_bd hF_meas ⟨M, hM⟩).abs
  have hint_M : Integrable (fun U => M * gibbsWeightSU4 S U) (piHaarSU4 E) :=
    (integrable_gibbsWeightSU4 hS_meas hS_bd).const_mul M
  have hle : |∫ U, F U * gibbsWeightSU4 S U ∂piHaarSU4 E| ≤ M * gibbsPartitionSU4 S := by
    calc
      |∫ U, F U * gibbsWeightSU4 S U ∂piHaarSU4 E|
          ≤ ∫ U, |F U * gibbsWeightSU4 S U| ∂piHaarSU4 E := abs_integral_le_integral_abs
      _ ≤ ∫ U, M * gibbsWeightSU4 S U ∂piHaarSU4 E :=
          integral_mono hint_abs hint_M fun U => by
            rw [abs_mul, gibbsWeightSU4, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hM U) (Real.exp_pos _).le
      _ = M * gibbsPartitionSU4 S := integral_const_mul M _
  calc
    (gibbsPartitionSU4 S)⁻¹ * |∫ U, F U * gibbsWeightSU4 S U ∂piHaarSU4 E|
        ≤ (gibbsPartitionSU4 S)⁻¹ * (M * gibbsPartitionSU4 S) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZ).le
    _ = M := by field_simp [ne_of_gt hZ]

lemma gibbsExpectSU4_sub_le_of_osc {E : Type*} [Fintype E] {S F : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    {osc : ℝ} (hosc : ∀ U V, |F U - F V| ≤ osc) (U : E → SU4) :
    |F U - gibbsExpectSU4 S F| ≤ osc := by
  have heq : F U - gibbsExpectSU4 S F = gibbsExpectSU4 S (fun V => F U - F V) := by
    rw [gibbsExpectSU4_sub hS_meas hS_bd measurable_const ⟨|F U|, fun _ => le_rfl⟩ hF_meas hF_bd,
      gibbsExpectSU4_const hS_meas hS_bd]
  rw [heq]
  exact abs_gibbsExpectSU4_le hS_meas hS_bd (measurable_const.sub hF_meas) (hosc U)

lemma gibbsCovSU4_eq_expect_centered {E : Type*} [Fintype E] {S F G : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hG_meas : Measurable G) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (c : ℝ) :
    gibbsCovSU4 S F G =
      gibbsExpectSU4 S (fun U => (F U - c) * (G U - gibbsExpectSU4 S G)) := by
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  let mG := gibbsExpectSU4 S G
  have h1 : (fun U => (F U - c) * (G U - mG)) =
      fun U => (F U * G U - mG * F U) - (c * G U - c * mG) := by funext U; ring
  have hFG_le : ∀ U, |F U * G U| ≤ max MF 0 * max MG 0 := fun U => by
    rw [abs_mul]
    exact mul_le_mul ((hMF U).trans (le_max_left _ _)) ((hMG U).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hFG_bd : ∃ M : ℝ, ∀ U, |F U * G U| ≤ M := ⟨max MF 0 * max MG 0, hFG_le⟩
  have hmGF_bd : ∃ M : ℝ, ∀ U, |mG * F U| ≤ M :=
    ⟨|mG| * max MF 0, fun U => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMF U).trans (le_max_left _ _)) (abs_nonneg _)⟩
  have hcG_bd : ∃ M : ℝ, ∀ U, |c * G U| ≤ M :=
    ⟨|c| * max MG 0, fun U => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMG U).trans (le_max_left _ _)) (abs_nonneg _)⟩
  have h1_bd : ∃ M : ℝ, ∀ U, |F U * G U - mG * F U| ≤ M :=
    ⟨max MF 0 * max MG 0 + |mG| * max MF 0, fun U =>
      (abs_sub _ _).trans (add_le_add (hFG_le U) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMF U).trans (le_max_left _ _)) (abs_nonneg _)))⟩
  have h2_bd : ∃ M : ℝ, ∀ U, |c * G U - c * mG| ≤ M :=
    ⟨|c| * max MG 0 + |c * mG|, fun U =>
      (abs_sub _ _).trans (add_le_add (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMG U).trans (le_max_left _ _)) (abs_nonneg _))
        le_rfl)⟩
  have hm1 : Measurable (fun U => F U * G U) := hF_meas.mul hG_meas
  have hm2 : Measurable (fun U => mG * F U) := measurable_const.mul hF_meas
  have hm3 : Measurable (fun U => c * G U) := measurable_const.mul hG_meas
  have hm12 : Measurable (fun U => F U * G U - mG * F U) := hm1.sub hm2
  have hm34 : Measurable (fun U => c * G U - c * mG) := hm3.sub measurable_const
  rw [h1,
    gibbsExpectSU4_sub hS_meas hS_bd hm12 h1_bd hm34 h2_bd,
    gibbsExpectSU4_sub hS_meas hS_bd hm1 hFG_bd hm2 hmGF_bd,
    gibbsExpectSU4_sub hS_meas hS_bd hm3 hcG_bd measurable_const ⟨|c * mG|, fun _ => le_rfl⟩,
    gibbsExpectSU4_const_mul, gibbsExpectSU4_const_mul, gibbsExpectSU4_const hS_meas hS_bd]
  dsimp only [gibbsCovSU4, mG]
  ring

/-- Single-link conditional partition function `Z_e(U) = ∫ exp(S(U[e ↦ u])) du` on `SU(4)`. -/
def singleLinkZSU4 {E : Type*} [DecidableEq E] (S : (E → SU4) → ℝ) (e : E) (U : E → SU4) : ℝ :=
  ∫ u : SU4, Real.exp (S (Function.update U e u)) ∂haarSU4

/-- Single-link conditional expectation operator `(Γ_e F)(U) = 𝔼_S[F | U_{e' ≠ e}]` on `SU(4)`. -/
def singleLinkCondSU4 {E : Type*} [DecidableEq E] (S : (E → SU4) → ℝ) (e : E)
    (F : (E → SU4) → ℝ) (U : E → SU4) : ℝ :=
  (singleLinkZSU4 S e U)⁻¹ *
    ∫ u : SU4, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂haarSU4

lemma measurable_update_prod_su4 {E : Type*} [DecidableEq E] (e : E) :
    Measurable (fun p : (E → SU4) × SU4 => Function.update p.1 e p.2) := by
  refine measurable_pi_iff.mpr fun e' => ?_
  by_cases h : e' = e
  · subst h; simpa [Function.update] using measurable_snd
  · simpa [Function.update, h] using
      show Measurable (fun p : (E → SU4) × SU4 => p.1 e') from
        (measurable_pi_apply e').comp measurable_fst

lemma singleLinkZSU4_pos {E : Type*} [DecidableEq E] {S : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) (e : E) (U : E → SU4) :
    0 < singleLinkZSU4 S e U := by
  rcases hS_bd with ⟨B, hB⟩
  have hupd : Measurable (fun u : SU4 => Function.update U e u) :=
    (measurable_update_prod_su4 e).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun u : SU4 => Real.exp (S (Function.update U e u))) haarSU4 :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hle : ∫ _ : SU4, Real.exp (-B) ∂haarSU4 ≤ singleLinkZSU4 S e U :=
    integral_mono (integrable_const _) hint fun u =>
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hB _))
  have hc : ∫ _ : SU4, Real.exp (-B) ∂haarSU4 = Real.exp (-B) := by simp
  rw [hc] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma measurable_singleLinkZSU4 {E : Type*} [DecidableEq E] {S : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (e : E) : Measurable (singleLinkZSU4 S e) := by
  have hsm : StronglyMeasurable
      (fun p : (E → SU4) × SU4 => Real.exp (S (Function.update p.1 e p.2))) :=
    (Real.continuous_exp.measurable.comp (hS_meas.comp (measurable_update_prod_su4 e))).stronglyMeasurable
  exact (hsm.integral_prod_right' (ν := haarSU4)).measurable

lemma measurable_singleLinkCondSU4 {E : Type*} [DecidableEq E] {S F : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hF_meas : Measurable F) (e : E) :
    Measurable (singleLinkCondSU4 S e F) := by
  unfold singleLinkCondSU4
  have hnum : StronglyMeasurable
      (fun p : (E → SU4) × SU4 =>
        F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    ((hF_meas.comp (measurable_update_prod_su4 e)).mul
      (Real.continuous_exp.measurable.comp
        (hS_meas.comp (measurable_update_prod_su4 e)))).stronglyMeasurable
  exact (measurable_singleLinkZSU4 hS_meas e).inv.mul
    (hnum.integral_prod_right' (ν := haarSU4)).measurable

lemma abs_singleLinkCondSU4_le {E : Type*} [DecidableEq E] {S F : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) (e : E) (U : E → SU4) :
    |singleLinkCondSU4 S e F U| ≤ M := by
  rcases hS_bd with ⟨B, hB⟩
  have hZ : 0 < singleLinkZSU4 S e U := singleLinkZSU4_pos hS_meas ⟨B, hB⟩ e U
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM U)
  have hupd : Measurable (fun u : SU4 => Function.update U e u) :=
    (measurable_update_prod_su4 e).comp (measurable_const.prodMk measurable_id)
  have hint_w : Integrable (fun u : SU4 => Real.exp (S (Function.update U e u))) haarSU4 :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hint_fw : Integrable
      (fun u : SU4 => F (Function.update U e u) * Real.exp (S (Function.update U e u))) haarSU4 :=
    Integrable.of_bound
      ((hF_meas.comp hupd).mul
        (Real.continuous_exp.measurable.comp (hS_meas.comp hupd))).aestronglyMeasurable
      (M * Real.exp B) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hM _) (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
          (Real.exp_pos _).le hM_nn)
  unfold singleLinkCondSU4
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  have hle : |∫ u, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂haarSU4| ≤
      M * singleLinkZSU4 S e U := by
    calc
      |∫ u, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂haarSU4|
          ≤ ∫ u, |F (Function.update U e u) * Real.exp (S (Function.update U e u))| ∂haarSU4 :=
            abs_integral_le_integral_abs
      _ ≤ ∫ u, M * Real.exp (S (Function.update U e u)) ∂haarSU4 :=
          integral_mono hint_fw.abs (hint_w.const_mul M) fun u => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
      _ = M * singleLinkZSU4 S e U := integral_const_mul M _
  calc
    (singleLinkZSU4 S e U)⁻¹ *
        |∫ u, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂haarSU4|
        ≤ (singleLinkZSU4 S e U)⁻¹ * (M * singleLinkZSU4 S e U) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZ).le
    _ = M := by field_simp [ne_of_gt hZ]

lemma singleLinkCondSU4_update_indep {E : Type*} [DecidableEq E]
    (S : (E → SU4) → ℝ) (e : E) (F : (E → SU4) → ℝ) (U : E → SU4) (u : SU4) :
    singleLinkCondSU4 S e F (Function.update U e u) = singleLinkCondSU4 S e F U := by
  unfold singleLinkCondSU4 singleLinkZSU4
  simp only [Function.update_idem]

lemma gibbsExpectSU4_singleLinkCond_mul {E : Type*} [Fintype E] [DecidableEq E]
    {S F G : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (e : E) (hG_indep : ∀ U u, G (Function.update U e u) = G U) :
    gibbsExpectSU4 S (fun U => singleLinkCondSU4 S e F U * G U) =
      gibbsExpectSU4 S (fun U => F U * G U) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  have hMG_nn : 0 ≤ MG := (abs_nonneg _).trans (hMG (fun _ => 1))
  unfold gibbsExpectSU4
  congr 1
  have hH1_meas : Measurable (fun U => singleLinkCondSU4 S e F U * G U * gibbsWeightSU4 S U) :=
    ((measurable_singleLinkCondSU4 hS_meas hF_meas e).mul hG_meas).mul
      (Real.continuous_exp.measurable.comp hS_meas)
  have hH1_bd : ∃ M : ℝ, ∀ U, |singleLinkCondSU4 S e F U * G U * gibbsWeightSU4 S U| ≤ M :=
    ⟨MF * MG * Real.exp B, fun U => by
      rw [abs_mul, abs_mul, gibbsWeightSU4, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
        (Real.exp_pos _).le (mul_nonneg hMF_nn hMG_nn)
      exact mul_le_mul (abs_singleLinkCondSU4_le hS_meas ⟨B, hB⟩ hF_meas hMF e U)
        (hMG U) (abs_nonneg _) hMF_nn⟩
  have hH2_meas : Measurable (fun U => F U * G U * gibbsWeightSU4 S U) :=
    (hF_meas.mul hG_meas).mul (Real.continuous_exp.measurable.comp hS_meas)
  have hH2_bd : ∃ M : ℝ, ∀ U, |F U * G U * gibbsWeightSU4 S U| ≤ M :=
    ⟨MF * MG * Real.exp B, fun U => by
      rw [abs_mul, abs_mul, gibbsWeightSU4, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (mul_le_mul (hMF U) (hMG U) (abs_nonneg _) hMF_nn)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
        (Real.exp_pos _).le (mul_nonneg hMF_nn hMG_nn)⟩
  rw [integral_piHaarSU4_update e hH1_meas hH1_bd, integral_piHaarSU4_update e hH2_meas hH2_bd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Urest => ?_)
  let U0 : E → SU4 := (piUpdateEquivSU4 e).symm (Urest, 1)
  have hupd_eq : ∀ u : SU4, (piUpdateEquivSU4 e).symm (Urest, u) = Function.update U0 e u :=
    fun u => (piUpdateEquivSU4_symm_update e Urest 1 u).symm
  simp_rw [hupd_eq, singleLinkCondSU4_update_indep, hG_indep]
  have hconst : (fun u : SU4 => singleLinkCondSU4 S e F U0 * G U0 *
      gibbsWeightSU4 S (Function.update U0 e u)) =
      fun u => (singleLinkCondSU4 S e F U0 * G U0) * Real.exp (S (Function.update U0 e u)) := rfl
  rw [hconst, integral_const_mul]
  change (singleLinkCondSU4 S e F U0 * G U0) * singleLinkZSU4 S e U0 =
    ∫ u, F (Function.update U0 e u) * G U0 * Real.exp (S (Function.update U0 e u)) ∂haarSU4
  have hZ : singleLinkZSU4 S e U0 ≠ 0 := ne_of_gt (singleLinkZSU4_pos hS_meas ⟨B, hB⟩ e U0)
  have hmul : (fun u : SU4 => F (Function.update U0 e u) * G U0 *
      Real.exp (S (Function.update U0 e u))) =
      fun u => G U0 * (F (Function.update U0 e u) * Real.exp (S (Function.update U0 e u))) := by
    funext u; ring
  rw [hmul, integral_const_mul]
  unfold singleLinkCondSU4
  field_simp [hZ]

lemma gibbsExpectSU4_singleLinkCond {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU4) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (e : E) :
    gibbsExpectSU4 S (singleLinkCondSU4 S e F) = gibbsExpectSU4 S F := by
  have h := gibbsExpectSU4_singleLinkCond_mul (G := fun _ => (1 : ℝ))
    hS_meas hS_bd hF_meas hF_bd measurable_const ⟨1, fun _ => by norm_num⟩ e (fun _ _ => rfl)
  simpa using h

/-- Single-link Dobrushin variation bound at link `e` with interdependence matrix `C` on `SU(4)`. -/
def HasSingleLinkVarBoundSU4 {E : Type*} [DecidableEq E]
    (S : (E → SU4) → ℝ) (C : E → E → ℝ) (e : E) : Prop :=
  ∀ e' : E, e' ≠ e → ∀ U V : E → SU4,
    (∀ x, x ≠ e' → U x = V x) →
    ∃ c : ℝ, ∀ u : SU4,
      |(S (Function.update U e u) - S (Function.update V e u)) - c| ≤ C e e' / 2

/-- Single-link Dobrushin contraction bound on `(E → SU4)`. -/
lemma isLinkLipSU4_singleLinkCond {E : Type*} [DecidableEq E]
    {S F : (E → SU4) → ℝ} {C : E → E → ℝ} {v : E → ℝ} {e : E}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hF_lip : IsLinkLipSU4 F v)
    (hC_nn : ∀ e', 0 ≤ C e e')
    (hvar : HasSingleLinkVarBoundSU4 S C e) :
    IsLinkLipSU4 (singleLinkCondSU4 S e F) (dobrushinUpdate C e v) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨MF, hMF⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · dsimp only [dobrushinUpdate]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (hC_nn e') (hF_lip.1 e))
  · dsimp only [dobrushinUpdate]
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte]
      have hupd : ∀ u : SU4, Function.update U e u = Function.update V e u := fun u => by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCondSU4 singleLinkZSU4
      simp_rw [hupd]
      simp
    · simp only [he', ↓reduceIte]
      obtain ⟨c, hc⟩ := hvar e' he' U V hUV
      let δ : ℝ := C e e' / 2
      let w1 : SU4 → ℝ := fun u => Real.exp (S (Function.update U e u) - c)
      let w2 : SU4 → ℝ := fun u => Real.exp (S (Function.update V e u))
      let Z1 : ℝ := ∫ u, w1 u ∂haarSU4
      let Z2 : ℝ := ∫ u, w2 u ∂haarSU4
      have hupdU : Measurable (fun u : SU4 => Function.update U e u) :=
        (measurable_update_prod_su4 e).comp (measurable_const.prodMk measurable_id)
      have hupdV : Measurable (fun u : SU4 => Function.update V e u) :=
        (measurable_update_prod_su4 e).comp (measurable_const.prodMk measurable_id)
      have hw1_meas : Measurable w1 :=
        Real.continuous_exp.measurable.comp ((hS_meas.comp hupdU).sub measurable_const)
      have hw2_meas : Measurable w2 :=
        Real.continuous_exp.measurable.comp (hS_meas.comp hupdV)
      have hw1_int : Integrable w1 haarSU4 :=
        Integrable.of_bound hw1_meas.aestronglyMeasurable (Real.exp (B - c))
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
      have hw2_int : Integrable w2 haarSU4 :=
        Integrable.of_bound hw2_meas.aestronglyMeasurable (Real.exp B)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
      have hZ1_eq : Z1 = Real.exp (-c) * singleLinkZSU4 S e U := by
        dsimp only [Z1, w1, singleLinkZSU4]
        have h : (fun u => Real.exp (S (Function.update U e u) - c)) =
            fun u => Real.exp (-c) * Real.exp (S (Function.update U e u)) := by
          funext u; rw [← Real.exp_add]; congr 1; ring
        rw [h, integral_const_mul]
      have hZ1_pos : 0 < Z1 := by
        rw [hZ1_eq]; exact mul_pos (Real.exp_pos _) (singleLinkZSU4_pos hS_meas ⟨B, hB⟩ e U)
      have hZ2_pos : 0 < Z2 := singleLinkZSU4_pos hS_meas ⟨B, hB⟩ e V
      let p1 : SU4 → ℝ := fun u => Z1⁻¹ * w1 u
      let p2 : SU4 → ℝ := fun u => Z2⁻¹ * w2 u
      have hp1_int : Integrable p1 haarSU4 := hw1_int.const_mul Z1⁻¹
      have hp2_int : Integrable p2 haarSU4 := hw2_int.const_mul Z2⁻¹
      have hp1_sum : ∫ u, p1 u ∂haarSU4 = 1 := by
        dsimp only [p1]; rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ1_pos)]
      have hp2_sum : ∫ u, p2 u ∂haarSU4 = 1 := by
        dsimp only [p2]; rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ2_pos)]
      have hcondU : singleLinkCondSU4 S e F U = ∫ u, F (Function.update U e u) * p1 u ∂haarSU4 := by
        unfold singleLinkCondSU4
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [p1, w1]
        rw [hZ1_eq, mul_inv, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        have hpos : Real.exp (-c) ≠ 0 := ne_of_gt (Real.exp_pos _)
        field_simp [hpos]
      have hcondV : singleLinkCondSU4 S e F V = ∫ u, F (Function.update V e u) * p2 u ∂haarSU4 := by
        unfold singleLinkCondSU4
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [p2, w2, Z2, singleLinkZSU4]; ring
      have hw_hi : ∀ u, w1 u ≤ Real.exp δ * w2 u := fun u => by
        dsimp only [w1, w2]; rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h := (abs_le.mp (hc u)).2
        dsimp only [δ]; linarith
      have hw_lo : ∀ u, Real.exp (-δ) * w2 u ≤ w1 u := fun u => by
        dsimp only [w1, w2]; rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h := (abs_le.mp (hc u)).1
        dsimp only [δ]; linarith
      have hZ_hi : Z1 ≤ Real.exp δ * Z2 := by
        dsimp only [Z1, Z2]; rw [← integral_const_mul]
        exact integral_mono hw1_int (hw2_int.const_mul _) hw_hi
      have hp_ratio : ∀ u, Real.exp (-2 * δ) * p2 u ≤ p1 u := fun u => by
        dsimp only [p1, p2]
        have hinv : (Real.exp δ * Z2)⁻¹ ≤ Z1⁻¹ := inv_anti₀ hZ1_pos hZ_hi
        calc
          Real.exp (-2 * δ) * (Z2⁻¹ * w2 u)
              = (Real.exp (-δ) * Z2⁻¹) * (Real.exp (-δ) * w2 u) := by
                have h2 : Real.exp (-2 * δ) = Real.exp (-δ) * Real.exp (-δ) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [h2]; ring
          _ = (Real.exp δ * Z2)⁻¹ * (Real.exp (-δ) * w2 u) := by rw [mul_inv, Real.exp_neg]
          _ ≤ Z1⁻¹ * w1 u :=
                mul_le_mul hinv (hw_lo u) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  (inv_pos.mpr hZ1_pos).le
      let fU : SU4 → ℝ := fun u => F (Function.update U e u)
      let fV : SU4 → ℝ := fun u => F (Function.update V e u)
      have hfU_meas : Measurable fU := hF_meas.comp hupdU
      have hfV_meas : Measurable fV := hF_meas.comp hupdV
      have hint_U1 : Integrable (fun u => fU u * p1 u) haarSU4 :=
        Integrable.of_bound (hfU_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
          (MF * (Z1⁻¹ * Real.exp (B - c))) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
                (inv_pos.mpr hZ1_pos).le)
              (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hMF_nn)
      have hint_V1 : Integrable (fun u => fV u * p1 u) haarSU4 :=
        Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
          (MF * (Z1⁻¹ * Real.exp (B - c))) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
                (inv_pos.mpr hZ1_pos).le)
              (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hMF_nn)
      have hint_V2 : Integrable (fun u => fV u * p2 u) haarSU4 :=
        Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw2_meas)).aestronglyMeasurable
          (MF * (Z2⁻¹ * Real.exp B)) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
                (inv_pos.mpr hZ2_pos).le)
              (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _)).le hMF_nn)
      let m : ℝ := ∫ u, fV u * p2 u ∂haarSU4
      have hterm1 : |∫ u, (fU u - fV u) * p1 u ∂haarSU4| ≤ v e' := by
        have hsub : (fun u => (fU u - fV u) * p1 u) = fun u => fU u * p1 u - fV u * p1 u := by
          funext u; ring
        have hint : Integrable (fun u => (fU u - fV u) * p1 u) haarSU4 := by
          rw [hsub]; exact hint_U1.sub hint_V1
        calc
          |∫ u, (fU u - fV u) * p1 u ∂haarSU4|
              ≤ ∫ u, |(fU u - fV u) * p1 u| ∂haarSU4 := abs_integral_le_integral_abs
          _ ≤ ∫ u, v e' * p1 u ∂haarSU4 :=
              integral_mono hint.abs (hp1_int.const_mul (v e')) fun u => by
                have hp1_nn : 0 ≤ p1 u := mul_nonneg (inv_pos.mpr hZ1_pos).le (Real.exp_pos _).le
                rw [abs_mul, abs_of_nonneg hp1_nn]
                refine mul_le_mul_of_nonneg_right ?_ hp1_nn
                refine hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => ?_
                by_cases hxe : x = e
                · subst hxe; simp
                · simp [Function.update, hxe, hUV x hx]
          _ = v e' := by rw [integral_const_mul, hp1_sum, mul_one]
      have hoscV : ∀ u : SU4, |fV u - m| ≤ v e := fun u => by
        have heq : fV u - m = ∫ u', (fV u - fV u') * p2 u' ∂haarSU4 := by
          have h1 : (fun u' => (fV u - fV u') * p2 u') =
              fun u' => fV u * p2 u' - fV u' * p2 u' := by funext u'; ring
          rw [h1, integral_sub (hp2_int.const_mul (fV u)) hint_V2, integral_const_mul, hp2_sum,
            mul_one]
        rw [heq]
        have hint : Integrable (fun u' => (fV u - fV u') * p2 u') haarSU4 := by
          have h1 : (fun u' => (fV u - fV u') * p2 u') =
              fun u' => fV u * p2 u' - fV u' * p2 u' := by funext u'; ring
          rw [h1]; exact (hp2_int.const_mul (fV u)).sub hint_V2
        calc
          |∫ u', (fV u - fV u') * p2 u' ∂haarSU4|
              ≤ ∫ u', |(fV u - fV u') * p2 u'| ∂haarSU4 := abs_integral_le_integral_abs
          _ ≤ ∫ u', v e * p2 u' ∂haarSU4 :=
              integral_mono hint.abs (hp2_int.const_mul (v e)) fun u' => by
                have hp2_nn : 0 ≤ p2 u' := mul_nonneg (inv_pos.mpr hZ2_pos).le (Real.exp_pos _).le
                rw [abs_mul, abs_of_nonneg hp2_nn]
                refine mul_le_mul_of_nonneg_right ?_ hp2_nn
                refine hF_lip.2 (Function.update V e u) (Function.update V e u') e fun x hx => ?_
                simp [Function.update, hx]
          _ = v e := by rw [integral_const_mul, hp2_sum, mul_one]
      have hterm2 : |∫ u, fV u * p1 u ∂haarSU4 - ∫ u, fV u * p2 u ∂haarSU4| ≤ C e e' * v e := by
        let q : SU4 → ℝ := fun u => p1 u - Real.exp (-2 * δ) * p2 u
        have hq_nn : ∀ u, 0 ≤ q u := fun u => sub_nonneg.mpr (hp_ratio u)
        have hq_int : Integrable q haarSU4 := hp1_int.sub (hp2_int.const_mul _)
        have hq_sum : ∫ u, q u ∂haarSU4 = 1 - Real.exp (-2 * δ) := by
          dsimp only [q]
          rw [integral_sub hp1_int (hp2_int.const_mul _), hp1_sum, integral_const_mul, hp2_sum,
            mul_one]
        have hiA : Integrable (fun u => fV u * p1 u - m * p1 u) haarSU4 :=
          hint_V1.sub (hp1_int.const_mul m)
        have hiB1 : Integrable (fun u => Real.exp (-2 * δ) * (fV u * p2 u)) haarSU4 :=
          hint_V2.const_mul _
        have hiB2 : Integrable (fun u => Real.exp (-2 * δ) * (m * p2 u)) haarSU4 :=
          (hp2_int.const_mul m).const_mul _
        have hiB : Integrable
            (fun u => Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u))
            haarSU4 := hiB1.sub hiB2
        have hrew : ∫ u, fV u * p1 u ∂haarSU4 - ∫ u, fV u * p2 u ∂haarSU4 =
            ∫ u, (fV u - m) * q u ∂haarSU4 := by
          have h1 : (fun u => (fV u - m) * q u) =
              fun u => (fV u * p1 u - m * p1 u) -
                (Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u)) := by
            funext u; dsimp only [q]; ring
          rw [h1, integral_sub hiA hiB, integral_sub hint_V1 (hp1_int.const_mul m),
            integral_sub hiB1 hiB2, integral_const_mul, hp1_sum, integral_const_mul,
            integral_const_mul, integral_const_mul, hp2_sum]
          dsimp only [m]; ring
        have hint_mq : Integrable (fun u => (fV u - m) * q u) haarSU4 := by
          have h1 : (fun u => (fV u - m) * q u) =
              fun u => (fV u * p1 u - m * p1 u) -
                (Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u)) := by
            funext u; dsimp only [q]; ring
          rw [h1]; exact hiA.sub hiB
        rw [hrew]
        have hexp_le : 1 - Real.exp (-2 * δ) ≤ C e e' := by
          have h := Real.add_one_le_exp (-2 * δ)
          dsimp only [δ] at h; linarith
        calc
          |∫ u, (fV u - m) * q u ∂haarSU4|
              ≤ ∫ u, |(fV u - m) * q u| ∂haarSU4 := abs_integral_le_integral_abs
          _ ≤ ∫ u, v e * q u ∂haarSU4 :=
              integral_mono hint_mq.abs (hq_int.const_mul (v e)) fun u => by
                rw [abs_mul, abs_of_nonneg (hq_nn u)]
                exact mul_le_mul_of_nonneg_right (hoscV u) (hq_nn u)
          _ = v e * (1 - Real.exp (-2 * δ)) := by rw [integral_const_mul, hq_sum]
          _ ≤ v e * C e e' := mul_le_mul_of_nonneg_left hexp_le (hF_lip.1 e)
          _ = C e e' * v e := mul_comm _ _
      rw [hcondU, hcondV]
      have hsplit : ∫ u, fU u * p1 u ∂haarSU4 - ∫ u, fV u * p2 u ∂haarSU4 =
          (∫ u, (fU u - fV u) * p1 u ∂haarSU4) +
            (∫ u, fV u * p1 u ∂haarSU4 - ∫ u, fV u * p2 u ∂haarSU4) := by
        have h1 : (fun u => (fU u - fV u) * p1 u) = fun u => fU u * p1 u - fV u * p1 u := by
          funext u; ring
        rw [h1, integral_sub hint_U1 hint_V1]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

lemma dobrushin_sweep_exists_su4 {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU4) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBoundSU4 S C e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {F₀ : (E → SU4) → ℝ} (hF₀_meas : Measurable F₀)
    {MF : ℝ} (hF₀_bd : ∀ U, |F₀ U| ≤ MF)
    {v₀ : E → ℝ} (hF₀_lip : IsLinkLipSU4 F₀ v₀) :
    ∀ n : ℕ, ∃ (Fn : (E → SU4) → ℝ) (vn : E → ℝ),
      Measurable Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsLinkLipSU4 Fn vn ∧
      (∑ e : E, Real.exp ((-Real.log α) * d e) * vn e ≤
        ∑ e : E, Real.exp ((-Real.log α) * d e) * v₀ e) ∧
      (∑ e ∈ Finset.univ \ Bset, vn e ≤
        (1 - (1 - α) / (max (Finset.univ \ Bset).card 1 : ℝ)) ^ n *
          ∑ e ∈ Finset.univ \ Bset, v₀ e) ∧
      (∀ (G : (E → SU4) → ℝ), Measurable G → (∃ MG : ℝ, ∀ U, |G U| ≤ MG) →
        (∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V) →
        gibbsExpectSU4 S (fun U => Fn U * G U) = gibbsExpectSU4 S (fun U => F₀ U * G U)) ∧
      (gibbsExpectSU4 S Fn = gibbsExpectSU4 S F₀) := by
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α := div_le_self (by linarith) h1
    linarith
  intro n
  induction n with
  | zero =>
    exact ⟨F₀, v₀, hF₀_meas, hF₀_bd, hF₀_lip, le_rfl, by simp, fun _ _ _ _ => rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hEinv⟩
    by_cases hne : rest.Nonempty
    · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
      have heStar_notB : eStar ∉ Bset := (Finset.mem_sdiff.mp heStar_mem).2
      let Fn1 := singleLinkCondSU4 S eStar Fn
      let vn1 := dobrushinUpdate C eStar vn
      refine ⟨Fn1, vn1, measurable_singleLinkCondSU4 hS_meas hFn_meas eStar,
        fun U => abs_singleLinkCondSU4_le hS_meas hS_bd hFn_meas hFn_bd eStar U,
        isLinkLipSU4_singleLinkCond hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hFn_lip
          (hC_nn eStar) (hvar eStar heStar_notB),
        ?_, ?_, ?_, ?_⟩
      · exact (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar)
          (hC_diag eStar) (hC_sum eStar heStar_notB) (hd_lip eStar heStar_notB)).trans hlyap
      · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤
            (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
          have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
              vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
            rw [← Finset.sum_sub_distrib]
            have hpt : ∀ e' ∈ rest, vn1 e' - vn e' =
                vn eStar * C eStar e' - if e' = eStar then vn eStar else 0 := fun e' _ => by
              dsimp only [vn1, dobrushinUpdate]
              by_cases h : e' = eStar
              · simp [h, hC_diag eStar]
              · simp [h]; ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
              Finset.sum_ite_eq' rest eStar]
            simp only [heStar_mem, ↓reduceIte, ← Finset.mul_sum]
          have hC_rest : ∑ e' ∈ rest, C eStar e' ≤ α :=
            (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar heStar_notB)
          have hmul : vn eStar * (∑ e' ∈ rest, C eStar e') ≤ vn eStar * α :=
            mul_le_mul_of_nonneg_left hC_rest (hFn_lip.1 eStar)
          linarith
        have hcard_pos : 0 < (rest.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        have hmax_eq : (max rest.card 1 : ℝ) = (rest.card : ℝ) := by
          have h1 : 1 ≤ rest.card := hne.card_pos
          exact_mod_cast max_eq_left h1
        have hsum_le_max : ∑ e' ∈ rest, vn e' ≤ (rest.card : ℝ) * vn eStar := by
          calc ∑ e' ∈ rest, vn e' ≤ ∑ _ ∈ rest, vn eStar :=
                Finset.sum_le_sum fun e' he' => heStar_max e' he'
            _ = (rest.card : ℝ) * vn eStar := by simp
        have hge : (∑ e' ∈ rest, vn e') / (rest.card : ℝ) ≤ vn eStar :=
          (div_le_iff₀ hcard_pos).mpr (by linarith)
        have hcontr : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
          dsimp only [q]; rw [hmax_eq]
          have h1 : (1 - α) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) ≤
              (1 - α) * vn eStar := mul_le_mul_of_nonneg_left hge (by linarith)
          calc
            ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := hstep_sum
            _ ≤ (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) := by linarith
            _ = (1 - (1 - α) / (rest.card : ℝ)) * ∑ e' ∈ rest, vn e' := by ring
        calc
          ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hcontr
          _ ≤ q * (q ^ n * ∑ e' ∈ rest, v₀ e') := mul_le_mul_of_nonneg_left hrem hq_nn
          _ = q ^ (n + 1) * ∑ e' ∈ rest, v₀ e' := by rw [pow_succ']; ring
      · intro G hG_meas hG_bd hG_dep
        have hG_indep : ∀ U u, G (Function.update U eStar u) = G U := fun U u =>
          hG_dep _ _ fun e he => by
            have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
            simp [Function.update, hne']
        rw [gibbsExpectSU4_singleLinkCond_mul hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hG_meas hG_bd
          eStar hG_indep, hGinv G hG_meas hG_bd hG_dep]
      · rw [gibbsExpectSU4_singleLinkCond hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ eStar, hEinv]
    · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, ?_, hGinv, hEinv⟩
      change ∑ e ∈ rest, vn e ≤ q ^ (n + 1) * ∑ e ∈ rest, v₀ e
      rw [hempty]; simp

/-- **General Finite-Graph Dobrushin Exponential Covariance Decay on `SU(4)`**:
for any Gibbs action `S` on `E → SU4` obeying `∑_{e'} C(e, e') ≤ α < 1` on `E \ Bset`,
connected correlations decay exponentially at rate `-log α > 0`. -/
theorem dobrushin_cov_exp_decay_su4 {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU4) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBoundSU4 S C e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F G : (E → SU4) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsLinkLipSU4 F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCovSU4 S F G| ≤
      (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) * oscG *
        Real.exp (-(-Real.log α) * D) := by
  rcases hF_bd with ⟨MF, hMF⟩
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α := div_le_self (by linarith) h1
    linarith
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    have hdiv : 0 < (1 - α) / (max rest.card 1 : ℝ) := div_pos (by linarith) hpos
    linarith
  have hstep : ∀ n : ℕ, |gibbsCovSU4 S F G| ≤
      ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hEinv⟩ :=
      dobrushin_sweep_exists_su4 hS_meas hS_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hd_lip
        hF_meas hMF hF_lip n
    have hcov_eq : gibbsCovSU4 S F G = gibbsCovSU4 S Fn G := by
      unfold gibbsCovSU4
      rw [hGinv G hG_meas hG_bd hG_dep, hEinv]
    let U0 : E → SU4 := fun _ => 1
    rw [hcov_eq, gibbsCovSU4_eq_expect_centered hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hG_meas hG_bd
      (Fn U0)]
    have hB_le : ∑ e ∈ Bset, vn e ≤
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ Bset, vn e ≤
          ∑ e : E, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc
          ∑ e ∈ Bset, Real.exp (lam * D) * vn e
              ≤ ∑ e ∈ Bset, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_sum fun e he =>
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                    (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_univ_sum_of_nonneg fun e =>
                  mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * v e := hlyap
      calc
        ∑ e ∈ Bset, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ Bset, vn e) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : -lam * D + lam * D = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : E, vn e = ∑ e ∈ Bset, vn e + ∑ e ∈ rest, vn e := by
      have h := Finset.sum_sdiff (s₁ := Bset) (s₂ := Finset.univ) (Finset.subset_univ Bset)
        (f := vn)
      dsimp only [rest]; linarith
    have hprod_meas : Measurable (fun U => (Fn U - Fn U0) * (G U - gibbsExpectSU4 S G)) :=
      (hFn_meas.sub measurable_const).mul (hG_meas.sub measurable_const)
    refine abs_gibbsExpectSU4_le hS_meas hS_bd hprod_meas fun U => ?_
    rw [abs_mul]
    have h1 : |Fn U - Fn U0| ≤
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) + q ^ n * ∑ e ∈ rest, v e := by
      have htot := hFn_lip.abs_sub_le U U0
      rw [hsum_split] at htot
      linarith
    have h2 : |G U - gibbsExpectSU4 S G| ≤ oscG :=
      gibbsExpectSU4_sub_le_of_osc hS_meas hS_bd hG_meas hG_bd hoscG U
    exact mul_le_mul h1 h2 (abs_nonneg _) (by
      have hA : 0 ≤ (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) :=
        mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
          (Real.exp_pos _).le
      have hR : 0 ≤ q ^ n * ∑ e ∈ rest, v e :=
        mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)
      linarith)
  have hlim : Tendsto (fun n : ℕ =>
      ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG) atTop
      (nhds (((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D)) * oscG)) := by
    have hq0 : Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have h1 : Tendsto (fun n : ℕ => q ^ n * ∑ e ∈ rest, v e) atTop (nhds 0) := by
      simpa using hq0.mul_const (∑ e ∈ rest, v e)
    have h2 : Tendsto (fun n : ℕ =>
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          q ^ n * ∑ e ∈ rest, v e) atTop
        (nhds ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D))) := by
      simpa using tendsto_const_nhds.add h1
    exact h2.mul_const oscG
  have hfinal := ge_of_tendsto' hlim hstep
  dsimp only [lam] at hfinal
  linarith

/-! ### 2. Concrete 4D `SU(4)` Strong-Coupling Uniform-in-Volume Exponential Decay -/

/-- 4D periodic `SU(4)` Wilson covariance `Cov_{L,T,β}^{(4)}(F, G)`. -/
def wilsonCov4SU4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F G : Config4SU4 L T → ℝ) : ℝ :=
  wilsonExpect4SU4 L T β (fun U => F U * G U) -
    wilsonExpect4SU4 L T β F * wilsonExpect4SU4 L T β G

lemma wilsonExpect4SU4_eq_gibbsExpectSU4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F : Config4SU4 L T → ℝ) :
    wilsonExpect4SU4 L T β F = gibbsExpectSU4 (wilsonAction4SU4 (L := L) (T := T) β) F := rfl

lemma wilsonCov4SU4_eq_gibbsCovSU4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F G : Config4SU4 L T → ℝ) :
    wilsonCov4SU4 L T β F G = gibbsCovSU4 (wilsonAction4SU4 (L := L) (T := T) β) F G := rfl

private lemma plaquetteHol4SU4_congr_plaqLinks4 {L T : ℕ} [NeZero L] [NeZero T]
    {U V : Config4SU4 L T} {x : Site4 L T} {μ ν : Fin 4}
    (h : ∀ l ∈ plaqLinks4 x μ ν, U l = V l) :
    plaquetteHol4SU4 U x μ ν = plaquetteHol4SU4 V x μ ν := by
  unfold plaquetteHol4SU4
  have h1 : U (x, μ) = V (x, μ) := h _ (by simp [plaqLinks4])
  have h2 : U (stepSite4 x μ, ν) = V (stepSite4 x μ, ν) := h _ (by simp [plaqLinks4])
  have h3 : U (stepSite4 x ν, μ) = V (stepSite4 x ν, μ) := h _ (by simp [plaqLinks4])
  have h4 : U (x, ν) = V (x, ν) := h _ (by simp [plaqLinks4])
  rw [h1, h2, h3, h4]

private lemma hasSingleLinkVarBoundSU4_wilsonAction4SU4 {L T : ℕ} [NeZero L] [NeZero T]
    {β : ℝ} (hβ : 0 ≤ β) (e : Link4 L T) :
    HasSingleLinkVarBoundSU4 (wilsonAction4SU4 (L := L) (T := T) β) (wilson4DMatrix β) e := by
  intro e' he' U V hUV
  let allPlaqs : Finset (Site4 L T × (Fin 4 × Fin 4)) := Finset.univ ×ˢ plaqPairs4
  let nonInc : Finset (Site4 L T × (Fin 4 × Fin 4)) :=
    allPlaqs.filter (fun qp => e ∉ plaqLinks4 qp.1 qp.2.1 qp.2.2)
  have hinc_eq : allPlaqs.filter (fun qp => e ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2) = incidentPlaqs4 e := by
    ext ⟨x, p⟩
    simp only [allPlaqs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hmem⟩; exact mem_incidentPlaqs4_of_mem_plaqLinks4 hp hmem
    · intro hmem; exact ⟨(mem_plaqLinks4_of_mem_incidentPlaqs4 hmem).2,
        (mem_plaqLinks4_of_mem_incidentPlaqs4 hmem).1⟩
  let c : ℝ := β * ∑ qp ∈ nonInc,
    (SU4.normTrace (plaquetteHol4SU4 U qp.1 qp.2.1 qp.2.2) -
      SU4.normTrace (plaquetteHol4SU4 V qp.1 qp.2.1 qp.2.2))
  refine ⟨c, fun u => ?_⟩
  have hact_eq : ∀ W : Config4SU4 L T,
      wilsonAction4SU4 β W =
        β * ∑ qp ∈ allPlaqs,
          SU4.normTrace (plaquetteHol4SU4 W qp.1 qp.2.1 qp.2.2) := fun W => by
    unfold wilsonAction4SU4
    congr 1
    dsimp only [allPlaqs]
    rw [Finset.sum_product]
  have hsplit : ∀ W : Config4SU4 L T,
      ∑ qp ∈ allPlaqs,
          SU4.normTrace (plaquetteHol4SU4 W qp.1 qp.2.1 qp.2.2) =
      (∑ qp ∈ incidentPlaqs4 e, SU4.normTrace (plaquetteHol4SU4 W qp.1 qp.2.1 qp.2.2)) +
      (∑ qp ∈ nonInc, SU4.normTrace (plaquetteHol4SU4 W qp.1 qp.2.1 qp.2.2)) := fun W => by
    have hdisj := (Finset.sum_filter_add_sum_filter_not allPlaqs
      (fun qp : Site4 L T × (Fin 4 × Fin 4) => e ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2)
      (fun qp => SU4.normTrace (plaquetteHol4SU4 W qp.1 qp.2.1 qp.2.2))).symm
    rw [hinc_eq] at hdisj
    exact hdisj
  have hnonInc_eq : ∀ W : Config4SU4 L T,
      ∑ qp ∈ nonInc, SU4.normTrace (plaquetteHol4SU4 (Function.update W e u) qp.1 qp.2.1 qp.2.2) =
      ∑ qp ∈ nonInc, SU4.normTrace (plaquetteHol4SU4 W qp.1 qp.2.1 qp.2.2) := fun W => by
    refine Finset.sum_congr rfl fun qp hqp => ?_
    have hnotmem : e ∉ plaqLinks4 qp.1 qp.2.1 qp.2.2 := (Finset.mem_filter.mp hqp).2
    congr 1
    exact plaquetteHol4SU4_congr_plaqLinks4 fun l hl => by
      have hne : l ≠ e := fun h => hnotmem (h ▸ hl)
      simp [Function.update, hne]
  have hdiff : (wilsonAction4SU4 β (Function.update U e u) -
        wilsonAction4SU4 β (Function.update V e u)) - c =
      ∑ qp ∈ incidentPlaqs4 e,
        β * (SU4.normTrace (plaquetteHol4SU4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
          SU4.normTrace (plaquetteHol4SU4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)) := by
    rw [hact_eq, hact_eq, hsplit, hsplit, hnonInc_eq, hnonInc_eq]
    dsimp only [c]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hmat : wilson4DMatrix β e e' / 2 =
      ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then 2 * β else 0 := by
    unfold wilson4DMatrix
    simp only [he', ↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun qp _ => ?_
    split_ifs <;> ring
  rw [hmat]
  calc
    |∑ qp ∈ incidentPlaqs4 e,
        β * (SU4.normTrace (plaquetteHol4SU4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
          SU4.normTrace (plaquetteHol4SU4 (Function.update V e u) qp.1 qp.2.1 qp.2.2))|
        ≤ ∑ qp ∈ incidentPlaqs4 e,
            |β * (SU4.normTrace (plaquetteHol4SU4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
              SU4.normTrace (plaquetteHol4SU4 (Function.update V e u) qp.1 qp.2.1 qp.2.2))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then 2 * β else 0 := by
          refine Finset.sum_le_sum fun qp _ => ?_
          by_cases hmem : e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2
          · simp only [hmem, ↓reduceIte, abs_mul, abs_of_nonneg hβ]
            have htr : |SU4.normTrace (plaquetteHol4SU4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
                SU4.normTrace (plaquetteHol4SU4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)| ≤ 2 :=
              (abs_sub _ _).trans (by
                have h1 := SU4.abs_normTrace_le_one (plaquetteHol4SU4 (Function.update U e u) qp.1 qp.2.1 qp.2.2)
                have h2 := SU4.abs_normTrace_le_one (plaquetteHol4SU4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)
                linarith)
            nlinarith
          · simp only [hmem, ↓reduceIte]
            have hhol : plaquetteHol4SU4 (Function.update U e u) qp.1 qp.2.1 qp.2.2 =
                plaquetteHol4SU4 (Function.update V e u) qp.1 qp.2.1 qp.2.2 :=
              plaquetteHol4SU4_congr_plaqLinks4 fun l hl => by
                by_cases hle : l = e
                · subst hle; simp
                · have hle' : l ≠ e' := fun h => hmem (h ▸ hl)
                  simp [Function.update, hle, hUV l hle']
            rw [hhol, sub_self, mul_zero, abs_zero]

/-- **Unconditional 4D `SU(4)` Strong-Coupling Uniform-in-Volume Exponential Decay**:
For ALL periodic 4D lattice sizes `L, T ≥ 1`, ALL couplings `0 < β < 1 / 72`, and ALL bounded
measurable observables `F, G : Config4SU4 L T → ℝ` supported on `A, B : Finset (Link4 L T)`:
`|wilsonCov4SU4 L T β F G| ≤ (∑ e ∈ A, v e) * oscG * exp(-(-log(72 β)) * dist(A, B))`,
with strictly positive, volume-independent decay rate `Δ(β) = -log(72 β) > 0`. -/
theorem wilson4DSU4_strong_coupling_decay (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4SU4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLipSU4 F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4SU4 L T β F G| ≤
      (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4SU4_eq_gibbsCovSU4]
  have hS_meas : Measurable (wilsonAction4SU4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4SU4 β).measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4SU4 L T, |wilsonAction4SU4 β U| ≤ B0 :=
    ⟨|β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ), wilsonAction4SU4_abs_le β⟩
  have hα_pos : 0 < 72 * β := by linarith
  have hα_lt : 72 * β < 1 := by linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e, e ∉ B → ∀ e', wilson4DMatrix β e e' ≠ 0 → d e' ≤ d e + 1 := by
    intro e _ e' hne
    have hstep : linkDist4 e e' ≤ 1 := siteDist4_of_wilson4DMatrix_ne_zero hne
    have hnat := linkSetDist4_lip A hA hstep
    dsimp only [d]
    exact_mod_cast hnat
  have hD : ∀ e ∈ B, (linkFinsetDist4 A B hA hB : ℝ) ≤ d e := fun e he => by
    dsimp only [d]
    exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hdec := dobrushin_cov_exp_decay_su4 hS_meas hS_bd B hα_pos hα_lt
    (wilson4DMatrix_nonneg hβ_pos.le) (wilson4DMatrix_diag β)
    (fun e _ => wilson4DMatrix_row_sum_le hβ_pos.le e)
    (fun e _ => hasSingleLinkVarBoundSU4_wilsonAction4SU4 hβ_pos.le e)
    hd_lip hD hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG
  have hpref : ∑ e : Link4 L T, Real.exp ((-Real.log (72 * β)) * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have hd0 : d e = 0 := by
        dsimp only [d]
        exact_mod_cast linkSetDist4_eq_zero_of_mem hA he
      simp [hd0]
    · intro e _ heA
      simp [hv_supp e heA]
  rwa [hpref] at hdec

/-! ### 3. Exact `ℤ₄` Center Symmetry & Polyakov-Loop Confinement on 4D `SU(4)` -/

/-- The 4D `SU(4)` Polyakov loop at spatial site `x : Fin L × Fin L × Fin L`. -/
def polyakovLoop4SU4 {L T : ℕ} (U : Config4SU4 L T) (x : Fin L × Fin L × Fin L) : SU4 :=
  (List.finRange T).foldl (fun acc t => acc * U ((x.1, x.2.1, x.2.2, t), 3)) 1

/-- Links supporting the Polyakov loop at spatial site `x`. -/
def polyakovLinks4 {L T : ℕ} (x : Fin L × Fin L × Fin L) : Finset (Link4 L T) :=
  Finset.univ.image (fun t : Fin T => ((x.1, x.2.1, x.2.2, t), (3 : Fin 4)))

private lemma su4Center_two_val : (su4Center 2).1 = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  change (Complex.I ^ (2 : ℕ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = _
  rw [sq, Complex.I_mul_I, neg_one_smul]

private lemma su4Center_two_mul_self : su4Center 2 * su4Center 2 = 1 := by
  apply Subtype.ext
  simp [SU4.mul_val, su4Center_two_val]

private lemma su4Center_two_inv : (su4Center 2)⁻¹ = su4Center 2 := by
  exact inv_eq_of_mul_eq_one_right su4Center_two_mul_self

private lemma su4NormTrace_mul_center_two (u : SU4) :
    SU4.normTrace (su4Center 2 * u) = -SU4.normTrace u := by
  unfold SU4.normTrace su4NormTraceMat
  rw [SU4.mul_val, su4Center_two_val, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg,
    Complex.neg_re]
  ring

/-- Global temporal `ℤ₂ ⊆ ℤ₄` center flip multiplying all `t = 0` temporal links by `-I₄ ∈ Z(SU(4))`. -/
def centerFlipTimeZeroSU4 {L T : ℕ} [NeZero T] (U : Config4SU4 L T) : Config4SU4 L T :=
  fun e => if e.2 = 3 ∧ e.1.2.2.2 = 0 then su4Center 2 * U e else U e

private lemma wilsonAction4SU4_centerFlipTimeZero {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (U : Config4SU4 L T) :
    wilsonAction4SU4 β (centerFlipTimeZeroSU4 U) = wilsonAction4SU4 β U := by
  unfold wilsonAction4SU4
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨μ, ν⟩
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  congr 1
  unfold plaquetteHol4SU4 centerFlipTimeZeroSU4
  have hμ_ne3 : μ ≠ 3 := by
    intro h; rw [h] at hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last ν))
  have hst1 : (stepSite4 x μ).2.2.2 = x.2.2.2 := by
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact (hμ_ne3 rfl).elim
  by_cases hν : ν = 3
  · subst hν
    by_cases ht : x.2.2.2 = 0
    · simp only [hμ_ne3, false_and, ↓reduceIte, hst1, ht, and_self]
      have hc := su4Center_comm 2
      have hci : (su4Center 2)⁻¹ = su4Center 2 := su4Center_two_inv
      simp only [mul_inv_rev, hci]
      calc
        U (x, μ) * (su4Center 2 * U (stepSite4 x μ, 3)) *
            (U (stepSite4 x 3, μ))⁻¹ * ((U (x, 3))⁻¹ * su4Center 2)
            = su4Center 2 * (U (x, μ) * U (stepSite4 x μ, 3) *
                (U (stepSite4 x 3, μ))⁻¹ * (U (x, 3))⁻¹) * su4Center 2 := by
                  rw [← mul_assoc (U (x, μ)) (su4Center 2), ← hc (U (x, μ))]
                  simp only [mul_assoc]
        _ = (su4Center 2 * su4Center 2) * (U (x, μ) * U (stepSite4 x μ, 3) *
              (U (stepSite4 x 3, μ))⁻¹ * (U (x, 3))⁻¹) := by
                  rw [← hc, ← mul_assoc]
        _ = U (x, μ) * U (stepSite4 x μ, 3) * (U (stepSite4 x 3, μ))⁻¹ * (U (x, 3))⁻¹ := by
                  rw [su4Center_two_mul_self, one_mul]
    · simp only [hμ_ne3, false_and, ↓reduceIte, hst1, ht, and_false]
  · simp only [hμ_ne3, hν, false_and, ↓reduceIte]

private lemma polyakovLoop4SU4_centerFlipTimeZero {L T : ℕ} [NeZero T]
    (U : Config4SU4 L T) (x : Fin L × Fin L × Fin L) :
    polyakovLoop4SU4 (centerFlipTimeZeroSU4 U) x = su4Center 2 * polyakovLoop4SU4 U x := by
  unfold polyakovLoop4SU4
  have hfold_mul : ∀ (l : List (Fin T)) (z acc : SU4),
      (∀ u : SU4, z * u = u * z) →
      l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) (z * acc) =
        z * l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) acc := by
    intro l
    induction l with
    | nil => intro z acc _; rfl
    | cons t ts ih =>
      intro z acc hz
      simp only [List.foldl_cons, mul_assoc]
      exact ih z (acc * U ((x.1, x.2.1, x.2.2, t), 3)) hz
  have hfold_nozero : ∀ (l : List (Fin T)), (∀ s ∈ l, s ≠ (0 : Fin T)) → ∀ acc : SU4,
      l.foldl (fun a t => a * centerFlipTimeZeroSU4 U ((x.1, x.2.1, x.2.2, t), 3)) acc =
      l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons s ss ihs =>
      intro hne acc
      simp only [List.foldl_cons]
      have hs0 : s ≠ 0 := hne s (List.mem_cons_self ..)
      have hcf : centerFlipTimeZeroSU4 U ((x.1, x.2.1, x.2.2, s), 3) =
          U ((x.1, x.2.1, x.2.2, s), 3) := by
        simp [centerFlipTimeZeroSU4, hs0]
      rw [hcf]
      exact ihs (fun r hr => hne r (List.mem_cons_of_mem s hr)) _
  have hfold_split : ∀ (l : List (Fin T)) (acc : SU4),
      l.Nodup → (0 : Fin T) ∈ l →
      l.foldl (fun a t => a * centerFlipTimeZeroSU4 U ((x.1, x.2.1, x.2.2, t), 3)) acc =
        su4Center 2 * l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) acc := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons t ts ih =>
      intro acc hnd hmem
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hmem
      simp only [List.foldl_cons]
      by_cases ht0 : t = 0
      · subst ht0
        have hstep : acc * centerFlipTimeZeroSU4 U ((x.1, x.2.1, x.2.2, 0), 3) =
            su4Center 2 * (acc * U ((x.1, x.2.1, x.2.2, 0), 3)) := by
          simp only [centerFlipTimeZeroSU4, and_self, ↓reduceIte]
          rw [← mul_assoc, ← su4Center_comm 2 acc, mul_assoc]
        rw [hstep, hfold_nozero ts (fun s hs h0 => hnd.1 (h0 ▸ hs)),
          hfold_mul ts (su4Center 2) _ (su4Center_comm 2)]
      · have hmem' : (0 : Fin T) ∈ ts := hmem.resolve_left (Ne.symm ht0)
        have hcf : centerFlipTimeZeroSU4 U ((x.1, x.2.1, x.2.2, t), 3) =
            U ((x.1, x.2.1, x.2.2, t), 3) := by
          simp [centerFlipTimeZeroSU4, ht0]
        rw [hcf]
        exact ih _ hnd.2 hmem'
  exact hfold_split (List.finRange T) 1 (List.nodup_finRange T) (List.mem_finRange 0)

/-- **Exact `ℤ₄` Center-Symmetry Vanishing of the 4D `SU(4)` Polyakov Loop**:
for ALL `L, T ≥ 1` and ALL `β : ℝ`, `𝔼_{L,T,β}^{(4)}[normTrace(P_x)] = 0`. -/
theorem wilson4DSU4_polyakov_zero (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (x : Fin L × Fin L × Fin L) :
    wilsonExpect4SU4 L T β (fun U => SU4.normTrace (polyakovLoop4SU4 U x)) = 0 := by
  unfold wilsonExpect4SU4
  suffices h0 : ∫ U, SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U
      ∂configHaar4SU4 L T = 0 by
    rw [h0, mul_zero]
  let l : Link4 L T → SU4 := fun e => if e.2 = 3 ∧ e.1.2.2.2 = 0 then su4Center 2 else 1
  have hcont : Continuous (centerFlipTimeZeroSU4 (L := L) (T := T)) :=
    continuous_pi fun e => by
      unfold centerFlipTimeZeroSU4
      split_ifs
      · exact continuous_const.mul (continuous_apply e)
      · exact continuous_apply e
  let φ : Config4SU4 L T ≃ᵐ Config4SU4 L T :=
    { toFun := centerFlipTimeZeroSU4
      invFun := centerFlipTimeZeroSU4
      left_inv := fun U => by
        funext e
        unfold centerFlipTimeZeroSU4
        split_ifs
        · rw [← mul_assoc, su4Center_two_mul_self, one_mul]
        · rfl
      right_inv := fun U => by
        funext e
        unfold centerFlipTimeZeroSU4
        split_ifs
        · rw [← mul_assoc, su4Center_two_mul_self, one_mul]
        · rfl
      measurable_toFun := hcont.measurable
      measurable_invFun := hcont.measurable }
  have hmp : MeasurePreserving φ (configHaar4SU4 L T) (configHaar4SU4 L T) := by
    have heq : (φ : Config4SU4 L T → Config4SU4 L T) =
        fun U e => l e * U e := by
      funext U e
      simp only [φ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, centerFlipTimeZeroSU4, l]
      split_ifs <;> simp
    rw [heq]
    unfold configHaar4SU4
    exact MeasureTheory.measurePreserving_pi (fun _ => haarSU4) (fun _ => haarSU4) fun e =>
      MeasureTheory.measurePreserving_mul_left haarSU4 (l e)
  have hflip :
      (∫ U, SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U ∂configHaar4SU4 L T) =
      -(∫ U, SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U ∂configHaar4SU4 L T) := by
    calc
      ∫ U, SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U ∂configHaar4SU4 L T
          = ∫ U, SU4.normTrace (polyakovLoop4SU4 (φ U) x) * wilsonWeight4SU4 β (φ U)
              ∂configHaar4SU4 L T :=
              (hmp.integral_comp'
                (fun U => SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U)).symm
      _ = ∫ U, -(SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U)
            ∂configHaar4SU4 L T := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
              change SU4.normTrace (polyakovLoop4SU4 (centerFlipTimeZeroSU4 U) x) *
                  wilsonWeight4SU4 β (centerFlipTimeZeroSU4 U) = _
              rw [polyakovLoop4SU4_centerFlipTimeZero, su4NormTrace_mul_center_two,
                wilsonWeight4SU4, wilsonAction4SU4_centerFlipTimeZero]
              dsimp only [wilsonWeight4SU4]; ring
      _ = -(∫ U, SU4.normTrace (polyakovLoop4SU4 U x) * wilsonWeight4SU4 β U
            ∂configHaar4SU4 L T) := integral_neg _
  linarith

private lemma continuous_polyakovLoop4SU4 {L T : ℕ} (x : Fin L × Fin L × Fin L) :
    Continuous (fun U : Config4SU4 L T => polyakovLoop4SU4 U x) := by
  unfold polyakovLoop4SU4
  suffices ∀ (l : List (Fin T)) (acc : Config4SU4 L T → SU4), Continuous acc →
      Continuous (fun U => l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) (acc U)) from
    this (List.finRange T) (fun _ => 1) continuous_const
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons t ts ih =>
    intro acc hacc
    exact ih (fun U => acc U * U ((x.1, x.2.1, x.2.2, t), 3)) (hacc.mul (continuous_apply _))

private lemma polyakovLoop4SU4_dep {L T : ℕ} (x : Fin L × Fin L × Fin L)
    (U V : Config4SU4 L T) (hUV : ∀ e ∈ polyakovLinks4 x, U e = V e) :
    polyakovLoop4SU4 U x = polyakovLoop4SU4 V x := by
  unfold polyakovLoop4SU4
  suffices ∀ (l : List (Fin T)) (acc : SU4),
      l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) acc =
      l.foldl (fun a t => a * V ((x.1, x.2.1, x.2.2, t), 3)) acc from this (List.finRange T) 1
  intro l
  induction l with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons]
    have ht : U ((x.1, x.2.1, x.2.2, t), 3) = V ((x.1, x.2.1, x.2.2, t), 3) :=
      hUV _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    rw [ht]
    exact ih _

/-- **Unconditional 4D `SU(4)` Strong-Coupling Polyakov-Loop Confinement**:
for ALL `L, T ≥ 1`, ALL `0 < β < 1 / 72`, and ANY two spatial sites `x, y`, the two-point
Polyakov-loop correlation decays exponentially at uniform volume-independent rate `-log(72 β) > 0`. -/
theorem wilson4DSU4_polyakov_two_point_decay (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (x y : Fin L × Fin L × Fin L) :
    let Ax := polyakovLinks4 (L := L) (T := T) x
    let Ay := polyakovLinks4 (L := L) (T := T) y
    have hAx : Ax.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3),
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    have hAy : Ay.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3),
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    |wilsonExpect4SU4 L T β (fun U =>
        SU4.normTrace (polyakovLoop4SU4 U x) * SU4.normTrace (polyakovLoop4SU4 U y))| ≤
      4 * (T : ℝ) *
        Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 Ax Ay hAx hAy : ℝ)) := by
  intro Ax Ay hAx hAy
  set Fx : Config4SU4 L T → ℝ := fun U => SU4.normTrace (polyakovLoop4SU4 U x)
  set Fy : Config4SU4 L T → ℝ := fun U => SU4.normTrace (polyakovLoop4SU4 U y)
  have hcov : wilsonExpect4SU4 L T β (fun U => Fx U * Fy U) = wilsonCov4SU4 L T β Fx Fy := by
    unfold wilsonCov4SU4
    rw [wilson4DSU4_polyakov_zero L T β x, wilson4DSU4_polyakov_zero L T β y]
    ring
  rw [hcov]
  have hFx_meas : Measurable Fx := (SU4.continuous_normTrace.comp (continuous_polyakovLoop4SU4 x)).measurable
  have hFy_meas : Measurable Fy := (SU4.continuous_normTrace.comp (continuous_polyakovLoop4SU4 y)).measurable
  have hFx_bd : ∀ U, |Fx U| ≤ 1 := fun U => SU4.abs_normTrace_le_one _
  have hFy_bd : ∀ U, |Fy U| ≤ 1 := fun U => SU4.abs_normTrace_le_one _
  have hFx_lip : IsLinkLipSU4 Fx (fun e => if e ∈ Ax then 2 else 0) := by
    simpa using IsLinkLipSU4.of_support_bound Ax zero_le_one hFx_bd
      (fun U V h => congrArg SU4.normTrace (polyakovLoop4SU4_dep x U V h))
  have hFy_dep : ∀ U V, (∀ e ∈ Ay, U e = V e) → Fy U = Fy V := fun U V h =>
    congrArg SU4.normTrace (polyakovLoop4SU4_dep y U V h)
  have hosc : ∀ U V, |Fy U - Fy V| ≤ 2 := fun U V =>
    (abs_sub _ _).trans (by linarith [hFy_bd U, hFy_bd V])
  have hdec := wilson4DSU4_strong_coupling_decay L T hβ_pos hβ_lt Ax Ay hAx hAy
    hFx_meas ⟨1, hFx_bd⟩ hFx_lip (fun e he => by simp [he])
    hFy_meas ⟨1, hFy_bd⟩ hFy_dep hosc
  have hcard : (Ax.card : ℝ) ≤ (T : ℝ) := by
    have hle : Ax.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
    simpa using (Nat.cast_le (α := ℝ)).mpr hle
  have hsum : ∑ e ∈ Ax, (if e ∈ Ax then (2 : ℝ) else 0) = 2 * (Ax.card : ℝ) := by
    have h1 : ∀ e ∈ Ax, (if e ∈ Ax then (2 : ℝ) else 0) = 2 := fun e he => by simp [he]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum] at hdec
  refine hdec.trans ?_
  have hexp_nn : 0 ≤ Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 Ax Ay hAx hAy : ℝ)) :=
    (Real.exp_pos _).le
  nlinarith

/-! ### 4. Iterated Log-Convexity Upgrade to Uniform Bare Reciprocal Flexibility Budget -/

/-- **Iterated Log-Convexity Constant-Elimination Theorem on Any `DiscreteLatticeLaw`**:
If a bare-lattice reflection-positive correlator `L : DiscreteLatticeLaw` obeys ANY exponential
upper envelope `L.D k ≤ C * exp(-Δ * (k * L.a))` (`C > 0, Δ > 0`) for all `k : ℕ`, then
monotonicity of `stepFlex` eliminates the prefactor `C` completely:
1. `Δ ≤ L.stepFlex k` for EVERY `k : ℕ` (equivalently `L.D (k + 1) ≤ exp(-Δ * L.a) * L.D k`);
2. Exact uniform finite bare discrete reciprocal flexibility budget:
   `∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ 1 / Δ - 1 / L.stepFlex K₀` (and `< 1 / Δ`)
   for EVERY `K₀ ≤ K`. -/
theorem discrete_law_exp_decay_implies_stepFlex_ge (L : DiscreteLatticeLaw)
    {C Δ : ℝ} (_hC : 0 < C) (hΔ : 0 < Δ)
    (henv : ∀ k : ℕ, L.D k ≤ C * Real.exp (-Δ * ((k : ℝ) * L.a))) :
    (∀ k : ℕ, Δ ≤ L.stepFlex k) ∧
    (∀ K₀ K : ℕ, K₀ ≤ K →
      ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ 1 / Δ - 1 / L.stepFlex K₀) := by
  have hstep : ∀ k₀ : ℕ, Δ ≤ L.stepFlex k₀ := by
    intro k₀
    by_contra hlt
    push Not at hlt
    set m : ℝ := L.stepFlex k₀
    have hgap : 0 < Δ - m := by linarith
    -- For every `n`, `L.D (k₀ + n) ≥ L.D k₀ * exp(-m * n * L.a)`.
    have hlow : ∀ n : ℕ, L.D k₀ * Real.exp (-m * ((n : ℝ) * L.a)) ≤ L.D (k₀ + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hflex_le : L.stepFlex (k₀ + n) ≤ m :=
          L.stepFlex_antitone_le (Nat.le_add_right k₀ n)
        have hlog : Real.log (L.D (k₀ + n) / L.D (k₀ + n + 1)) ≤ m * L.a :=
          (div_le_iff₀ L.a_pos).mp hflex_le
        have hrat : L.D (k₀ + n) / L.D (k₀ + n + 1) ≤ Real.exp (m * L.a) := by
          have hexp := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log (div_pos (L.D_pos _) (L.D_pos _))] at hexp
        have hnext : L.D (k₀ + n) * Real.exp (-m * L.a) ≤ L.D (k₀ + n + 1) := by
          have hmul : L.D (k₀ + n) ≤ Real.exp (m * L.a) * L.D (k₀ + n + 1) :=
            (div_le_iff₀ (L.D_pos _)).mp hrat
          have h1 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-m * L.a)).le
          have hcancel : Real.exp (m * L.a) * L.D (k₀ + n + 1) * Real.exp (-m * L.a) =
              L.D (k₀ + n + 1) := by
            have he : Real.exp (m * L.a) * Real.exp (-m * L.a) = 1 := by
              rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            calc
              Real.exp (m * L.a) * L.D (k₀ + n + 1) * Real.exp (-m * L.a)
                  = (Real.exp (m * L.a) * Real.exp (-m * L.a)) * L.D (k₀ + n + 1) := by ring
              _ = L.D (k₀ + n + 1) := by rw [he, one_mul]
          linarith
        have hstep_comb : L.D k₀ * Real.exp (-m * (((n + 1 : ℕ) : ℝ) * L.a)) =
            (L.D k₀ * Real.exp (-m * ((n : ℝ) * L.a))) * Real.exp (-m * L.a) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring
        rw [Nat.add_succ, hstep_comb]
        exact (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans hnext
    -- Compare `hlow n` with `henv (k₀ + n)` to get `exp((Δ - m) * n * L.a)` bounded above!
    have hcontra : ∀ n : ℕ,
        Real.exp (((Δ - m) * L.a) * (n : ℝ)) ≤
          (C / L.D k₀) * Real.exp (-Δ * ((k₀ : ℝ) * L.a)) := by
      intro n
      have h1 := (hlow n).trans (henv (k₀ + n))
      have hd_pos : 0 < L.D k₀ := L.D_pos k₀
      have hdiv : Real.exp (-m * ((n : ℝ) * L.a)) ≤
          (C / L.D k₀) * Real.exp (-Δ * (((k₀ + n : ℕ) : ℝ) * L.a)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (Δ * ((n : ℝ) * L.a))).le
      have hlhs : Real.exp (-m * ((n : ℝ) * L.a)) * Real.exp (Δ * ((n : ℝ) * L.a)) =
          Real.exp (((Δ - m) * L.a) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrhs : (C / L.D k₀) * Real.exp (-Δ * (((k₀ + n : ℕ) : ℝ) * L.a)) *
          Real.exp (Δ * ((n : ℝ) * L.a)) = (C / L.D k₀) * Real.exp (-Δ * ((k₀ : ℝ) * L.a)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
      linarith
    -- Pick `n` large enough that `1 + ((Δ - m) * L.a) * n > RHS`, contradicting `1 + x ≤ exp x`.
    set rate : ℝ := (Δ - m) * L.a
    have hrate : 0 < rate := mul_pos hgap L.a_pos
    set B : ℝ := (C / L.D k₀) * Real.exp (-Δ * ((k₀ : ℝ) * L.a))
    obtain ⟨n, hn⟩ := exists_nat_gt (B / rate)
    have hlin : B < rate * (n : ℝ) := by linarith [(div_lt_iff₀ hrate).mp hn]
    have hexp := Real.add_one_le_exp (rate * (n : ℝ))
    have hbn := hcontra n
    linarith
  refine ⟨hstep, fun K₀ K hle => ?_⟩
  rw [← L.discrete_reciprocal_telescoping hle]
  have h1 : 1 / L.stepFlex K ≤ 1 / Δ := one_div_le_one_div_of_le hΔ (hstep K)
  linarith

/-- **Concrete Bare 4D `SU(4)` Strong-Coupling Reciprocal Budget & `1/1000` Thermal Seed**:
For any bare 4D `SU(4)` transfer-operator law `L = su4BareDiscreteLatticeLaw a b c hβ ha f hf`
at strong coupling `0 < β < 1 / 72` obeying the Dobrushin exponential envelope
`⟨f, (T_β^(4))^k f⟩ ≤ C * exp(-(-log(72 β)) * k)` (`C > 0`):
1. Uniform bare step-flexibility floor: `(-log(72 β)) / a_lat ≤ L.stepFlex k` for EVERY `k : ℕ`;
2. Uniform finite bare discrete reciprocal budget:
   `∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ a_lat / (-log(72 β))` for ALL `K₀ ≤ K`;
3. Explicit `1/1000` thermal rigidity threshold crossing:
   for every `t₀ : ℕ` with `Real.log 1000 / (-Real.log (72 * β)) ≤ (t₀ : ℝ)`,
   `L.D (K₀ + t₀) / L.D K₀ ≤ 1 / 1000`. -/
theorem su4_strong_coupling_bare_reciprocal_budget (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β a_lat C : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) (ha : 0 < a_lat) (hC : 0 < C)
    (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0)
    (henv : ∀ k : ℕ,
      inner ℝ f (((su4TransferCLM a b c β) ^ k) f) ≤
        C * Real.exp (-(-Real.log (72 * β)) * (k : ℝ))) :
    let L := su4BareDiscreteLatticeLaw a b c hβ_pos.le ha f hf
    let Δ := (-Real.log (72 * β)) / a_lat
    (∀ k : ℕ, Δ ≤ L.stepFlex k) ∧
    (∀ K₀ K : ℕ, K₀ ≤ K → ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ a_lat / (-Real.log (72 * β))) ∧
    (∀ (K₀ t₀ : ℕ), Real.log 1000 / (-Real.log (72 * β)) ≤ (t₀ : ℝ) →
      L.D (K₀ + t₀) / L.D K₀ ≤ 1 / 1000) := by
  intro L Δ
  have hlog_pos : 0 < -Real.log (72 * β) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hΔ_pos : 0 < Δ := div_pos hlog_pos ha
  have henv' : ∀ k : ℕ, L.D k ≤ C * Real.exp (-Δ * ((k : ℝ) * L.a)) := by
    intro k
    have hmul : -Δ * ((k : ℝ) * L.a) = -(-Real.log (72 * β)) * (k : ℝ) := by
      change -((-Real.log (72 * β)) / a_lat) * ((k : ℝ) * a_lat) = _
      field_simp [ha.ne']
    rw [hmul]
    exact henv k
  obtain ⟨hstep, hbud⟩ := discrete_law_exp_decay_implies_stepFlex_ge L hC hΔ_pos henv'
  refine ⟨hstep, fun K₀ K hle => ?_, fun K₀ t₀ ht₀ => ?_⟩
  · have h1 := hbud K₀ K hle
    have hinv_nn : 0 ≤ 1 / L.stepFlex K₀ := div_nonneg zero_le_one (hΔ_pos.le.trans (hstep K₀))
    have hrec : 1 / Δ = a_lat / (-Real.log (72 * β)) := by
      dsimp only [Δ]; rw [one_div_div]
    linarith
  · have hpos : ∀ k, K₀ ≤ k → k ≤ K₀ + t₀ → 0 < L.stepFlex k := fun k _ _ =>
      lt_of_lt_of_le hΔ_pos (hstep k)
    have hdec2 := L.discrete_reciprocal_ratio_decay (Nat.le_add_right K₀ t₀)
      (lt_of_lt_of_le hΔ_pos (hstep K₀))
      (sub_nonneg.mpr (one_div_le_one_div_of_le hΔ_pos (hstep K₀)))
      le_rfl hpos (hbud K₀ (K₀ + t₀) (Nat.le_add_right K₀ t₀))
    have hsimp : 1 / L.stepFlex K₀ + (1 / Δ - 1 / L.stepFlex K₀) = 1 / Δ := by ring
    rw [hsimp, Nat.add_sub_cancel_left] at hdec2
    have hexp_eq : -((t₀ : ℝ) * L.a) / (1 / Δ) = -((-Real.log (72 * β)) * (t₀ : ℝ)) := by
      change -((t₀ : ℝ) * a_lat) / (1 / ((-Real.log (72 * β)) / a_lat)) = _
      field_simp [ha.ne', hlog_pos.ne']
    rw [hexp_eq] at hdec2
    have hmul : Real.log 1000 ≤ (-Real.log (72 * β)) * (t₀ : ℝ) := by
      have := (div_le_iff₀ hlog_pos).mp ht₀
      linarith
    have hexp_le : Real.exp (-((-Real.log (72 * β)) * (t₀ : ℝ))) ≤ 1 / 1000 := by
      calc
        Real.exp (-((-Real.log (72 * β)) * (t₀ : ℝ)))
            ≤ Real.exp (-Real.log 1000) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 1000 := by
              rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1000), one_div]
    exact hdec2.trans hexp_le

end YMMassGap.QuantumRigidity.SU4StrongCoupling
end
