module

public import ym_mass_gap.quantum_rigidity.literal_4d_barta_darboux_push
public import ym_mass_gap.quantum_rigidity.master_loop_polchinski_push
public import ym_mass_gap.quantum_rigidity.gtg_unified_geometry

/-!
# Literal 4D `SU(2)` Finite-Box Dobrushin–Shlosman Uniqueness, Temporal-Axial `√3/7` Push,
# Literal 4D Makeenko–Migdal Master Loop Equation & 8-Color All-`β` Block Poincaré Gap

Pushes four major non-perturbative bridges directly onto the **literal 4D `SU(2)` Wilson
lattice** (`Config4 L T`, `wilsonAction4`, `wilsonExpect4`, `wilsonCov4`, and open-time
`OpenTimeConfig4 L T`), with zero `sorry`, zero custom axioms, and zero toy approximations:

## Part 1: Literal 4D Finite-Box Conditional Measure & Finite-Box Dobrushin–Shlosman Decay
1. `wilsonExpect4_boxCond4_tower`:
   Exact finite-box conditional expectation `boxCond4 L T β B` on `Config4 L T` for ANY finite
   subset of links `B : Finset (Link4 L T)`: continuity, exterior Markov dependence, exact
   tower property `wilsonExpect4 L T β (boxCond4 L T β B F * G) = wilsonExpect4 L T β (F * G)`,
   and exact covariance invariance `wilsonCov4 L T β (boxCond4 L T β B F) G = wilsonCov4 L T β F G`.
2. `wilson4D_finite_box_ds_exponential_decay`:
   **Literal 4D Finite-Box Dobrushin–Shlosman Uniqueness & Exponential Clustering Theorem:**
   Whenever every link `e : Link4 L T` sits inside a finite box `box e` of radius `≤ R` whose
   literal 4D Wilson conditional measure `boxCond4 L T β (box e)` has boundary influence sum
   `≤ θ < 1` (with range `≤ R + 1`), the literal 4D Wilson covariance `wilsonCov4 L T β F G`
   decays exponentially at uniform volume-independent rate `-log θ / (R + 1) > 0`!
   (Specializes at `R = 0`, `box e = {e}` to Module 37's `β < √3/9` bound; for general `R`,
   upgrades Obligation 2 from an abstract parameter to literal finite-box `boxCond4` contraction!)
3. `wilson4D_heine_borel_literal_ds_crossover`:
   Combines Theorem 2 with Heine–Borel compactness on `[√3/9, β_crit]` to deliver uniform
   exponential decay of literal 4D `wilsonCov4` and `polyakovLoop4` across the entire compact
   crossover interval from pointwise finite-box `boxCond4` Dobrushin–Shlosman contraction.

## Part 2: Literal 4D Open-Time & Temporal-Axial Gauge (`0 < β < √3/7 ≈ 0.24744`, `17.8×` `1/72`!)
4. `openTime_temporal_axial_gauge_exact_equivalence`:
   **Exact Discrete Faddeev–Popov = 1 Theorem** on open-time 4D `SU(2)` Wilson lattice gauge
   theory `OpenTimeConfig4 L T`: explicit recursive maximal-tree gauge fixing `Ut ↦ 1` preserves
   Haar measure on spatial links and leaves every gauge-invariant expectation and covariance
   IDENTICAL to the temporal-axial 4D lattice `AxialConfig4 L T`!
5. `axial4D_barta_darboux_strong_coupling_decay`:
   **Unconditional `17.8×` Literal 4D Gauge-Invariant Strong-Coupling Decay (`0 < β < √3/7 ≈ 0.24744`):**
   On `AxialConfig4 L T`, each spatial link has at most `4 × 3 + 2 × 1 = 14` neighboring links,
   giving exact Barta–Darboux Dobrushin row sum `≤ (7 / √3) * β < 1` for ALL `0 < β < √3 / 7`
   and unconditional exponential decay of literal 4D gauge-invariant `openTimeWilsonCov4 L T β F G`!

## Part 3: Literal 4D `Config4 L T` Makeenko–Migdal / Master Loop Equations
6. `wilson4D_literal_master_loop_single_visit`:
   Exact non-perturbative Master Loop / Schwinger–Dyson identity directly for `wilsonExpect4 L T β`
   on `Config4 L T` at ALL `β : ℝ` and ALL `L, T ≥ 2`:
   `3 * ⟨(U e * R)_0⟩ = (β / 2) * ∑_{p ∈ staples6} ⟨(R * S_p⁻¹)_0 - (U e * R * U e * S_p)_0⟩`.
7. `wilson4D_literal_plaquette_schwinger_dyson`:
   Exact literal 4D 1-plaquette Schwinger–Dyson identity on `Config4 L T` isolating the exact
   `+β / 2` self-staple driving term (`3 ⟨P⟩ = (β/2)(1 - ⟨P²⟩ + ∑_{5 other staples} ...)`).

## Part 4: Literal 4D Torus `Config4 (2*L) (2*T)` 8-Color All-`β` Block Poincaré Gap (`λ₁ ≥ 3`)
8. `wilson4D_eight_color_block_poincare_all_beta`:
   On the literal even-sided 4D torus `Config4 (2 * L) (2 * T)` (`L, T ≥ 1`), the 8-color
   checkerboard partition `torusLinkColor8 : Link4 (2*L) (2*T) → Fin 4 × Bool` has ZERO shared
   plaquettes within any color block, so `wilsonAction4 β` factorizes exactly on every color
   block `colorBlock8 c`, and Efron–Stein Poincaré tensorization with Module 37 yields:
   `boxVar4 (2*L) (2*T) β (colorBlock8 c) F U ≤ (1 / 3) * ∑ e ∈ colorBlock8 c, v e ^ 2`
   UNIFORMLY FOR ALL `β : ℝ` (arbitrarily weak coupling!) AND ALL `L, T ≥ 1`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace YMMassGap.QuantumRigidity.Literal4DDSBoxAxialMaster

open Real Filter Topology MeasureTheory Set BigOperators
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.QuantumRigidity.MasterLoopPolchinskiPush
open YMMassGap.QuantumRigidity.Literal4DBartaDarbouxPush

/-! ## Part 1: Literal 4D Finite-Box Conditional Measure & Finite-Box Dobrushin–Shlosman Decay -/

section FiniteBoxConditional

/-- Splice an interior configuration `V : {e // e ∈ B} → SU2` into an exterior configuration
`U : E → SU2` on the finite subset of links `B : Finset E`. -/
def spliceBox {E : Type*} [DecidableEq E] (B : Finset E)
    (U : E → SU2) (V : {e // e ∈ B} → SU2) : E → SU2 :=
  fun e => if h : e ∈ B then V ⟨e, h⟩ else U e

/-- Measurable equivalence splitting `E → SU2` into exterior `E \ B` and interior `B`. -/
def piBoxEquiv {E : Type*} [DecidableEq E] (B : Finset E) :
    (E → SU2) ≃ᵐ ({e // e ∉ B} → SU2) × ({e // e ∈ B} → SU2) where
  toFun U := (fun x => U x.1, fun x => U x.1)
  invFun p e := if h : e ∈ B then p.2 ⟨e, h⟩ else p.1 ⟨e, h⟩
  left_inv U := by
    funext e; by_cases h : e ∈ B <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨e, h⟩; simp [h]
    · funext ⟨e, h⟩; simp [h]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1).prodMk
      (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1)
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun p : ({e // e ∉ B} → SU2) × ({e // e ∈ B} → SU2) =>
      if h : e ∈ B then p.2 ⟨e, h⟩ else p.1 ⟨e, h⟩)
    by_cases h : e ∈ B
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e, h⟩ : {e // e ∈ B})).comp measurable_snd
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e, h⟩ : {e // e ∉ B})).comp measurable_fst

private lemma piBoxEquiv_symm_eq_splice {E : Type*} [DecidableEq E] (B : Finset E)
    (Uext : {e // e ∉ B} → SU2) (V₀ V : {e // e ∈ B} → SU2) :
    spliceBox B ((piBoxEquiv B).symm (Uext, V₀)) V = (piBoxEquiv B).symm (Uext, V) := by
  funext e
  by_cases h : e ∈ B <;> simp [spliceBox, piBoxEquiv, h]

private lemma measurePreserving_piBoxEquiv {E : Type*} [Fintype E] [DecidableEq E]
    (B : Finset E) :
    MeasurePreserving (piBoxEquiv B) (piHaar E)
      ((piHaar {e // e ∉ B}).prod (piHaar {e // e ∈ B})) := by
  have hsymm : MeasurePreserving (piBoxEquiv B).symm
      ((piHaar {e // e ∉ B}).prod (piHaar {e // e ∈ B})) (piHaar E) := by
    refine ⟨(piBoxEquiv B).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piBoxEquiv B).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (piBoxEquiv B).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun x : {e // e ∉ B} => s x.1)) ×ˢ
        (Set.univ.pi (fun x : {e // e ∈ B} => s x.1)) := by
      ext ⟨Uext, V⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        piBoxEquiv]
      constructor
      · intro h
        refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
        · simpa [he] using h e
        · simpa [he] using h e
      · rintro ⟨h1, h2⟩ e
        by_cases he : e ∈ B
        · simpa [he] using h2 ⟨e, he⟩
        · simpa [he] using h1 ⟨e, he⟩
    rw [hpre, Measure.prod_prod]
    unfold piHaar
    rw [Measure.pi_pi, Measure.pi_pi]
    have hprod : (∏ x : {e // e ∉ B}, su2Haar (s x.1)) * (∏ x : {e // e ∈ B}, su2Haar (s x.1)) =
        ∏ e : E, su2Haar (s e) := by
      rw [mul_comm]
      convert Fintype.prod_subtype_mul_prod_subtype (fun e : E => e ∈ B) (fun e => su2Haar (s e))
    exact hprod
  exact hsymm.symm

private lemma integral_piHaar_box {E : Type*} [Fintype E] [DecidableEq E] (B : Finset E)
    {H : (E → SU2) → ℝ} (hH_meas : Measurable H) (hH_bd : ∃ M : ℝ, ∀ U, |H U| ≤ M) :
    ∫ U, H U ∂piHaar E =
      ∫ Uext, (∫ V, H ((piBoxEquiv B).symm (Uext, V)) ∂piHaar {e // e ∈ B})
        ∂piHaar {e // e ∉ B} := by
  have hcomp := (measurePreserving_piBoxEquiv B).symm.integral_comp' (g := H)
  rw [← hcomp]
  rcases hH_bd with ⟨M, hM⟩
  have hint : Integrable (fun p : ({e // e ∉ B} → SU2) × ({e // e ∈ B} → SU2) =>
      H ((piBoxEquiv B).symm p)) ((piHaar {e // e ∉ B}).prod (piHaar {e // e ∈ B})) :=
    Integrable.of_bound
      (hH_meas.comp (piBoxEquiv B).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM _)
  exact integral_prod _ hint

/-- Finite-box conditional partition function `Z_B(U) = ∫ exp(S(spliceBox B U V)) dV`. -/
def boxZ {E : Type*} [Fintype E] [DecidableEq E]
    (S : (E → SU2) → ℝ) (B : Finset E) (U : E → SU2) : ℝ :=
  ∫ V, Real.exp (S (spliceBox B U V)) ∂piHaar {e // e ∈ B}

/-- Finite-box conditional expectation `(Γ_B F)(U) = 𝔼_S[F | U_{B^c}]`. -/
def boxCond {E : Type*} [Fintype E] [DecidableEq E]
    (S : (E → SU2) → ℝ) (B : Finset E) (F : (E → SU2) → ℝ) (U : E → SU2) : ℝ :=
  (boxZ S B U)⁻¹ *
    ∫ V, F (spliceBox B U V) * Real.exp (S (spliceBox B U V)) ∂piHaar {e // e ∈ B}

/-- Literal 4D Wilson finite-box conditional partition function on `Config4 L T`. -/
def boxZ4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (B : Finset (Link4 L T))
    (U : Config4 L T) : ℝ :=
  boxZ (wilsonAction4 β) B U

/-- Literal 4D Wilson finite-box conditional expectation on `Config4 L T`. -/
def boxCond4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (B : Finset (Link4 L T))
    (F : Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  boxCond (wilsonAction4 β) B F U

/-- Literal 4D Wilson finite-box conditional variance `Var_B(F | U_{B^c})` on `Config4 L T`. -/
def boxVar4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (B : Finset (Link4 L T))
    (F : Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  boxCond4 L T β B (fun W => (F W - boxCond4 L T β B F U) ^ 2) U

private lemma continuous_spliceBox_prod {E : Type*} [DecidableEq E] (B : Finset E) :
    Continuous (fun p : (E → SU2) × ({e // e ∈ B} → SU2) => spliceBox B p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold spliceBox
  by_cases h : e ∈ B
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply (⟨e, h⟩ : {e // e ∈ B})).comp continuous_snd
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

private lemma continuous_box_integral {E : Type*} [Fintype E] [DecidableEq E] (B : Finset E)
    {H : (E → SU2) → ℝ} (hH : Continuous H) :
    Continuous (fun U : E → SU2 => ∫ V, H (spliceBox B U V) ∂piHaar {e // e ∈ B}) := by
  have hcomp : Continuous (fun p : (E → SU2) × ({e // e ∈ B} → SU2) => H (spliceBox B p.1 p.2)) :=
    hH.comp (continuous_spliceBox_prod B)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp.continuousOn
  rw [continuous_iff_continuousAt]
  intro U₀
  refine MeasureTheory.continuousAt_of_dominated (μ := piHaar {e // e ∈ B})
    (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · exact Filter.Eventually.of_forall fun U =>
      (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun U => Filter.Eventually.of_forall fun V =>
      hM (U, V) (Set.mem_univ _)
  · exact Filter.Eventually.of_forall fun V =>
      (hcomp.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma boxZ_pos {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS : Continuous S) (B : Finset E) (U : E → SU2) :
    0 < boxZ S B U := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  have hM' : ∀ W : E → SU2, |S W| ≤ M := fun W => by
    simpa [Real.norm_eq_abs] using hM W (Set.mem_univ W)
  have hint : Integrable (fun V : {e // e ∈ B} → SU2 => Real.exp (S (spliceBox B U V)))
      (piHaar {e // e ∈ B}) :=
    (Real.continuous_exp.comp (hS.comp ((continuous_spliceBox_prod B).comp
      (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : {e // e ∈ B} → SU2, Real.exp (-M) ∂piHaar {e // e ∈ B} ≤ boxZ S B U :=
    integral_mono (integrable_const _) hint fun V =>
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hM' _))
  have hc : ∫ _ : {e // e ∈ B} → SU2, Real.exp (-M) ∂piHaar {e // e ∈ B} = Real.exp (-M) := by
    simp [integral_const]
  linarith [Real.exp_pos (-M)]

private lemma continuous_boxCond {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (B : Finset E) :
    Continuous (boxCond S B F) := by
  unfold boxCond
  have hZ : Continuous (boxZ S B) := continuous_box_integral B (Real.continuous_exp.comp hS)
  have hN : Continuous (fun U => ∫ V, F (spliceBox B U V) *
      Real.exp (S (spliceBox B U V)) ∂piHaar {e // e ∈ B}) :=
    continuous_box_integral B (hF.mul (Real.continuous_exp.comp hS))
  exact (hZ.inv₀ fun U => (boxZ_pos hS B U).ne').mul hN

private lemma boxCond_eq_of_ext_eq {E : Type*} [Fintype E] [DecidableEq E]
    (S : (E → SU2) → ℝ) (B : Finset E) (F : (E → SU2) → ℝ) {U W : E → SU2}
    (hUW : ∀ e, e ∉ B → U e = W e) :
    boxCond S B F U = boxCond S B F W := by
  have hsp : ∀ V : {e // e ∈ B} → SU2, spliceBox B U V = spliceBox B W V := fun V => by
    funext e; unfold spliceBox; by_cases h : e ∈ B <;> simp [h, hUW]
  unfold boxCond boxZ
  simp_rw [hsp]

private lemma abs_boxCond_le {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F)
    {M : ℝ} (hM : ∀ U, |F U| ≤ M) (B : Finset E) (U : E → SU2) :
    |boxCond S B F U| ≤ M := by
  have hZ : 0 < boxZ S B U := boxZ_pos hS B U
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM U)
  have hint_w : Integrable (fun V : {e // e ∈ B} → SU2 => Real.exp (S (spliceBox B U V)))
      (piHaar {e // e ∈ B}) :=
    (Real.continuous_exp.comp (hS.comp ((continuous_spliceBox_prod B).comp
      (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_fw : Integrable (fun V : {e // e ∈ B} → SU2 =>
      F (spliceBox B U V) * Real.exp (S (spliceBox B U V))) (piHaar {e // e ∈ B}) :=
    ((hF.mul (Real.continuous_exp.comp hS)).comp ((continuous_spliceBox_prod B).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold boxCond
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  have hle : |∫ V, F (spliceBox B U V) * Real.exp (S (spliceBox B U V)) ∂piHaar {e // e ∈ B}| ≤
      M * boxZ S B U := by
    calc |∫ V, F (spliceBox B U V) * Real.exp (S (spliceBox B U V)) ∂piHaar {e // e ∈ B}|
        ≤ ∫ V, |F (spliceBox B U V) * Real.exp (S (spliceBox B U V))| ∂piHaar {e // e ∈ B} :=
          abs_integral_le_integral_abs
      _ ≤ ∫ V, M * Real.exp (S (spliceBox B U V)) ∂piHaar {e // e ∈ B} :=
          integral_mono hint_fw.abs (hint_w.const_mul M) fun V => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
      _ = M * boxZ S B U := integral_const_mul M _
  calc (boxZ S B U)⁻¹ * |∫ V, F (spliceBox B U V) * Real.exp (S (spliceBox B U V))
        ∂piHaar {e // e ∈ B}|
      ≤ (boxZ S B U)⁻¹ * (M * boxZ S B U) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZ).le
    _ = M := by field_simp [hZ.ne']

private lemma gibbsExpect_boxCond_mul {E : Type*} [Fintype E] [DecidableEq E]
    {S F G : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (hG : Continuous G)
    (B : Finset E) (hG_indep : ∀ U W, (∀ e, e ∉ B → U e = W e) → G U = G W) :
    gibbsExpect S (fun U => boxCond S B F U * G U) = gibbsExpect S (fun U => F U * G U) := by
  unfold gibbsExpect
  congr 1
  have hH1_c : Continuous (fun U => boxCond S B F U * G U * gibbsWeight S U) :=
    ((continuous_boxCond hS hF B).mul hG).mul (Real.continuous_exp.comp hS)
  have hH2_c : Continuous (fun U => F U * G U * gibbsWeight S U) :=
    (hF.mul hG).mul (Real.continuous_exp.comp hS)
  obtain ⟨M1, hM1⟩ := isCompact_univ.exists_bound_of_continuousOn hH1_c.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_univ.exists_bound_of_continuousOn hH2_c.continuousOn
  rw [integral_piHaar_box B hH1_c.measurable ⟨M1, fun U => by simpa [Real.norm_eq_abs] using hM1 U (Set.mem_univ U)⟩,
      integral_piHaar_box B hH2_c.measurable ⟨M2, fun U => by simpa [Real.norm_eq_abs] using hM2 U (Set.mem_univ U)⟩]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Uext => ?_)
  let U₀ : E → SU2 := (piBoxEquiv B).symm (Uext, fun _ => 1)
  have hsp : ∀ V : {e // e ∈ B} → SU2, (piBoxEquiv B).symm (Uext, V) = spliceBox B U₀ V :=
    fun V => (piBoxEquiv_symm_eq_splice B Uext (fun _ => 1) V).symm
  have hext : ∀ V : {e // e ∈ B} → SU2, ∀ e, e ∉ B → spliceBox B U₀ V e = U₀ e :=
    fun V e he => by simp [spliceBox, he]
  simp_rw [hsp]
  have hbc : ∀ V : {e // e ∈ B} → SU2, boxCond S B F (spliceBox B U₀ V) = boxCond S B F U₀ :=
    fun V => boxCond_eq_of_ext_eq S B F (hext V)
  have hGeq : ∀ V : {e // e ∈ B} → SU2, G (spliceBox B U₀ V) = G U₀ :=
    fun V => hG_indep _ _ (hext V)
  simp_rw [hbc, hGeq]
  have hconst : (fun V : {e // e ∈ B} → SU2 =>
      boxCond S B F U₀ * G U₀ * gibbsWeight S (spliceBox B U₀ V)) =
      fun V => (boxCond S B F U₀ * G U₀) * Real.exp (S (spliceBox B U₀ V)) := rfl
  rw [hconst, integral_const_mul]
  change (boxCond S B F U₀ * G U₀) * boxZ S B U₀ =
    ∫ V, F (spliceBox B U₀ V) * G U₀ * Real.exp (S (spliceBox B U₀ V)) ∂piHaar {e // e ∈ B}
  have hZ : boxZ S B U₀ ≠ 0 := (boxZ_pos hS B U₀).ne'
  have hmul : (fun V : {e // e ∈ B} → SU2 =>
      F (spliceBox B U₀ V) * G U₀ * Real.exp (S (spliceBox B U₀ V))) =
      fun V => G U₀ * (F (spliceBox B U₀ V) * Real.exp (S (spliceBox B U₀ V))) := by
    funext V; ring
  rw [hmul, integral_const_mul]
  unfold boxCond
  field_simp [hZ]

/-- **Theorem 1 (Literal 4D Finite-Box Conditional Tower & Covariance Invariance):**
For ALL `L, T`, `β : ℝ`, finite box `B : Finset (Link4 L T)`, and continuous `F, G : Config4 L T → ℝ`
where `G` does not depend on links in `B`:
1. `boxCond4 L T β B F` is continuous;
2. `wilsonExpect4 L T β (fun U => boxCond4 L T β B F U * G U) = wilsonExpect4 L T β (fun U => F U * G U)`;
3. `wilsonExpect4 L T β (boxCond4 L T β B F) = wilsonExpect4 L T β F`;
4. `wilsonCov4 L T β (boxCond4 L T β B F) G = wilsonCov4 L T β F G`. -/
theorem wilsonExpect4_boxCond4_tower (L T : ℕ) [NeZero L] [NeZero T]
    (β : ℝ) (B : Finset (Link4 L T))
    {F G : Config4 L T → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ U W, (∀ e, e ∉ B → U e = W e) → G U = G W) :
    Continuous (boxCond4 L T β B F) ∧
    wilsonExpect4 L T β (fun U => boxCond4 L T β B F U * G U) =
      wilsonExpect4 L T β (fun U => F U * G U) ∧
    wilsonExpect4 L T β (boxCond4 L T β B F) = wilsonExpect4 L T β F ∧
    wilsonCov4 L T β (boxCond4 L T β B F) G = wilsonCov4 L T β F G := by
  have hS : Continuous (wilsonAction4 (L := L) (T := T) β) := continuous_wilsonAction4 β
  have hcont : Continuous (boxCond4 L T β B F) := continuous_boxCond hS hF B
  have hmul : wilsonExpect4 L T β (fun U => boxCond4 L T β B F U * G U) =
      wilsonExpect4 L T β (fun U => F U * G U) := by
    change gibbsExpect (wilsonAction4 β) (fun U => boxCond (wilsonAction4 β) B F U * G U) =
      gibbsExpect (wilsonAction4 β) (fun U => F U * G U)
    exact gibbsExpect_boxCond_mul hS hF hG B hG_indep
  have hexp : wilsonExpect4 L T β (boxCond4 L T β B F) = wilsonExpect4 L T β F := by
    have h1 := gibbsExpect_boxCond_mul hS hF (G := fun _ => (1 : ℝ)) continuous_const B
      (fun _ _ _ => rfl)
    simpa [wilsonExpect4, gibbsExpect, wilsonPartition4, gibbsPartition, wilsonWeight4,
      gibbsWeight, configHaar4, boxCond4] using h1
  have hcov : wilsonCov4 L T β (boxCond4 L T β B F) G = wilsonCov4 L T β F G := by
    unfold wilsonCov4; rw [hmul, hexp]
  exact ⟨hcont, hmul, hexp, hcov⟩

private lemma linkSetDist4_le_add {L T : ℕ} (A : Finset (Link4 L T)) (hA : A.Nonempty)
    (e e' : Link4 L T) :
    linkSetDist4 A hA e' ≤ linkSetDist4 A hA e + linkDist4 e e' := by
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hA (fun a => linkDist4 a e)
  have h1 : linkSetDist4 A hA e' ≤ linkDist4 a e' := Finset.inf'_le _ ha
  have h2 : linkDist4 a e' ≤ linkDist4 a e + linkDist4 e e' := siteDist4_triangle a.1 e.1 e'.1
  have h3 : linkSetDist4 A hA e = linkDist4 a e := ha_eq
  omega

private lemma boxLip_abs_sub_le_two_sum {L T : ℕ} [NeZero L] [NeZero T]
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ} (hF : IsChordalLinkLip F v) (U V : Config4 L T) :
    |F U - F V| ≤ 2 * ∑ e : Link4 L T, v e := by
  have hlip : IsLinkLip F (fun e => 2 * v e) := by
    refine ⟨fun e => mul_nonneg (by norm_num) (hF.1 e), fun U' V' e hUV => ?_⟩
    calc |F U' - F V'| ≤ v e * Concrete4DWeakLattice.su2ChordDist (U' e) (V' e) := hF.2 U' V' e hUV
      _ ≤ v e * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (hF.1 e)
        unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have h1 := (U' e).2; have h2 := (V' e).2
        have hcs := qdot_sq_le (U' e).1 (V' e).1
        have hdot : -1 ≤ qdot (U' e).1 (V' e).1 := by
          have hsq : (qdot (U' e).1 (V' e).1) ^ 2 ≤ 1 := by simpa [qnormSq_su2] using hcs
          nlinarith [sq_nonneg (qdot (U' e).1 (V' e).1 + 1)]
        have hexp : qnormSq ((U' e).1 - (V' e).1) =
            qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
          unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
        rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
      _ = 2 * v e := mul_comm _ _
  have h := hlip.abs_sub_le_finset Finset.univ U V (fun e he => absurd (Finset.mem_univ e) he)
  simpa [Finset.mul_sum] using h

/-- **Theorem 2 (Literal 4D Finite-Box Dobrushin–Shlosman Uniqueness & Exponential Clustering):**
Directly on the literal 4D `SU(2)` Wilson torus `Config4 L T`: suppose every link `e` belongs
to a finite box `box e` of link-graph radius `≤ R` whose literal finite-box conditional operator
`boxCond4 L T β (box e)` has boundary influence weights `c e a f ≥ 0` (range `≤ R + 1`) with
contraction factor `∑_{f ∉ box e} c e a f ≤ θ < 1` (`0 < θ < 1`).
Then for ALL nonempty `A, B : Finset (Link4 L T)` and ALL continuous `F, G : Config4 L T → ℝ`
with `IsChordalLinkLip F v` supported on `A`, `G` supported on `B`, and `|G U - G V| ≤ oscG`:
```
  |wilsonCov4 L T β F G| ≤
    2 * exp (lam * R) * (∑ e ∈ A, v e) * oscG * exp (-lam * linkFinsetDist4 A B),
  where lam = -log θ / (R + 1) > 0.
``` -/
theorem wilson4D_finite_box_ds_exponential_decay (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} {R : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (box : Link4 L T → Finset (Link4 L T))
    (c : Link4 L T → Link4 L T → Link4 L T → ℝ)
    (he_mem : ∀ e, e ∈ box e)
    (hbox_rad : ∀ e, ∀ a ∈ box e, linkDist4 e a ≤ R)
    (hc_nn : ∀ e a f, 0 ≤ c e a f)
    (hc_range : ∀ e, ∀ a ∈ box e, ∀ f, f ∉ box e → c e a f ≠ 0 → linkDist4 a f ≤ R + 1)
    (hc_sum : ∀ e, ∀ a ∈ box e, ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f ≤ θ)
    (hds : ∀ e, ∀ {H : Config4 L T → ℝ} {w : Link4 L T → ℝ},
      Continuous H → IsChordalLinkLip H w →
      IsChordalLinkLip (boxCond4 L T β (box e) H)
        (fun f => if f ∈ box e then 0 else w f + ∑ a ∈ box e, c e a f * w a))
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    let lam : ℝ := -Real.log θ / ((R : ℝ) + 1)
    |wilsonCov4 L T β F G| ≤
      2 * Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * oscG *
        Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) := by
  intro lam
  have hS : Continuous (wilsonAction4 (L := L) (T := T) β) := continuous_wilsonAction4 β
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) := hS.measurable
  have hS_bd : ∃ M : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ M :=
    ⟨|β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ), fun U => wilsonAction4_abs_le β U⟩
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  have hF_bd : ∀ U : Config4 L T, |F U| ≤ MF := fun U => by
    simpa [Real.norm_eq_abs] using hMF U (Set.mem_univ U)
  obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hG_bd : ∃ M : ℝ, ∀ U : Config4 L T, |G U| ≤ M :=
    ⟨MG, fun U => by simpa [Real.norm_eq_abs] using hMG U (Set.mem_univ U)⟩
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg (G (fun _ => 1) - G (fun _ => 1))).trans (hoscG _ _)
  have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hlog_pos : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hlam_pos : 0 < lam := div_pos hlog_pos hR1_pos
  have hexp_R1 : θ * Real.exp (lam * ((R : ℝ) + 1)) = 1 := by
    have hmul : lam * ((R : ℝ) + 1) = -Real.log θ := div_mul_cancel₀ _ hR1_pos.ne'
    rw [hmul, Real.exp_neg, Real.exp_log hθ0, mul_inv_cancel₀ hθ0.ne']
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  let far : Finset (Link4 L T) := Finset.univ.filter (fun e => Disjoint (box e) B)
  let nearB : Finset (Link4 L T) := Finset.univ.filter (fun e => ¬ Disjoint (box e) B)
  have hbox_step : ∀ (e : Link4 L T) (w : Link4 L T → ℝ), (∀ x, 0 ≤ w x) →
      let w' : Link4 L T → ℝ := fun f => if f ∈ box e then 0 else w f + ∑ a ∈ box e, c e a f * w a
      (∑ f : Link4 L T, Real.exp (lam * d f) * w' f ≤ ∑ f : Link4 L T, Real.exp (lam * d f) * w f) ∧
      (∑ f : Link4 L T, w' f ≤ (∑ f : Link4 L T, w f) - (1 - θ) * w e) := by
    intro e w hw_nn w'
    have hsplit : ∀ g : Link4 L T → ℝ,
        ∑ f : Link4 L T, g f =
          (∑ f ∈ box e, g f) + ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), g f := fun g => by
      have hunion : box e ∪ Finset.univ.filter (fun f => f ∉ box e) = Finset.univ := by
        ext f; simp [em]
      have hdisj : Disjoint (box e) (Finset.univ.filter (fun f => f ∉ box e)) := by
        rw [Finset.disjoint_left]; intro f hf; simp [hf]
      rw [← Finset.sum_union hdisj, hunion]
    have hout_eq : ∑ f : Link4 L T, Real.exp (lam * d f) * w' f =
        (∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), Real.exp (lam * d f) * w f) +
        ∑ a ∈ box e, w a * ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e),
          c e a f * Real.exp (lam * d f) := by
      rw [hsplit (fun f => Real.exp (lam * d f) * w' f)]
      have h0 : ∑ f ∈ box e, Real.exp (lam * d f) * w' f = 0 :=
        Finset.sum_eq_zero fun f hf => by simp [w', hf]
      rw [h0, zero_add]
      have h1 : ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), Real.exp (lam * d f) * w' f =
          (∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), Real.exp (lam * d f) * w f) +
          ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e),
            ∑ a ∈ box e, Real.exp (lam * d f) * (c e a f * w a) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f hf => ?_
        have hf' : f ∉ box e := (Finset.mem_filter.mp hf).2
        simp only [w', hf', ↓reduceIte, mul_add, Finset.mul_sum]
      rw [h1]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    have hlyap : ∑ f : Link4 L T, Real.exp (lam * d f) * w' f ≤
        ∑ f : Link4 L T, Real.exp (lam * d f) * w f := by
      rw [hout_eq, hsplit (fun f => Real.exp (lam * d f) * w f), add_comm (∑ f ∈ box e, _)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun a ha => ?_)
      have hterm : ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f * Real.exp (lam * d f) ≤
          Real.exp (lam * d a) := by
        calc ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f * Real.exp (lam * d f)
            ≤ ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e),
                c e a f * (Real.exp (lam * d a) * Real.exp (lam * ((R : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun f hf => ?_
              have hf' : f ∉ box e := (Finset.mem_filter.mp hf).2
              by_cases hc0 : c e a f = 0
              · simp [hc0]
              · have hdist := hc_range e a ha f hf' hc0
                have hlip := linkSetDist4_le_add A hA a f
                have hdf : d f ≤ d a + ((R : ℝ) + 1) := by
                  dsimp only [d]; exact_mod_cast (hlip.trans (Nat.add_le_add_left hdist _))
                refine mul_le_mul_of_nonneg_left ?_ (hc_nn e a f)
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by nlinarith)
          _ = (∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f) *
                (Real.exp (lam * d a) * Real.exp (lam * ((R : ℝ) + 1))) := (Finset.sum_mul ..).symm
          _ ≤ θ * (Real.exp (lam * d a) * Real.exp (lam * ((R : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (hc_sum e a ha) (by positivity)
          _ = Real.exp (lam * d a) * (θ * Real.exp (lam * ((R : ℝ) + 1))) := by ring
          _ = Real.exp (lam * d a) := by rw [hexp_R1, mul_one]
      have h2 := mul_le_mul_of_nonneg_left hterm (hw_nn a)
      linarith
    have hmass : ∑ f : Link4 L T, w' f ≤ (∑ f : Link4 L T, w f) - (1 - θ) * w e := by
      have hout_m : ∑ f : Link4 L T, w' f =
          (∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), w f) +
          ∑ a ∈ box e, w a * ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f := by
        rw [hsplit w']
        have h0 : ∑ f ∈ box e, w' f = 0 := Finset.sum_eq_zero fun f hf => by simp [w', hf]
        rw [h0, zero_add]
        have h1 : ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), w' f =
            (∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), w f) +
            ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), ∑ a ∈ box e, c e a f * w a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f hf => ?_
          have hf' : f ∉ box e := (Finset.mem_filter.mp hf).2
          simp only [w', hf', ↓reduceIte]
        rw [h1]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by ring
      have hle_box : ∑ a ∈ box e, w a * ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f ≤
          ∑ a ∈ box e, θ * w a :=
        Finset.sum_le_sum fun a ha => by
          have := mul_le_mul_of_nonneg_left (hc_sum e a ha) (hw_nn a); linarith
      have hsingle : (1 - θ) * w e ≤ ∑ a ∈ box e, (1 - θ) * w a :=
        Finset.single_le_sum (f := fun a => (1 - θ) * w a)
          (fun a _ => mul_nonneg (by linarith) (hw_nn a)) (he_mem e)
      have hcomb : (∑ a ∈ box e, w a) - ∑ a ∈ box e, θ * w a = ∑ a ∈ box e, (1 - θ) * w a := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hout_m, hsplit w]
      linarith
    exact ⟨hlyap, hmass⟩
  -- Build a recursive sweep of `boxCond4` on `far` via `Nat.rec`, tracking `(F_n, v_n)` + total mass drop
  let step : (Config4 L T → ℝ) × (Link4 L T → ℝ) → (Config4 L T → ℝ) × (Link4 L T → ℝ) := fun p =>
    if hne : far.Nonempty then
      let eStar := Classical.choose (Finset.exists_max_image far p.2 hne)
      (boxCond4 L T β (box eStar) p.1,
       fun f => if f ∈ box eStar then 0 else p.2 f + ∑ a ∈ box eStar, c eStar a f * p.2 a)
    else p
  let seq : ℕ → (Config4 L T → ℝ) × (Link4 L T → ℝ) := fun n => step^[n] (F, v)
  have hinv : ∀ n : ℕ,
      Continuous (seq n).1 ∧
      (∀ U, |(seq n).1 U| ≤ MF) ∧
      IsChordalLinkLip (seq n).1 (seq n).2 ∧
      (∑ e : Link4 L T, Real.exp (lam * d e) * (seq n).2 e ≤
        ∑ e : Link4 L T, Real.exp (lam * d e) * v e) ∧
      wilsonCov4 L T β (seq n).1 G = wilsonCov4 L T β F G := by
    intro n
    induction n with
    | zero => exact ⟨hF_cont, hF_bd, hF_lip, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨hFn_c, hFn_bd, hFn_lip, hlyap, hcov⟩ := ih
      have hseq_succ : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n (F, v)
      rw [hseq_succ]
      dsimp only [step]
      by_cases hne : far.Nonempty
      · simp only [hne, ↓reduceDIte]
        set eStar := Classical.choose (Finset.exists_max_image far (seq n).2 hne)
        have heStar_mem : eStar ∈ far := (Classical.choose_spec (Finset.exists_max_image far (seq n).2 hne)).1
        have hdisj : Disjoint (box eStar) B := (Finset.mem_filter.mp heStar_mem).2
        have hG_indep : ∀ U W, (∀ e, e ∉ box eStar → U e = W e) → G U = G W := fun U W hUW =>
          hG_dep U W fun b hb => hUW b (Finset.disjoint_right.mp hdisj hb)
        have htow := wilsonExpect4_boxCond4_tower L T β (box eStar) hFn_c hG_cont hG_indep
        refine ⟨htow.1, fun U => abs_boxCond_le hS hFn_c hFn_bd (box eStar) U,
          hds eStar hFn_c hFn_lip, ?_, htow.2.2.2.trans hcov⟩
        exact (hbox_step eStar (seq n).2 hFn_lip.1).1.trans hlyap
      · simp only [hne, ↓reduceDIte]
        exact ⟨hFn_c, hFn_bd, hFn_lip, hlyap, hcov⟩
  -- Mass-drop lemma at every step `n`
  have hdrop : ∀ n : ℕ, ∀ e ∈ far,
      (1 - θ) * (seq n).2 e ≤ (∑ x : Link4 L T, (seq n).2 x) - ∑ x : Link4 L T, (seq (n + 1)).2 x := by
    intro n e he
    have hne : far.Nonempty := ⟨e, he⟩
    have hseq_succ : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n (F, v)
    rw [hseq_succ]; dsimp only [step]; simp only [hne, ↓reduceDIte]
    set eStar := Classical.choose (Finset.exists_max_image far (seq n).2 hne)
    have hmax : (seq n).2 e ≤ (seq n).2 eStar :=
      (Classical.choose_spec (Finset.exists_max_image far (seq n).2 hne)).2 e he
    have hm := (hbox_step eStar (seq n).2 (hinv n).2.2.1.1).2
    have h1 : (1 - θ) * (seq n).2 e ≤ (1 - θ) * (seq n).2 eStar :=
      mul_le_mul_of_nonneg_left hmax (by linarith)
    linarith
  let D : ℝ := (linkFinsetDist4 A B hA hB : ℝ)
  have hnearB_dist : ∀ x ∈ nearB, D - (R : ℝ) ≤ d x := by
    intro x hx
    have hnd : ¬ Disjoint (box x) B := (Finset.mem_filter.mp hx).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨b, hb_box, hb_B⟩ := hnd
    have hxb : linkDist4 x b ≤ R := hbox_rad x b hb_box
    have hDb : linkFinsetDist4 A B hA hB ≤ linkSetDist4 A hA b := Finset.inf'_le _ hb_B
    have hlip := linkSetDist4_le_add A hA x b
    have hnat : linkFinsetDist4 A B hA hB ≤ linkSetDist4 A hA x + R := by omega
    dsimp only [D, d]
    have hcast : (linkFinsetDist4 A B hA hB : ℝ) ≤ (linkSetDist4 A hA x : ℝ) + (R : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsumA : ∑ e : Link4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      dsimp only [d]
      rw [linkSetDist4_eq_zero_of_mem hA he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  -- For EVERY `N ≥ 1`, pigeonhole yields `n < N` with `∑_{far} v_n ≤ |far| * S₀ / ((1 - θ) * N)`
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      |wilsonCov4 L T β F G| ≤
        2 * (Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * Real.exp (-lam * D) +
          (far.card : ℝ) * (∑ x : Link4 L T, v x) / ((1 - θ) * (N : ℝ))) * oscG := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have h1θ_pos : 0 < 1 - θ := by linarith
    -- Existence of `n < N` with `∀ e ∈ far, (1 - θ) * (seq n).2 e ≤ (∑ v) / N`
    have hex_n : ∃ n < N, ∀ e ∈ far, (1 - θ) * (seq n).2 e ≤ (∑ x : Link4 L T, v x) / (N : ℝ) := by
      by_cases hne : far.Nonempty
      · let m : ℕ → ℝ := fun n =>
          (seq n).2 (Classical.choose (Finset.exists_max_image far (seq n).2 hne))
        have hm_max : ∀ n, ∀ e ∈ far, (seq n).2 e ≤ m n := fun n e he =>
          (Classical.choose_spec (Finset.exists_max_image far (seq n).2 hne)).2 e he
        have hm_drop : ∀ n, (1 - θ) * m n ≤
            (∑ x : Link4 L T, (seq n).2 x) - ∑ x : Link4 L T, (seq (n + 1)).2 x := fun n =>
          hdrop n _ (Classical.choose_spec (Finset.exists_max_image far (seq n).2 hne)).1
        have htele : ∑ n ∈ Finset.range N, (1 - θ) * m n ≤ ∑ x : Link4 L T, v x := by
          calc ∑ n ∈ Finset.range N, (1 - θ) * m n
              ≤ ∑ n ∈ Finset.range N,
                  ((∑ x : Link4 L T, (seq n).2 x) - ∑ x : Link4 L T, (seq (n + 1)).2 x) :=
                Finset.sum_le_sum fun n _ => hm_drop n
            _ = (∑ x : Link4 L T, (seq 0).2 x) - ∑ x : Link4 L T, (seq N).2 x := by
                have := Finset.sum_range_sub' (fun n => ∑ x : Link4 L T, (seq n).2 x) N
                linarith
            _ ≤ ∑ x : Link4 L T, (seq 0).2 x := by
                have hnn : 0 ≤ ∑ x : Link4 L T, (seq N).2 x :=
                  Finset.sum_nonneg fun x _ => (hinv N).2.2.1.1 x
                linarith
            _ = ∑ x : Link4 L T, v x := rfl
        by_contra hall
        push Not at hall
        have hgt : ∀ n ∈ Finset.range N, (∑ x : Link4 L T, v x) / (N : ℝ) < (1 - θ) * m n := by
          intro n hn
          obtain ⟨e, he, hlt⟩ := hall n (Finset.mem_range.mp hn)
          exact hlt.trans_le (mul_le_mul_of_nonneg_left (hm_max n e he) h1θ_pos.le)
        have hsum_gt : ∑ _n ∈ Finset.range N, (∑ x : Link4 L T, v x) / (N : ℝ) <
            ∑ n ∈ Finset.range N, (1 - θ) * m n :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
        have hconst : ∑ _n ∈ Finset.range N, (∑ x : Link4 L T, v x) / (N : ℝ) =
            ∑ x : Link4 L T, v x := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_pos.ne']
        linarith
      · refine ⟨0, by omega, fun e he => absurd ⟨e, he⟩ hne⟩
    obtain ⟨n, _, hn_far⟩ := hex_n
    obtain ⟨hFn_c, hFn_bd, hFn_lip, hlyap, hcov⟩ := hinv n
    let U0 : Config4 L T := fun _ => 1
    rw [← hcov]
    change |gibbsCov (wilsonAction4 β) (seq n).1 G| ≤ _
    rw [gibbsCov_eq_expect_centered hS_meas hS_bd hFn_c.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd ((seq n).1 U0)]
    have hnear_le : ∑ x ∈ nearB, (seq n).2 x ≤
        Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * (D - (R : ℝ))) * ∑ x ∈ nearB, (seq n).2 x ≤ ∑ e ∈ A, v e := by
        rw [Finset.mul_sum, ← hsumA]
        calc ∑ x ∈ nearB, Real.exp (lam * (D - (R : ℝ))) * (seq n).2 x
            ≤ ∑ x ∈ nearB, Real.exp (lam * d x) * (seq n).2 x := Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hnearB_dist x hx) hlam_pos.le))
                (hFn_lip.1 x)
          _ ≤ ∑ x : Link4 L T, Real.exp (lam * d x) * (seq n).2 x :=
              Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 x)
          _ ≤ ∑ x : Link4 L T, Real.exp (lam * d x) * v x := hlyap
      have hexp_eq : Real.exp (-(lam * (D - (R : ℝ)))) =
          Real.exp (lam * (R : ℝ)) * Real.exp (-lam * D) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ∑ x ∈ nearB, (seq n).2 x
          = Real.exp (-(lam * (D - (R : ℝ)))) *
              (Real.exp (lam * (D - (R : ℝ))) * ∑ x ∈ nearB, (seq n).2 x) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(lam * (D - (R : ℝ)))) * ∑ e ∈ A, v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * Real.exp (-lam * D) := by
            rw [hexp_eq]; ring
    have hfar_le : ∑ x ∈ far, (seq n).2 x ≤
        (far.card : ℝ) * (∑ x : Link4 L T, v x) / ((1 - θ) * (N : ℝ)) := by
      have hpt : ∀ x ∈ far, (seq n).2 x ≤ (∑ y : Link4 L T, v y) / ((1 - θ) * (N : ℝ)) := fun x hx => by
        have h1 := hn_far x hx
        rw [le_div_iff₀ (mul_pos h1θ_pos hN_pos)]
        rw [le_div_iff₀ hN_pos] at h1
        linarith
      calc ∑ x ∈ far, (seq n).2 x
          ≤ ∑ _x ∈ far, (∑ y : Link4 L T, v y) / ((1 - θ) * (N : ℝ)) := Finset.sum_le_sum hpt
        _ = (far.card : ℝ) * (∑ y : Link4 L T, v y) / ((1 - θ) * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hsplit_univ : ∑ x : Link4 L T, (seq n).2 x =
        (∑ x ∈ nearB, (seq n).2 x) + ∑ x ∈ far, (seq n).2 x := by
      have hunion : nearB ∪ far = Finset.univ := by ext x; simp [nearB, far]; tauto
      have hdisj : Disjoint nearB far := by
        rw [Finset.disjoint_left]; intro x hx; simp [nearB, far] at hx ⊢; exact hx
      rw [← Finset.sum_union hdisj, hunion]
    have hS0_nn : 0 ≤ ∑ x : Link4 L T, v x := Finset.sum_nonneg fun x _ => hF_lip.1 x
    have hA_nn : 0 ≤ ∑ e ∈ A, v e := Finset.sum_nonneg fun e _ => hF_lip.1 e
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_c.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |(seq n).1 U - (seq n).1 U0|
              ≤ 2 * ∑ x : Link4 L T, (seq n).2 x := boxLip_abs_sub_le_two_sum hFn_lip U U0
            _ = 2 * ((∑ x ∈ nearB, (seq n).2 x) + ∑ x ∈ far, (seq n).2 x) := by rw [hsplit_univ]
            _ ≤ 2 * (Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * Real.exp (-lam * D) +
                (far.card : ℝ) * (∑ x : Link4 L T, v x) / ((1 - θ) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add hnear_le hfar_le) (by norm_num)
        · positivity
  -- Send `N → ∞`!
  have hlim : Tendsto (fun N : ℕ =>
      2 * (Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * Real.exp (-lam * D) +
        (far.card : ℝ) * (∑ x : Link4 L T, v x) / ((1 - θ) * (N : ℝ))) * oscG)
      atTop
      (nhds (2 * (Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * Real.exp (-lam * D) + 0) * oscG)) := by
    have hinvN : Tendsto (fun N : ℕ => ((far.card : ℝ) * (∑ x : Link4 L T, v x) / (1 - θ)) * ((N : ℝ)⁻¹))
        atTop (nhds (((far.card : ℝ) * (∑ x : Link4 L T, v x) / (1 - θ)) * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at hinvN
    have hterm : Tendsto (fun N : ℕ =>
        (far.card : ℝ) * (∑ x : Link4 L T, v x) / ((1 - θ) * (N : ℝ))) atTop (nhds 0) :=
      hinvN.congr fun N => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    exact (((hterm.const_add _).const_mul 2).mul_const oscG)
  have hle := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hbound_N⟩)
  simp only [add_zero] at hle
  linarith

/-- **Theorem 3 (Heine–Borel Literal 4D Finite-Box Dobrushin–Shlosman Crossover Upgrade):**
Upgrades Obligation 2 on `[√3/9, β_crit]` directly to the literal finite-box conditional
expectation `boxCond4 L T β (box R e)` on `Config4 L T`: if the finite-box contraction factor
`α_ds R β` is continuous in `β` and pointwise `< 1` at every `β ∈ [√3/9, β_crit]`, then there
exist uniform `R_max`, `θ_max ∈ (0, 1)`, and `μ_cross > 0` such that EVERY `β ∈ [√3/9, β_crit]`
admits a box radius `R ≤ R_max` giving UNIFORM exponential decay of literal `wilsonCov4 L T β`
at rate `≥ μ_cross` for ALL `L, T ≥ 2`! -/
theorem wilson4D_heine_borel_literal_ds_crossover {β_crit : ℝ}
    (hcross_ord : Real.sqrt 3 / 9 ≤ β_crit)
    (α_ds : ℕ → ℝ → ℝ)
    (hα_nn : ∀ R β, β ∈ Icc (Real.sqrt 3 / 9) β_crit → 0 ≤ α_ds R β)
    (hα_cont : ∀ R, Continuous (α_ds R))
    (hα_pt : ∀ β ∈ Icc (Real.sqrt 3 / 9) β_crit, ∃ R : ℕ, α_ds R β < 1) :
    ∃ (R_max : ℕ) (θ_max μ_cross : ℝ),
      0 < θ_max ∧ θ_max < 1 ∧ 0 < μ_cross ∧
      ∀ β ∈ Icc (Real.sqrt 3 / 9) β_crit, ∃ R : ℕ, R ≤ R_max ∧
        α_ds R β ≤ θ_max ∧
        μ_cross ≤ -Real.log θ_max / ((R : ℝ) + 1) ∧
        ∀ (L T : ℕ) [NeZero L] [NeZero T],
          ∀ (box : Link4 L T → Finset (Link4 L T))
            (c : Link4 L T → Link4 L T → Link4 L T → ℝ),
            (∀ e, e ∈ box e) →
            (∀ e, ∀ a ∈ box e, linkDist4 e a ≤ R) →
            (∀ e a f, 0 ≤ c e a f) →
            (∀ e, ∀ a ∈ box e, ∀ f, f ∉ box e → c e a f ≠ 0 → linkDist4 a f ≤ R + 1) →
            (∀ e, ∀ a ∈ box e, ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f ≤ α_ds R β) →
            (∀ e, ∀ {H : Config4 L T → ℝ} {w : Link4 L T → ℝ},
              Continuous H → IsChordalLinkLip H w →
              IsChordalLinkLip (boxCond4 L T β (box e) H)
                (fun f => if f ∈ box e then 0 else w f + ∑ a ∈ box e, c e a f * w a)) →
            ∀ (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
              {F G : Config4 L T → ℝ}, Continuous F →
              ∀ {v : Link4 L T → ℝ}, IsChordalLinkLip F v → (∀ e, e ∉ A → v e = 0) →
              Continuous G →
              (∀ U V, (∀ e ∈ B, U e = V e) → G U = G V) →
              ∀ {oscG : ℝ}, (∀ U V, |G U - G V| ≤ oscG) →
              |wilsonCov4 L T β F G| ≤
                2 * Real.exp ((-Real.log θ_max / ((R : ℝ) + 1)) * (R : ℝ)) *
                  (∑ e ∈ A, v e) * oscG *
                  Real.exp (-μ_cross * (linkFinsetDist4 A B hA hB : ℝ)) := by
  obtain ⟨R_max, θ_max, μ_cross, hθ0, hθ1, hμ0, hcov⟩ :=
    heine_borel_crossover_uniform_ds_contraction hcross_ord α_ds hα_nn hα_cont hα_pt
  refine ⟨R_max, θ_max, μ_cross, hθ0, hθ1, hμ0, fun β hβ => ?_⟩
  obtain ⟨R, hR_le, hα_le, hμ_le⟩ := hcov β hβ
  refine ⟨R, hR_le, hα_le, hμ_le, fun L T _ _ box c he_mem hbox_rad hc_nn hc_range hc_sum hds
    A B hA hB F G hF_cont v hF_lip hv_supp hG_cont hG_dep oscG hoscG => ?_⟩
  have hdec := wilson4D_finite_box_ds_exponential_decay L T hθ0 hθ1 box c he_mem hbox_rad
    hc_nn hc_range (fun e a ha => (hc_sum e a ha).trans hα_le) hds A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG
  have hD_nn : (0 : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := Nat.cast_nonneg _
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg (G (fun _ => 1) - G (fun _ => 1))).trans (hoscG _ _)
  have hA_nn : 0 ≤ ∑ e ∈ A, v e := Finset.sum_nonneg fun e _ => hF_lip.1 e
  have hexp_le : Real.exp (-(-Real.log θ_max / ((R : ℝ) + 1)) * (linkFinsetDist4 A B hA hB : ℝ)) ≤
      Real.exp (-μ_cross * (linkFinsetDist4 A B hA hB : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hdec.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

end FiniteBoxConditional

/-! ## Part 2: Literal 4D Open-Time & Temporal-Axial Gauge (`0 < β < √3/7 ≈ 0.24744`) -/

section TemporalAxial4D

/-- 3D periodic spatial site `Fin L × Fin L × Fin L`. -/
abbrev Site3 (L : ℕ) := Fin L × Fin L × Fin L

/-- Forward step along spatial axis `i : Fin 3` on the periodic 3-torus. -/
def stepSite3 {L : ℕ} [NeZero L] (x : Site3 L) (i : Fin 3) : Site3 L :=
  match i with
  | 0 => (finSuccMod x.1, x.2.1, x.2.2)
  | 1 => (x.1, finSuccMod x.2.1, x.2.2)
  | 2 => (x.1, x.2.1, finSuccMod x.2.2)

/-- Backward step along spatial axis `i : Fin 3` on the periodic 3-torus. -/
def backSite3 {L : ℕ} [NeZero L] (x : Site3 L) (i : Fin 3) : Site3 L :=
  match i with
  | 0 => (finPredMod x.1, x.2.1, x.2.2)
  | 1 => (x.1, finPredMod x.2.1, x.2.2)
  | 2 => (x.1, x.2.1, finPredMod x.2.2)

private lemma stepSite3_backSite3 {L : ℕ} [NeZero L] (x : Site3 L) (i : Fin 3) :
    stepSite3 (backSite3 x i) i = x := by
  fin_cases i <;> simp [stepSite3, backSite3, finSuccMod_finPredMod]

private lemma backSite3_stepSite3 {L : ℕ} [NeZero L] (x : Site3 L) (i : Fin 3) :
    backSite3 (stepSite3 x i) i = x := by
  fin_cases i <;> simp [stepSite3, backSite3, finPredMod_finSuccMod]

private lemma stepSite3_comm {L : ℕ} [NeZero L] (x : Site3 L) (i j : Fin 3) :
    stepSite3 (stepSite3 x i) j = stepSite3 (stepSite3 x j) i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma stepSite3_backSite3_comm {L : ℕ} [NeZero L] (x : Site3 L) {i j : Fin 3} (hij : i ≠ j) :
    stepSite3 (backSite3 x j) i = backSite3 (stepSite3 x i) j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

private lemma finSuccMod_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (a : Fin L) :
    finSuccMod a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSuccMod] at hv
  have ha : a.1 < L := a.2
  by_cases hlast : a.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have heq : a.1 + 1 = L := by omega
    rw [heq, Nat.mod_self] at hv; omega

private lemma stepSite3_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x : Site3 L) (i : Fin 3) :
    stepSite3 x i ≠ x := by
  intro h
  fin_cases i
  · exact finSuccMod_ne_self hL x.1 (congrArg Prod.fst h)
  · exact finSuccMod_ne_self hL x.2.1 (congrArg (fun z : Site3 L => z.2.1) h)
  · exact finSuccMod_ne_self hL x.2.2 (congrArg (fun z : Site3 L => z.2.2) h)

private lemma backSite3_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x : Site3 L) (i : Fin 3) :
    backSite3 x i ≠ x := by
  intro h
  have := congrArg (fun z => stepSite3 z i) h
  rw [stepSite3_backSite3] at this
  exact stepSite3_ne_self hL x i this.symm

/-- Spatial links on the open-time 4D lattice `(Site3 L × Fin T) × Fin 3`. -/
abbrev SpatialLink4 (L T : ℕ) := Site3 L × Fin T × Fin 3

/-- Temporal links on the open-time 4D lattice `Site3 L × Fin (T - 1)` (vertical forest!). -/
abbrev TimeLink4 (L T : ℕ) := Site3 L × Fin (T - 1)

/-- Full open-time 4D `SU(2)` gauge configuration `(Us, Ut)`. -/
abbrev OpenTimeConfig4 (L T : ℕ) := (SpatialLink4 L T → SU2) × (TimeLink4 L T → SU2)

/-- Temporal-axial gauge-fixed 4D `SU(2)` configuration (spatial links only; `Ut ≡ 1`). -/
abbrev AxialConfig4 (L T : ℕ) := SpatialLink4 L T → SU2

/-- The 3 ordered spatial plaquette plane pairs `(i, j)` with `i < j` in `Fin 3`. -/
def spatialPlaqPairs3 : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2)

/-- Spatial plaquette holonomy at `(x, t)` in plane `(i, j)`. -/
def spatialPlaqHol {L T : ℕ} [NeZero L] (Us : AxialConfig4 L T)
    (x : Site3 L) (t : Fin T) (i j : Fin 3) : SU2 :=
  Us (x, t, i) * Us (stepSite3 x i, t, j) * (Us (stepSite3 x j, t, i))⁻¹ * (Us (x, t, j))⁻¹

/-- Temporal plaquette holonomy at `(x, t)` (`t : Fin (T - 1)`) in spatial direction `i`. -/
def timePlaqHol {L T : ℕ} [NeZero L] (Us : AxialConfig4 L T) (Ut : TimeLink4 L T → SU2)
    (x : Site3 L) (t : Fin (T - 1)) (i : Fin 3) : SU2 :=
  let t0 : Fin T := ⟨t.1, by omega⟩
  let t1 : Fin T := ⟨t.1 + 1, by omega⟩
  Us (x, t0, i) * Ut (stepSite3 x i, t) * (Us (x, t1, i))⁻¹ * (Ut (x, t))⁻¹

/-- Local gauge transformation on open-time 4D `SU(2)` gauge fields. -/
def openTimeGaugeTransform {L T : ℕ} [NeZero L]
    (g : Site3 L × Fin T → SU2) (U : OpenTimeConfig4 L T) : OpenTimeConfig4 L T :=
  (fun e => g (e.1, e.2.1) * U.1 e * (g (stepSite3 e.1 e.2.2, e.2.1))⁻¹,
   fun e => g (e.1, ⟨e.2.1, by omega⟩) * U.2 e * (g (e.1, ⟨e.2.1 + 1, by omega⟩))⁻¹)

/-- Full open-time 4D `SU(2)` Wilson action. -/
def openTimeWilsonAction4 {L T : ℕ} [NeZero L] (β : ℝ) (U : OpenTimeConfig4 L T) : ℝ :=
  β * ((∑ x : Site3 L, ∑ t : Fin T, ∑ p ∈ spatialPlaqPairs3,
          SU2.normTrace (spatialPlaqHol U.1 x t p.1 p.2)) +
       (∑ x : Site3 L, ∑ t : Fin (T - 1), ∑ i : Fin 3,
          SU2.normTrace (timePlaqHol U.1 U.2 x t i)))

/-- Temporal-axial 4D `SU(2)` Wilson action (`Ut ≡ 1`). -/
def axialWilsonAction4 {L T : ℕ} [NeZero L] (β : ℝ) (Us : AxialConfig4 L T) : ℝ :=
  openTimeWilsonAction4 β (Us, fun _ => 1)

/-- Full open-time 4D product Haar measure `(piHaar SpatialLink4) × (piHaar TimeLink4)`. -/
def openTimeHaar4 (L T : ℕ) : Measure (OpenTimeConfig4 L T) :=
  (piHaar (SpatialLink4 L T)).prod (piHaar (TimeLink4 L T))

instance openTimeHaar4_isProbabilityMeasure (L T : ℕ) :
    IsProbabilityMeasure (openTimeHaar4 L T) := by
  unfold openTimeHaar4; infer_instance

/-- Open-time 4D Wilson partition function. -/
def openTimeWilsonPartition4 (L T : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∫ U, Real.exp (openTimeWilsonAction4 β U) ∂openTimeHaar4 L T

/-- Open-time 4D Wilson expectation. -/
def openTimeWilsonExpect4 (L T : ℕ) [NeZero L] (β : ℝ) (F : OpenTimeConfig4 L T → ℝ) : ℝ :=
  (openTimeWilsonPartition4 L T β)⁻¹ *
    ∫ U, F U * Real.exp (openTimeWilsonAction4 β U) ∂openTimeHaar4 L T

/-- Open-time 4D Wilson covariance. -/
def openTimeWilsonCov4 (L T : ℕ) [NeZero L] (β : ℝ) (F G : OpenTimeConfig4 L T → ℝ) : ℝ :=
  openTimeWilsonExpect4 L T β (fun U => F U * G U) -
    openTimeWilsonExpect4 L T β F * openTimeWilsonExpect4 L T β G

/-- Temporal-axial 4D Wilson expectation (`gibbsExpect (axialWilsonAction4 β)`). -/
def axialWilsonExpect4 (L T : ℕ) [NeZero L] (β : ℝ) (F : AxialConfig4 L T → ℝ) : ℝ :=
  gibbsExpect (axialWilsonAction4 β) F

/-- Temporal-axial 4D Wilson covariance (`gibbsCov (axialWilsonAction4 β)`). -/
def axialWilsonCov4 (L T : ℕ) [NeZero L] (β : ℝ) (F G : AxialConfig4 L T → ℝ) : ℝ :=
  gibbsCov (axialWilsonAction4 β) F G

/-- Recursive temporal-axial gauge transformation killing every temporal link `Ut ↦ 1`. -/
def axialGaugeNat {L T : ℕ} (Ut : TimeLink4 L T → SU2) (x : Site3 L) : ℕ → SU2
  | 0 => 1
  | k + 1 =>
    if h : k < T - 1 then axialGaugeNat Ut x k * Ut (x, ⟨k, h⟩) else 1

/-- Explicit maximal-tree temporal-axial gauge transformation on `Site3 L × Fin T`. -/
def axialGauge {L T : ℕ} (Ut : TimeLink4 L T → SU2) (s : Site3 L × Fin T) : SU2 :=
  axialGaugeNat Ut s.1 s.2.1

private lemma continuous_openTimeWilsonAction4 {L T : ℕ} [NeZero L] (β : ℝ) :
    Continuous (openTimeWilsonAction4 (L := L) (T := T) β) := by
  unfold openTimeWilsonAction4
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun p _ => SU2.continuous_normTrace.comp ?_
    unfold spatialPlaqHol
    exact ((((continuous_apply (x, t, p.1)).comp continuous_fst).mul
      ((continuous_apply (stepSite3 x p.1, t, p.2)).comp continuous_fst)).mul
      ((continuous_apply (stepSite3 x p.2, t, p.1)).comp continuous_fst).inv).mul
      ((continuous_apply (x, t, p.2)).comp continuous_fst).inv
  · refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun i _ => SU2.continuous_normTrace.comp ?_
    unfold timePlaqHol
    exact ((((continuous_apply (x, (⟨t.1, by omega⟩ : Fin T), i)).comp continuous_fst).mul
      ((continuous_apply (stepSite3 x i, t)).comp continuous_snd)).mul
      ((continuous_apply (x, (⟨t.1 + 1, by omega⟩ : Fin T), i)).comp continuous_fst).inv).mul
      ((continuous_apply (x, t)).comp continuous_snd).inv

private lemma continuous_axialWilsonAction4 {L T : ℕ} [NeZero L] (β : ℝ) :
    Continuous (axialWilsonAction4 (L := L) (T := T) β) :=
  (continuous_openTimeWilsonAction4 β).comp (continuous_id.prodMk continuous_const)

private lemma openTimeWilsonAction4_gauge_invariant {L T : ℕ} [NeZero L]
    (β : ℝ) (g : Site3 L × Fin T → SU2) (U : OpenTimeConfig4 L T) :
    openTimeWilsonAction4 β (openTimeGaugeTransform g U) = openTimeWilsonAction4 β U := by
  unfold openTimeWilsonAction4
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun p _ => ?_
    have hhol : spatialPlaqHol (openTimeGaugeTransform g U).1 x t p.1 p.2 =
        g (x, t) * spatialPlaqHol U.1 x t p.1 p.2 * (g (x, t))⁻¹ := by
      simp only [spatialPlaqHol, openTimeGaugeTransform, stepSite3_comm]; group
    rw [hhol, SU2.normTrace_conj]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun i _ => ?_
    have hhol : timePlaqHol (openTimeGaugeTransform g U).1 (openTimeGaugeTransform g U).2 x t i =
        g (x, ⟨t.1, by omega⟩) * timePlaqHol U.1 U.2 x t i * (g (x, ⟨t.1, by omega⟩))⁻¹ := by
      simp only [timePlaqHol, openTimeGaugeTransform]; group
    rw [hhol, SU2.normTrace_conj]

/-- **Theorem 4 (Exact Discrete Faddeev–Popov = 1 Temporal-Axial Gauge Equivalence):**
For ALL `L, T`, `β : ℝ`, and ALL gauge-invariant continuous observables
`F, G : OpenTimeConfig4 L T → ℝ`:
1. `openTimeWilsonAction4 β` is exactly locally gauge-invariant;
2. `openTimeWilsonExpect4 L T β F = axialWilsonExpect4 L T β (fun Us => F (Us, fun _ => 1))`;
3. `openTimeWilsonCov4 L T β F G = axialWilsonCov4 L T β (fun Us => F (Us, fun _ => 1)) (fun Us => G (Us, fun _ => 1))`. -/
theorem openTime_temporal_axial_gauge_exact_equivalence (L T : ℕ) [NeZero L] (β : ℝ)
    {F G : OpenTimeConfig4 L T → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hF_gi : ∀ g U, F (openTimeGaugeTransform g U) = F U)
    (hG_gi : ∀ g U, G (openTimeGaugeTransform g U) = G U) :
    (∀ (g : Site3 L × Fin T → SU2) (U : OpenTimeConfig4 L T),
      openTimeWilsonAction4 β (openTimeGaugeTransform g U) = openTimeWilsonAction4 β U) ∧
    openTimeWilsonExpect4 L T β F =
      axialWilsonExpect4 L T β (fun Us => F (Us, fun _ => 1)) ∧
    openTimeWilsonCov4 L T β F G =
      axialWilsonCov4 L T β (fun Us => F (Us, fun _ => 1)) (fun Us => G (Us, fun _ => 1)) := by
  have hint_eq : ∀ {H : OpenTimeConfig4 L T → ℝ}, Continuous H →
      (∀ g U, H (openTimeGaugeTransform g U) = H U) →
      ∫ U, H U ∂openTimeHaar4 L T = ∫ Us, H (Us, fun _ => 1) ∂piHaar (SpatialLink4 L T) := by
    intro H hH hH_gi
    have hint : Integrable H (openTimeHaar4 L T) :=
      hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold openTimeHaar4
    rw [integral_prod_symm H hint]
    have hinner : ∀ Ut : TimeLink4 L T → SU2,
        ∫ Us, H (Us, Ut) ∂piHaar (SpatialLink4 L T) =
          ∫ Us, H (Us, fun _ => 1) ∂piHaar (SpatialLink4 L T) := fun Ut => by
      let g : Site3 L × Fin T → SU2 := axialGauge Ut
      let L_mul : SpatialLink4 L T → SU2 := fun e => g (e.1, e.2.1)
      let R_mul : SpatialLink4 L T → SU2 := fun e => (g (stepSite3 e.1 e.2.2, e.2.1))⁻¹
      have hUt_kill : (openTimeGaugeTransform g (fun _ => 1, Ut)).2 = fun _ => 1 := by
        funext ⟨x, t⟩
        change axialGaugeNat Ut x t.1 * Ut (x, t) * (axialGaugeNat Ut x (t.1 + 1))⁻¹ = 1
        simp [axialGaugeNat, t.2]
      have hgt : ∀ Us : AxialConfig4 L T,
          openTimeGaugeTransform g (Us, Ut) = (piMulEquiv L_mul R_mul Us, fun _ => 1) := fun Us => by
        refine Prod.ext ?_ hUt_kill
        funext e; rfl
      have hmp : MeasurePreserving (piMulEquiv L_mul R_mul)
          (piHaar (SpatialLink4 L T)) (piHaar (SpatialLink4 L T)) :=
        measurePreserving_piHaar_mul L_mul R_mul
      have hcomp := hmp.integral_comp' (g := fun Us => H (Us, fun _ => 1))
      calc ∫ Us, H (Us, Ut) ∂piHaar (SpatialLink4 L T)
          = ∫ Us, H (openTimeGaugeTransform g (Us, Ut)) ∂piHaar (SpatialLink4 L T) := by
            simp_rw [hH_gi g]
        _ = ∫ Us, H (piMulEquiv L_mul R_mul Us, fun _ => 1) ∂piHaar (SpatialLink4 L T) := by
            simp_rw [hgt]
        _ = ∫ Us, H (Us, fun _ => 1) ∂piHaar (SpatialLink4 L T) := hcomp
    simp_rw [hinner]
    simp [integral_const]
  have hS_gi := fun g U => openTimeWilsonAction4_gauge_invariant (L := L) (T := T) β g U
  have hS_c := continuous_openTimeWilsonAction4 (L := L) (T := T) β
  have hZ : openTimeWilsonPartition4 L T β = gibbsPartition (axialWilsonAction4 (L := L) (T := T) β) := by
    unfold openTimeWilsonPartition4 gibbsPartition gibbsWeight axialWilsonAction4
    exact hint_eq (Real.continuous_exp.comp hS_c) (fun g U => by rw [hS_gi g U])
  have hexp : ∀ {H : OpenTimeConfig4 L T → ℝ}, Continuous H →
      (∀ g U, H (openTimeGaugeTransform g U) = H U) →
      openTimeWilsonExpect4 L T β H = axialWilsonExpect4 L T β (fun Us => H (Us, fun _ => 1)) := by
    intro H hH hH_gi
    unfold openTimeWilsonExpect4 axialWilsonExpect4 gibbsExpect gibbsWeight axialWilsonAction4
    rw [hZ]
    congr 1
    exact hint_eq (hH.mul (Real.continuous_exp.comp hS_c)) (fun g U => by rw [hH_gi g U, hS_gi g U])
  refine ⟨hS_gi, hexp hF hF_gi, ?_⟩
  unfold openTimeWilsonCov4 axialWilsonCov4 gibbsCov
  rw [hexp (H := fun U => F U * G U) (hF.mul hG) (fun g U => by rw [hF_gi g U, hG_gi g U]),
      hexp hF hF_gi, hexp hG hG_gi]
  rfl

/-- 4D open-time `ℓ∞` distance between spatial links `((x, t), i)` and `((y, s), j)`. -/
def axialLinkDist {L T : ℕ} (e₁ e₂ : SpatialLink4 L T) : ℕ :=
  max (spatialDist3 e₁.1 e₂.1) ((e₁.2.1.1 - e₂.2.1.1) + (e₂.2.1.1 - e₁.2.1.1))

private lemma axialLinkDist_self {L T : ℕ} (e : SpatialLink4 L T) : axialLinkDist e e = 0 := by
  simp [axialLinkDist, spatialDist3, torusDist_self]

private lemma axialLinkDist_triangle {L T : ℕ} (e₁ e₂ e₃ : SpatialLink4 L T) :
    axialLinkDist e₁ e₃ ≤ axialLinkDist e₁ e₂ + axialLinkDist e₂ e₃ := by
  unfold axialLinkDist spatialDist3
  have h0 := torusDist_triangle e₁.1.1 e₂.1.1 e₃.1.1
  have h1 := torusDist_triangle e₁.1.2.1 e₂.1.2.1 e₃.1.2.1
  have h2 := torusDist_triangle e₁.1.2.2 e₂.1.2.2 e₃.1.2.2
  omega

/-- Distance from a spatial link `e` to a nonempty finset `A`. -/
def axialLinkSetDist {L T : ℕ} (A : Finset (SpatialLink4 L T)) (hA : A.Nonempty)
    (e : SpatialLink4 L T) : ℕ :=
  A.inf' hA fun a => axialLinkDist a e

/-- `ℓ∞` distance between two nonempty finsets of spatial links `A, B`. -/
def axialLinkFinsetDist {L T : ℕ} (A B : Finset (SpatialLink4 L T))
    (hA : A.Nonempty) (hB : B.Nonempty) : ℕ :=
  B.inf' hB fun b => axialLinkSetDist A hA b

/-- Chordal link-Lipschitz predicate on the temporal-axial 4D configuration space `AxialConfig4 L T`. -/
def IsAxialChordalLip {L T : ℕ} (F : AxialConfig4 L T → ℝ) (v : SpatialLink4 L T → ℝ) : Prop :=
  (∀ e : SpatialLink4 L T, 0 ≤ v e) ∧
  ∀ (U V : AxialConfig4 L T) (e : SpatialLink4 L T),
    (∀ l, l ≠ e → U l = V l) →
    |F U - F V| ≤ v e * Concrete4DWeakLattice.su2ChordDist (U e) (V e)

/-- Forward spatial staple around `(x, t, i)` in orthogonal spatial direction `j : Fin 3`. -/
def axialFwdSpatialStaple {L T : ℕ} [NeZero L] (Us : AxialConfig4 L T)
    (x : Site3 L) (t : Fin T) (i j : Fin 3) : SU2 :=
  Us (x, t, j) * Us (stepSite3 x j, t, i) * (Us (stepSite3 x i, t, j))⁻¹

/-- Backward spatial staple around `(x, t, i)` in orthogonal spatial direction `j : Fin 3`. -/
def axialBwdSpatialStaple {L T : ℕ} [NeZero L] (Us : AxialConfig4 L T)
    (x : Site3 L) (t : Fin T) (i j : Fin 3) : SU2 :=
  (Us (backSite3 x j, t, j))⁻¹ * Us (backSite3 x j, t, i) *
    Us (stepSite3 (backSite3 x j) i, t, j)

/-- Exact temporal-axial staple sum around spatial link `e = (x, t, i)`:
`4` spatial staples (`3` links each) + up to `2` temporal staples (`1` link each, since `Ut ≡ 1`!). -/
def axialStapleSum {L T : ℕ} [NeZero L] (Us : AxialConfig4 L T) (e : SpatialLink4 L T) :
    Fin 4 → ℝ :=
  fun k =>
    (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
      ((axialFwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k +
       (axialBwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k)) +
    (if h : e.2.1.1 + 1 < T then (Us (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2)).1 k else 0) +
    (if h : 0 < e.2.1.1 then (Us (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2)).1 k else 0)

/-- Exact temporal-axial link-to-link staple multiplicity (total row sum `≤ 4 * 3 + 2 * 1 = 14`!). -/
def axialStapleMult {L T : ℕ} [NeZero L] (e e' : SpatialLink4 L T) : ℕ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
    ((if e' = (e.1, e.2.1, j) then 1 else 0) +
     (if e' = (stepSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
     (if e' = (stepSite3 e.1 e.2.2, e.2.1, j) then 1 else 0) +
     (if e' = (backSite3 e.1 j, e.2.1, j) then 1 else 0) +
     (if e' = (backSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
     (if e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) then 1 else 0))) +
  (if h : e.2.1.1 + 1 < T then (if e' = (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2) then 1 else 0) else 0) +
  (if h : 0 < e.2.1.1 then (if e' = (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2) then 1 else 0) else 0)

private lemma axialStapleMult_sum_le_14 {L T : ℕ} [NeZero L] (e : SpatialLink4 L T) :
    ∑ e' : SpatialLink4 L T, axialStapleMult e e' ≤ 14 := by
  unfold axialStapleMult
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ e' : SpatialLink4 L T,
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
        ((if e' = (e.1, e.2.1, j) then 1 else 0) +
         (if e' = (stepSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
         (if e' = (stepSite3 e.1 e.2.2, e.2.1, j) then 1 else 0) +
         (if e' = (backSite3 e.1 j, e.2.1, j) then 1 else 0) +
         (if e' = (backSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
         (if e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) then 1 else 0)) = 12 := by
    rw [Finset.sum_comm]
    have hcard_all : ∀ i : Fin 3, (Finset.univ.filter (fun j : Fin 3 => j ≠ i)).card = 2 := by decide
    have hcard := hcard_all e.2.2
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
        ∑ e' : SpatialLink4 L T,
          ((if e' = (e.1, e.2.1, j) then 1 else 0) +
           (if e' = (stepSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
           (if e' = (stepSite3 e.1 e.2.2, e.2.1, j) then 1 else 0) +
           (if e' = (backSite3 e.1 j, e.2.1, j) then 1 else 0) +
           (if e' = (backSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
           (if e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) then 1 else 0)) = 6 := by
      intro j _; simp [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]; norm_num
  have h2 : ∑ e' : SpatialLink4 L T,
      (if h : e.2.1.1 + 1 < T then (if e' = (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2) then 1 else 0) else 0) ≤ 1 := by
    by_cases h : e.2.1.1 + 1 < T <;> simp [h]
  have h3 : ∑ e' : SpatialLink4 L T,
      (if h : 0 < e.2.1.1 then (if e' = (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2) then 1 else 0) else 0) ≤ 1 := by
    by_cases h : 0 < e.2.1.1 <;> simp [h]
  omega

private lemma axialLinkDist_le_one_of_mult_ne_zero {L T : ℕ} [NeZero L]
    {e e' : SpatialLink4 L T} (h : axialStapleMult e e' ≠ 0) :
    axialLinkDist e e' ≤ 1 := by
  have hstep1 : ∀ (x : Site3 L) (i : Fin 3), spatialDist3 x (stepSite3 x i) ≤ 1 := fun x i => by
    fin_cases i <;> simp [spatialDist3, stepSite3, torusDist_self, torusDist_finSuccMod_le]
  have hback1 : ∀ (x : Site3 L) (i : Fin 3), spatialDist3 x (backSite3 x i) ≤ 1 := fun x i => by
    have h1 := hstep1 (backSite3 x i) i
    rw [stepSite3_backSite3] at h1
    have hcomm : spatialDist3 x (backSite3 x i) = spatialDist3 (backSite3 x i) x := by
      simp [spatialDist3, torusDist_comm]
    rwa [hcomm]
  have hdiag1 : ∀ (x : Site3 L) (i j : Fin 3), j ≠ i →
      spatialDist3 x (stepSite3 (backSite3 x j) i) ≤ 1 := fun x i j hji => by
    have hback_t : ∀ a : Fin L, torusDist a (finPredMod a) ≤ 1 := fun a => by
      rw [torusDist_comm]; simpa [finSuccMod_finPredMod] using torusDist_finSuccMod_le (finPredMod a)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hji
      | simp [spatialDist3, stepSite3, backSite3, torusDist_self, torusDist_finSuccMod_le, hback_t]
  unfold axialStapleMult at h
  by_cases ht1 : (if h : e.2.1.1 + 1 < T then (if e' = (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2) then 1 else 0) else 0) ≠ 0
  · split_ifs at ht1 with hlt heq
    · rw [heq]
      unfold axialLinkDist
      dsimp only
      have h0 : spatialDist3 e.1 e.1 = 0 := by simp [spatialDist3, torusDist_self]
      omega
    · exact absurd rfl ht1
    · exact absurd rfl ht1
  · by_cases ht2 : (if h : 0 < e.2.1.1 then (if e' = (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2) then 1 else 0) else 0) ≠ 0
    · split_ifs at ht2 with hpos heq
      · rw [heq]
        unfold axialLinkDist
        dsimp only
        have h0 : spatialDist3 e.1 e.1 = 0 := by simp [spatialDist3, torusDist_self]
        omega
      · exact absurd rfl ht2
      · exact absurd rfl ht2
    · push Not at ht1 ht2
      have hsp : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
          ((if e' = (e.1, e.2.1, j) then 1 else 0) +
           (if e' = (stepSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
           (if e' = (stepSite3 e.1 e.2.2, e.2.1, j) then 1 else 0) +
           (if e' = (backSite3 e.1 j, e.2.1, j) then 1 else 0) +
           (if e' = (backSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
           (if e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) then 1 else 0))) ≠ 0 := by omega
      obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp
      have hji : j ≠ e.2.2 := (Finset.mem_filter.mp hj).2
      have hcases : e' = (e.1, e.2.1, j) ∨ e' = (stepSite3 e.1 j, e.2.1, e.2.2) ∨
          e' = (stepSite3 e.1 e.2.2, e.2.1, j) ∨ e' = (backSite3 e.1 j, e.2.1, j) ∨
          e' = (backSite3 e.1 j, e.2.1, e.2.2) ∨ e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) := by
        by_contra hnone; push Not at hnone
        rcases hnone with ⟨h1, h2, h3, h4, h5, h6⟩
        simp [h1, h2, h3, h4, h5, h6] at hj_ne
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [axialLinkDist, spatialDist3, torusDist_self]
      · simp [axialLinkDist, hstep1]
      · simp [axialLinkDist, hstep1]
      · simp [axialLinkDist, hback1]
      · simp [axialLinkDist, hback1]
      · simp [axialLinkDist, hdiag1 e.1 e.2.2 j hji]

private lemma axialStapleSum_diff_le {L T : ℕ} [NeZero L]
    (Us Vs : AxialConfig4 L T) (e e' : SpatialLink4 L T)
    (hUV : ∀ l, l ≠ e' → Us l = Vs l) :
    Real.sqrt (qnormSq (axialStapleSum Us e - axialStapleSum Vs e)) ≤
      (axialStapleMult e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') := by
  have hnorm_add : ∀ a b : Fin 4 → ℝ,
      Real.sqrt (qnormSq (a + b)) ≤ Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := fun a b => by
    have ha := qnormSq_nonneg a; have hb := qnormSq_nonneg b; have hcs := qdot_sq_le a b
    have hdot : qdot a b ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
      have hsq : (qdot a b) ^ 2 ≤ (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
      exact (le_abs_self _).trans habs
    have hexp : qnormSq (a + b) = qnormSq a + qnormSq b + 2 * qdot a b := by
      unfold qnormSq qdot; simp only [Pi.add_apply]; ring
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  have hnorm_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin 4 → ℝ),
      Real.sqrt (qnormSq (fun k => ∑ i ∈ s, f i k)) ≤ ∑ i ∈ s, Real.sqrt (qnormSq (f i)) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : qnormSq (fun _ : Fin 4 => (0 : ℝ)) = 0 := by unfold qnormSq qdot; norm_num
      simp [h0]
    | @insert a s ha ih =>
      have hsum : (fun k => ∑ i ∈ insert a s, f i k) = f a + (fun k => ∑ i ∈ s, f i k) := by
        funext k; simp [Finset.sum_insert ha]
      rw [hsum, Finset.sum_insert ha]
      exact (hnorm_add _ _).trans (add_le_add le_rfl ih)
  have htri_su2 : ∀ p q r : SU2,
      Concrete4DWeakLattice.su2ChordDist p r ≤
      Concrete4DWeakLattice.su2ChordDist p q + Concrete4DWeakLattice.su2ChordDist q r := fun p q r => by
    unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq
    have hsub : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by funext k; simp
    rw [hsub]; exact hnorm_add _ _
  have hbi := fun a p q => su2_chordal_metric_biinvariant a p q
  have hmul3 : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : SU2),
      Concrete4DWeakLattice.su2ChordDist (a₁ * b₁ * c₁) (a₂ * b₂ * c₂) ≤
      Concrete4DWeakLattice.su2ChordDist a₁ a₂ + Concrete4DWeakLattice.su2ChordDist b₁ b₂ +
      Concrete4DWeakLattice.su2ChordDist c₁ c₂ := fun a₁ b₁ c₁ a₂ b₂ c₂ => by
    have h1 := htri_su2 (a₁ * b₁ * c₁) (a₂ * b₁ * c₁) (a₂ * b₂ * c₂)
    have h2 := htri_su2 (a₂ * b₁ * c₁) (a₂ * b₂ * c₁) (a₂ * b₂ * c₂)
    have ha : Concrete4DWeakLattice.su2ChordDist (a₁ * b₁ * c₁) (a₂ * b₁ * c₁) =
        Concrete4DWeakLattice.su2ChordDist a₁ a₂ := by
      calc Concrete4DWeakLattice.su2ChordDist (a₁ * b₁ * c₁) (a₂ * b₁ * c₁)
          = Concrete4DWeakLattice.su2ChordDist (a₁ * b₁) (a₂ * b₁) := (hbi c₁ (a₁ * b₁) (a₂ * b₁)).2.1
        _ = Concrete4DWeakLattice.su2ChordDist a₁ a₂ := (hbi b₁ a₁ a₂).2.1
    have hb : Concrete4DWeakLattice.su2ChordDist (a₂ * b₁ * c₁) (a₂ * b₂ * c₁) =
        Concrete4DWeakLattice.su2ChordDist b₁ b₂ := by
      calc Concrete4DWeakLattice.su2ChordDist (a₂ * b₁ * c₁) (a₂ * b₂ * c₁)
          = Concrete4DWeakLattice.su2ChordDist (a₂ * b₁) (a₂ * b₂) := (hbi c₁ (a₂ * b₁) (a₂ * b₂)).2.1
        _ = Concrete4DWeakLattice.su2ChordDist b₁ b₂ := (hbi a₂ b₁ b₂).1
    have hc : Concrete4DWeakLattice.su2ChordDist (a₂ * b₂ * c₁) (a₂ * b₂ * c₂) =
        Concrete4DWeakLattice.su2ChordDist c₁ c₂ := (hbi (a₂ * b₂) c₁ c₂).1
    linarith
  have hlink_bd : ∀ l : SpatialLink4 L T,
      Concrete4DWeakLattice.su2ChordDist (Us l) (Vs l) ≤
      (if e' = l then (1 : ℝ) else 0) * Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') := fun l => by
    by_cases hl : e' = l
    · subst hl; simp
    · have heq : Us l = Vs l := hUV l (Ne.symm hl)
      simp only [hl, ↓reduceIte, zero_mul, heq]
      have h0 : Concrete4DWeakLattice.su2ChordDist (Vs l) (Vs l) = 0 := by
        unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq qnormSq qdot; simp
      linarith
  have hlink_inv_bd : ∀ l : SpatialLink4 L T,
      Concrete4DWeakLattice.su2ChordDist (Us l)⁻¹ (Vs l)⁻¹ ≤
      (if e' = l then (1 : ℝ) else 0) * Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') := fun l => by
    have hinv : Concrete4DWeakLattice.su2ChordDist (Us l)⁻¹ (Vs l)⁻¹ =
        Concrete4DWeakLattice.su2ChordDist (Us l) (Vs l) := (hbi 1 (Us l) (Vs l)).2.2.1
    rw [hinv]; exact hlink_bd l
  -- Decompose `axialStapleSum Us e - axialStapleSum Vs e`
  let sDiff : Fin 3 → Fin 4 → ℝ := fun j k =>
    ((axialFwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k - (axialFwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1 k) +
    ((axialBwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k - (axialBwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1 k)
  let t1Diff : Fin 4 → ℝ := fun k =>
    if h : e.2.1.1 + 1 < T then
      (Us (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2)).1 k - (Vs (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2)).1 k
    else 0
  let t2Diff : Fin 4 → ℝ := fun k =>
    if h : 0 < e.2.1.1 then
      (Us (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2)).1 k - (Vs (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2)).1 k
    else 0
  have hdecomp : axialStapleSum Us e - axialStapleSum Vs e =
      ((fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2), sDiff j k) + t1Diff) + t2Diff := by
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, axialStapleSum, sDiff, t1Diff, t2Diff]
    have hsum_sub :
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
          ((axialFwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k +
           (axialBwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k)) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
          ((axialFwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1 k +
           (axialBwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1 k)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
          (((axialFwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k -
            (axialFwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1 k) +
           ((axialBwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 k -
            (axialBwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1 k)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    split_ifs <;> linarith
  rw [hdecomp]
  have hsp_bd : Real.sqrt (qnormSq (fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2), sDiff j k)) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
        (((if e' = (e.1, e.2.1, j) then (1 : ℝ) else 0) +
          (if e' = (stepSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
          (if e' = (stepSite3 e.1 e.2.2, e.2.1, j) then 1 else 0) +
          (if e' = (backSite3 e.1 j, e.2.1, j) then 1 else 0) +
          (if e' = (backSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
          (if e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) then 1 else 0)) *
          Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e'))) := by
    refine (hnorm_sum _ sDiff).trans (Finset.sum_le_sum fun j _ => ?_)
    have hsplit_j : sDiff j =
        ((axialFwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 - (axialFwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1) +
        ((axialBwdSpatialStaple Us e.1 e.2.1 e.2.2 j).1 - (axialBwdSpatialStaple Vs e.1 e.2.1 e.2.2 j).1) := rfl
    rw [hsplit_j]
    refine (hnorm_add _ _).trans ?_
    have hfwd := hmul3 (Us (e.1, e.2.1, j)) (Us (stepSite3 e.1 j, e.2.1, e.2.2))
      (Us (stepSite3 e.1 e.2.2, e.2.1, j))⁻¹
      (Vs (e.1, e.2.1, j)) (Vs (stepSite3 e.1 j, e.2.1, e.2.2))
      (Vs (stepSite3 e.1 e.2.2, e.2.1, j))⁻¹
    have hbwd := hmul3 (Us (backSite3 e.1 j, e.2.1, j))⁻¹ (Us (backSite3 e.1 j, e.2.1, e.2.2))
      (Us (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j))
      (Vs (backSite3 e.1 j, e.2.1, j))⁻¹ (Vs (backSite3 e.1 j, e.2.1, e.2.2))
      (Vs (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j))
    change Concrete4DWeakLattice.su2ChordDist (axialFwdSpatialStaple Us e.1 e.2.1 e.2.2 j)
        (axialFwdSpatialStaple Vs e.1 e.2.1 e.2.2 j) +
      Concrete4DWeakLattice.su2ChordDist (axialBwdSpatialStaple Us e.1 e.2.1 e.2.2 j)
        (axialBwdSpatialStaple Vs e.1 e.2.1 e.2.2 j) ≤ _
    have b1 := hlink_bd (e.1, e.2.1, j)
    have b2 := hlink_bd (stepSite3 e.1 j, e.2.1, e.2.2)
    have b3 := hlink_inv_bd (stepSite3 e.1 e.2.2, e.2.1, j)
    have b4 := hlink_inv_bd (backSite3 e.1 j, e.2.1, j)
    have b5 := hlink_bd (backSite3 e.1 j, e.2.1, e.2.2)
    have b6 := hlink_bd (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j)
    unfold axialFwdSpatialStaple axialBwdSpatialStaple
    linarith
  have ht1_bd : Real.sqrt (qnormSq t1Diff) ≤
      (if h : e.2.1.1 + 1 < T then (if e' = (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2) then (1 : ℝ) else 0) else 0) *
        Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') := by
    by_cases h : e.2.1.1 + 1 < T
    · simp only [h, ↓reduceDIte]
      have hteq : t1Diff = (Us (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2)).1 - (Vs (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2)).1 := by
        funext k; simp [t1Diff, h]
      rw [hteq]; exact hlink_bd (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2)
    · have h0 : t1Diff = fun _ => 0 := by funext k; simp [t1Diff, h]
      have hq0 : qnormSq (fun _ : Fin 4 => (0 : ℝ)) = 0 := by unfold qnormSq qdot; norm_num
      simp [h, h0, hq0]
  have ht2_bd : Real.sqrt (qnormSq t2Diff) ≤
      (if h : 0 < e.2.1.1 then (if e' = (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2) then (1 : ℝ) else 0) else 0) *
        Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') := by
    by_cases h : 0 < e.2.1.1
    · simp only [h, ↓reduceDIte]
      have hteq : t2Diff = (Us (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2)).1 - (Vs (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2)).1 := by
        funext k; simp [t2Diff, h]
      rw [hteq]; exact hlink_bd (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2)
    · have h0 : t2Diff = fun _ => 0 := by funext k; simp [t2Diff, h]
      have hq0 : qnormSq (fun _ : Fin 4 => (0 : ℝ)) = 0 := by unfold qnormSq qdot; norm_num
      simp [h, h0, hq0]
  have hcast_eq : (axialStapleMult e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') =
      (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2),
        (((if e' = (e.1, e.2.1, j) then (1 : ℝ) else 0) +
          (if e' = (stepSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
          (if e' = (stepSite3 e.1 e.2.2, e.2.1, j) then 1 else 0) +
          (if e' = (backSite3 e.1 j, e.2.1, j) then 1 else 0) +
          (if e' = (backSite3 e.1 j, e.2.1, e.2.2) then 1 else 0) +
          (if e' = (stepSite3 (backSite3 e.1 j) e.2.2, e.2.1, j) then 1 else 0)) *
          Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e'))) +
      (if h : e.2.1.1 + 1 < T then (if e' = (e.1, ⟨e.2.1.1 + 1, h⟩, e.2.2) then (1 : ℝ) else 0) else 0) *
        Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') +
      (if h : 0 < e.2.1.1 then (if e' = (e.1, ⟨e.2.1.1 - 1, by omega⟩, e.2.2) then (1 : ℝ) else 0) else 0) *
        Concrete4DWeakLattice.su2ChordDist (Us e') (Vs e') := by
    unfold axialStapleMult
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, Finset.sum_mul]
    split_ifs <;> simp
  have htot :=
    (hnorm_add ((fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2), sDiff j k) + t1Diff) t2Diff).trans
      (add_le_add (hnorm_add (fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ e.2.2), sDiff j k) t1Diff) le_rfl)
  linarith

private lemma axialWilsonAction4_update_diff {L T : ℕ} [NeZero L]
    (hL : 2 ≤ L) (β : ℝ) (e : SpatialLink4 L T) (Us : AxialConfig4 L T) (u v : SU2) :
    axialWilsonAction4 β (Function.update Us e u) - axialWilsonAction4 β (Function.update Us e v) =
      qdot u.1 (fun k => β * axialStapleSum Us e k) -
      qdot v.1 (fun k => β * axialStapleSum Us e k) := by
  have hnorm_qdot : ∀ p q : SU2, SU2.normTrace (p * q⁻¹) = qdot p.1 q.1 := fun p q => by
    unfold SU2.normTrace qdot
    change SU2.qmul p.1 (SU2.qconj q.1) 0 = _
    simp [SU2.qmul, SU2.qconj]
  have hnorm_inv : ∀ p : SU2, SU2.normTrace p⁻¹ = SU2.normTrace p := fun p => by
    unfold SU2.normTrace; change SU2.qconj p.1 0 = p.1 0; simp [SU2.qconj]
  have hnorm_comm : ∀ p q : SU2, SU2.normTrace (p * q) = SU2.normTrace (q * p) :=
    fun p q => su2_coord0_mul_comm p q
  -- Separate spatial and temporal plaquettes containing `e = (x₀, t₀, i₀)`
  rcases e with ⟨x₀, t₀, i₀⟩
  let Us_u := Function.update Us (x₀, t₀, i₀) u
  let Us_v := Function.update Us (x₀, t₀, i₀) v
  have hsp_diff :
      (∑ x : Site3 L, ∑ t : Fin T, ∑ p ∈ spatialPlaqPairs3,
        (SU2.normTrace (spatialPlaqHol Us_u x t p.1 p.2) -
         SU2.normTrace (spatialPlaqHol Us_v x t p.1 p.2))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i₀),
        ((qdot u.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ j).1 -
          qdot v.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ j).1) +
         (qdot u.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ j).1 -
          qdot v.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ j).1)) := by
    have hnot_t : ∀ x : Site3 L, ∀ t : Fin T, t ≠ t₀ →
        ∑ p ∈ spatialPlaqPairs3,
          (SU2.normTrace (spatialPlaqHol Us_u x t p.1 p.2) -
           SU2.normTrace (spatialPlaqHol Us_v x t p.1 p.2)) = 0 := fun x t ht =>
      Finset.sum_eq_zero fun p _ => by
        have h1 : spatialPlaqHol Us_u x t p.1 p.2 = spatialPlaqHol Us_v x t p.1 p.2 := by
          unfold spatialPlaqHol Us_u Us_v
          simp [Function.update, ht]
        rw [h1, sub_self]
    have hsum_t : ∀ x : Site3 L,
        ∑ t : Fin T, ∑ p ∈ spatialPlaqPairs3,
          (SU2.normTrace (spatialPlaqHol Us_u x t p.1 p.2) -
           SU2.normTrace (spatialPlaqHol Us_v x t p.1 p.2)) =
        ∑ p ∈ spatialPlaqPairs3,
          (SU2.normTrace (spatialPlaqHol Us_u x t₀ p.1 p.2) -
           SU2.normTrace (spatialPlaqHol Us_v x t₀ p.1 p.2)) := fun x =>
      Finset.sum_eq_single t₀ (fun t _ ht => hnot_t x t ht) (fun h => absurd (Finset.mem_univ t₀) h)
    simp_rw [hsum_t]
    rw [Finset.sum_comm]
    -- Compute for each pair `p = (a, b) ∈ spatialPlaqPairs3` (`a < b`)
    have hp_eval : ∀ p ∈ spatialPlaqPairs3,
        ∑ x : Site3 L,
          (SU2.normTrace (spatialPlaqHol Us_u x t₀ p.1 p.2) -
           SU2.normTrace (spatialPlaqHol Us_v x t₀ p.1 p.2)) =
        (if p.1 = i₀ then
          (qdot u.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ p.2).1 -
           qdot v.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ p.2).1) +
          (qdot u.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ p.2).1 -
           qdot v.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ p.2).1)
        else if p.2 = i₀ then
          (qdot u.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ p.1).1 -
           qdot v.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ p.1).1) +
          (qdot u.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ p.1).1 -
           qdot v.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ p.1).1)
        else 0) := by
      intro p hp
      rcases p with ⟨a, b⟩
      dsimp only
      have hlt : a < b := (Finset.mem_filter.mp hp).2
      have hne12 : a ≠ b := ne_of_lt hlt
      by_cases h1 : a = i₀
      · subst h1
        simp only [↓reduceIte]
        have hne_i : b ≠ a := hne12.symm
        have hbx_ne : backSite3 x₀ b ≠ x₀ := backSite3_ne_self hL x₀ b
        have hother : ∀ x : Site3 L, x ≠ x₀ → x ≠ backSite3 x₀ b →
            SU2.normTrace (spatialPlaqHol Us_u x t₀ a b) -
            SU2.normTrace (spatialPlaqHol Us_v x t₀ a b) = 0 := fun x hx1 hx2 => by
          have hsx : stepSite3 x b ≠ x₀ := fun h => hx2 (by rw [← h, backSite3_stepSite3])
          have heq : spatialPlaqHol Us_u x t₀ a b = spatialPlaqHol Us_v x t₀ a b := by
            unfold spatialPlaqHol Us_u Us_v
            simp [Function.update, hx1, hsx, hne_i]
          rw [heq, sub_self]
        have h2pt : ∑ x : Site3 L,
            (SU2.normTrace (spatialPlaqHol Us_u x t₀ a b) -
             SU2.normTrace (spatialPlaqHol Us_v x t₀ a b)) =
            (SU2.normTrace (spatialPlaqHol Us_u x₀ t₀ a b) -
             SU2.normTrace (spatialPlaqHol Us_v x₀ t₀ a b)) +
            (SU2.normTrace (spatialPlaqHol Us_u (backSite3 x₀ b) t₀ a b) -
             SU2.normTrace (spatialPlaqHol Us_v (backSite3 x₀ b) t₀ a b)) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({x₀, backSite3 x₀ b} : Finset (Site3 L)))]
          · rw [Finset.sum_pair hbx_ne.symm]
          · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            exact hother x hx.1 hx.2
        rw [h2pt]
        have hfwd : ∀ w : SU2,
            SU2.normTrace (spatialPlaqHol (Function.update Us (x₀, t₀, a) w) x₀ t₀ a b) =
            qdot w.1 (axialFwdSpatialStaple Us x₀ t₀ a b).1 := fun w => by
          have hs2 : stepSite3 x₀ b ≠ x₀ := stepSite3_ne_self hL x₀ b
          have hhol : spatialPlaqHol (Function.update Us (x₀, t₀, a) w) x₀ t₀ a b =
              w * (axialFwdSpatialStaple Us x₀ t₀ a b)⁻¹ := by
            unfold spatialPlaqHol axialFwdSpatialStaple
            simp only [Function.update_self, Function.update_of_ne (by simp [hne_i] : (stepSite3 x₀ a, t₀, b) ≠ (x₀, t₀, a)),
              Function.update_of_ne (by simp [hs2] : (stepSite3 x₀ b, t₀, a) ≠ (x₀, t₀, a)),
              Function.update_of_ne (by simp [hne_i] : (x₀, t₀, b) ≠ (x₀, t₀, a))]
            group
          rw [hhol, hnorm_qdot]
        have hbwd : ∀ w : SU2,
            SU2.normTrace (spatialPlaqHol (Function.update Us (x₀, t₀, a) w) (backSite3 x₀ b) t₀ a b) =
            qdot w.1 (axialBwdSpatialStaple Us x₀ t₀ a b).1 := fun w => by
          have hhol : spatialPlaqHol (Function.update Us (x₀, t₀, a) w) (backSite3 x₀ b) t₀ a b =
              Us (backSite3 x₀ b, t₀, a) * Us (stepSite3 (backSite3 x₀ b) a, t₀, b) *
              w⁻¹ * (Us (backSite3 x₀ b, t₀, b))⁻¹ := by
            unfold spatialPlaqHol
            rw [stepSite3_backSite3, Function.update_self,
              Function.update_of_ne (by simp [hbx_ne] : (backSite3 x₀ b, t₀, a) ≠ (x₀, t₀, a)),
              Function.update_of_ne (by simp [hne_i] : (stepSite3 (backSite3 x₀ b) a, t₀, b) ≠ (x₀, t₀, a)),
              Function.update_of_ne (by simp [hne_i] : (backSite3 x₀ b, t₀, b) ≠ (x₀, t₀, a))]
          rw [hhol]
          have hconj : SU2.normTrace (Us (backSite3 x₀ b, t₀, a) *
              Us (stepSite3 (backSite3 x₀ b) a, t₀, b) * w⁻¹ *
              (Us (backSite3 x₀ b, t₀, b))⁻¹) =
              SU2.normTrace (w * (axialBwdSpatialStaple Us x₀ t₀ a b)⁻¹) := by
            rw [← hnorm_inv, show (Us (backSite3 x₀ b, t₀, a) *
                Us (stepSite3 (backSite3 x₀ b) a, t₀, b) * w⁻¹ *
                (Us (backSite3 x₀ b, t₀, b))⁻¹)⁻¹ =
                Us (backSite3 x₀ b, t₀, b) * (w *
                ((Us (stepSite3 (backSite3 x₀ b) a, t₀, b))⁻¹ *
                (Us (backSite3 x₀ b, t₀, a))⁻¹)) by group]
            rw [hnorm_comm (Us (backSite3 x₀ b, t₀, b))]
            unfold axialBwdSpatialStaple
            congr 1; group
          rw [hconj, hnorm_qdot]
        rw [hfwd u, hfwd v, hbwd u, hbwd v]
      · by_cases h2 : b = i₀
        · subst h2
          simp only [h1, ↓reduceIte]
          have hne_i : a ≠ b := h1
          have hbx_ne : backSite3 x₀ a ≠ x₀ := backSite3_ne_self hL x₀ a
          have hother : ∀ x : Site3 L, x ≠ x₀ → x ≠ backSite3 x₀ a →
              SU2.normTrace (spatialPlaqHol Us_u x t₀ a b) -
              SU2.normTrace (spatialPlaqHol Us_v x t₀ a b) = 0 := fun x hx1 hx2 => by
            have hsx : stepSite3 x a ≠ x₀ := fun h => hx2 (by rw [← h, backSite3_stepSite3])
            have heq : spatialPlaqHol Us_u x t₀ a b = spatialPlaqHol Us_v x t₀ a b := by
              unfold spatialPlaqHol Us_u Us_v
              simp [Function.update, hx1, hsx, hne_i]
            rw [heq, sub_self]
          have h2pt : ∑ x : Site3 L,
              (SU2.normTrace (spatialPlaqHol Us_u x t₀ a b) -
               SU2.normTrace (spatialPlaqHol Us_v x t₀ a b)) =
              (SU2.normTrace (spatialPlaqHol Us_u x₀ t₀ a b) -
               SU2.normTrace (spatialPlaqHol Us_v x₀ t₀ a b)) +
              (SU2.normTrace (spatialPlaqHol Us_u (backSite3 x₀ a) t₀ a b) -
               SU2.normTrace (spatialPlaqHol Us_v (backSite3 x₀ a) t₀ a b)) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({x₀, backSite3 x₀ a} : Finset (Site3 L)))]
            · rw [Finset.sum_pair hbx_ne.symm]
            · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              exact hother x hx.1 hx.2
          rw [h2pt]
          have hfwd : ∀ w : SU2,
              SU2.normTrace (spatialPlaqHol (Function.update Us (x₀, t₀, b) w) x₀ t₀ a b) =
              qdot w.1 (axialFwdSpatialStaple Us x₀ t₀ b a).1 := fun w => by
            have hs1 : stepSite3 x₀ a ≠ x₀ := stepSite3_ne_self hL x₀ a
            have hhol : spatialPlaqHol (Function.update Us (x₀, t₀, b) w) x₀ t₀ a b =
                Us (x₀, t₀, a) * Us (stepSite3 x₀ a, t₀, b) *
                (Us (stepSite3 x₀ b, t₀, a))⁻¹ * w⁻¹ := by
              unfold spatialPlaqHol
              rw [Function.update_self,
                Function.update_of_ne (by simp [hne_i] : (x₀, t₀, a) ≠ (x₀, t₀, b)),
                Function.update_of_ne (by simp [hs1] : (stepSite3 x₀ a, t₀, b) ≠ (x₀, t₀, b)),
                Function.update_of_ne (by simp [hne_i] : (stepSite3 x₀ b, t₀, a) ≠ (x₀, t₀, b))]
            rw [hhol, ← hnorm_inv]
            have hinv_eq : (Us (x₀, t₀, a) * Us (stepSite3 x₀ a, t₀, b) *
                (Us (stepSite3 x₀ b, t₀, a))⁻¹ * w⁻¹)⁻¹ =
                w * (axialFwdSpatialStaple Us x₀ t₀ b a)⁻¹ := by
              unfold axialFwdSpatialStaple; group
            rw [hinv_eq, hnorm_qdot]
          have hbwd : ∀ w : SU2,
              SU2.normTrace (spatialPlaqHol (Function.update Us (x₀, t₀, b) w) (backSite3 x₀ a) t₀ a b) =
              qdot w.1 (axialBwdSpatialStaple Us x₀ t₀ b a).1 := fun w => by
            have hhol : spatialPlaqHol (Function.update Us (x₀, t₀, b) w) (backSite3 x₀ a) t₀ a b =
                Us (backSite3 x₀ a, t₀, a) * (w *
                ((Us (stepSite3 (backSite3 x₀ a) b, t₀, a))⁻¹ *
                (Us (backSite3 x₀ a, t₀, b))⁻¹)) := by
              unfold spatialPlaqHol
              rw [stepSite3_backSite3, Function.update_self,
                Function.update_of_ne (by simp [hne_i] : (backSite3 x₀ a, t₀, a) ≠ (x₀, t₀, b)),
                Function.update_of_ne (by simp [hne_i] : (stepSite3 (backSite3 x₀ a) b, t₀, a) ≠ (x₀, t₀, b)),
                Function.update_of_ne (by simp [hbx_ne] : (backSite3 x₀ a, t₀, b) ≠ (x₀, t₀, b))]
              group
            rw [hhol, hnorm_comm (Us (backSite3 x₀ a, t₀, a))]
            rw [show w * ((Us (stepSite3 (backSite3 x₀ a) b, t₀, a))⁻¹ *
                (Us (backSite3 x₀ a, t₀, b))⁻¹) * Us (backSite3 x₀ a, t₀, a) =
                w * (axialBwdSpatialStaple Us x₀ t₀ b a)⁻¹ by
              unfold axialBwdSpatialStaple; group]
            rw [hnorm_qdot]
          rw [hfwd u, hfwd v, hbwd u, hbwd v]
        · simp only [h1, h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have heq : spatialPlaqHol Us_u x t₀ a b = spatialPlaqHol Us_v x t₀ a b := by
            unfold spatialPlaqHol Us_u Us_v
            simp [Function.update, h1, h2]
          rw [heq, sub_self]
    rw [Finset.sum_congr rfl hp_eval]
    have hsp3 : spatialPlaqPairs3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hsp3]
    fin_cases i₀ <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  have htm_diff :
      (∑ x : Site3 L, ∑ t : Fin (T - 1), ∑ i : Fin 3,
        (SU2.normTrace (timePlaqHol Us_u (fun _ => 1) x t i) -
         SU2.normTrace (timePlaqHol Us_v (fun _ => 1) x t i))) =
      (if h : t₀.1 + 1 < T then
        qdot u.1 (Us (x₀, ⟨t₀.1 + 1, h⟩, i₀)).1 - qdot v.1 (Us (x₀, ⟨t₀.1 + 1, h⟩, i₀)).1
      else 0) +
      (if h : 0 < t₀.1 then
        qdot u.1 (Us (x₀, ⟨t₀.1 - 1, by omega⟩, i₀)).1 - qdot v.1 (Us (x₀, ⟨t₀.1 - 1, by omega⟩, i₀)).1
      else 0) := by
    have hnot_x : ∀ x : Site3 L, x ≠ x₀ →
        ∑ t : Fin (T - 1), ∑ i : Fin 3,
          (SU2.normTrace (timePlaqHol Us_u (fun _ => 1) x t i) -
           SU2.normTrace (timePlaqHol Us_v (fun _ => 1) x t i)) = 0 := fun x hx =>
      Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => by
        have heq : timePlaqHol Us_u (fun _ => 1) x t i = timePlaqHol Us_v (fun _ => 1) x t i := by
          unfold timePlaqHol Us_u Us_v; simp [Function.update, hx]
        rw [heq, sub_self]
    rw [Finset.sum_eq_single x₀ (fun x _ hx => hnot_x x hx) (fun h => absurd (Finset.mem_univ _) h)]
    have hnot_i : ∀ t : Fin (T - 1), ∀ i : Fin 3, i ≠ i₀ →
        SU2.normTrace (timePlaqHol Us_u (fun _ => 1) x₀ t i) -
        SU2.normTrace (timePlaqHol Us_v (fun _ => 1) x₀ t i) = 0 := fun t i hi => by
      have heq : timePlaqHol Us_u (fun _ => 1) x₀ t i = timePlaqHol Us_v (fun _ => 1) x₀ t i := by
        unfold timePlaqHol Us_u Us_v; simp [Function.update, hi]
      rw [heq, sub_self]
    simp_rw [fun t => Finset.sum_eq_single i₀ (fun i _ hi => hnot_i t i hi) (fun h => absurd (Finset.mem_univ _) h)]
    have hterm_t : ∀ t : Fin (T - 1),
        SU2.normTrace (timePlaqHol Us_u (fun _ => 1) x₀ t i₀) -
        SU2.normTrace (timePlaqHol Us_v (fun _ => 1) x₀ t i₀) =
        (if h1 : t.1 = t₀.1 then
          qdot u.1 (Us (x₀, ⟨t.1 + 1, by omega⟩, i₀)).1 -
          qdot v.1 (Us (x₀, ⟨t.1 + 1, by omega⟩, i₀)).1
        else 0) +
        (if h2 : t.1 + 1 = t₀.1 then
          qdot u.1 (Us (x₀, ⟨t.1, by omega⟩, i₀)).1 -
          qdot v.1 (Us (x₀, ⟨t.1, by omega⟩, i₀)).1
        else 0) := fun t => by
      have hsimp : ∀ w : SU2,
          timePlaqHol (Function.update Us (x₀, t₀, i₀) w) (fun _ => 1) x₀ t i₀ =
          (Function.update Us (x₀, t₀, i₀) w) (x₀, ⟨t.1, by omega⟩, i₀) *
          ((Function.update Us (x₀, t₀, i₀) w) (x₀, ⟨t.1 + 1, by omega⟩, i₀))⁻¹ := fun w => by
        unfold timePlaqHol; simp
      by_cases h1 : t.1 = t₀.1
      · have h2 : t.1 + 1 ≠ t₀.1 := by omega
        have ht0_eq : (⟨t.1, by omega⟩ : Fin T) = t₀ := Fin.ext h1
        have ht1_ne : (⟨t.1 + 1, by omega⟩ : Fin T) ≠ t₀ := fun h => h2 (congrArg Fin.val h)
        dsimp only [Us_u, Us_v]
        split_ifs
        rw [add_zero, hsimp u, hsimp v, ht0_eq,
          Function.update_self, Function.update_self,
          Function.update_of_ne (by simp [ht1_ne] : (x₀, (⟨t.1 + 1, by omega⟩ : Fin T), i₀) ≠ (x₀, t₀, i₀)),
          Function.update_of_ne (by simp [ht1_ne] : (x₀, (⟨t.1 + 1, by omega⟩ : Fin T), i₀) ≠ (x₀, t₀, i₀)),
          hnorm_qdot, hnorm_qdot]
      · by_cases h2 : t.1 + 1 = t₀.1
        · have ht0_ne : (⟨t.1, by omega⟩ : Fin T) ≠ t₀ := fun h => h1 (congrArg Fin.val h)
          have ht1_eq : (⟨t.1 + 1, by omega⟩ : Fin T) = t₀ := Fin.ext h2
          simp only [h1, h2, ↓reduceDIte, zero_add]
          rw [hsimp u, hsimp v, ht1_eq, Function.update_self, Function.update_self,
            Function.update_of_ne (by simp [ht0_ne] : (x₀, (⟨t.1, by omega⟩ : Fin T), i₀) ≠ (x₀, t₀, i₀)),
            Function.update_of_ne (by simp [ht0_ne] : (x₀, (⟨t.1, by omega⟩ : Fin T), i₀) ≠ (x₀, t₀, i₀))]
          have hswap : ∀ w : SU2,
              SU2.normTrace (Us (x₀, ⟨t.1, by omega⟩, i₀) * w⁻¹) =
              qdot w.1 (Us (x₀, ⟨t.1, by omega⟩, i₀)).1 := fun w => by
            rw [← hnorm_inv, mul_inv_rev, inv_inv, hnorm_qdot]
          rw [hswap u, hswap v]
        · have ht0_ne : (⟨t.1, by omega⟩ : Fin T) ≠ t₀ := fun h => h1 (congrArg Fin.val h)
          have ht1_ne : (⟨t.1 + 1, by omega⟩ : Fin T) ≠ t₀ := fun h => h2 (congrArg Fin.val h)
          simp only [h1, h2, ↓reduceDIte, add_zero]
          rw [hsimp u, hsimp v]
          simp [Function.update, ht0_ne, ht1_ne]
    simp_rw [hterm_t, Finset.sum_add_distrib]
    congr 1
    · by_cases hlt : t₀.1 + 1 < T
      · simp only [hlt, ↓reduceDIte]
        have hmem : (⟨t₀.1, by omega⟩ : Fin (T - 1)) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single (⟨t₀.1, by omega⟩ : Fin (T - 1))]
        · simp
        · intro t _ ht
          have hne : t.1 ≠ t₀.1 := fun h => ht (Fin.ext h)
          simp [hne]
        · intro h; exact absurd hmem h
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : t.1 ≠ t₀.1 := by omega
        simp [hne]
    · by_cases hpos : 0 < t₀.1
      · simp only [hpos, ↓reduceDIte]
        have hmem : (⟨t₀.1 - 1, by omega⟩ : Fin (T - 1)) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single (⟨t₀.1 - 1, by omega⟩ : Fin (T - 1))]
        · have h1 : t₀.1 - 1 + 1 = t₀.1 := by omega
          simp [h1]
        · intro t _ ht
          have hne : t.1 + 1 ≠ t₀.1 := fun h => ht (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro h; exact absurd hmem h
      · simp only [hpos, ↓reduceDIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : t.1 + 1 ≠ t₀.1 := by omega
        simp [hne]
  -- Combine spatial and temporal plaquette differences into `qdot u - qdot v`
  have hact_diff : axialWilsonAction4 β Us_u - axialWilsonAction4 β Us_v =
      β * ((∑ x : Site3 L, ∑ t : Fin T, ∑ p ∈ spatialPlaqPairs3,
              (SU2.normTrace (spatialPlaqHol Us_u x t p.1 p.2) -
               SU2.normTrace (spatialPlaqHol Us_v x t p.1 p.2))) +
           (∑ x : Site3 L, ∑ t : Fin (T - 1), ∑ i : Fin 3,
              (SU2.normTrace (timePlaqHol Us_u (fun _ => 1) x t i) -
               SU2.normTrace (timePlaqHol Us_v (fun _ => 1) x t i)))) := by
    unfold axialWilsonAction4 openTimeWilsonAction4
    simp_rw [Finset.sum_sub_distrib]; ring
  rw [hact_diff, hsp_diff, htm_diff]
  have hqdot_lin : ∀ (w : SU2),
      qdot w.1 (fun k => β * axialStapleSum Us (x₀, t₀, i₀) k) =
      β * ((∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i₀),
              (qdot w.1 (axialFwdSpatialStaple Us x₀ t₀ i₀ j).1 +
               qdot w.1 (axialBwdSpatialStaple Us x₀ t₀ i₀ j).1)) +
           (if h : t₀.1 + 1 < T then qdot w.1 (Us (x₀, ⟨t₀.1 + 1, h⟩, i₀)).1 else 0) +
           (if h : 0 < t₀.1 then qdot w.1 (Us (x₀, ⟨t₀.1 - 1, by omega⟩, i₀)).1 else 0)) := fun w => by
    unfold qdot axialStapleSum
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hcomm_sum : ∀ (g : Fin 3 → ℝ) (k : Fin 4),
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i₀), w.1 k * (β * g j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i₀), β * (w.1 k * g j) := fun g k =>
      Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hcomm_sum]
    split_ifs <;> ring
  rw [hqdot_lin u, hqdot_lin v]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  split_ifs <;> ring

private lemma singleLinkCond_axialWilsonAction4_eq_su2Expect {L T : ℕ} [NeZero L]
    (hL : 2 ≤ L) (β : ℝ) (e : SpatialLink4 L T) (F : AxialConfig4 L T → ℝ) (Us : AxialConfig4 L T) :
    singleLinkCond (axialWilsonAction4 β) e F Us =
      su2Expect (fun k => β * axialStapleSum Us e k) (fun u => F (Function.update Us e u)) := by
  let V : Fin 4 → ℝ := fun k => β * axialStapleSum Us e k
  let c : ℝ := axialWilsonAction4 β (Function.update Us e 1) - qdot (1 : SU2).1 V
  have hrel : ∀ u : SU2, axialWilsonAction4 β (Function.update Us e u) = c + qdot u.1 V := fun u => by
    have h := axialWilsonAction4_update_diff hL β e Us u 1
    dsimp only [c, V]; linarith
  have hexp : ∀ u : SU2, Real.exp (axialWilsonAction4 β (Function.update Us e u)) =
      Real.exp c * Real.exp (qdot u.1 V) := fun u => by rw [hrel u, Real.exp_add]
  unfold singleLinkCond singleLinkZ su2Expect su2Z
  simp_rw [hexp]
  have h1 : (fun u : SU2 => F (Function.update Us e u) * (Real.exp c * Real.exp (qdot u.1 V))) =
      fun u => Real.exp c * (F (Function.update Us e u) * Real.exp (qdot u.1 V)) := by
    funext u; ring
  rw [h1, integral_const_mul, integral_const_mul]
  have hc_ne : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  calc (Real.exp c * ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar)⁻¹ *
        (Real.exp c * ∫ u : SU2, F (Function.update Us e u) * Real.exp (qdot u.1 V) ∂su2Haar)
      = ((Real.exp c)⁻¹ * Real.exp c) *
        ((∫ u : SU2, F (Function.update Us e u) * Real.exp (qdot u.1 V) ∂su2Haar) /
         (∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar)) := by
          rw [mul_inv, div_eq_mul_inv]; ring
    _ = (∫ u : SU2, F (Function.update Us e u) * Real.exp (qdot u.1 V) ∂su2Haar) /
        (∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar) := by
          rw [inv_mul_cancel₀ hc_ne, one_mul]

/-- Exact axial Barta–Darboux Dobrushin matrix `((1 / (2 √3)) * β) * axialStapleMult e e'`,
with row sum `≤ (7 / √3) * β < 1` for ALL `0 < β < √3 / 7 ≈ 0.24744`! -/
def axialBartaDarbouxMatrix {L T : ℕ} [NeZero L] (β : ℝ) (e e' : SpatialLink4 L T) : ℝ :=
  ((1 / (2 * Real.sqrt 3)) * β) * (axialStapleMult e e' : ℝ)

private lemma su2_boltzmann_barta_scaled_ax (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ u w : SU2, |f u - f w| ≤ c * Concrete4DWeakLattice.su2ChordDist u w) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / (2 * Real.sqrt 3)) * c * Real.sqrt (qnormSq (V' - V)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ W : Fin 4 → ℝ, su2Expect W (fun _ => f 1) = f 1 := fun W => by
      have hZ : 0 < su2Z W := by
        unfold su2Z
        have hlow : ∀ u : SU2, Real.exp (-(2 * Real.sqrt (qnormSq W))) ≤ Real.exp (qdot u.1 W) := fun u => by
          apply Real.exp_le_exp.mpr
          have hcs := qdot_sq_le u.1 W
          rw [qnormSq_su2, one_mul] at hcs
          have hsq : |qdot u.1 W| ≤ Real.sqrt (qnormSq W) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
          have := neg_le_of_abs_le hsq
          linarith [Real.sqrt_nonneg (qnormSq W)]
        have hint : Integrable (fun u : SU2 => Real.exp (qdot u.1 W)) su2Haar :=
          (continuous_qdot_su2 W).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hle := integral_mono (integrable_const _) hint hlow
        simp only [integral_const, probReal_univ, one_smul] at hle
        exact lt_of_lt_of_le (Real.exp_pos _) hle
      unfold su2Expect; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ hZ.ne'
    rw [hE V', hE V, sub_self, abs_zero, mul_zero, zero_mul]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : ∀ u w : SU2, |g u - g w| ≤ Concrete4DWeakLattice.su2ChordDist u w := fun u w => by
      dsimp only [g]; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := su2_boltzmann_chordal_lipschitz_all_lip V V' hg
    have hsc : ∀ W : Fin 4 → ℝ, su2Expect W f = c * su2Expect W g := fun W => by
      unfold su2Expect g
      have hpt : (fun u : SU2 => f u * Real.exp (qdot u.1 W)) =
          fun u => c * (f u / c * Real.exp (qdot u.1 W)) := by funext u; field_simp [hc_pos.ne']
      rw [hpt, integral_const_mul, mul_div_assoc]
    rw [hsc V', hsc V, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |su2Expect V' g - su2Expect V g|
        ≤ c * ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V))) :=
          mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = (1 / (2 * Real.sqrt 3)) * c * Real.sqrt (qnormSq (V' - V)) := by ring

private lemma isAxialChordalLip_singleLinkCond {L T : ℕ} [NeZero L]
    (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    {F : AxialConfig4 L T → ℝ} (hF_cont : Continuous F)
    {v : SpatialLink4 L T → ℝ} (hF_lip : IsAxialChordalLip F v) (e : SpatialLink4 L T) :
    IsAxialChordalLip (singleLinkCond (axialWilsonAction4 β) e F)
      (dobrushinUpdate (axialBartaDarbouxMatrix β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate axialBartaDarbouxMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (by positivity) (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x; by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_axialWilsonAction4_eq_su2Expect hL β e F U,
          singleLinkCond_axialWilsonAction4_eq_su2Expect hL β e F V]
      set VU : Fin 4 → ℝ := fun k => β * axialStapleSum U e k
      set VV : Fin 4 → ℝ := fun k => β * axialStapleSum V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_c : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_c : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hZpos : 0 < su2Z VU := by
        unfold su2Z
        have hlow : ∀ u : SU2, Real.exp (-(2 * Real.sqrt (qnormSq VU))) ≤ Real.exp (qdot u.1 VU) := fun u => by
          apply Real.exp_le_exp.mpr
          have hcs := qdot_sq_le u.1 VU; rw [qnormSq_su2, one_mul] at hcs
          have hsq : |qdot u.1 VU| ≤ Real.sqrt (qnormSq VU) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
          linarith [neg_le_of_abs_le hsq, Real.sqrt_nonneg (qnormSq VU)]
        have hint : Integrable (fun u : SU2 => Real.exp (qdot u.1 VU)) su2Haar :=
          (continuous_qdot_su2 VU).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hle := integral_mono (integrable_const _) hint hlow
        simp only [integral_const, probReal_univ, one_smul] at hle
        exact lt_of_lt_of_le (Real.exp_pos _) hle
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤
          v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
        unfold su2Expect
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_c.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_c.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hiU hiV]
        have hpt : (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) := by funext u; ring
        rw [hpt]
        have hi_sub : Integrable (fun u : SU2 => (fU u - fV u) * Real.exp (qdot u.1 VU)) su2Haar := by
          rw [← hpt]; exact hiU.sub hiV
        have hi_c : Integrable (fun u : SU2 =>
            (v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) *
                Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono hi_sub.abs hi_c fun u => by
                dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hdiff := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun l hl => by
                  by_cases hle : l = e
                  · subst hle; simp
                  · simp [Function.update, hle, hUV l hl]
                simpa [fU, fV, Function.update, he'] using hdiff
          _ = (v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) * su2Z VU := by
              unfold su2Z; rw [integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * Concrete4DWeakLattice.su2ChordDist u w :=
        fun u w => by
          have h := hF_lip.2 (Function.update V e u) (Function.update V e w) e fun l hl => by
            simp [Function.update, hl]
          simpa [fV] using h
      have hterm2_raw := su2_boltzmann_barta_scaled_ax VV VU (hF_lip.1 e) hfV_lip
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤
          β * (axialStapleMult e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
        have hsc : qnormSq (VU - VV) = β ^ 2 * qnormSq (axialStapleSum U e - axialStapleSum V e) := by
          unfold qnormSq qdot VU VV; simp only [Pi.sub_apply]; ring
        rw [hsc, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        calc β * Real.sqrt (qnormSq (axialStapleSum U e - axialStapleSum V e))
            ≤ β * ((axialStapleMult e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left (axialStapleSum_diff_le U V e e' hUV) hβ
          _ = β * (axialStapleMult e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by ring
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          axialBartaDarbouxMatrix β e e' * v e * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / (2 * Real.sqrt 3)) * v e * Real.sqrt (qnormSq (VU - VV)) := hterm2_raw
          _ ≤ (1 / (2 * Real.sqrt 3)) * v e *
                (β * (axialStapleMult e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left hVdiff (mul_nonneg (by positivity) (hF_lip.1 e))
          _ = axialBartaDarbouxMatrix β e e' * v e * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
              unfold axialBartaDarbouxMatrix; ring
      have htri : |su2Expect VU fU - su2Expect VV fV| ≤
          |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := by
        have h1 := abs_add_le (su2Expect VU fU - su2Expect VU fV) (su2Expect VU fV - su2Expect VV fV)
        simpa [sub_add_sub_cancel] using h1
      linarith

/-- **Theorem 5 (Unconditional `17.8×` Literal 4D Gauge-Invariant Strong-Coupling Decay: `0 < β < √3 / 7 ≈ 0.24744`):**
For ALL `L ≥ 2`, `T ≥ 2`, ALL `0 < β < √3 / 7 ≈ 0.24744`, and ALL gauge-invariant continuous
observables `F, G : OpenTimeConfig4 L T → ℝ` whose temporal-axial restrictions `F_ax, G_ax`
satisfy `IsAxialChordalLip F_ax v` supported on `A`, `G_ax` supported on `B`, and oscillation `≤ oscG`:
```
  |openTimeWilsonCov4 L T β F G| ≤
    2 * (∑ e ∈ A, v e) * oscG *
      exp (-(-log ((7 / √3) * β)) * axialLinkFinsetDist A B).
```
This unconditionally pushes literal 4D `SU(2)` Wilson strong-coupling decay to **`√3 / 7 ≈ 0.24744`**
(`17.8×` wider than `1/72`, `1.29×` wider than Module 37's `√3/9 ≈ 0.19245`)! -/
theorem axial4D_barta_darboux_strong_coupling_decay (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (A B : Finset (SpatialLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : OpenTimeConfig4 L T → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : ∀ g U, F (openTimeGaugeTransform g U) = F U)
    (hG_gi : ∀ g U, G (openTimeGaugeTransform g U) = G U)
    {v : SpatialLink4 L T → ℝ}
    (hF_lip : IsAxialChordalLip (fun Us => F (Us, fun _ => 1)) v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_dep : ∀ Us Vs, (∀ e ∈ B, Us e = Vs e) → G (Us, fun _ => 1) = G (Vs, fun _ => 1))
    {oscG : ℝ} (hoscG : ∀ Us Vs, |G (Us, fun _ => 1) - G (Vs, fun _ => 1)| ≤ oscG) :
    |openTimeWilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((7 / Real.sqrt 3) * β)) * (axialLinkFinsetDist A B hA hB : ℝ)) := by
  have heq_cov := (openTime_temporal_axial_gauge_exact_equivalence L T β hF_cont hG_cont hF_gi hG_gi).2.2
  rw [heq_cov]
  let Fax : AxialConfig4 L T → ℝ := fun Us => F (Us, fun _ => 1)
  let Gax : AxialConfig4 L T → ℝ := fun Us => G (Us, fun _ => 1)
  have hFax_c : Continuous Fax := hF_cont.comp (continuous_id.prodMk continuous_const)
  have hGax_c : Continuous Gax := hG_cont.comp (continuous_id.prodMk continuous_const)
  let S : AxialConfig4 L T → ℝ := axialWilsonAction4 β
  have hS_c : Continuous S := continuous_axialWilsonAction4 β
  obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_c.continuousOn
  have hS_bd : ∃ M : ℝ, ∀ U, |S U| ≤ M := ⟨MS, fun U => by simpa [Real.norm_eq_abs] using hMS U (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFax_c.continuousOn
  have hMF_bd : ∀ U, |Fax U| ≤ MF := fun U => by simpa [Real.norm_eq_abs] using hMF U (Set.mem_univ U)
  obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGax_c.continuousOn
  have hG_bd : ∃ M : ℝ, ∀ U, |Gax U| ≤ M := ⟨MG, fun U => by simpa [Real.norm_eq_abs] using hMG U (Set.mem_univ U)⟩
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg (Gax (fun _ => 1) - Gax (fun _ => 1))).trans (hoscG _ _)
  let α : ℝ := (7 / Real.sqrt 3) * β
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_lt_one hs3_pos]
    linarith
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hα_exp : α * Real.exp lam = 1 := by
    dsimp only [lam]; rw [Real.exp_neg, Real.exp_log hα_pos, mul_inv_cancel₀ hα_pos.ne']
  have hrow_sum : ∀ e : SpatialLink4 L T, ∑ e' : SpatialLink4 L T, axialBartaDarbouxMatrix β e e' ≤ α := fun e => by
    unfold axialBartaDarbouxMatrix
    rw [← Finset.mul_sum]
    have h14 : (∑ e' : SpatialLink4 L T, (axialStapleMult e e' : ℝ)) ≤ 14 := by
      exact_mod_cast axialStapleMult_sum_le_14 e
    calc ((1 / (2 * Real.sqrt 3)) * β) * ∑ e' : SpatialLink4 L T, (axialStapleMult e e' : ℝ)
        ≤ ((1 / (2 * Real.sqrt 3)) * β) * 14 := mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = α := by dsimp only [α]; field_simp [hs3_pos.ne']; ring
  let d : SpatialLink4 L T → ℝ := fun e => (axialLinkSetDist A hA e : ℝ)
  have hd_lip : ∀ e e' : SpatialLink4 L T, axialStapleMult e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' h => by
    obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hA (fun a => axialLinkDist a e)
    have h1 : axialLinkSetDist A hA e' ≤ axialLinkDist a e' := Finset.inf'_le _ ha
    have h2 : axialLinkDist a e' ≤ axialLinkDist a e + axialLinkDist e e' := axialLinkDist_triangle a e e'
    have h3 : axialLinkDist e e' ≤ 1 := axialLinkDist_le_one_of_mult_ne_zero h
    have h4 : axialLinkSetDist A hA e = axialLinkDist a e := ha_eq
    have hnat : axialLinkSetDist A hA e' ≤ axialLinkSetDist A hA e + 1 := by omega
    dsimp only [d]; exact_mod_cast hnat
  let rest : Finset (SpatialLink4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hmax_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by positivity
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 := by
      rw [div_le_one hmax_pos]
      have hge1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
      linarith
    linarith
  have hq_lt : q < 1 := by
    dsimp only [q]; have : 0 < (1 - α) / (max rest.card 1 : ℝ) := div_pos (by linarith) hmax_pos; linarith
  -- Sweep `singleLinkCond` over `rest`
  have hsweep : ∀ n : ℕ, ∃ (Fn : AxialConfig4 L T → ℝ) (vn : SpatialLink4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsAxialChordalLip Fn vn ∧
      (∑ e : SpatialLink4 L T, Real.exp (lam * d e) * vn e ≤
        ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧
      gibbsCov S Fn Gax = gibbsCov S Fax Gax := by
    intro n
    induction n with
    | zero => exact ⟨Fax, v, hFax_c, hMF_bd, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨Fn, vn, hFn_c, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := ih
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate (axialBartaDarbouxMatrix β) eStar vn
        have hFn1_c : Continuous Fn1 := by
          have hupd_c : Continuous (fun p : AxialConfig4 L T × SU2 => Function.update p.1 eStar p.2) := by
            refine continuous_pi fun x => ?_
            by_cases hx : x = eStar
            · subst hx; simpa [Function.update] using continuous_snd
            · simp only [Function.update, hx, ↓reduceDIte]
              exact (continuous_apply x).comp continuous_fst
          have hZ_c : Continuous (singleLinkZ S eStar) := by
            have hcomp : Continuous (fun p : AxialConfig4 L T × SU2 =>
                Real.exp (S (Function.update p.1 eStar p.2))) :=
              (Real.continuous_exp.comp hS_c).comp hupd_c
            obtain ⟨Mz, hMz⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp.continuousOn
            rw [continuous_iff_continuousAt]; intro U₀
            refine MeasureTheory.continuousAt_of_dominated (μ := su2Haar) (bound := fun _ => Mz)
              ?_ ?_ (integrable_const Mz) ?_
            · exact Filter.Eventually.of_forall fun U =>
                (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            · exact Filter.Eventually.of_forall fun U => Filter.Eventually.of_forall fun u =>
                hMz (U, u) (Set.mem_univ _)
            · exact Filter.Eventually.of_forall fun u =>
                (hcomp.comp (continuous_id.prodMk continuous_const)).continuousAt
          have hN_c : Continuous (fun U : AxialConfig4 L T =>
              ∫ u : SU2, Fn (Function.update U eStar u) *
                Real.exp (S (Function.update U eStar u)) ∂su2Haar) := by
            have hcomp : Continuous (fun p : AxialConfig4 L T × SU2 =>
                Fn (Function.update p.1 eStar p.2) * Real.exp (S (Function.update p.1 eStar p.2))) :=
              (hFn_c.mul (Real.continuous_exp.comp hS_c)).comp hupd_c
            obtain ⟨Mn, hMn⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp.continuousOn
            rw [continuous_iff_continuousAt]; intro U₀
            refine MeasureTheory.continuousAt_of_dominated (μ := su2Haar) (bound := fun _ => Mn)
              ?_ ?_ (integrable_const Mn) ?_
            · exact Filter.Eventually.of_forall fun U =>
                (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            · exact Filter.Eventually.of_forall fun U => Filter.Eventually.of_forall fun u =>
                hMn (U, u) (Set.mem_univ _)
            · exact Filter.Eventually.of_forall fun u =>
                (hcomp.comp (continuous_id.prodMk continuous_const)).continuousAt
          exact (hZ_c.inv₀ fun U => (singleLinkZ_pos hS_c.measurable hS_bd eStar U).ne').mul hN_c
        refine ⟨Fn1, vn1, hFn1_c,
          fun U => abs_singleLinkCond_le hS_c.measurable hS_bd hFn_c.measurable hFn_bd eStar U,
          isAxialChordalLip_singleLinkCond hL hβ_pos.le hFn_c hFn_lip eStar, ?_, ?_, ?_⟩
        · have hstep : ∑ e' : SpatialLink4 L T, Real.exp (lam * d e') * vn1 e' ≤
              ∑ e' : SpatialLink4 L T, Real.exp (lam * d e') * vn e' := by
            have hsplit : ∀ g : SpatialLink4 L T → ℝ,
                ∑ e' : SpatialLink4 L T, g e' = g eStar + ∑ e' ∈ Finset.univ.erase eStar, g e' :=
              fun g => (Finset.add_sum_erase _ g (Finset.mem_univ eStar)).symm
            rw [hsplit (fun e' => Real.exp (lam * d e') * vn1 e'),
                hsplit (fun e' => Real.exp (lam * d e') * vn e')]
            have h0 : vn1 eStar = 0 := by simp [vn1, dobrushinUpdate]
            rw [h0, mul_zero, zero_add]
            have herase : ∑ e' ∈ Finset.univ.erase eStar, Real.exp (lam * d e') * vn1 e' =
                (∑ e' ∈ Finset.univ.erase eStar, Real.exp (lam * d e') * vn e') +
                vn eStar * ∑ e' ∈ Finset.univ.erase eStar,
                  Real.exp (lam * d e') * axialBartaDarbouxMatrix β eStar e' := by
              have hpt : ∀ e' ∈ Finset.univ.erase eStar,
                  Real.exp (lam * d e') * vn1 e' =
                  Real.exp (lam * d e') * vn e' +
                  vn eStar * (Real.exp (lam * d e') * axialBartaDarbouxMatrix β eStar e') := fun e' he' => by
                have hne' : e' ≠ eStar := Finset.ne_of_mem_erase he'
                simp only [vn1, dobrushinUpdate, hne', ↓reduceIte]; ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [herase]
            have hrow_exp : ∑ e' ∈ Finset.univ.erase eStar,
                Real.exp (lam * d e') * axialBartaDarbouxMatrix β eStar e' ≤
                Real.exp (lam * d eStar) := by
              calc ∑ e' ∈ Finset.univ.erase eStar,
                    Real.exp (lam * d e') * axialBartaDarbouxMatrix β eStar e'
                  ≤ ∑ e' ∈ Finset.univ.erase eStar,
                      (Real.exp (lam * d eStar) * Real.exp lam) *
                        axialBartaDarbouxMatrix β eStar e' := by
                    refine Finset.sum_le_sum fun e' _ => ?_
                    by_cases hm : axialStapleMult eStar e' = 0
                    · simp [axialBartaDarbouxMatrix, hm]
                    · have hdl := hd_lip eStar e' hm
                      have hnn : 0 ≤ axialBartaDarbouxMatrix β eStar e' := by
                        unfold axialBartaDarbouxMatrix; positivity
                      refine mul_le_mul_of_nonneg_right ?_ hnn
                      rw [← Real.exp_add]
                      exact Real.exp_le_exp.mpr (by nlinarith)
                _ = (Real.exp (lam * d eStar) * Real.exp lam) *
                      ∑ e' ∈ Finset.univ.erase eStar, axialBartaDarbouxMatrix β eStar e' :=
                    (Finset.mul_sum ..).symm
                _ ≤ (Real.exp (lam * d eStar) * Real.exp lam) *
                      ∑ e' : SpatialLink4 L T, axialBartaDarbouxMatrix β eStar e' :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by
                        unfold axialBartaDarbouxMatrix; positivity)
                      (by positivity)
                _ ≤ (Real.exp (lam * d eStar) * Real.exp lam) * α :=
                    mul_le_mul_of_nonneg_left (hrow_sum eStar) (by positivity)
                _ = Real.exp (lam * d eStar) * (α * Real.exp lam) := by ring
                _ = Real.exp (lam * d eStar) := by rw [hα_exp, mul_one]
            have hterm := mul_le_mul_of_nonneg_left hrow_exp (hFn_lip.1 eStar)
            linarith
          exact hstep.trans hlyap
        · have hsum_rest : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsplit : ∀ g : SpatialLink4 L T → ℝ,
                ∑ e' ∈ rest, g e' = g eStar + ∑ e' ∈ rest.erase eStar, g e' :=
              fun g => (Finset.add_sum_erase rest g heStar_mem).symm
            rw [hsplit vn1, hsplit vn]
            have h0 : vn1 eStar = 0 := by simp [vn1, dobrushinUpdate]
            rw [h0, zero_add]
            have herase : ∑ e' ∈ rest.erase eStar, vn1 e' =
                (∑ e' ∈ rest.erase eStar, vn e') +
                vn eStar * ∑ e' ∈ rest.erase eStar, axialBartaDarbouxMatrix β eStar e' := by
              have hpt : ∀ e' ∈ rest.erase eStar,
                  vn1 e' = vn e' + vn eStar * axialBartaDarbouxMatrix β eStar e' := fun e' he' => by
                have hne' : e' ≠ eStar := Finset.ne_of_mem_erase he'
                simp only [vn1, dobrushinUpdate, hne', ↓reduceIte]; ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [herase]
            have hsub : ∑ e' ∈ rest.erase eStar, axialBartaDarbouxMatrix β eStar e' ≤ α :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
                unfold axialBartaDarbouxMatrix; positivity).trans (hrow_sum eStar)
            have hterm := mul_le_mul_of_nonneg_left hsub (hFn_lip.1 eStar)
            linarith
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar := by
            rw [div_le_iff₀ hmax_pos]
            calc ∑ e' ∈ rest, vn e'
                ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum fun e' he' => heStar_max e' he'
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar := by
                  have hle : (rest.card : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_left rest.card 1
                  exact mul_le_mul_of_nonneg_right hle (hFn_lip.1 eStar)
              _ = vn eStar * (max rest.card 1 : ℝ) := mul_comm _ _
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [← hcov]
          exact gibbsCov_singleLinkCond hS_c.measurable hS_bd hFn_c.measurable ⟨MF, hFn_bd⟩
            hGax_c.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_c, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  -- Telescopic chordal bound on `AxialConfig4 L T`
  have hax_sub_le : ∀ {H : AxialConfig4 L T → ℝ} {w : SpatialLink4 L T → ℝ},
      IsAxialChordalLip H w → ∀ U V, |H U - H V| ≤ 2 * ∑ e : SpatialLink4 L T, w e := by
    intro H w hH U V
    have hlip : IsLinkLip H (fun e => 2 * w e) := by
      refine ⟨fun e => mul_nonneg (by norm_num) (hH.1 e), fun U' V' e hUV => ?_⟩
      calc |H U' - H V'| ≤ w e * Concrete4DWeakLattice.su2ChordDist (U' e) (V' e) := hH.2 U' V' e hUV
        _ ≤ w e * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (hH.1 e)
          unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
          have hcs := qdot_sq_le (U' e).1 (V' e).1
          have hdot : -1 ≤ qdot (U' e).1 (V' e).1 := by
            have hsq : (qdot (U' e).1 (V' e).1) ^ 2 ≤ 1 := by simpa [qnormSq_su2] using hcs
            nlinarith [sq_nonneg (qdot (U' e).1 (V' e).1 + 1)]
          have hexp : qnormSq ((U' e).1 - (V' e).1) =
              qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
            unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
          rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
        _ = 2 * w e := mul_comm _ _
    have h := hlip.abs_sub_le_finset Finset.univ U V (fun e he => absurd (Finset.mem_univ e) he)
    simpa [Finset.mul_sum] using h
  let D : ℝ := (axialLinkFinsetDist A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]; exact_mod_cast Finset.inf'_le (fun b => axialLinkSetDist A hA b) he
  have hstep_n : ∀ n : ℕ, |axialWilsonCov4 L T β Fax Gax| ≤
      2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_c, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : AxialConfig4 L T := fun _ => 1
    change |gibbsCov S Fax Gax| ≤ _
    rw [← hcov, gibbsCov_eq_expect_centered hS_c.measurable hS_bd hFn_c.measurable ⟨MF, hFn_bd⟩
      hGax_c.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤
        (∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤
          ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : SpatialLink4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    exact abs_gibbsExpect_le hS_c.measurable hS_bd
      ((hFn_c.measurable.sub measurable_const).mul (hGax_c.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_c.measurable hS_bd hGax_c.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : SpatialLink4 L T, vn e := hax_sub_le hFn_lip U U0
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) :=
              mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
              (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have h0 : axialLinkSetDist A hA e = 0 := by
        have hle0 : axialLinkSetDist A hA e ≤ axialLinkDist e e := Finset.inf'_le _ he
        rw [axialLinkDist_self] at hle0; omega
      dsimp only [d]; rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  dsimp only [lam, α, D] at hle
  linarith

end TemporalAxial4D

/-! ## Part 3: Literal 4D `Config4 L T` Makeenko–Migdal / Master Loop Equations -/

section Literal4DMasterLoop

/-- The 6 oriented plaquette staples surrounding link `e = (x, μ)` on `Config4 L T`,
indexed by `{ν : Fin 4 // ν ≠ e.2} × Bool` so that `U e * staples6 U e (⟨ν, true⟩) = plaquetteHol4 U x μ ν`
and `stapleField β (staples6 U e) = fun k => β * stapleSum4 U e k`. -/
def staples6 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (e : Link4 L T) :
    {ν : Fin 4 // ν ≠ e.2} × Bool → SU2 :=
  fun ⟨ν, fwd⟩ => if fwd then (fwdStaple4 U e.1 e.2 ν.1)⁻¹ else (bwdStaple4 U e.1 e.2 ν.1)⁻¹

private lemma stapleField_staples6_eq {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (U : Config4 L T) (e : Link4 L T) :
    stapleField β (staples6 U e) = fun k => β * stapleSum4 U e k := by
  funext k
  unfold stapleField staples6 stapleSum4
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, inv_inv]
  symm
  exact Finset.sum_subtype (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2))
    (fun ν => by simp)
    (fun ν => (fwdStaple4 U e.1 e.2 ν).1 k + (bwdStaple4 U e.1 e.2 ν).1 k)

private lemma stepSite4_ne_self {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) (ν : Fin 4) :
    stepSite4 x ν ≠ x := by
  intro h
  fin_cases ν
  · exact finSuccMod_ne_self hL x.1 (congrArg Prod.fst h)
  · exact finSuccMod_ne_self hL x.2.1 (congrArg (fun z : Site4 L T => z.2.1) h)
  · exact finSuccMod_ne_self hL x.2.2.1 (congrArg (fun z : Site4 L T => z.2.2.1) h)
  · exact finSuccMod_ne_self hT x.2.2.2 (congrArg (fun z : Site4 L T => z.2.2.2) h)

private lemma backSite4_ne_self {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) (ν : Fin 4) :
    backSite4 x ν ≠ x := by
  intro h
  have := congrArg (fun z => stepSite4 z ν) h
  rw [stepSite4_backSite4] at this
  exact stepSite4_ne_self hL hT x ν this.symm

private lemma staples6_update_indep {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) (U : Config4 L T) (u : SU2)
    (p : {ν : Fin 4 // ν ≠ e.2} × Bool) :
    staples6 (Function.update U e u) e p = staples6 U e p := by
  rcases e with ⟨x, μ⟩
  rcases p with ⟨⟨ν, hν⟩, fwd⟩
  have hs : stepSite4 x ν ≠ x := stepSite4_ne_self hL hT x ν
  have hb : backSite4 x ν ≠ x := backSite4_ne_self hL hT x ν
  cases fwd
  · simp only [staples6, Bool.false_eq_true, ↓reduceIte, bwdStaple4]
    simp [Function.update, hν, hb]
  · simp only [staples6, ↓reduceIte, fwdStaple4]
    simp [Function.update, hν, hs]

private lemma continuous_staples6 {L T : ℕ} [NeZero L] [NeZero T]
    (e : Link4 L T) (p : {ν : Fin 4 // ν ≠ e.2} × Bool) :
    Continuous (fun U : Config4 L T => staples6 U e p) := by
  rcases p with ⟨⟨ν, _⟩, fwd⟩
  cases fwd
  · exact (continuous_bwdStaple4 e.1 e.2 ν).inv
  · exact (continuous_fwdStaple4 e.1 e.2 ν).inv

private lemma wilsonExpect4_linear_sum {L T : ℕ} [NeZero L] [NeZero T] {ι : Type*}
    (β : ℝ) (s : Finset ι) (F : ι → Config4 L T → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpect4 L T β (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, wilsonExpect4 L T β (F i) := by
  classical
  unfold wilsonExpect4
  rw [← Finset.mul_sum]
  congr 1
  have hpt : (fun U : Config4 L T => (∑ i ∈ s, F i U) * wilsonWeight4 β U) =
      fun U => ∑ i ∈ s, F i U * wilsonWeight4 β U := by
    funext U; rw [Finset.sum_mul]
  rw [hpt]
  have hsum_int : ∀ (t : Finset ι) (g : ι → Config4 L T → ℝ),
      (∀ i ∈ t, Continuous (g i)) →
      ∫ U, (∑ i ∈ t, g i U) ∂configHaar4 L T = ∑ i ∈ t, ∫ U, g i U ∂configHaar4 L T := by
    intro t g hg
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hsplit : (fun U : Config4 L T => ∑ i ∈ insert a t, g i U) =
          fun U => g a U + ∑ i ∈ t, g i U := by funext U; exact Finset.sum_insert ha
      have hia : Integrable (g a) (configHaar4 L T) :=
        (hg a (Finset.mem_insert_self a t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hit : Integrable (fun U : Config4 L T => ∑ i ∈ t, g i U) (configHaar4 L T) :=
        (continuous_finsetSum t fun i hi => hg i (Finset.mem_insert_of_mem hi)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hsplit, integral_add hia hit, Finset.sum_insert ha,
          ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
  exact hsum_int s (fun i U => F i U * wilsonWeight4 β U)
    (fun i hi => (hF i hi).mul (Real.continuous_exp.comp (continuous_wilsonAction4 β)))

private lemma wilsonExpect4_const_mul {L T : ℕ} [NeZero L] [NeZero T]
    (β c : ℝ) (F : Config4 L T → ℝ) :
    wilsonExpect4 L T β (fun U => c * F U) = c * wilsonExpect4 L T β F := by
  unfold wilsonExpect4
  have hpt : (fun U : Config4 L T => c * F U * wilsonWeight4 β U) =
      fun U => c * (F U * wilsonWeight4 β U) := by funext U; ring
  rw [hpt, integral_const_mul]; ring

/-- **Theorem 6 (Exact Literal 4D `Config4 L T` Makeenko–Migdal / Master Loop Equation):**
For ALL `L, T ≥ 2`, ALL `β : ℝ` (strong AND weak coupling!), ANY link `e : Link4 L T`, and
ANY continuous rest-of-loop `R : Config4 L T → SU2` independent of `U e`:
```
  3 * wilsonExpect4 L T β (fun U => (U e * R U).1 0) =
    (β / 2) * ∑ p : {ν : Fin 4 // ν ≠ e.2} × Bool,
      wilsonExpect4 L T β (fun U =>
        (R U * (staples6 U e p)⁻¹).1 0 - (U e * R U * U e * staples6 U e p).1 0).
``` -/
theorem wilson4D_literal_master_loop_single_visit (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T)
    {R : Config4 L T → SU2} (hR_cont : Continuous R)
    (hR_indep : ∀ U u, R (Function.update U e u) = R U) :
    3 * wilsonExpect4 L T β (fun U => (U e * R U).1 0) =
      (β / 2) * ∑ p : {ν : Fin 4 // ν ≠ e.2} × Bool,
        wilsonExpect4 L T β (fun U =>
          (R U * (staples6 U e p)⁻¹).1 0 - (U e * R U * U e * staples6 U e p).1 0) := by
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) := (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ M : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ M :=
    ⟨|β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ), fun U => wilsonAction4_abs_le β U⟩
  have hF_c : Continuous (fun U : Config4 L T => (U e * R U).1 0) :=
    (continuous_su2_coord 0).comp ((continuous_apply e).mul hR_cont)
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF_c.continuousOn
  have hF_bd : ∃ M : ℝ, ∀ U, |(U e * R U).1 0| ≤ M :=
    ⟨MF, fun U => by simpa [Real.norm_eq_abs] using hMF U (Set.mem_univ U)⟩
  let Gp : ({ν : Fin 4 // ν ≠ e.2} × Bool) → Config4 L T → ℝ := fun p U =>
    (R U * (staples6 U e p)⁻¹).1 0 - (U e * R U * U e * staples6 U e p).1 0
  have hGp_c : ∀ p, Continuous (Gp p) := fun p =>
    ((continuous_su2_coord 0).comp (hR_cont.mul (continuous_staples6 e p).inv)).sub
      ((continuous_su2_coord 0).comp
        ((((continuous_apply e).mul hR_cont).mul (continuous_apply e)).mul (continuous_staples6 e p)))
  have hGp_bd : ∀ p, ∃ M : ℝ, ∀ U, |Gp p U| ≤ M := fun p => by
    obtain ⟨Mp, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn (hGp_c p).continuousOn
    exact ⟨Mp, fun U => by simpa [Real.norm_eq_abs] using hMp U (Set.mem_univ U)⟩
  -- Tower property on LHS and each RHS summand
  have hLHS : wilsonExpect4 L T β (fun U => (U e * R U).1 0) =
      wilsonExpect4 L T β (singleLinkCond (wilsonAction4 β) e (fun U => (U e * R U).1 0)) := by
    symm; exact gibbsExpect_singleLinkCond hS_meas hS_bd hF_c.measurable hF_bd e
  have hRHS_p : ∀ p, wilsonExpect4 L T β (Gp p) =
      wilsonExpect4 L T β (singleLinkCond (wilsonAction4 β) e (Gp p)) := fun p => by
    symm; exact gibbsExpect_singleLinkCond hS_meas hS_bd (hGp_c p).measurable (hGp_bd p) e
  -- Pointwise identity via Module 35's `su2_master_loop_single_visit`!
  have hpt : (fun U : Config4 L T =>
        3 * singleLinkCond (wilsonAction4 β) e (fun W => (W e * R W).1 0) U) =
      fun U => (β / 2) * ∑ p : {ν : Fin 4 // ν ≠ e.2} × Bool,
        singleLinkCond (wilsonAction4 β) e (Gp p) U := by
    funext U
    rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e _ U, ← stapleField_staples6_eq β U e]
    have hL_eq : (fun u : SU2 => (Function.update U e u e * R (Function.update U e u)).1 0) =
        fun u => (u * R U).1 0 := by funext u; simp [hR_indep U u]
    rw [hL_eq, su2_master_loop_single_visit β (staples6 U e) (R U)]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e (Gp p) U, ← stapleField_staples6_eq β U e]
    congr 1; funext u
    dsimp only [Gp]
    simp [hR_indep U u, staples6_update_indep hL hT e U u p]
  have hsc_c : ∀ p, Continuous (singleLinkCond (wilsonAction4 β) e (Gp p)) := fun p => by
    have h1 : singleLinkCond (wilsonAction4 β) e (Gp p) = boxCond4 L T β {e} (Gp p) := by
      funext U
      have heq_f : ∀ H : Config4 L T → ℝ,
          ∫ u : SU2, H (Function.update U e u) ∂su2Haar =
            ∫ V : {l // l ∈ ({e} : Finset (Link4 L T))} → SU2, H (spliceBox {e} U V)
              ∂piHaar {l // l ∈ ({e} : Finset (Link4 L T))} := fun H => by
        let eEquiv : ({l // l ∈ ({e} : Finset (Link4 L T))} → SU2) ≃ᵐ SU2 :=
          { toFun := fun V => V ⟨e, Finset.mem_singleton_self e⟩
            invFun := fun u _ => u
            left_inv := fun V => by
              funext ⟨l, hl⟩; have hle : l = e := Finset.mem_singleton.mp hl; subst hle; rfl
            right_inv := fun _ => rfl
            measurable_toFun := measurable_pi_apply _
            measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id }
        have hmp : MeasurePreserving eEquiv (piHaar {l // l ∈ ({e} : Finset (Link4 L T))}) su2Haar := by
          refine ⟨eEquiv.measurable, ?_⟩
          refine Measure.ext fun s hs => ?_
          rw [Measure.map_apply eEquiv.measurable hs]
          have hpre : eEquiv ⁻¹' s = Set.univ.pi (fun _ : {l // l ∈ ({e} : Finset (Link4 L T))} => s) := by
            ext V; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eEquiv]
            constructor
            · intro h ⟨l, hl⟩; have hle : l = e := Finset.mem_singleton.mp hl; subst hle; exact h
            · intro h; exact h ⟨e, Finset.mem_singleton_self e⟩
          rw [hpre, piHaar, Measure.pi_pi]
          have hcard : Fintype.card {l // l ∈ ({e} : Finset (Link4 L T))} = 1 := by simp
          rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
        have hcomp := hmp.integral_comp' (g := fun u => H (Function.update U e u))
        rw [← hcomp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        dsimp only
        congr 1; funext l
        by_cases hl : l = e
        · subst hl; simp [spliceBox, eEquiv]
        · simp [Function.update, spliceBox, hl]
      unfold singleLinkCond singleLinkZ boxCond4 boxCond boxZ
      rw [heq_f (fun W => Real.exp (wilsonAction4 β W)),
          heq_f (fun W => Gp p W * Real.exp (wilsonAction4 β W))]
    rw [h1]
    exact continuous_boxCond (continuous_wilsonAction4 β) (hGp_c p) {e}
  rw [hLHS, ← wilsonExpect4_const_mul, hpt, wilsonExpect4_const_mul,
      wilsonExpect4_linear_sum β Finset.univ _ (fun p _ => hsc_c p)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => (hRHS_p p).symm

/-- **Theorem 7 (Exact Non-Perturbative 4D `SU(2)` Plaquette Schwinger–Dyson Identity on `Config4 L T`):**
Specializing Theorem 6 to a literal 4D plaquette `plaquetteHol4 U x μ ν` (`μ ≠ ν`) yields the exact
all-`β` identity isolating the `+β / 2` self-staple driving term:
```
  3 * ⟨P_{x,μ,ν}⟩_β = (β / 2) * (1 - ⟨P_{x,μ,ν}²⟩_β + ∑_{5 other staples p} ⟨...⟩_β).
``` -/
theorem wilson4D_literal_plaquette_schwinger_dyson (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (x : Site4 L T) {μ ν : Fin 4} (hne : ν ≠ μ) :
    3 * wilsonExpect4 L T β (fun U => SU2.normTrace (plaquetteHol4 U x μ ν)) =
      (β / 2) * (1 - wilsonExpect4 L T β (fun U => SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν)) +
        ∑ p ∈ Finset.univ.erase ((⟨ν, hne⟩ : {α : Fin 4 // α ≠ μ}), true),
          wilsonExpect4 L T β (fun U =>
            ((fwdStaple4 U x μ ν)⁻¹ * (staples6 U (x, μ) p)⁻¹).1 0 -
            (plaquetteHol4 U x μ ν * U (x, μ) * staples6 U (x, μ) p).1 0)) := by
  let R : Config4 L T → SU2 := fun U => (fwdStaple4 U x μ ν)⁻¹
  have hR_c : Continuous R := (continuous_fwdStaple4 x μ ν).inv
  have hR_indep : ∀ U u, R (Function.update U (x, μ) u) = R U := fun U u => by
    simpa [R, staples6] using staples6_update_indep hL hT (x, μ) U u (⟨ν, hne⟩, true)
  have hplaq_eq : ∀ U : Config4 L T, U (x, μ) * R U = plaquetteHol4 U x μ ν := fun U => by
    unfold R fwdStaple4 plaquetteHol4; group
  have hml := wilson4D_literal_master_loop_single_visit L T hL hT β (x, μ) hR_c hR_indep
  have hLHS : (fun U : Config4 L T => (U (x, μ) * R U).1 0) =
      fun U => SU2.normTrace (plaquetteHol4 U x μ ν) := funext fun U => by rw [hplaq_eq U]; rfl
  rw [hLHS] at hml
  rw [hml]; congr 1
  let p0 : {α : Fin 4 // α ≠ μ} × Bool := (⟨ν, hne⟩, true)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  have hp0_eq : wilsonExpect4 L T β (fun U =>
      (R U * (staples6 U (x, μ) p0)⁻¹).1 0 - (U (x, μ) * R U * U (x, μ) * staples6 U (x, μ) p0).1 0) =
      1 - wilsonExpect4 L T β (fun U => SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν)) := by
    have hpt : (fun U : Config4 L T =>
        (R U * (staples6 U (x, μ) p0)⁻¹).1 0 - (U (x, μ) * R U * U (x, μ) * staples6 U (x, μ) p0).1 0) =
        fun U => 1 - SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν) := by
      funext U
      have hs0 : staples6 U (x, μ) p0 = R U := rfl
      rw [hs0, mul_inv_cancel]
      have h1 : (1 : SU2).1 0 = 1 := rfl
      have h2 : U (x, μ) * R U * U (x, μ) * R U = plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν := by
        rw [← hplaq_eq U]; group
      rw [h1, h2]; rfl
    rw [hpt]
    unfold wilsonExpect4
    have hZ_ne : wilsonPartition4 L T β ≠ 0 := (wilsonPartition4_pos L T β).ne'
    have hi1 : Integrable (fun U : Config4 L T => (1 : ℝ) * wilsonWeight4 β U) (configHaar4 L T) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_wilsonAction4 β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun U : Config4 L T =>
        SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν) * wilsonWeight4 β U) (configHaar4 L T) :=
      ((SU2.continuous_normTrace.comp ((continuous_plaquetteHol4 x μ ν).mul (continuous_plaquetteHol4 x μ ν))).mul
        (Real.continuous_exp.comp (continuous_wilsonAction4 β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : (fun U : Config4 L T =>
        (1 - SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν)) * wilsonWeight4 β U) =
        fun U => 1 * wilsonWeight4 β U -
          SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν) * wilsonWeight4 β U := by
      funext U; ring
    rw [hsub, integral_sub hi1 hi2]
    have hZ1 : ∫ U : Config4 L T, (1 : ℝ) * wilsonWeight4 β U ∂configHaar4 L T = wilsonPartition4 L T β := by
      simp [wilsonPartition4]
    rw [hZ1, mul_sub, inv_mul_cancel₀ hZ_ne]
  rw [hp0_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1; funext U; rw [hplaq_eq U]

end Literal4DMasterLoop

/-! ## Part 4: Literal 4D Torus `Config4 (2*L) (2*T)` 8-Color All-`β` Block Poincaré Gap (`λ₁ ≥ 3`) -/

section EightColorBlockPoincare4D

/-- 4D checkerboard site parity `(x₀ + x₁ + x₂ + x₃) % 2 == 0` on `Site4 L T`. -/
def siteParity4 {L T : ℕ} (x : Site4 L T) : Bool :=
  decide ((x.1.1 + x.2.1.1 + x.2.2.1.1 + x.2.2.2.1) % 2 = 0)

/-- 8-color checkerboard coloring `(μ, siteParity4 x) : Fin 4 × Bool` on the literal even-sided
4D torus `Link4 (2 * L) (2 * T)`. -/
def torusLinkColor8 {L T : ℕ} (e : Link4 (2 * L) (2 * T)) : Fin 4 × Bool :=
  (e.2, siteParity4 e.1)

/-- The finite set of all links in color block `c : Fin 4 × Bool` on `Link4 (2 * L) (2 * T)`. -/
def colorBlock8 (L T : ℕ) (c : Fin 4 × Bool) : Finset (Link4 (2 * L) (2 * T)) :=
  Finset.univ.filter (fun e => torusLinkColor8 e = c)

private lemma finSuccMod_even_parity {M : ℕ} [NeZero (2 * M)] (a : Fin (2 * M)) :
    (finSuccMod a).1 % 2 = (a.1 + 1) % 2 := by
  change ((a.1 + 1) % (2 * M)) % 2 = (a.1 + 1) % 2
  exact Nat.mod_mod_of_dvd (a.1 + 1) ⟨M, rfl⟩

private lemma siteParity4_stepSite4_ne {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (ν : Fin 4) :
    siteParity4 (stepSite4 x ν) ≠ siteParity4 x := by
  have hodd : ∀ a a' r : ℕ, a' % 2 = (a + 1) % 2 →
      decide ((a' + r) % 2 = 0) ≠ decide ((a + r) % 2 = 0) := fun a a' r h => by
    intro heq
    have hiff : (a' + r) % 2 = 0 ↔ (a + r) % 2 = 0 := by simpa using heq
    omega
  unfold siteParity4
  fin_cases ν
  · have h := finSuccMod_even_parity x.1
    simpa [stepSite4, Nat.add_assoc] using hodd x.1.1 (finSuccMod x.1).1 (x.2.1.1 + x.2.2.1.1 + x.2.2.2.1) h
  · have h := finSuccMod_even_parity x.2.1
    have h1 := hodd x.2.1.1 (finSuccMod x.2.1).1 (x.1.1 + x.2.2.1.1 + x.2.2.2.1) h
    simpa [stepSite4, show x.1.1 + (finSuccMod x.2.1).1 + x.2.2.1.1 + x.2.2.2.1 =
        (finSuccMod x.2.1).1 + (x.1.1 + x.2.2.1.1 + x.2.2.2.1) by omega,
      show x.1.1 + x.2.1.1 + x.2.2.1.1 + x.2.2.2.1 =
        x.2.1.1 + (x.1.1 + x.2.2.1.1 + x.2.2.2.1) by omega] using h1
  · have h := finSuccMod_even_parity x.2.2.1
    have h1 := hodd x.2.2.1.1 (finSuccMod x.2.2.1).1 (x.1.1 + x.2.1.1 + x.2.2.2.1) h
    simpa [stepSite4, show x.1.1 + x.2.1.1 + (finSuccMod x.2.2.1).1 + x.2.2.2.1 =
        (finSuccMod x.2.2.1).1 + (x.1.1 + x.2.1.1 + x.2.2.2.1) by omega,
      show x.1.1 + x.2.1.1 + x.2.2.1.1 + x.2.2.2.1 =
        x.2.2.1.1 + (x.1.1 + x.2.1.1 + x.2.2.2.1) by omega] using h1
  · have h := finSuccMod_even_parity x.2.2.2
    have h1 := hodd x.2.2.2.1 (finSuccMod x.2.2.2).1 (x.1.1 + x.2.1.1 + x.2.2.1.1) h
    simpa [stepSite4, show x.1.1 + x.2.1.1 + x.2.2.1.1 + (finSuccMod x.2.2.2).1 =
        (finSuccMod x.2.2.2).1 + (x.1.1 + x.2.1.1 + x.2.2.1.1) by omega,
      show x.1.1 + x.2.1.1 + x.2.2.1.1 + x.2.2.2.1 =
        x.2.2.2.1 + (x.1.1 + x.2.1.1 + x.2.2.1.1) by omega] using h1

private lemma siteParity4_backSite4_ne {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (ν : Fin 4) :
    siteParity4 (backSite4 x ν) ≠ siteParity4 x := by
  have h := siteParity4_stepSite4_ne (backSite4 x ν) ν
  rw [stepSite4_backSite4] at h
  exact h.symm

private lemma stapleSum4_update_same_color {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    {e₁ e₂ : Link4 (2 * L) (2 * T)} (hcol : torusLinkColor8 e₁ = torusLinkColor8 e₂)
    (U : Config4 (2 * L) (2 * T)) (u : SU2) :
    stapleSum4 (Function.update U e₂ u) e₁ = stapleSum4 U e₁ := by
  have hdir : e₁.2 = e₂.2 := congrArg Prod.fst hcol
  have hpar : siteParity4 e₁.1 = siteParity4 e₂.1 := congrArg Prod.snd hcol
  funext k
  unfold stapleSum4
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν_ne : ν ≠ e₁.2 := (Finset.mem_filter.mp hν).2
  have hν_ne2 : ν ≠ e₂.2 := hdir ▸ hν_ne
  have hs_ne : stepSite4 e₁.1 ν ≠ e₂.1 := fun h =>
    siteParity4_stepSite4_ne e₁.1 ν (by rw [h, hpar])
  have hb_ne : backSite4 e₁.1 ν ≠ e₂.1 := fun h =>
    siteParity4_backSite4_ne e₁.1 ν (by rw [h, hpar])
  have hfwd : fwdStaple4 (Function.update U e₂ u) e₁.1 e₁.2 ν = fwdStaple4 U e₁.1 e₁.2 ν := by
    unfold fwdStaple4
    have h1 : (e₁.1, ν) ≠ e₂ := fun h => hν_ne2 (congrArg Prod.snd h)
    have h2 : (stepSite4 e₁.1 ν, e₁.2) ≠ e₂ := fun h => hs_ne (congrArg Prod.fst h)
    have h3 : (stepSite4 e₁.1 e₁.2, ν) ≠ e₂ := fun h => hν_ne2 (congrArg Prod.snd h)
    simp [Function.update, h1, h2, h3]
  have hbwd : bwdStaple4 (Function.update U e₂ u) e₁.1 e₁.2 ν = bwdStaple4 U e₁.1 e₁.2 ν := by
    unfold bwdStaple4
    have h1 : (backSite4 e₁.1 ν, ν) ≠ e₂ := fun h => hν_ne2 (congrArg Prod.snd h)
    have h2 : (backSite4 e₁.1 ν, e₁.2) ≠ e₂ := fun h => hb_ne (congrArg Prod.fst h)
    have h3 : (stepSite4 (backSite4 e₁.1 ν) e₁.2, ν) ≠ e₂ := fun h => hν_ne2 (congrArg Prod.snd h)
    simp [Function.update, h1, h2, h3]
  rw [hfwd, hbwd]

private lemma stapleSum4_splice_same_color {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    {c : Fin 4 × Bool} (B : Finset (Link4 (2 * L) (2 * T))) (hB : B ⊆ colorBlock8 L T c)
    {e₀ : Link4 (2 * L) (2 * T)} (he₀ : torusLinkColor8 e₀ = c)
    (U : Config4 (2 * L) (2 * T)) (V : {e // e ∈ B} → SU2) :
    stapleSum4 (spliceBox B U V) e₀ = stapleSum4 U e₀ := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have heq : spliceBox ∅ U V = U := by funext e; simp [spliceBox]
    rw [heq]
  | @insert a s ha ih =>
    have ha_col : torusLinkColor8 a = c := (Finset.mem_filter.mp (hB (Finset.mem_insert_self a s))).2
    have hs_sub : s ⊆ colorBlock8 L T c := (Finset.subset_insert a s).trans hB
    let Vs : {e // e ∈ s} → SU2 := fun ⟨e, he⟩ => V ⟨e, Finset.mem_insert_of_mem he⟩
    have hsp : spliceBox (insert a s) U V =
        Function.update (spliceBox s U Vs) a (V ⟨a, Finset.mem_insert_self a s⟩) := by
      funext e
      by_cases hea : e = a
      · subst hea; simp [spliceBox]
      · by_cases hes : e ∈ s
        · simp [spliceBox, Function.update, hea, hes, Vs]
        · simp [spliceBox, Function.update, hea, hes]
    rw [hsp, stapleSum4_update_same_color (he₀.trans ha_col.symm), ih hs_sub Vs]

private lemma wilsonAction4_colorBlock_factorize {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 1 ≤ L) (hT : 1 ≤ T) (β : ℝ) {c : Fin 4 × Bool}
    (B : Finset (Link4 (2 * L) (2 * T))) (hB : B ⊆ colorBlock8 L T c)
    (U : Config4 (2 * L) (2 * T)) (V : {e // e ∈ B} → SU2) :
    wilsonAction4 β (spliceBox B U V) =
      wilsonAction4 β (spliceBox B U (fun _ => 1)) +
      ∑ e : {e // e ∈ B},
        (qdot (V e).1 (fun k => β * stapleSum4 U e.1 k) -
         qdot (1 : SU2).1 (fun k => β * stapleSum4 U e.1 k)) := by
  classical
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  induction B using Finset.induction_on with
  | empty =>
    have h1 : spliceBox ∅ U V = spliceBox ∅ U (fun _ => 1) := by funext e; simp [spliceBox]
    rw [h1]; simp
  | @insert a s ha ih =>
    have ha_col : torusLinkColor8 a = c := (Finset.mem_filter.mp (hB (Finset.mem_insert_self a s))).2
    have hs_sub : s ⊆ colorBlock8 L T c := (Finset.subset_insert a s).trans hB
    let Vs : {e // e ∈ s} → SU2 := fun ⟨e, he⟩ => V ⟨e, Finset.mem_insert_of_mem he⟩
    have hsp : spliceBox (insert a s) U V =
        Function.update (spliceBox s U Vs) a (V ⟨a, Finset.mem_insert_self a s⟩) := by
      funext e
      by_cases hea : e = a
      · subst hea; simp [spliceBox]
      · by_cases hes : e ∈ s
        · simp [spliceBox, Function.update, hea, hes, Vs]
        · simp [spliceBox, Function.update, hea, hes]
    have hsp1 : spliceBox (insert a s) U (fun _ => 1) =
        Function.update (spliceBox s U (fun _ => 1)) a 1 := by
      funext e
      by_cases hea : e = a
      · subst hea; simp [spliceBox]
      · by_cases hes : e ∈ s
        · simp [spliceBox, Function.update, hea, hes]
        · simp [spliceBox, Function.update, hea, hes]
    have hstep_v := wilsonAction4_update_eq_staple h2L h2T β a (spliceBox s U Vs)
      (V ⟨a, Finset.mem_insert_self a s⟩)
    have hstep_u := wilsonAction4_update_eq_staple h2L h2T β a (spliceBox s U Vs) (U a)
    have hupd_same : Function.update (spliceBox s U Vs) a (U a) = spliceBox s U Vs := by
      funext e; by_cases hea : e = a
      · subst hea; simp [spliceBox, ha]
      · simp [Function.update, hea]
    rw [hupd_same] at hstep_u
    have hstep_1 := wilsonAction4_update_eq_staple h2L h2T β a (spliceBox s U (fun _ => 1)) 1
    have hstep_1u := wilsonAction4_update_eq_staple h2L h2T β a (spliceBox s U (fun _ => 1)) (U a)
    have hupd_same1 : Function.update (spliceBox s U (fun _ => 1)) a (U a) = spliceBox s U (fun _ => 1) := by
      funext e; by_cases hea : e = a
      · subst hea; simp [spliceBox, ha]
      · simp [Function.update, hea]
    rw [hupd_same1] at hstep_1u
    have hst1 : stapleSum4 (spliceBox s U Vs) a = stapleSum4 U a :=
      stapleSum4_splice_same_color s hs_sub ha_col U Vs
    have hst2 : stapleSum4 (spliceBox s U (fun _ => 1)) a = stapleSum4 U a :=
      stapleSum4_splice_same_color s hs_sub ha_col U (fun _ => 1)
    have hih := ih hs_sub Vs
    have hsum_ins : ∑ e : {e // e ∈ insert a s},
        (qdot (V e).1 (fun k => β * stapleSum4 U e.1 k) -
         qdot (1 : SU2).1 (fun k => β * stapleSum4 U e.1 k)) =
        (qdot (V ⟨a, Finset.mem_insert_self a s⟩).1 (fun k => β * stapleSum4 U a k) -
         qdot (1 : SU2).1 (fun k => β * stapleSum4 U a k)) +
        ∑ e : {e // e ∈ s},
          (qdot (Vs e).1 (fun k => β * stapleSum4 U e.1 k) -
           qdot (1 : SU2).1 (fun k => β * stapleSum4 U e.1 k)) := by
      have hL_eq : ∑ e : {e // e ∈ insert a s},
          (qdot (V e).1 (fun k => β * stapleSum4 U e.1 k) -
           qdot (1 : SU2).1 (fun k => β * stapleSum4 U e.1 k)) =
          ∑ e ∈ insert a s,
            (if h : e ∈ insert a s then
              qdot (V ⟨e, h⟩).1 (fun k => β * stapleSum4 U e k) -
              qdot (1 : SU2).1 (fun k => β * stapleSum4 U e k)
            else 0) := by
        rw [← Finset.sum_coe_sort (insert a s)]
        refine Finset.sum_congr rfl fun e _ => by simp [e.2]
      rw [hL_eq, Finset.sum_insert ha]
      simp only [Finset.mem_insert_self, ↓reduceDIte]
      congr 1
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => by
        simp [Finset.mem_insert_of_mem he, Vs]
    rw [hsp, hsp1, hsum_ins]
    rw [hst1] at hstep_v hstep_u
    rw [hst2] at hstep_1 hstep_1u
    linarith

private lemma su2Var_scaled_all_lip (V : Fin 4 → ℝ) {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ u w : SU2, |f u - f w| ≤ c * Concrete4DWeakLattice.su2ChordDist u w) :
    su2Var V f ≤ (1 / 3 : ℝ) * c ^ 2 := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hlip u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hZ : 0 < su2Z V := by
      unfold su2Z
      have hlow : ∀ u : SU2, Real.exp (-(2 * Real.sqrt (qnormSq V))) ≤ Real.exp (qdot u.1 V) := fun u => by
        apply Real.exp_le_exp.mpr
        have hcs := qdot_sq_le u.1 V; rw [qnormSq_su2, one_mul] at hcs
        have hsq : |qdot u.1 V| ≤ Real.sqrt (qnormSq V) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
        linarith [neg_le_of_abs_le hsq, Real.sqrt_nonneg (qnormSq V)]
      have hint : Integrable (fun u : SU2 => Real.exp (qdot u.1 V)) su2Haar :=
        (continuous_qdot_su2 V).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle := integral_mono (integrable_const _) hint hlow
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (Real.exp_pos _) hle
    have hE : su2Expect V (fun _ => f 1) = f 1 := by
      unfold su2Expect; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ hZ.ne'
    unfold su2Var; rw [hE]; simp [su2Expect]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : ∀ u w : SU2, |g u - g w| ≤ Concrete4DWeakLattice.su2ChordDist u w := fun u w => by
      dsimp only [g]; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hlip u w
    have h1 := su2_vmf_poincare_three_all_lip V hg
    have hEf : su2Expect V f = c * su2Expect V g := by
      unfold su2Expect g
      have hpt : (fun u : SU2 => f u * Real.exp (qdot u.1 V)) =
          fun u => c * (f u / c * Real.exp (qdot u.1 V)) := by funext u; field_simp [hc_pos.ne']
      rw [hpt, integral_const_mul, mul_div_assoc]
    have hVf : su2Var V f = c ^ 2 * su2Var V g := by
      unfold su2Var
      rw [hEf]
      set μg : ℝ := su2Expect V g
      unfold su2Expect
      have hpt : (fun u : SU2 => (f u - c * μg) ^ 2 * Real.exp (qdot u.1 V)) =
          fun u => c ^ 2 * ((g u - μg) ^ 2 * Real.exp (qdot u.1 V)) := by
        funext u; dsimp only [g]; field_simp [hc_pos.ne']
      dsimp only
      rw [hpt, integral_const_mul, mul_div_assoc]
    rw [hVf]
    nlinarith [sq_nonneg c]

private lemma boxVar4_colorBlock_subset_le {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 1 ≤ L) (hT : 1 ≤ T) (β : ℝ) {c : Fin 4 × Bool}
    (B : Finset (Link4 (2 * L) (2 * T))) (hB : B ⊆ colorBlock8 L T c) :
    ∀ {F : Config4 (2 * L) (2 * T) → ℝ} {v : Link4 (2 * L) (2 * T) → ℝ},
      Continuous F → IsChordalLinkLip F v →
      ∀ U : Config4 (2 * L) (2 * T),
        boxVar4 (2 * L) (2 * T) β B F U ≤ (1 / 3 : ℝ) * ∑ e ∈ B, v e ^ 2 := by
  classical
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  have hS_c : Continuous (wilsonAction4 (L := 2 * L) (T := 2 * T) β) := continuous_wilsonAction4 β
  induction B using Finset.induction_on with
  | empty =>
    intro F v _ _ U
    have hsp : ∀ V : {e // e ∈ (∅ : Finset (Link4 (2 * L) (2 * T)))} → SU2, spliceBox ∅ U V = U :=
      fun V => by funext e; simp [spliceBox]
    have hZ : boxZ4 (2 * L) (2 * T) β ∅ U = Real.exp (wilsonAction4 β U) := by
      unfold boxZ4 boxZ; simp_rw [hsp]; simp [integral_const]
    have hC : boxCond4 (2 * L) (2 * T) β ∅ F U = F U := by
      unfold boxCond4 boxCond; rw [show boxZ (wilsonAction4 β) ∅ U = Real.exp (wilsonAction4 β U) from hZ]
      simp_rw [hsp]; simp only [integral_const, probReal_univ, one_smul]
      have hne : Real.exp (wilsonAction4 β U) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    unfold boxVar4
    rw [hC]
    unfold boxCond4 boxCond
    rw [show boxZ (wilsonAction4 β) ∅ U = Real.exp (wilsonAction4 β U) from hZ]
    simp_rw [hsp]; simp
  | @insert a s ha ih =>
    intro F v hF_c hF_lip U
    have ha_col : torusLinkColor8 a = c := (Finset.mem_filter.mp (hB (Finset.mem_insert_self a s))).2
    have hs_sub : s ⊆ colorBlock8 L T c := (Finset.subset_insert a s).trans hB
    let Va : Fin 4 → ℝ := fun k => β * stapleSum4 U a k
    -- Factorize `piHaar {e // e ∈ insert a s}` as `piHaar {e // e ∈ s} × su2Haar`!
    let splitEquiv : ({e // e ∈ insert a s} → SU2) ≃ᵐ ({e // e ∈ s} → SU2) × SU2 :=
      { toFun := fun V => (fun x => V ⟨x.1, Finset.mem_insert_of_mem x.2⟩, V ⟨a, Finset.mem_insert_self a s⟩)
        invFun := fun p x => if h : x.1 = a then p.2 else p.1 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun V => by
          funext ⟨e, he⟩; by_cases h : e = a
          · subst h; simp
          · simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext ⟨e, he⟩; have hne : e ≠ a := fun h => ha (h ▸ he); simp [hne]
          · simp
        measurable_toFun :=
          (measurable_pi_iff.mpr fun x => measurable_pi_apply _).prodMk (measurable_pi_apply _)
        measurable_invFun := measurable_pi_iff.mpr fun ⟨e, he⟩ => by
          change Measurable (fun p : ({e // e ∈ s} → SU2) × SU2 =>
            if h : e = a then p.2 else p.1 ⟨e, (Finset.mem_insert.mp he).resolve_left h⟩)
          by_cases h : e = a
          · simp only [h, ↓reduceDIte]; exact measurable_snd
          · simp only [h, ↓reduceDIte]
            exact (measurable_pi_apply _).comp measurable_fst }
    have hmp : MeasurePreserving splitEquiv (piHaar {e // e ∈ insert a s})
        ((piHaar {e // e ∈ s}).prod su2Haar) := by
      have hsymm : MeasurePreserving splitEquiv.symm
          ((piHaar {e // e ∈ s}).prod su2Haar) (piHaar {e // e ∈ insert a s}) := by
        refine ⟨splitEquiv.symm.measurable, ?_⟩
        symm
        refine Measure.pi_eq fun t ht => ?_
        rw [Measure.map_apply splitEquiv.symm.measurable (MeasurableSet.univ_pi ht)]
        have hpre : splitEquiv.symm ⁻¹' (Set.univ.pi t) =
            (Set.univ.pi (fun x : {e // e ∈ s} => t ⟨x.1, Finset.mem_insert_of_mem x.2⟩)) ×ˢ
            (t ⟨a, Finset.mem_insert_self a s⟩) := by
          ext ⟨Vs, u⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, splitEquiv]
          constructor
          · intro h
            refine ⟨fun ⟨e, he⟩ => ?_, ?_⟩
            · have hne : e ≠ a := fun h' => ha (h' ▸ he)
              simpa [hne] using h ⟨e, Finset.mem_insert_of_mem he⟩
            · simpa using h ⟨a, Finset.mem_insert_self a s⟩
          · rintro ⟨h1, h2⟩ ⟨e, he⟩
            by_cases hea : e = a
            · subst hea; simpa using h2
            · simpa [hea] using h1 ⟨e, (Finset.mem_insert.mp he).resolve_left hea⟩
        rw [hpre, Measure.prod_prod]
        unfold piHaar
        rw [Measure.pi_pi]
        rw [mul_comm]
        have hprod : su2Haar (t ⟨a, Finset.mem_insert_self a s⟩) *
            ∏ x : {e // e ∈ s}, su2Haar (t ⟨x.1, Finset.mem_insert_of_mem x.2⟩) =
            ∏ x : {e // e ∈ insert a s}, su2Haar (t x) := by
          let f : Link4 (2 * L) (2 * T) → ENNReal := fun e =>
            if h : e ∈ insert a s then su2Haar (t ⟨e, h⟩) else 1
          have hL1 : ∏ x : {e // e ∈ insert a s}, su2Haar (t x) = ∏ e ∈ insert a s, f e := by
            rw [← Finset.prod_coe_sort (insert a s) f]
            refine Finset.prod_congr rfl fun x _ => by simp only [f, x.2, ↓reduceDIte]
          have hL2 : ∏ x : {e // e ∈ s}, su2Haar (t ⟨x.1, Finset.mem_insert_of_mem x.2⟩) =
              ∏ e ∈ s, f e := by
            rw [← Finset.prod_coe_sort s f]
            refine Finset.prod_congr rfl fun x _ => by
              simp only [f, Finset.mem_insert_of_mem x.2, ↓reduceDIte]
          rw [hL1, hL2, Finset.prod_insert ha]
          simp [f]
        exact hprod
      exact hsymm.symm
    have hsp_eq : ∀ (Vs : {e // e ∈ s} → SU2) (u : SU2),
        spliceBox (insert a s) U (splitEquiv.symm (Vs, u)) =
        Function.update (spliceBox s U Vs) a u := fun Vs u => by
      funext e
      by_cases hea : e = a
      · subst hea; simp [spliceBox, splitEquiv]
      · by_cases hes : e ∈ s
        · simp [spliceBox, Function.update, hea, hes, splitEquiv]
        · simp [spliceBox, Function.update, hea, hes]
    have hact_split : ∀ (Vs : {e // e ∈ s} → SU2) (u : SU2),
        wilsonAction4 β (Function.update (spliceBox s U Vs) a u) =
        wilsonAction4 β (spliceBox s U Vs) + (qdot u.1 Va - qdot (U a).1 Va) := fun Vs u => by
      have h1 := wilsonAction4_update_eq_staple h2L h2T β a (spliceBox s U Vs) u
      have h2 := wilsonAction4_update_eq_staple h2L h2T β a (spliceBox s U Vs) (U a)
      have hsame : Function.update (spliceBox s U Vs) a (U a) = spliceBox s U Vs := by
        funext e; by_cases hea : e = a
        · subst hea; simp [spliceBox, ha]
        · simp [Function.update, hea]
      rw [hsame] at h2
      have hst : stapleSum4 (spliceBox s U Vs) a = stapleSum4 U a :=
        stapleSum4_splice_same_color s hs_sub ha_col U Vs
      rw [hst] at h1 h2
      dsimp only [Va]; linarith
    -- Exact factorization of `boxCond4 (insert a s)` into `boxCond4 s ∘ su2Expect Va`!
    have hcond_factor : ∀ {H : Config4 (2 * L) (2 * T) → ℝ}, Continuous H →
        boxCond4 (2 * L) (2 * T) β (insert a s) H U =
          boxCond4 (2 * L) (2 * T) β s
            (fun W => su2Expect Va (fun u => H (Function.update W a u))) U := by
      intro H hH_c
      have hint_split : ∀ {K : Config4 (2 * L) (2 * T) → ℝ}, Continuous K →
          ∫ V, K (spliceBox (insert a s) U V) *
              Real.exp (wilsonAction4 β (spliceBox (insert a s) U V)) ∂piHaar {e // e ∈ insert a s} =
            Real.exp (-qdot (U a).1 Va) *
              ∫ Vs, (∫ u, K (Function.update (spliceBox s U Vs) a u) * Real.exp (qdot u.1 Va) ∂su2Haar) *
                Real.exp (wilsonAction4 β (spliceBox s U Vs)) ∂piHaar {e // e ∈ s} := by
        intro K hK_c
        have hcomp := hmp.symm.integral_comp' (g := fun V =>
          K (spliceBox (insert a s) U V) * Real.exp (wilsonAction4 β (spliceBox (insert a s) U V)))
        rw [← hcomp]
        have hint : Integrable (fun p : ({e // e ∈ s} → SU2) × SU2 =>
            K (spliceBox (insert a s) U (splitEquiv.symm p)) *
              Real.exp (wilsonAction4 β (spliceBox (insert a s) U (splitEquiv.symm p))))
            ((piHaar {e // e ∈ s}).prod su2Haar) := by
          have hc : Continuous (fun p : ({e // e ∈ s} → SU2) × SU2 =>
              Function.update (spliceBox s U p.1) a p.2) := by
            refine continuous_pi fun e => ?_
            by_cases hea : e = a
            · subst hea; simpa [Function.update] using continuous_snd
            · by_cases hes : e ∈ s
              · simp only [Function.update, hea, spliceBox, hes, ↓reduceDIte]
                exact (continuous_apply (⟨e, hes⟩ : {e // e ∈ s})).comp continuous_fst
              · simp only [Function.update, hea, spliceBox, hes, ↓reduceDIte]
                exact continuous_const
          have heq : (fun p : ({e // e ∈ s} → SU2) × SU2 =>
              K (spliceBox (insert a s) U (splitEquiv.symm p)) *
                Real.exp (wilsonAction4 β (spliceBox (insert a s) U (splitEquiv.symm p)))) =
              fun p => K (Function.update (spliceBox s U p.1) a p.2) *
                Real.exp (wilsonAction4 β (Function.update (spliceBox s U p.1) a p.2)) := by
            funext ⟨Vs, u⟩; rw [hsp_eq Vs u]
          rw [heq]
          exact ((hK_c.mul (Real.continuous_exp.comp hS_c)).comp hc).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_prod _ hint]
        simp_rw [hsp_eq, hact_split]
        have hpt : ∀ Vs : {e // e ∈ s} → SU2,
            (∫ u : SU2, K (Function.update (spliceBox s U Vs) a u) *
                Real.exp (wilsonAction4 β (spliceBox s U Vs) + (qdot u.1 Va - qdot (U a).1 Va)) ∂su2Haar) =
            Real.exp (-qdot (U a).1 Va) *
              ((∫ u : SU2, K (Function.update (spliceBox s U Vs) a u) * Real.exp (qdot u.1 Va) ∂su2Haar) *
                Real.exp (wilsonAction4 β (spliceBox s U Vs))) := fun Vs => by
          have hrew : (fun u : SU2 => K (Function.update (spliceBox s U Vs) a u) *
              Real.exp (wilsonAction4 β (spliceBox s U Vs) + (qdot u.1 Va - qdot (U a).1 Va))) =
              fun u => (Real.exp (-qdot (U a).1 Va) * Real.exp (wilsonAction4 β (spliceBox s U Vs))) *
                (K (Function.update (spliceBox s U Vs) a u) * Real.exp (qdot u.1 Va)) := by
            funext u
            rw [Real.exp_add, show qdot u.1 Va - qdot (U a).1 Va = qdot u.1 Va + (-qdot (U a).1 Va) by ring,
                Real.exp_add]; ring
          rw [hrew, integral_const_mul]; ring
        simp_rw [hpt]
        rw [integral_const_mul]
      have hZ_ins : boxZ (wilsonAction4 β) (insert a s) U =
          Real.exp (-qdot (U a).1 Va) * (su2Z Va * boxZ (wilsonAction4 β) s U) := by
        have h1 := hint_split (K := fun _ => (1 : ℝ)) continuous_const
        simp only [one_mul] at h1
        change ∫ V, Real.exp (wilsonAction4 β (spliceBox (insert a s) U V)) ∂piHaar {e // e ∈ insert a s} = _
        rw [h1]; congr 1
        unfold su2Z boxZ
        rw [integral_const_mul]
      have hN_ins := hint_split hH_c
      have hZVa : 0 < su2Z Va := by
        unfold su2Z
        have hlow : ∀ u : SU2, Real.exp (-(2 * Real.sqrt (qnormSq Va))) ≤ Real.exp (qdot u.1 Va) := fun u => by
          apply Real.exp_le_exp.mpr
          have hcs := qdot_sq_le u.1 Va; rw [qnormSq_su2, one_mul] at hcs
          have hsq : |qdot u.1 Va| ≤ Real.sqrt (qnormSq Va) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
          linarith [neg_le_of_abs_le hsq, Real.sqrt_nonneg (qnormSq Va)]
        have hint : Integrable (fun u : SU2 => Real.exp (qdot u.1 Va)) su2Haar :=
          (continuous_qdot_su2 Va).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hle := integral_mono (integrable_const _) hint hlow
        simp only [integral_const, probReal_univ, one_smul] at hle
        exact lt_of_lt_of_le (Real.exp_pos _) hle
      have hZs : 0 < boxZ (wilsonAction4 β) s U := boxZ_pos hS_c s U
      have hE_ne : Real.exp (-qdot (U a).1 Va) ≠ 0 := (Real.exp_pos _).ne'
      unfold boxCond4 boxCond
      rw [hZ_ins, hN_ins]
      have hpull : ∫ Vs, su2Expect Va (fun u => H (Function.update (spliceBox s U Vs) a u)) *
          Real.exp (wilsonAction4 β (spliceBox s U Vs)) ∂piHaar {e // e ∈ s} =
          (su2Z Va)⁻¹ * ∫ Vs, (∫ u, H (Function.update (spliceBox s U Vs) a u) *
            Real.exp (qdot u.1 Va) ∂su2Haar) *
            Real.exp (wilsonAction4 β (spliceBox s U Vs)) ∂piHaar {e // e ∈ s} := by
        unfold su2Expect
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun Vs => by ring)
      rw [hpull]
      field_simp [hE_ne, hZVa.ne', hZs.ne']
    -- Apply Law of Total Variance: `boxVar4 (insert a s) F = boxCond4 s (su2Var Va F) + boxVar4 s (μ_a F)`
    let m : ℝ := boxCond4 (2 * L) (2 * T) β (insert a s) F U
    let G : Config4 (2 * L) (2 * T) → ℝ := fun W => su2Expect Va (fun u => F (Function.update W a u))
    have hZVa : 0 < su2Z Va := by
      unfold su2Z
      have hlow : ∀ u : SU2, Real.exp (-(2 * Real.sqrt (qnormSq Va))) ≤ Real.exp (qdot u.1 Va) := fun u => by
        apply Real.exp_le_exp.mpr
        have hcs := qdot_sq_le u.1 Va; rw [qnormSq_su2, one_mul] at hcs
        have hsq : |qdot u.1 Va| ≤ Real.sqrt (qnormSq Va) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
        linarith [neg_le_of_abs_le hsq, Real.sqrt_nonneg (qnormSq Va)]
      have hint : Integrable (fun u : SU2 => Real.exp (qdot u.1 Va)) su2Haar :=
        (continuous_qdot_su2 Va).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle := integral_mono (integrable_const _) hint hlow
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (Real.exp_pos _) hle
    have hG_c : Continuous G := by
      have hupd_c : Continuous (fun p : Config4 (2 * L) (2 * T) × SU2 => Function.update p.1 a p.2) := by
        refine continuous_pi fun e => ?_
        by_cases hea : e = a
        · subst hea; simpa [Function.update] using continuous_snd
        · simp only [Function.update, hea, ↓reduceDIte]
          exact (continuous_apply e).comp continuous_fst
      have hcomp : Continuous (fun p : Config4 (2 * L) (2 * T) × SU2 =>
          F (Function.update p.1 a p.2) * Real.exp (qdot p.2.1 Va)) :=
        (hF_c.comp hupd_c).mul ((continuous_qdot_su2 Va).rexp.comp continuous_snd)
      obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp.continuousOn
      have hnum : Continuous (fun W => ∫ u : SU2, F (Function.update W a u) * Real.exp (qdot u.1 Va) ∂su2Haar) := by
        rw [continuous_iff_continuousAt]; intro W₀
        refine MeasureTheory.continuousAt_of_dominated (μ := su2Haar) (bound := fun _ => Mg)
          ?_ ?_ (integrable_const Mg) ?_
        · exact Filter.Eventually.of_forall fun W =>
            (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun W => Filter.Eventually.of_forall fun u =>
            hMg (W, u) (Set.mem_univ _)
        · exact Filter.Eventually.of_forall fun u =>
            (hcomp.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact hnum.div_const (su2Z Va)
    have hG_lip : IsChordalLinkLip G v := by
      refine ⟨hF_lip.1, fun W₁ W₂ e hW => ?_⟩
      by_cases hea : e = a
      · subst hea
        have hupd : ∀ u : SU2, Function.update W₁ e u = Function.update W₂ e u := fun u => by
          funext x; by_cases hx : x = e
          · subst hx; simp
          · simp [Function.update, hx, hW x hx]
        dsimp only [G]; simp_rw [hupd]; rw [sub_self, abs_zero]
        exact mul_nonneg (hF_lip.1 e) (Real.sqrt_nonneg _)
      · dsimp only [G]; unfold su2Expect
        rw [← sub_div, abs_div, abs_of_pos hZVa, div_le_iff₀ hZVa]
        have hf1 : Continuous (fun u : SU2 => F (Function.update W₁ a u)) :=
          hF_c.comp (continuous_pi fun x => by
            by_cases hx : x = a
            · subst hx; convert continuous_id using 1; ext u; simp
            · simpa [Function.update, hx] using continuous_const)
        have hf2 : Continuous (fun u : SU2 => F (Function.update W₂ a u)) :=
          hF_c.comp (continuous_pi fun x => by
            by_cases hx : x = a
            · subst hx; convert continuous_id using 1; ext u; simp
            · simpa [Function.update, hx] using continuous_const)
        have hi1 : Integrable (fun u : SU2 => F (Function.update W₁ a u) * Real.exp (qdot u.1 Va)) su2Haar :=
          (hf1.mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : SU2 => F (Function.update W₂ a u) * Real.exp (qdot u.1 Va)) su2Haar :=
          (hf2.mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hi1 hi2]
        have hpt : (fun u : SU2 => F (Function.update W₁ a u) * Real.exp (qdot u.1 Va) -
            F (Function.update W₂ a u) * Real.exp (qdot u.1 Va)) =
            fun u => (F (Function.update W₁ a u) - F (Function.update W₂ a u)) * Real.exp (qdot u.1 Va) := by
          funext u; ring
        rw [hpt]
        have hi_sub : Integrable (fun u : SU2 =>
            (F (Function.update W₁ a u) - F (Function.update W₂ a u)) * Real.exp (qdot u.1 Va)) su2Haar := by
          rw [← hpt]; exact hi1.sub hi2
        have hi_c : Integrable (fun u : SU2 =>
            (v e * Concrete4DWeakLattice.su2ChordDist (W₁ e) (W₂ e)) * Real.exp (qdot u.1 Va)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc |∫ u : SU2, (F (Function.update W₁ a u) - F (Function.update W₂ a u)) * Real.exp (qdot u.1 Va) ∂su2Haar|
            ≤ ∫ u : SU2, |(F (Function.update W₁ a u) - F (Function.update W₂ a u)) * Real.exp (qdot u.1 Va)| ∂su2Haar :=
              abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e * Concrete4DWeakLattice.su2ChordDist (W₁ e) (W₂ e)) * Real.exp (qdot u.1 Va) ∂su2Haar :=
              integral_mono hi_sub.abs hi_c fun u => by
                dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hd := hF_lip.2 (Function.update W₁ a u) (Function.update W₂ a u) e fun x hx => by
                  by_cases hxa : x = a
                  · subst hxa; simp
                  · simp [Function.update, hxa, hW x hx]
                simpa [Function.update, hea] using hd
          _ = (v e * Concrete4DWeakLattice.su2ChordDist (W₁ e) (W₂ e)) * su2Z Va := by
              unfold su2Z; rw [integral_const_mul]
    have hm_eq : m = boxCond4 (2 * L) (2 * T) β s G U := hcond_factor hF_c
    have hltv_pt : ∀ W : Config4 (2 * L) (2 * T),
        su2Expect Va (fun u => (F (Function.update W a u) - m) ^ 2) =
        su2Var Va (fun u => F (Function.update W a u)) + (G W - m) ^ 2 := fun W => by
      have hfW : Continuous (fun u : SU2 => F (Function.update W a u)) :=
        hF_c.comp (continuous_pi fun x => by
          by_cases hx : x = a
          · subst hx; convert continuous_id using 1; ext u; simp
          · simpa [Function.update, hx] using continuous_const)
      unfold su2Var su2Expect
      have h1 : (fun u : SU2 => (F (Function.update W a u) - m) ^ 2 * Real.exp (qdot u.1 Va)) =
          fun u => (F (Function.update W a u) - G W) ^ 2 * Real.exp (qdot u.1 Va) +
            (2 * (G W - m)) * ((F (Function.update W a u) - G W) * Real.exp (qdot u.1 Va)) +
            ((G W - m) ^ 2) * Real.exp (qdot u.1 Va) := by funext u; ring
      have hi_sq : Integrable (fun u : SU2 => (F (Function.update W a u) - G W) ^ 2 * Real.exp (qdot u.1 Va)) su2Haar :=
        (((hfW.sub continuous_const).pow 2).mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_cr : Integrable (fun u : SU2 =>
          (2 * (G W - m)) * ((F (Function.update W a u) - G W) * Real.exp (qdot u.1 Va))) su2Haar :=
        ((continuous_const.mul ((hfW.sub continuous_const).mul (continuous_qdot_su2 Va).rexp))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_co : Integrable (fun u : SU2 => (G W - m) ^ 2 * Real.exp (qdot u.1 Va)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcross_zero : ∫ u : SU2, (F (Function.update W a u) - G W) * Real.exp (qdot u.1 Va) ∂su2Haar = 0 := by
        have hhi1 : Integrable (fun u : SU2 => F (Function.update W a u) * Real.exp (qdot u.1 Va)) su2Haar :=
          (hfW.mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hhi2 : Integrable (fun u : SU2 => G W * Real.exp (qdot u.1 Va)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 Va).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hsub : (fun u : SU2 => (F (Function.update W a u) - G W) * Real.exp (qdot u.1 Va)) =
            fun u => F (Function.update W a u) * Real.exp (qdot u.1 Va) - G W * Real.exp (qdot u.1 Va) := by
          funext u; ring
        rw [hsub, integral_sub hhi1 hhi2, integral_const_mul]
        have hZne : su2Z Va ≠ 0 := hZVa.ne'
        dsimp only [G]; unfold su2Expect
        change (∫ u : SU2, F (Function.update W a u) * Real.exp (qdot u.1 Va) ∂su2Haar) -
          ((∫ u : SU2, F (Function.update W a u) * Real.exp (qdot u.1 Va) ∂su2Haar) / su2Z Va) * su2Z Va = 0
        rw [div_mul_cancel₀ _ hZne, sub_self]
      have hi_sq_cr : Integrable (fun u : SU2 =>
          (F (Function.update W a u) - G W) ^ 2 * Real.exp (qdot u.1 Va) +
          (2 * (G W - m)) * ((F (Function.update W a u) - G W) * Real.exp (qdot u.1 Va))) su2Haar :=
        hi_sq.add hi_cr
      dsimp only
      rw [h1, integral_add hi_sq_cr hi_co, integral_add hi_sq hi_cr,
          integral_const_mul, hcross_zero, mul_zero, add_zero, integral_const_mul]
      change ((∫ u : SU2, (F (Function.update W a u) - G W) ^ 2 * Real.exp (qdot u.1 Va) ∂su2Haar) +
          (G W - m) ^ 2 * su2Z Va) / su2Z Va =
        (∫ u : SU2, (F (Function.update W a u) - G W) ^ 2 * Real.exp (qdot u.1 Va) ∂su2Haar) / su2Z Va +
          (G W - m) ^ 2
      rw [add_div, mul_div_cancel_right₀ _ hZVa.ne']
    have hvar_bd : ∀ W : Config4 (2 * L) (2 * T),
        su2Var Va (fun u => F (Function.update W a u)) ≤ (1 / 3 : ℝ) * v a ^ 2 := fun W =>
      su2Var_scaled_all_lip Va (hF_lip.1 a) fun u w => by
        have h := hF_lip.2 (Function.update W a u) (Function.update W a w) a fun x hx => by
          simp [Function.update, hx]
        simpa using h
    have hltv_step : boxVar4 (2 * L) (2 * T) β (insert a s) F U ≤
        (1 / 3 : ℝ) * v a ^ 2 + boxVar4 (2 * L) (2 * T) β s G U := by
      unfold boxVar4
      change boxCond4 (2 * L) (2 * T) β (insert a s) (fun W => (F W - m) ^ 2) U ≤ _
      rw [hcond_factor (H := fun W => (F W - m) ^ 2) ((hF_c.sub continuous_const).pow 2)]
      simp_rw [hltv_pt]
      have hZs : 0 < boxZ (wilsonAction4 β) s U := boxZ_pos hS_c s U
      rw [← hm_eq]
      unfold boxCond4 boxCond
      have hpt_le : ∀ V : {e // e ∈ s} → SU2,
          (su2Var Va (fun u => F (Function.update (spliceBox s U V) a u)) + (G (spliceBox s U V) - m) ^ 2) *
            Real.exp (wilsonAction4 β (spliceBox s U V)) ≤
          ((1 / 3 : ℝ) * v a ^ 2) * Real.exp (wilsonAction4 β (spliceBox s U V)) +
          (G (spliceBox s U V) - m) ^ 2 * Real.exp (wilsonAction4 β (spliceBox s U V)) := fun V => by
        have := hvar_bd (spliceBox s U V)
        have hexp := (Real.exp_pos (wilsonAction4 β (spliceBox s U V))).le
        nlinarith
      have hcont_l : Continuous (fun V : {e // e ∈ s} → SU2 =>
          (su2Var Va (fun u => F (Function.update (spliceBox s U V) a u)) + (G (spliceBox s U V) - m) ^ 2) *
            Real.exp (wilsonAction4 β (spliceBox s U V))) := by
        have hsame : (fun V : {e // e ∈ s} → SU2 =>
            su2Var Va (fun u => F (Function.update (spliceBox s U V) a u)) + (G (spliceBox s U V) - m) ^ 2) =
            fun V => su2Expect Va (fun u => (F (Function.update (spliceBox s U V) a u) - m) ^ 2) := by
          funext V; exact (hltv_pt (spliceBox s U V)).symm
        have hsp_c : Continuous (fun V : {e // e ∈ s} → SU2 => spliceBox s U V) :=
          (continuous_spliceBox_prod s).comp (continuous_const.prodMk continuous_id)
        have he_c : Continuous (fun W : Config4 (2 * L) (2 * T) =>
            su2Expect Va (fun u => (F (Function.update W a u) - m) ^ 2)) := by
          have hupd_c : Continuous (fun p : Config4 (2 * L) (2 * T) × SU2 => Function.update p.1 a p.2) := by
            refine continuous_pi fun e => ?_
            by_cases hea : e = a
            · subst hea; simpa [Function.update] using continuous_snd
            · simp only [Function.update, hea, ↓reduceDIte]
              exact (continuous_apply e).comp continuous_fst
          have hcomp : Continuous (fun p : Config4 (2 * L) (2 * T) × SU2 =>
              (F (Function.update p.1 a p.2) - m) ^ 2 * Real.exp (qdot p.2.1 Va)) :=
            (((hF_c.comp hupd_c).sub continuous_const).pow 2).mul ((continuous_qdot_su2 Va).rexp.comp continuous_snd)
          obtain ⟨Me, hMe⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp.continuousOn
          have hnum : Continuous (fun W => ∫ u : SU2,
              (F (Function.update W a u) - m) ^ 2 * Real.exp (qdot u.1 Va) ∂su2Haar) := by
            rw [continuous_iff_continuousAt]; intro W₀
            refine MeasureTheory.continuousAt_of_dominated (μ := su2Haar) (bound := fun _ => Me)
              ?_ ?_ (integrable_const Me) ?_
            · exact Filter.Eventually.of_forall fun W =>
                (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            · exact Filter.Eventually.of_forall fun W => Filter.Eventually.of_forall fun u =>
                hMe (W, u) (Set.mem_univ _)
            · exact Filter.Eventually.of_forall fun u =>
                (hcomp.comp (continuous_id.prodMk continuous_const)).continuousAt
          exact hnum.div_const (su2Z Va)
        have hrew : (fun V : {e // e ∈ s} → SU2 =>
            (su2Var Va (fun u => F (Function.update (spliceBox s U V) a u)) + (G (spliceBox s U V) - m) ^ 2) *
              Real.exp (wilsonAction4 β (spliceBox s U V))) =
            fun V => su2Expect Va (fun u => (F (Function.update (spliceBox s U V) a u) - m) ^ 2) *
              Real.exp (wilsonAction4 β (spliceBox s U V)) := by
          funext V; rw [← hltv_pt]
        rw [hrew]
        exact (he_c.comp hsp_c).mul ((Real.continuous_exp.comp hS_c).comp hsp_c)
      have hsp_c : Continuous (fun V : {e // e ∈ s} → SU2 => spliceBox s U V) :=
        (continuous_spliceBox_prod s).comp (continuous_const.prodMk continuous_id)
      have hi_r1 : Integrable (fun V : {e // e ∈ s} → SU2 =>
          ((1 / 3 : ℝ) * v a ^ 2) * Real.exp (wilsonAction4 β (spliceBox s U V))) (piHaar {e // e ∈ s}) :=
        (continuous_const.mul ((Real.continuous_exp.comp hS_c).comp hsp_c)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_r2 : Integrable (fun V : {e // e ∈ s} → SU2 =>
          (G (spliceBox s U V) - m) ^ 2 * Real.exp (wilsonAction4 β (spliceBox s U V))) (piHaar {e // e ∈ s}) :=
        ((((hG_c.comp hsp_c).sub continuous_const).pow 2).mul
          ((Real.continuous_exp.comp hS_c).comp hsp_c)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_r12 : Integrable (fun V : {e // e ∈ s} → SU2 =>
          ((1 / 3 : ℝ) * v a ^ 2) * Real.exp (wilsonAction4 β (spliceBox s U V)) +
          (G (spliceBox s U V) - m) ^ 2 * Real.exp (wilsonAction4 β (spliceBox s U V))) (piHaar {e // e ∈ s}) :=
        hi_r1.add hi_r2
      have hint_le := integral_mono (hcont_l.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hi_r12 hpt_le
      rw [integral_add hi_r1 hi_r2, integral_const_mul] at hint_le
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hZs).le
      rw [mul_add] at hmul
      have hsimp : (boxZ (wilsonAction4 β) s U)⁻¹ * (((1 / 3 : ℝ) * v a ^ 2) *
          ∫ V, Real.exp (wilsonAction4 β (spliceBox s U V)) ∂piHaar {e // e ∈ s}) =
          (1 / 3 : ℝ) * v a ^ 2 := by
        change (boxZ (wilsonAction4 β) s U)⁻¹ * (((1 / 3 : ℝ) * v a ^ 2) * boxZ (wilsonAction4 β) s U) = _
        field_simp [hZs.ne']
      rw [hsimp] at hmul
      exact hmul
    have hih := ih hs_sub hG_c hG_lip U
    rw [Finset.sum_insert ha, mul_add]
    linarith

/-- **Theorem 8 (Literal 4D Torus `Config4 (2*L) (2*T)` 8-Color Conditional Factorization & All-`β` Block Poincaré Gap `λ₁ ≥ 3`):**
For ALL `L, T ≥ 1`, ALL `β : ℝ` (arbitrarily weak AND strong coupling!), EVERY color `c : Fin 4 × Bool`,
EVERY exterior configuration `U : Config4 (2 * L) (2 * T)`, and EVERY continuous `F` with `IsChordalLinkLip F v`:
1. The 8 color classes partition `Link4 (2 * L) (2 * T)` with `Fintype.card (Fin 4 × Bool) = 8`;
2. `wilsonAction4 β` factorizes EXACTLY across all links in `colorBlock8 L T c` (zero intra-block coupling);
3. The literal 4D finite-volume conditional variance on the entire color block `colorBlock8 L T c`
   obeys the uniform all-`β`, all-volume Poincaré / Efron–Stein spectral gap `λ₁ ≥ 3`:
   ```
     boxVar4 (2 * L) (2 * T) β (colorBlock8 L T c) F U ≤ (1 / 3) * ∑ e ∈ colorBlock8 L T c, v e ^ 2.
   ``` -/
theorem wilson4D_eight_color_block_poincare_all_beta (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 1 ≤ L) (hT : 1 ≤ T) (β : ℝ) (c : Fin 4 × Bool)
    (U : Config4 (2 * L) (2 * T))
    {F : Config4 (2 * L) (2 * T) → ℝ} {v : Link4 (2 * L) (2 * T) → ℝ}
    (hF_cont : Continuous F) (hF_lip : IsChordalLinkLip F v) :
    Fintype.card (Fin 4 × Bool) = 8 ∧
    (∀ V : {e // e ∈ colorBlock8 L T c} → SU2,
      wilsonAction4 β (spliceBox (colorBlock8 L T c) U V) =
        wilsonAction4 β (spliceBox (colorBlock8 L T c) U (fun _ => 1)) +
        ∑ e : {e // e ∈ colorBlock8 L T c},
          (qdot (V e).1 (fun k => β * stapleSum4 U e.1 k) -
           qdot (1 : SU2).1 (fun k => β * stapleSum4 U e.1 k))) ∧
    boxVar4 (2 * L) (2 * T) β (colorBlock8 L T c) F U ≤
      (1 / 3 : ℝ) * ∑ e ∈ colorBlock8 L T c, v e ^ 2 := by
  refine ⟨by decide, fun V =>
    wilsonAction4_colorBlock_factorize hL hT β (colorBlock8 L T c) Finset.Subset.rfl U V,
    boxVar4_colorBlock_subset_le hL hT β (colorBlock8 L T c) Finset.Subset.rfl hF_cont hF_lip U⟩

end EightColorBlockPoincare4D

end YMMassGap.QuantumRigidity.Literal4DDSBoxAxialMaster
