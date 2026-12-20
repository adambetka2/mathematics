module

public import ym_mass_gap.master_assembly.birkhoff
public import ym_mass_gap.torus.box
public import ym_mass_gap.strings.bridge
public import ym_mass_gap.volume_gap.transfer_operator
public import ym_mass_gap.axis.walls

/-!
# Explicit All-$\beta$ Wilson Slab Projective Contraction & Vortex-Ratio Bounds

Applies the measure-theoretic Birkhoff–Hopf engine (`master_assembly/birkhoff.lean`) to both
general compact gauge groups (`Torus.kern`, `Torus.slab`, `Torus.table`) and the genuine 4D
$SU(2)$ Wilson models (`Strings.wilsonVortexRatio`, `VolumeGap.wilsonKernel`):

## Main Theorems

1. **General Compact Gauge Group `G` (`Torus.Action G`)**:
   - `torus_kern_projDiam`: Spatial plaquette energies and link terms cancel identically by row/column
     scale invariance; one-step transfer kernel `Torus.kern A s ν` has projective diameter at most
     `6 * Fintype.card V * ΔE`, where `ΔE` bounds the plaquette oscillation `|A.E a - A.E b| ≤ ΔE`.
   - `torus_slab_projDiam`: `t`-step slab `Torus.slab A ν s t` contracts exponentially to
     `D₁ * (Real.tanh (D₁ / 4)) ^ (t - 1)`.
   - `torus_two_box_defect_le_projDiam`: `2 * table A ν a b c t - table A ν a b c (2 * t) ≤ D`
     whenever `HasProjDiam (Torus.slab A ν (shift₃ (2*a) (2*b) (2*c)) t) D`.
   - `torus_test_of_slab_projDiam` & `torus_test_of_subslab_projDiam`: Any slab projective diameter
     `≤ 1/1000` (or ANY coarse `t₀`-subslab diameter `D₀ < ∞` iterated `k` times until
     `D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1/1000`) unconditionally discharges
     `RigidityStep.Test (Torus.table A ν) t` — completely center-independent (holds for `SO(3), G₂, F₄, E₈`).
   - `torus_strong_coupling_test`: Unconditional `RigidityStep.Test` for every compact group `G`
     at sufficiently small plaquette oscillation `ΔE`.

2. **All-$\beta$ Explicit Strict Bound on `Strings.wilsonVortexRatio m M β < 1`**:
   Directly addresses the open remark in `ym/README.md` (*"No bound on `r` is proved for `β ≠ 0`"*):
   - `wilson4D_single_twist_ge_exp_mul`: For ALL `m, M ≥ 1` and ALL `β : ℝ`,
     `Real.exp (-(8 * m^2 * |β|)) * Z_∅ ≤ Z_{03}`.
   - `wilson4D_vortexRatio_le_tanh_all_beta`: `wilsonVortexRatio m M β ≤ Real.tanh (4 * m^2 * |β|) < 1`
     for ALL `m, M ≥ 1` and ALL `β : ℝ`!
   - `wilson4D_periodic_vs_neutral_explicit_all_beta`: Explicit strict `r(β, m) = tanh(4 m^2 |β|) < 1`
     periodic-vs-projected comparison `(μ_∅(F) - μ_+(F))^2 ≤ tanh(4 m^2 |β|) * Q_∅(F)` for ALL `β : ℝ`.

3. **All-$\beta$ Finite-Box Projective Contraction & Spectral Gap for `VolumeGap.wilsonKernel`**:
   - `wilsonKernel_projDiam`: `HasProjDiam (VolumeGap.wilsonKernel a b c β) (12 * (a * b * c) * |β|)`.
   - `wilsonKernel_birkhoff_eig_bound`: Every excited continuous eigenfunction `u ⊥ w` of
     `VolumeGap.wilsonKernel a b c β` satisfies `|lam| ≤ Real.tanh (3 * (a * b * c) * |β|) * l < l`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped BigOperators
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.MasterAssembly

/-! ### Part A. General Compact Gauge Group `G` (`Torus.kern`, `Torus.slab`, `Torus.table`) -/

section GeneralCompactGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in
/-- **One-Step Wilson Kernel Projective Diameter (Any Compact Group `G`, Any Action `A`)**:
Both the spatial slice energies `energy A s x / 2` and any single-link / Higgs term `A.link`
cancel identically! Only the temporal plaquette oscillation `|A.E a - A.E b| ≤ ΔE` contributes,
giving `HasProjDiam (Torus.kern A s ν) (6 * Fintype.card V * ΔE)`. -/
theorem torus_kern_projDiam (A : Torus.Action G) {V : Type} [Fintype V] (s : Fin 3 → V → V)
    {ΔE : ℝ} (hΔE_nn : 0 ≤ ΔE) (hΔE : ∀ a b : G, |A.E a - A.E b| ≤ ΔE) :
    HasProjDiam (Torus.kern A s ν) (6 * (Fintype.card V : ℝ) * ΔE) := by
  let W : Slice G V → Slice G V → ℝ := fun x y =>
    ∫ g, Real.exp (-(vertical A s x y g)) ∂(links ν V)
  have hfact : Torus.kern A s ν = fun x y =>
      Real.exp (-(energy A s x / 2)) * W x y * Real.exp (-(energy A s y / 2)) := by
    funext x y
    unfold Torus.kern stepEnergy W
    have heq : (fun g : Verticals G V =>
        Real.exp (-(energy A s x / 2 + vertical A s x y g + energy A s y / 2))) =
      fun g => Real.exp (-(energy A s x / 2)) * Real.exp (-(vertical A s x y g)) *
        Real.exp (-(energy A s y / 2)) := by
      funext g
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [heq, integral_mul_const, integral_const_mul]
  rw [hfact, HasProjDiam.scale_invariant (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)]
  have hD_nn : 0 ≤ 6 * (Fintype.card V : ℝ) * ΔE := by positivity
  refine hasProjDiam_integral hD_nn ?_ ?_
  · intro x y
    exact ci ((vertical_cont A s continuous_const continuous_const continuous_id).neg.rexp)
  · intro x x' y y' g g'
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : ∀ (u v₁ v₂ : Slice G V) (h : Verticals G V),
        vertical A s u v₂ h - vertical A s u v₁ h ≤ 3 * (Fintype.card V : ℝ) * ΔE := by
      intro u v₁ v₂ h
      unfold vertical
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p : V,
          (∑ i : Fin 3, A.E (u (p, i) * h (s i p) * (v₂ (p, i))⁻¹ * (h p)⁻¹) + A.link (h p)) -
          (∑ i : Fin 3, A.E (u (p, i) * h (s i p) * (v₁ (p, i))⁻¹ * (h p)⁻¹) + A.link (h p)) ≤
          3 * ΔE := fun p => by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        calc ∑ i : Fin 3,
              (A.E (u (p, i) * h (s i p) * (v₂ (p, i))⁻¹ * (h p)⁻¹) -
               A.E (u (p, i) * h (s i p) * (v₁ (p, i))⁻¹ * (h p)⁻¹))
            ≤ ∑ _i : Fin 3, ΔE := Finset.sum_le_sum fun i _ =>
                (le_abs_self _).trans (hΔE _ _)
          _ = 3 * ΔE := by simp
      calc ∑ p : V, _ ≤ ∑ _p : V, (3 * ΔE) := Finset.sum_le_sum fun p _ => hterm p
        _ = (Fintype.card V : ℝ) * (3 * ΔE) := by simp
        _ = 3 * (Fintype.card V : ℝ) * ΔE := by ring
    linarith [hdiff x y y' g, hdiff x' y' y g']

omit [T2Space G] [ν.IsInvInvariant] in
/-- **Exponential Slab Contraction for Any Compact Group `G`**:
The `t`-step slab `Torus.slab A ν s t` has projective diameter at most
`D₁ * (Real.tanh (D₁ / 4)) ^ (t - 1)` with `D₁ = 6 * |V| * ΔE`. -/
theorem torus_slab_projDiam (A : Torus.Action G) {V : Type} [Fintype V] (s : Fin 3 → V → V)
    {ΔE : ℝ} (hΔE_nn : 0 ≤ ΔE) (hΔE : ∀ a b : G, |A.E a - A.E b| ≤ ΔE) (t : ℕ) :
    let D₁ := 6 * (Fintype.card V : ℝ) * ΔE
    HasProjDiam (Torus.slab A ν s t) (D₁ * (Real.tanh (D₁ / 4)) ^ (t - 1)) := by
  dsimp only
  unfold Torus.slab
  exact birkhoff_chain_contraction (kern_cont A s) (kern_pos A s)
    (torus_kern_projDiam A s hΔE_nn hΔE) t

omit [T2Space G] in
/-- **Universal Two-Box Thermal Defect Bound for Any Compact Group `G`**:
For any spatial box `(2a, 2b, 2c)` and `t ≥ 1`, if the `t`-step Wilson slab has projective
diameter `≤ D`, then `2 * table A ν a b c t - table A ν a b c (2 * t) ≤ D`. -/
theorem torus_two_box_defect_le_projDiam (A : Torus.Action G) (a b c : ℕ) {t : ℕ} (ht : 1 ≤ t)
    {D : ℝ} (hD : HasProjDiam (Torus.slab A ν (shift₃ (2 * a) (2 * b) (2 * c)) t) D) :
    2 * Torus.table A ν a b c t - Torus.table A ν a b c (2 * t) ≤ D := by
  have ht0 : 0 < t := by omega
  have h2t0 : 0 < 2 * t := by omega
  rw [Torus.table_hs A a b c ht0, Torus.table_hs A a b c h2t0]
  have hgl := Torus.slab_gluing A (ν := ν) (shift₃ (2 * a) (2 * b) (2 * c))
  rw [hgl.double ht0]
  exact two_box_defect_le_projDiam (hgl.cont t ht0) (hgl.pos t ht0) (hgl.sym t ht0) hD

omit [T2Space G] in
/-- **Slab Projective Diameter `≤ 1/1000` Discharges `RigidityStep.Test` (Any Compact Group `G`)**:
Completely center-independent — works identically for `SU(N)`, `SO(3)`, `G₂`, `F₄`, `E₈`. -/
theorem torus_test_of_slab_projDiam (A : Torus.Action G) {t : ℕ} (ht : 1 ≤ t)
    {D : ℝ} (hD : HasProjDiam (Torus.slab A ν (shift₃ (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t))) t) D)
    (hD_le : D ≤ 1 / 1000) :
    RigidityStep.Test (Torus.table A ν) t := by
  have hdef := torus_two_box_defect_le_projDiam A (3 * t) (3 * t) (3 * t) ht hD
  exact hdef.trans hD_le

omit [T2Space G] in
/-- **Coarse Sub-Slab Gate (`RigidityStep.Test` from ANY Finite Coarse Diameter `D₀`)**:
If a coarse sub-slab of thickness `t₀ ≥ 1` on the spatial box `(6 * (k * t₀))³` has projective
diameter `≤ D₀`, and `D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000`, then
`RigidityStep.Test (Torus.table A ν) (k * t₀)` holds unconditionally! -/
theorem torus_test_of_subslab_projDiam (A : Torus.Action G) {t₀ k : ℕ}
    (ht₀ : 1 ≤ t₀) (hk : 1 ≤ k) {D₀ : ℝ}
    (hD₀ : HasProjDiam
      (Torus.slab A ν (shift₃ (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀)))) t₀) D₀)
    (hsmall : D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000) :
    RigidityStep.Test (Torus.table A ν) (k * t₀) := by
  have hkt : 1 ≤ k * t₀ := Nat.mul_pos (by omega) (by omega)
  have hslab : HasProjDiam
      (Torus.slab A ν (shift₃ (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀)))) (k * t₀))
      (D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1)) := by
    unfold Torus.slab
    exact birkhoff_subslab_contraction ht₀ hk (kern_cont A _) (kern_pos A _) hD₀
  exact torus_test_of_slab_projDiam A hkt hslab hsmall

omit [T2Space G] in
/-- **Strong-Coupling `RigidityStep.Test` for Every Compact Gauge Group `G`**:
Whenever the plaquette oscillation `ΔE` satisfies `D₁ * (Real.tanh (D₁ / 4)) ^ (t - 1) ≤ 1 / 1000`
with `D₁ = 6 * (2 * (3 * t)) ^ 3 * ΔE` (for example `6 * (2 * (3 * t)) ^ 3 * ΔE ≤ 1 / 1000`),
the two-box test `RigidityStep.Test (Torus.table A ν) t` holds unconditionally! -/
theorem torus_strong_coupling_test (A : Torus.Action G) {t : ℕ} (ht : 1 ≤ t)
    {ΔE : ℝ} (hΔE_nn : 0 ≤ ΔE) (hΔE : ∀ a b : G, |A.E a - A.E b| ≤ ΔE)
    (hsmall :
      let D₁ := 6 * ((2 * (3 * t)) ^ 3 : ℕ) * ΔE
      D₁ * (Real.tanh (D₁ / 4)) ^ (t - 1) ≤ 1 / 1000) :
    RigidityStep.Test (Torus.table A ν) t := by
  have hcard : (Fintype.card (Cube (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t))) : ℝ) =
      ((2 * (3 * t)) ^ 3 : ℕ) := by
    simp only [Cube, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have hslab := torus_slab_projDiam (ν := ν) A (shift₃ (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t)))
    hΔE_nn hΔE t
  rw [hcard] at hslab
  exact torus_test_of_slab_projDiam A ht hslab hsmall

end GeneralCompactGroup

/-- **Explicit Multi-Step Threshold**: For EVERY `D₀ ≥ 0`, there exists `k ≥ 3`
such that `D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000`. -/
theorem exists_subslab_steps (D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∃ k : ℕ, 3 ≤ k ∧ D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000 := by
  have ht_nn : 0 ≤ Real.tanh (D₀ / 4) := tanh_div_four_nonneg hD₀
  have ht_lt : Real.tanh (D₀ / 4) < 1 := tanh_div_four_lt_one D₀
  have hlim : Tendsto (fun n : ℕ => D₀ * (Real.tanh (D₀ / 4)) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one ht_nn ht_lt).const_mul D₀
  have hev := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 2 + 1, by omega, ?_⟩
  have hle : N ≤ max N 2 := le_max_left _ _
  have hval := hN (max N 2) hle
  simpa only [Nat.add_sub_cancel] using le_of_lt hval

/-! ### Part B. Explicit All-$\beta$ Strict Bound on `Strings.wilsonVortexRatio < 1` -/

section AllBetaVortexRatio

/-- **All-$\beta$ Lower Bound on the Single-Twist 4D $SU(2)$ Wilson Partition Function**:
For ALL `m, M ≥ 1` and ALL `β : ℝ` (no small-`β` restriction!),
`Real.exp (-(8 * m^2 * |β|)) * wilsonPartition4 (2 * m) (2 * M) β ≤ wilsonSingleTwistPartition4 (2 * m) (2 * M) β`. -/
theorem wilson4D_single_twist_ge_exp_mul (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    Real.exp (-(8 * (m : ℝ) ^ 2 * |β|)) * wilsonPartition4 (2 * m) (2 * M) β ≤
      Strings.wilsonSingleTwistPartition4 (2 * m) (2 * M) β := by
  unfold wilsonPartition4 wilsonWeight4
    Strings.wilsonSingleTwistPartition4 Strings.wilsonTwistedPartition4
  rw [← integral_const_mul]
  have hact_eq : ∀ U : Config4 (2 * m) (2 * M),
      Strings.wilsonTwistedAction4 Strings.twist03 β U =
        wilsonAction4 β U -
          2 * β * ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
            SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3) := fun U => by
    rw [← Strings.wilsonPlaneTwistedAction4_single00, Strings.wilsonPlaneTwistedAction4_eq_sub]
    congr 2
    simpa only [decide_eq_true_eq] using
      Strings.sum_site4_filter_x0_x3 (0 : Fin (2 * m)) (0 : Fin (2 * M))
        (fun x => SU2.normTrace (plaquetteHol4 U x 0 3))
  have hpt : ∀ U : Config4 (2 * m) (2 * M),
      Real.exp (-(8 * (m : ℝ) ^ 2 * |β|)) * Real.exp (wilsonAction4 β U) ≤
        Real.exp (Strings.wilsonTwistedAction4 Strings.twist03 β U) := fun U => by
    rw [← Real.exp_add, hact_eq U]
    refine Real.exp_le_exp.mpr ?_
    have hsum_abs : |∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
        SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)| ≤ 4 * (m : ℝ) ^ 2 := by
      calc |∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
            SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)|
          ≤ ∑ x1 : Fin (2 * m), |∑ x2 : Fin (2 * m),
              SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
              |SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x1 : Fin (2 * m), ∑ _x2 : Fin (2 * m), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => SU2.abs_normTrace_le_one _
        _ = 4 * (m : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; ring
    have hprod_abs : |2 * β * ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
        SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)| ≤ 8 * (m : ℝ) ^ 2 * |β| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |β| * |∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
            SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)|
          ≤ 2 * |β| * (4 * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = 8 * (m : ℝ) ^ 2 * |β| := by ring
    linarith [(abs_le.mp hprod_abs).2]
  have hint1 : Integrable (fun U => Real.exp (wilsonAction4 β U))
      (configHaar4 (2 * m) (2 * M)) :=
    (Real.continuous_exp.comp (continuous_wilsonAction4 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htw_cont : Continuous (fun U : Config4 (2 * m) (2 * M) =>
      Strings.wilsonTwistedAction4 Strings.twist03 β U) := by
    have heq : (fun U : Config4 (2 * m) (2 * M) =>
        Strings.wilsonTwistedAction4 Strings.twist03 β U) =
      fun U => wilsonAction4 β U -
        2 * β * ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
          SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3) := funext hact_eq
    rw [heq]
    exact (continuous_wilsonAction4 β).sub
      (continuous_const.mul (continuous_finsetSum _ fun x1 _ => continuous_finsetSum _ fun x2 _ =>
        SU2.continuous_normTrace.comp (continuous_plaquetteHol4 (0, x1, x2, 0) 0 3)))
  have hint2 : Integrable (fun U => Real.exp (Strings.wilsonTwistedAction4 Strings.twist03 β U))
      (configHaar4 (2 * m) (2 * M)) :=
    (Real.continuous_exp.comp htw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_mono (hint1.const_mul _) hint2 hpt

/-- **Explicit All-$\beta$ Strict Upper Bound on `Strings.wilsonVortexRatio m M β`**:
For ALL `m, M ≥ 1` and ALL `β : ℝ`:
`Strings.wilsonVortexRatio m M β ≤ Real.tanh (4 * m^2 * |β|)` AND `Strings.wilsonVortexRatio m M β < 1`!
Directly resolves the open remark in `ym/README.md` (*"No bound on `r` is proved for `β ≠ 0`"*). -/
theorem wilson4D_vortexRatio_le_tanh_all_beta (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    Strings.wilsonVortexRatio m M β ≤ Real.tanh (4 * (m : ℝ) ^ 2 * |β|) ∧
    Strings.wilsonVortexRatio m M β < 1 := by
  have hZpos : 0 < wilsonPartition4 (2 * m) (2 * M) β :=
    wilsonPartition4_pos (2 * m) (2 * M) β
  have hZp_pos : 0 < Strings.wilsonFluxPlus m M β :=
    Strings.wilsonFluxPlus_pos m M hm hM β
  have hge := wilson4D_single_twist_ge_exp_mul m M β
  set Z := wilsonPartition4 (2 * m) (2 * M) β
  set Ztw := Strings.wilsonSingleTwistPartition4 (2 * m) (2 * M) β
  set x := 4 * (m : ℝ) ^ 2 * |β|
  have htanh : Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
    have h := Gromov.Quantum.LocalSweep.tanh_half_eq (2 * x)
    simpa only [show 2 * x / 2 = x by ring] using h
  have hexp_inv : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hge' : Real.exp (-(2 * x)) * Z ≤ Ztw := by
    simpa only [x, show 2 * (4 * (m : ℝ) ^ 2 * |β|) = 8 * (m : ℝ) ^ 2 * |β| by ring] using hge
  have hmul : Z ≤ Real.exp (2 * x) * Ztw := by
    have h1 := mul_le_mul_of_nonneg_left hge' (Real.exp_pos (2 * x)).le
    have h2 : Real.exp (2 * x) * (Real.exp (-(2 * x)) * Z) = Z := by
      rw [← mul_assoc, mul_comm (Real.exp (2 * x)), hexp_inv, one_mul]
    linarith
  have hbound : Strings.wilsonVortexRatio m M β ≤ Real.tanh x := by
    unfold Strings.wilsonVortexRatio Strings.wilsonFluxMinus Strings.wilsonFluxPlus
    have hZp' : 0 < (Z + Ztw) / 2 := hZp_pos
    rw [htanh, div_le_div_iff₀ hZp' (by positivity)]
    nlinarith
  refine ⟨hbound, hbound.trans_lt ?_⟩
  rw [htanh, div_lt_one (by positivity)]
  linarith

/-- **Explicit All-$\beta$ Periodic-vs-Projected Neutral Comparison**:
Plugs `wilson4D_vortexRatio_le_tanh_all_beta` directly into
`Strings.wilson4D_periodic_vs_neutral_sq_le_sharp` (`strings/bridge.lean#L614`), yielding an
explicit `r(β, m) = Real.tanh (4 * m^2 * |β|) < 1` for EVERY `β : ℝ`, `m, M ≥ 1`, and every
bounded measurable half-space observable `F`. -/
theorem wilson4D_periodic_vs_neutral_explicit_all_beta (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬Strings.isSiteNegLink0 e → U e = V e) → F U = F V) :
    (wilsonExpect4 (2 * m) (2 * M) β F -
        Strings.wilsonNeutralProjExpect4 m M hm β F) ^ 2 ≤
      Real.tanh (4 * (m : ℝ) ^ 2 * |β|) * Strings.wilsonNeutralReturn4 m M hm β F :=
  (Strings.wilson4D_periodic_vs_neutral_sq_le_sharp m M hm hM β hF_meas hF_bd hF_dep).trans
    (mul_le_mul_of_nonneg_right (wilson4D_vortexRatio_le_tanh_all_beta m M hm hM β).1
      (Strings.wilson4D_neutral_return_nonneg m M hm hM β hF_meas hF_bd hF_dep))

/-- **Simultaneous All-$\beta$ Control of Rectangular Wilson Loops and Neutral Shifts**:
Upgrades `Strings.wilson4D_joint_wilson_and_neutral_control` with the explicit strict contraction
factor `r(β, m) = Real.tanh (4 * m^2 * |β|) < 1` valid for ALL `β : ℝ` and ALL `m, M ≥ 1`. -/
theorem wilson4D_joint_explicit_all_beta (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ 2 * M)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬Strings.isSiteNegLink0 e → U e = V e) → F U = F V) :
    |wilsonExpect4 (2 * m) (2 * M) β (Strings.rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ ((T' : ℝ) / (2 * M : ℝ)) *
        (Real.tanh (4 * (m : ℝ) ^ 2 * |β|)) ^ (((R * T' : ℕ) : ℝ) / ((4 * m * M : ℕ) : ℝ)) ∧
    |wilsonExpect4 (2 * m) (2 * M) β F - Strings.wilsonNeutralProjExpect4 m M hm β F| ≤
      Real.sqrt (Real.tanh (4 * (m : ℝ) ^ 2 * |β|)) *
        Real.sqrt (Strings.wilsonNeutralReturn4 m M hm β F) := by
  obtain ⟨hloop, hneut⟩ := Strings.wilson4D_joint_wilson_and_neutral_control m M hm hM β R T' hR hT'
    hF_meas hF_bd hF_dep
  have hvr_nn := Strings.wilsonVortexRatio_nonneg m M hm hM β
  have hvr_le := (wilson4D_vortexRatio_le_tanh_all_beta m M hm hM β).1
  refine ⟨hloop.trans ?_, hneut.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hvr_nn hvr_le (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hvr_le) (Real.sqrt_nonneg _)

end AllBetaVortexRatio

/-! ### Part C. All-$\beta$ Finite-Box Projective Contraction & Spectral Gap for `VolumeGap.wilsonKernel` -/

section WilsonKernelBirkhoff

/-- **One-Step Projective Diameter of `VolumeGap.wilsonKernel` (All `a, b, c ≥ 1`, All `β : ℝ`)**:
The spatial plaquette action `(β / 2) * (spAction x + spAction y)` cancels identically!
Only the `3 a b c` temporal plaquettes contribute, giving
`HasProjDiam (VolumeGap.wilsonKernel a b c β) (12 * (a * b * c : ℕ) * |β|)`. -/
theorem wilsonKernel_projDiam (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    HasProjDiam (VolumeGap.wilsonKernel a b c β) (12 * ((a * b * c : ℕ) : ℝ) * |β|) := by
  let W : VolumeGap.SpaceRect a b c → VolumeGap.SpaceRect a b c → ℝ := fun x y =>
    ∫ g, Real.exp (β * VolumeGap.tempAction x y g) ∂VolumeGap.gaugeHaar a b c
  have hfact : VolumeGap.wilsonKernel a b c β = fun x y =>
      Real.exp (β * ((1 / 2 : ℝ) * VolumeGap.spAction x)) * W x y *
        Real.exp (β * ((1 / 2 : ℝ) * VolumeGap.spAction y)) := by
    funext x y
    unfold VolumeGap.wilsonKernel VolumeGap.stepAction W
    have heq : (fun g : VolumeGap.GaugeRect a b c =>
        Real.exp (β * ((1 / 2 : ℝ) * VolumeGap.spAction x +
          (1 / 2 : ℝ) * VolumeGap.spAction y + VolumeGap.tempAction x y g))) =
      fun g => Real.exp (β * ((1 / 2 : ℝ) * VolumeGap.spAction x)) *
        Real.exp (β * VolumeGap.tempAction x y g) *
        Real.exp (β * ((1 / 2 : ℝ) * VolumeGap.spAction y)) := by
      funext g
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [heq, integral_mul_const, integral_const_mul]
  rw [hfact, HasProjDiam.scale_invariant (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)]
  have hD_nn : 0 ≤ 12 * ((a * b * c : ℕ) : ℝ) * |β| := by positivity
  refine hasProjDiam_integral hD_nn ?_ ?_
  · intro x y
    have hmap : Continuous (fun g : VolumeGap.GaugeRect a b c => (x, y, g)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact ci ((continuous_const.mul (VolumeGap.continuous_tempAction.comp hmap)).rexp)
  · intro x x' y y' g g'
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : ∀ (u v₁ v₂ : VolumeGap.SpaceRect a b c) (h : VolumeGap.GaugeRect a b c),
        β * (VolumeGap.tempAction u v₁ h - VolumeGap.tempAction u v₂ h) ≤
          6 * ((a * b * c : ℕ) : ℝ) * |β| := by
      intro u v₁ v₂ h
      have habs : |VolumeGap.tempAction u v₁ h - VolumeGap.tempAction u v₂ h| ≤
          6 * ((a * b * c : ℕ) : ℝ) := by
        unfold VolumeGap.tempAction
        rw [← Finset.sum_sub_distrib]
        calc |∑ v : VolumeGap.VertexRect a b c,
              ((∑ μ : Fin 3, SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                  (v₁ (v, μ))⁻¹ * (h v)⁻¹)) -
               (∑ μ : Fin 3, SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                  (v₂ (v, μ))⁻¹ * (h v)⁻¹)))|
            ≤ ∑ v : VolumeGap.VertexRect a b c,
              |(∑ μ : Fin 3, SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                  (v₁ (v, μ))⁻¹ * (h v)⁻¹)) -
               (∑ μ : Fin 3, SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                  (v₂ (v, μ))⁻¹ * (h v)⁻¹))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _v : VolumeGap.VertexRect a b c, (6 : ℝ) := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [← Finset.sum_sub_distrib]
              calc |∑ μ : Fin 3,
                    (SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                        (v₁ (v, μ))⁻¹ * (h v)⁻¹) -
                     SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                        (v₂ (v, μ))⁻¹ * (h v)⁻¹))|
                  ≤ ∑ μ : Fin 3,
                    |SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                        (v₁ (v, μ))⁻¹ * (h v)⁻¹) -
                     SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                        (v₂ (v, μ))⁻¹ * (h v)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _μ : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun μ _ => by
                    have h1 := SU2.abs_normTrace_le_one
                      (u (v, μ) * h (VolumeGap.stepVertexRect v μ) * (v₁ (v, μ))⁻¹ * (h v)⁻¹)
                    have h2 := SU2.abs_normTrace_le_one
                      (u (v, μ) * h (VolumeGap.stepVertexRect v μ) * (v₂ (v, μ))⁻¹ * (h v)⁻¹)
                    linarith [abs_sub (SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                        (v₁ (v, μ))⁻¹ * (h v)⁻¹))
                      (SU2.normTrace (u (v, μ) * h (VolumeGap.stepVertexRect v μ) *
                        (v₂ (v, μ))⁻¹ * (h v)⁻¹))]
                _ = 6 := by simp; norm_num
          _ = 6 * ((a * b * c : ℕ) : ℝ) := by
              simp only [VolumeGap.VertexRect, Finset.sum_const, Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      calc β * (VolumeGap.tempAction u v₁ h - VolumeGap.tempAction u v₂ h)
          ≤ |β * (VolumeGap.tempAction u v₁ h - VolumeGap.tempAction u v₂ h)| := le_abs_self _
        _ = |β| * |VolumeGap.tempAction u v₁ h - VolumeGap.tempAction u v₂ h| := abs_mul _ _
        _ ≤ |β| * (6 * ((a * b * c : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = 6 * ((a * b * c : ℕ) : ℝ) * |β| := by ring
    linarith [hdiff x y y' g, hdiff x' y' y g']

/-- **All-$\beta$ Explicit Finite-Box Spectral Contraction for `VolumeGap.wilsonKernel`**:
For ALL `a, b, c ≥ 1` and ALL `β : ℝ`, every continuous excited eigenfunction `u` orthogonal to
the positive ground state `w` of `VolumeGap.wilsonKernel a b c β` satisfies
`|lam| ≤ Real.tanh (3 * (a * b * c) * |β|) * l` (strictly `< l`!). -/
theorem wilsonKernel_birkhoff_eig_bound (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    {w u : VolumeGap.SpaceRect a b c → ℝ} {l lam : ℝ}
    (hL : RigidityStep.Level (VolumeGap.spaceHaar a b c) (VolumeGap.wilsonKernel a b c β) w l)
    (hu_cont : Continuous u)
    (hu_orth : dot (VolumeGap.spaceHaar a b c) w u = 0)
    (hu_eig : RigidityStep.act (VolumeGap.spaceHaar a b c) (VolumeGap.wilsonKernel a b c β) u = lam • u)
    (hu_ne : ∃ x₀, u x₀ ≠ 0) :
    |lam| ≤ Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * |β|) * l ∧ |lam| < l := by
  have hD := wilsonKernel_projDiam a b c β
  have hb := birkhoff_eigenvalue_contraction hL hD hu_cont hu_orth hu_eig hu_ne
  have hdiv : 12 * ((a * b * c : ℕ) : ℝ) * |β| / 4 = 3 * ((a * b * c : ℕ) : ℝ) * |β| := by ring
  rw [hdiv] at hb
  refine ⟨hb, hb.trans_lt ?_⟩
  have hlt : Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * |β|) < 1 := by
    have h := tanh_div_four_lt_one (12 * ((a * b * c : ℕ) : ℝ) * |β|)
    rwa [hdiv] at h
  nlinarith [hL.lp]

/-- **Iterated `t`-Step Chain Contraction for `VolumeGap.wilsonKernel`**:
For ALL `a, b, c ≥ 1`, `t ≥ 1`, and ALL `β : ℝ`, the `t`-step iterated Wilson kernel contracts
in Hilbert projective diameter as `(Real.tanh (3 * a * b * c * |β|)) ^ (t - 1)`. -/
theorem wilsonKernel_chain_projDiam (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (t : ℕ) :
    HasProjDiam (Torus.chain (VolumeGap.spaceHaar a b c) (VolumeGap.wilsonKernel a b c β) t)
      (12 * ((a * b * c : ℕ) : ℝ) * |β| *
        (Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * |β|)) ^ (t - 1)) := by
  have hD := birkhoff_chain_contraction (μ := VolumeGap.spaceHaar a b c)
    (VolumeGap.continuous_wilsonKernel a b c β) (VolumeGap.wilsonKernel_pos a b c β)
    (wilsonKernel_projDiam a b c β) t
  have hdiv : 12 * ((a * b * c : ℕ) : ℝ) * |β| / 4 = 3 * ((a * b * c : ℕ) : ℝ) * |β| := by ring
  rwa [hdiv] at hD

end WilsonKernelBirkhoff

end YMMassGap.MasterAssembly
