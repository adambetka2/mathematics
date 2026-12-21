module

public import ym_literal_4d.su2_w1_lip
public import ym_literal_4d.temporal_gauge_and_blocks

/-!
# Literal 4D `SU(2)` Single-Link Chordal Dobrushin Mass Gap: `0 < β < 2 / 9` (Isotropic) & `0 ≤ β < 2 / 7` (Temporal-Gauge)

Module 4 of the 100% pure-Lean 4, zero-external-software, zero-abstract-hypothesis literal 4D
`SU(2)` Yang–Mills mass-gap library (`Res_ym_literal_4d_su2_mass_gap`).

Combines:
- Module 1's unconditional sharp `1 / 4` chordal `W₁` bound (`su2_boltzmann_chordal_lipschitz_quarter_of_lip`)
  and measurable bounded TV bound (`su2_boltzmann_tv_measurable_le`) on literal `YMMassGap.su2Haar`,
- Module 2's exact temporal-gauge Haar reduction (`wilsonExpect4_eq_temporalGaugeExpect`), bulk
  neighbor multiplicity bound (`tempBulk_incident_plaq_link_sum_le_14`), chordal Dobrushin engine
  (`singleLink_dobrushin_chordal_boundary_comparison`, `singleLink_dobrushin_chordal_cov_exp_decay`),
  and 1-sweep measurable-to-chordal-Lipschitz regularization (`single_sweep_regularize_chordalLip`),

to prove ZERO-HYPOTHESIS literal 4D `SU(2)` theorems:

1. **Part 1 — Exact Single-Link Staple Linearity & Sharp `β / 4` Chordal Lipschitz Transfer (`2 ≤ L, 2 ≤ T`)**:
   - `wilsonWeightedStaple4`, `wilsonWeightedAction4_update_linear`,
   - `singleLinkCond_wilsonWeightedAction4_eq_su2Expect`,
   - `wilson4DChordalMatrix` (row sum `≤ (9 / 2) * β`), `singleLinkCond_wilsonWeightedAction4_chordalLip`,
     `hasSingleLinkChordalTVBound_wilsonWeightedAction4`,
   - `wilsonTempChordalMatrix` (bulk row sum `≤ (7 / 2) * β`), `singleLinkCond_wilsonTempAction4_chordalLip`.

2. **Part 2 — 16.0× Isotropic Upgrade (`0 < β < 2 / 9`, ZERO Gauge Fixing!)**:
   - `wilson4D_chordal_decay_2_9` & `wilson4D_measurable_decay_2_9` (arbitrary bounded measurable observables),
   - `wilsonWeighted_cube_comparison_2_9`, `wilsonPeriodic_cube_comparison_2_9`, `wilsonOpen_cube_comparison_2_9`,
   - `wilson4DInfExpect_2_9`, `wilson4D_infinite_volume_exists_2_9`, `wilson4DInfiniteOS_2_9`,
     and **`wilson4D_mass_gap_2_9`** (genuine infinite-volume `DiscreteOSSystem` with spectral gap `≥ -log(9 β / 2)`),
   - `wilson_volume_gap_2_9` & `wilson_fluxSector_gap_2_9` (`TransferGap` and `SelectedSectorGap` on `wilsonPhysTransfer`).

3. **Part 3 — 20.57× Exact Temporal-Gauge Upgrade (`0 ≤ β < 2 / 7`, ZERO Gauge-Fixing Caveat in Final Theorem!)**:
   - `originPlaqAvg_pullback_chordalLip`, `wilsonTempCubeAction`, `wilsonTempCubeExpect`,
   - `wilsonPeriodic_tempCube_comparison_2_7`, `meanRect_diff_2_7`, `rectDefect_le_2_7`,
     `wilson_strong_coupling_defect_2_7`, `wilson_P_le_2_7`, `wilson_strong_coupling_pressure_2_7`,
   - **`wilson_volume_gap_2_7`** & **`wilson_fluxSector_gap_2_7`** directly on literal
     `wilsonPhysTransfer n n n β`, `wilsonPhysVac n n n β`, `wilsonTopEig n n n β`, and `fluxSector n n n e`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open YMMassGap
open YMMassGap.VolumeGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush (su2ChordDist su2_chordal_metric_biinvariant)

namespace Results.YMLiteral4DSU2

/-! ## Part 1: Literal Single-Link Staple Linearity & Sharp `β / 4` Chordal Lipschitz Transfer -/

section SingleLinkStaple

/-- Euclidean norm triangle inequality on `Fin 4 → ℝ`:
`√(qnormSq (u + v)) ≤ √(qnormSq u) + √(qnormSq v)`. -/
private lemma sqrt_qnormSq_add_le (u v : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (fun k => u k + v k)) ≤
      Real.sqrt (qnormSq u) + Real.sqrt (qnormSq v) := by
  have hu : 0 ≤ qnormSq u := qnormSq_nonneg u
  have hv : 0 ≤ qnormSq v := qnormSq_nonneg v
  have hcs : qdot u v ≤ Real.sqrt (qnormSq u) * Real.sqrt (qnormSq v) := by
    have hsq := qdot_sq_le u v
    have hnn : 0 ≤ Real.sqrt (qnormSq u) * Real.sqrt (qnormSq v) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hmul : (Real.sqrt (qnormSq u) * Real.sqrt (qnormSq v)) ^ 2 = qnormSq u * qnormSq v := by
      rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith
  have hexp : qnormSq (fun k => u k + v k) = qnormSq u + qnormSq v + 2 * qdot u v := by
    unfold qnormSq qdot; ring
  have hle : qnormSq (fun k => u k + v k) ≤ (Real.sqrt (qnormSq u) + Real.sqrt (qnormSq v)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]; linarith
  calc
    Real.sqrt (qnormSq (fun k => u k + v k))
        ≤ Real.sqrt ((Real.sqrt (qnormSq u) + Real.sqrt (qnormSq v)) ^ 2) :=
          Real.sqrt_le_sqrt hle
    _ = Real.sqrt (qnormSq u) + Real.sqrt (qnormSq v) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Finite-sum Euclidean norm triangle inequality on `Fin 4 → ℝ`. -/
private lemma sqrt_qnormSq_finset_sum_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Fin 4 → ℝ) :
    Real.sqrt (qnormSq (fun k => ∑ i ∈ s, f i k)) ≤ ∑ i ∈ s, Real.sqrt (qnormSq (f i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : qnormSq (fun _ : Fin 4 => (0 : ℝ)) = 0 := by unfold qnormSq qdot; norm_num
    simp [h0]
  | @insert a s ha ih =>
    have hrew : (fun k : Fin 4 => ∑ i ∈ insert a s, f i k) =
        fun k => f a k + ∑ i ∈ s, f i k := by
      funext k; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (sqrt_qnormSq_add_le (f a) (fun k => ∑ i ∈ s, f i k)).trans (add_le_add le_rfl ih)

/-- Scaling law for `√(qnormSq ·)` on `Fin 4 → ℝ`. -/
private lemma sqrt_qnormSq_smul (c : ℝ) (v : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (fun k => c * v k)) = |c| * Real.sqrt (qnormSq v) := by
  have hsq : qnormSq (fun k => c * v k) = c ^ 2 * qnormSq v := by
    unfold qnormSq qdot; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Three-factor chordal product Lipschitz bound on `SU2`. -/
private lemma su2ChordDist_mul3_le (a₁ a₂ b₁ b₂ c₁ c₂ : SU2) :
    su2ChordDist (a₁ * b₁ * c₁) (a₂ * b₂ * c₂) ≤
      su2ChordDist a₁ a₂ + su2ChordDist b₁ b₂ + su2ChordDist c₁ c₂ := by
  have h1 := su2ChordDist_mul_le (a₁ * b₁) (a₂ * b₂) c₁ c₂
  have h2 := su2ChordDist_mul_le a₁ a₂ b₁ b₂
  linarith

/-- Reversing orientation of a plaquette preserves `SU2.normTrace`. -/
private lemma normTrace_plaquetteHol4_swap {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    SU2.normTrace (plaquetteHol4 U x μ ν) = SU2.normTrace (plaquetteHol4 U x ν μ) := by
  rw [← SU2.normTrace_inv]
  congr 1
  unfold plaquetteHol4
  group

/-- The 3-link `SU2` staple opposite to link `e` inside plaquette `(x, μ, ν)`. -/
def plaqStaple4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (e : Link4 L T)
    (x : Site4 L T) (μ ν : Fin 4) : SU2 :=
  if e = (x, μ) then fwdStaple4 U x μ ν
  else if e = (stepSite4 x ν, μ) then bwdStaple4 U (stepSite4 x ν) μ ν
  else if e = (x, ν) then fwdStaple4 U x ν μ
  else bwdStaple4 U (stepSite4 x μ) ν μ

/-- Weighted 6-staple external field `V_{w,e}(U) ∈ ℝ⁴` coupled to link `e` in `wilsonWeightedAction4 w`. -/
def wilsonWeightedStaple4 {L T : ℕ} [NeZero L] [NeZero T]
    (w : Site4 L T → Fin 4 × Fin 4 → ℝ) (U : Config4 L T) (e : Link4 L T) : Fin 4 → ℝ :=
  fun k => ∑ qp ∈ incidentPlaqs4 e, w qp.1 qp.2 * (plaqStaple4 U e qp.1 qp.2.1 qp.2.2).1 k

/-- Exact linearity of an incident plaquette's half-trace in `u = U(e)` when `2 ≤ L, 2 ≤ T`. -/
lemma normTrace_plaquetteHol4_update_eq_qdot {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (U : Config4 L T) (e : Link4 L T) (u : SU2)
    {x : Site4 L T} {μ ν : Fin 4} (hμν : μ ≠ ν) (he : e ∈ plaqLinks4 x μ ν) :
    SU2.normTrace (plaquetteHol4 (Function.update U e u) x μ ν) =
      qdot u.1 (plaqStaple4 U e x μ ν).1 := by
  have hstep_μ : stepSite4 x μ ≠ x := stepSite4_ne_self hL hT x μ
  have hstep_ν : stepSite4 x ν ≠ x := stepSite4_ne_self hL hT x ν
  simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · -- Case 1: `e = (x, μ)`
    unfold plaqStaple4
    simp only [↓reduceIte]
    rw [qdot_su2_eq_normTrace_mul_inv]
    unfold plaquetteHol4 fwdStaple4
    have h2 : (stepSite4 x μ, ν) ≠ (x, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have h3 : (stepSite4 x ν, μ) ≠ (x, μ) := fun h => hstep_ν (congrArg Prod.fst h)
    have h4 : (x, ν) ≠ (x, μ) := fun h => hμν (congrArg Prod.snd h).symm
    simp only [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4]
    congr 1; group
  · -- Case 2: `e = (stepSite4 x μ, ν)`
    have hne1 : (stepSite4 x μ, ν) ≠ (x, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hne2 : (stepSite4 x μ, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hne3 : (stepSite4 x μ, ν) ≠ (x, ν) := fun h => hstep_μ (congrArg Prod.fst h)
    unfold plaqStaple4
    simp only [hne1, hne2, hne3, ↓reduceIte]
    rw [normTrace_plaquetteHol4_swap, qdot_su2_eq_normTrace_mul_inv]
    unfold plaquetteHol4 bwdStaple4
    rw [backSite4_stepSite4 x μ]
    have h1 : (x, ν) ≠ (stepSite4 x μ, ν) := fun h => hstep_μ (congrArg Prod.fst h).symm
    have h2 : (stepSite4 x ν, μ) ≠ (stepSite4 x μ, ν) := fun h => hμν (congrArg Prod.snd h)
    have h4 : (x, μ) ≠ (stepSite4 x μ, ν) := fun h => hμν (congrArg Prod.snd h)
    simp only [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h4]
    rw [← SU2.normTrace_inv]
    have hg : (U (x, ν) * U (stepSite4 x ν, μ) * u⁻¹ * (U (x, μ))⁻¹)⁻¹ =
        U (x, μ) * (u * (U (stepSite4 x ν, μ))⁻¹ * (U (x, ν))⁻¹) := by group
    rw [hg, SU2.normTrace_mul_comm]
    congr 1; group
  · -- Case 3: `e = (stepSite4 x ν, μ)`
    have hne1 : (stepSite4 x ν, μ) ≠ (x, μ) := fun h => hstep_ν (congrArg Prod.fst h)
    unfold plaqStaple4
    simp only [hne1, ↓reduceIte]
    rw [qdot_su2_eq_normTrace_mul_inv]
    unfold plaquetteHol4 bwdStaple4
    rw [backSite4_stepSite4 x ν]
    have h1 : (x, μ) ≠ (stepSite4 x ν, μ) := fun h => hstep_ν (congrArg Prod.fst h).symm
    have h2 : (stepSite4 x μ, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have h4 : (x, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    simp only [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h4]
    rw [← SU2.normTrace_inv]
    have hg : (U (x, μ) * U (stepSite4 x μ, ν) * u⁻¹ * (U (x, ν))⁻¹)⁻¹ =
        U (x, ν) * (u * (U (stepSite4 x μ, ν))⁻¹ * (U (x, μ))⁻¹) := by group
    rw [hg, SU2.normTrace_mul_comm]
    congr 1; group
  · -- Case 4: `e = (x, ν)`
    have hne1 : (x, ν) ≠ (x, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hne2 : (x, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    unfold plaqStaple4
    simp only [hne1, hne2, ↓reduceIte]
    rw [normTrace_plaquetteHol4_swap, qdot_su2_eq_normTrace_mul_inv]
    unfold plaquetteHol4 fwdStaple4
    have h2 : (stepSite4 x ν, μ) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
    have h3 : (stepSite4 x μ, ν) ≠ (x, ν) := fun h => hstep_μ (congrArg Prod.fst h)
    have h4 : (x, μ) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
    simp only [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4]
    congr 1; group

/-- **Exact Single-Link Affine Decomposition of `wilsonWeightedAction4 w`** (`2 ≤ L, 2 ≤ T`):
splitting into the `u`-independent exterior sum plus `qdot u.1 (wilsonWeightedStaple4 w U e)`. -/
lemma wilsonWeightedAction4_update_eq_const_add_qdot {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (w : Site4 L T → Fin 4 × Fin 4 → ℝ)
    (U : Config4 L T) (e : Link4 L T) (u : SU2) :
    wilsonWeightedAction4 w (Function.update U e u) =
      (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        if (x, p) ∈ incidentPlaqs4 e then 0
        else w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)) +
      qdot u.1 (wilsonWeightedStaple4 w U e) := by
  have hsplit : wilsonWeightedAction4 w (Function.update U e u) =
      (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        if (x, p) ∈ incidentPlaqs4 e then 0
        else w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)) +
      (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        if (x, p) ∈ incidentPlaqs4 e then
          w x p * SU2.normTrace (plaquetteHol4 (Function.update U e u) x p.1 p.2)
        else 0) := by
    unfold wilsonWeightedAction4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hinc : (x, p) ∈ incidentPlaqs4 e
    · simp only [hinc, ↓reduceIte, zero_add]
    · simp only [hinc, ↓reduceIte, add_zero]
      have he_not : e ∉ plaqLinks4 x p.1 p.2 := fun hmem =>
        hinc (mem_incidentPlaqs4_of_mem_plaqLinks4 hp hmem)
      have hhol : plaquetteHol4 (Function.update U e u) x p.1 p.2 = plaquetteHol4 U x p.1 p.2 :=
        plaquetteHol4_congr_plaqLinks4 fun l hl => by
          have hne : l ≠ e := fun h => he_not (h ▸ hl)
          simp [Function.update, hne]
      rw [hhol]
  rw [hsplit]
  congr 1
  rw [← Finset.sum_product']
  have hsub : incidentPlaqs4 e ⊆ Finset.univ ×ˢ plaqPairs4 := fun qp hqp =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).2⟩
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  unfold wilsonWeightedStaple4
  rw [qdot_sum_right]
  refine Finset.sum_congr rfl fun qp hqp => ?_
  obtain ⟨he_mem, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
  have hμν : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp).2
  rw [normTrace_plaquetteHol4_update_eq_qdot hL hT U e u hμν he_mem]
  unfold qdot; ring

/-- Exact single-link linearity of `wilsonWeightedAction4 w` for `2 ≤ L, 2 ≤ T`. -/
theorem wilsonWeightedAction4_update_linear {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (w : Site4 L T → Fin 4 × Fin 4 → ℝ)
    (U : Config4 L T) (e : Link4 L T) (u : SU2) :
    wilsonWeightedAction4 w (Function.update U e u) -
        wilsonWeightedAction4 w (Function.update U e 1) =
      qdot u.1 (wilsonWeightedStaple4 w U e) -
        qdot (1 : SU2).1 (wilsonWeightedStaple4 w U e) := by
  rw [wilsonWeightedAction4_update_eq_const_add_qdot hL hT w U e u,
    wilsonWeightedAction4_update_eq_const_add_qdot hL hT w U e 1]
  ring

/-- **Exact Single-Link Conditional Boltzmann Identification**:
for `2 ≤ L, 2 ≤ T`, the lattice single-link conditional expectation under `wilsonWeightedAction4 w`
equals the literal `SU(2)` Boltzmann expectation `su2Expect (wilsonWeightedStaple4 w U e)`. -/
theorem singleLinkCond_wilsonWeightedAction4_eq_su2Expect {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (w : Site4 L T → Fin 4 × Fin 4 → ℝ)
    (e : Link4 L T) (F : Config4 L T → ℝ) (U : Config4 L T) :
    singleLinkCond (wilsonWeightedAction4 w) e F U =
      su2Expect (wilsonWeightedStaple4 w U e) (fun u => F (Function.update U e u)) := by
  let C : ℝ := ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    if (x, p) ∈ incidentPlaqs4 e then 0
    else w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
  have hexp : ∀ u : SU2, Real.exp (wilsonWeightedAction4 w (Function.update U e u)) =
      Real.exp C * Real.exp (qdot u.1 (wilsonWeightedStaple4 w U e)) := fun u => by
    rw [wilsonWeightedAction4_update_eq_const_add_qdot hL hT w U e u, Real.exp_add]
  unfold singleLinkCond singleLinkZ su2Expect su2Z
  simp_rw [hexp]
  have hmul : (fun u : SU2 => F (Function.update U e u) *
        (Real.exp C * Real.exp (qdot u.1 (wilsonWeightedStaple4 w U e)))) =
      fun u => Real.exp C *
        (F (Function.update U e u) * Real.exp (qdot u.1 (wilsonWeightedStaple4 w U e))) := by
    funext u; ring
  rw [hmul, integral_const_mul, integral_const_mul, ← div_eq_inv_mul,
    mul_div_mul_left _ _ (Real.exp_pos C).ne']

/-- Exact chordal Lipschitz sensitivity of a single plaquette staple `plaqStaple4` under a
single-link perturbation at `e' ≠ e` (`2 ≤ L, 2 ≤ T`): at most `su2ChordDist (U e') (V e')` if
`e' ∈ plaqLinks4 x μ ν`, and `0` otherwise. -/
private lemma plaqStaple4_chordDist_le {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {U V : Config4 L T} {e e' : Link4 L T}
    (hUV : ∀ l, l ≠ e' → U l = V l)
    {x : Site4 L T} {μ ν : Fin 4} (hμν : μ ≠ ν) (he : e ∈ plaqLinks4 x μ ν) :
    su2ChordDist (plaqStaple4 U e x μ ν) (plaqStaple4 V e x μ ν) ≤
      if e' ∈ plaqLinks4 x μ ν then su2ChordDist (U e') (V e') else 0 := by
  have hslot : ∀ l : Link4 L T,
      su2ChordDist (U l) (V l) ≤ if l = e' then su2ChordDist (U e') (V e') else 0 := fun l => by
    by_cases h : l = e'
    · subst h; simp
    · simp [h, hUV l h, su2ChordDist_self]
  have hslot_inv : ∀ l : Link4 L T,
      su2ChordDist (U l)⁻¹ (V l)⁻¹ ≤ if l = e' then su2ChordDist (U e') (V e') else 0 := fun l => by
    rw [(su2_chordal_metric_biinvariant 1 (U l) (V l)).2.2.1]
    exact hslot l
  have h3_bound : ∀ {l₁ l₂ l₃ : Link4 L T} {a₁ a₂ b₁ b₂ c₁ c₂ : SU2},
      l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      l₁ ∈ plaqLinks4 x μ ν → l₂ ∈ plaqLinks4 x μ ν → l₃ ∈ plaqLinks4 x μ ν →
      su2ChordDist a₁ a₂ ≤ (if l₁ = e' then su2ChordDist (U e') (V e') else 0) →
      su2ChordDist b₁ b₂ ≤ (if l₂ = e' then su2ChordDist (U e') (V e') else 0) →
      su2ChordDist c₁ c₂ ≤ (if l₃ = e' then su2ChordDist (U e') (V e') else 0) →
      su2ChordDist (a₁ * b₁ * c₁) (a₂ * b₂ * c₂) ≤
        if e' ∈ plaqLinks4 x μ ν then su2ChordDist (U e') (V e') else 0 := by
    intro l₁ l₂ l₃ a₁ a₂ b₁ b₂ c₁ c₂ h12 h13 h23 hm1 hm2 hm3 ha hb hc
    have htri := su2ChordDist_mul3_le a₁ a₂ b₁ b₂ c₁ c₂
    by_cases he1 : l₁ = e'
    · subst he1
      have hne2 : l₂ ≠ l₁ := h12.symm
      have hne3 : l₃ ≠ l₁ := h13.symm
      simp only [↓reduceIte, hne2, hne3, hm1] at ha hb hc ⊢
      linarith
    · by_cases he2 : l₂ = e'
      · subst he2
        have hne3 : l₃ ≠ l₂ := h23.symm
        simp only [he1, ↓reduceIte, hne3, hm2] at ha hb hc ⊢
        linarith
      · by_cases he3 : l₃ = e'
        · subst he3
          simp only [he1, he2, ↓reduceIte, hm3] at ha hb hc ⊢
          linarith
        · simp only [he1, he2, he3, ↓reduceIte] at ha hb hc
          split_ifs
          · linarith [su2ChordDist_nonneg (U e') (V e')]
          · linarith
  have hstep_μ : stepSite4 x μ ≠ x := stepSite4_ne_self hL hT x μ
  have hstep_ν : stepSite4 x ν ≠ x := stepSite4_ne_self hL hT x ν
  have hm_xμ : (x, μ) ∈ plaqLinks4 x μ ν := by simp [plaqLinks4]
  have hm_sμν : (stepSite4 x μ, ν) ∈ plaqLinks4 x μ ν := by simp [plaqLinks4]
  have hm_sνμ : (stepSite4 x ν, μ) ∈ plaqLinks4 x μ ν := by simp [plaqLinks4]
  have hm_xν : (x, ν) ∈ plaqLinks4 x μ ν := by simp [plaqLinks4]
  simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · -- `e = (x, μ)`: `fwdStaple4 · x μ ν`
    unfold plaqStaple4
    simp only [↓reduceIte]
    unfold fwdStaple4
    exact h3_bound
      (fun h => hμν (congrArg Prod.snd h).symm)
      (fun h => hstep_μ (congrArg Prod.fst h).symm)
      (fun h => hμν (congrArg Prod.snd h))
      hm_xν hm_sνμ hm_sμν (hslot _) (hslot _) (hslot_inv _)
  · -- `e = (stepSite4 x μ, ν)`: `bwdStaple4 · (stepSite4 x μ) ν μ`
    have hne1 : (stepSite4 x μ, ν) ≠ (x, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hne2 : (stepSite4 x μ, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hne3 : (stepSite4 x μ, ν) ≠ (x, ν) := fun h => hstep_μ (congrArg Prod.fst h)
    unfold plaqStaple4
    simp only [hne1, hne2, hne3, ↓reduceIte]
    unfold bwdStaple4
    rw [backSite4_stepSite4 x μ]
    exact h3_bound
      (fun h => hμν (congrArg Prod.snd h))
      (fun h => hstep_ν (congrArg Prod.fst h).symm)
      (fun h => hμν (congrArg Prod.snd h).symm)
      hm_xμ hm_xν hm_sνμ (hslot_inv _) (hslot _) (hslot _)
  · -- `e = (stepSite4 x ν, μ)`: `bwdStaple4 · (stepSite4 x ν) μ ν`
    have hne1 : (stepSite4 x ν, μ) ≠ (x, μ) := fun h => hstep_ν (congrArg Prod.fst h)
    unfold plaqStaple4
    simp only [hne1, ↓reduceIte]
    unfold bwdStaple4
    rw [backSite4_stepSite4 x ν]
    exact h3_bound
      (fun h => hμν (congrArg Prod.snd h).symm)
      (fun h => hstep_μ (congrArg Prod.fst h).symm)
      (fun h => hμν (congrArg Prod.snd h))
      hm_xν hm_xμ hm_sμν (hslot_inv _) (hslot _) (hslot _)
  · -- `e = (x, ν)`: `fwdStaple4 · x ν μ`
    have hne1 : (x, ν) ≠ (x, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hne2 : (x, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    unfold plaqStaple4
    simp only [hne1, hne2, ↓reduceIte]
    unfold fwdStaple4
    exact h3_bound
      (fun h => hμν (congrArg Prod.snd h))
      (fun h => hstep_ν (congrArg Prod.fst h).symm)
      (fun h => hμν (congrArg Prod.snd h).symm)
      hm_xμ hm_sμν hm_sνμ (hslot _) (hslot _) (hslot_inv _)

/-- Chordal shift of the weighted staple field `wilsonWeightedStaple4 w U e` when `U, V` differ
only at `e'`. -/
lemma sqrt_qnormSq_wilsonWeightedStaple4_sub_le {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {w : Site4 L T → Fin 4 × Fin 4 → ℝ} {β : ℝ}
    (hw : ∀ x p, |w x p| ≤ β) (e e' : Link4 L T)
    {U V : Config4 L T} (hUV : ∀ l, l ≠ e' → U l = V l) :
    Real.sqrt (qnormSq (wilsonWeightedStaple4 w U e - wilsonWeightedStaple4 w V e)) ≤
      (β * ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
        su2ChordDist (U e') (V e') := by
  have hrew : wilsonWeightedStaple4 w U e - wilsonWeightedStaple4 w V e =
      fun k => ∑ qp ∈ incidentPlaqs4 e,
        w qp.1 qp.2 *
          ((plaqStaple4 U e qp.1 qp.2.1 qp.2.2).1 - (plaqStaple4 V e qp.1 qp.2.1 qp.2.2).1) k := by
    funext k
    simp only [Pi.sub_apply, wilsonWeightedStaple4, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun qp _ => by ring
  rw [hrew]
  calc
    Real.sqrt (qnormSq (fun k => ∑ qp ∈ incidentPlaqs4 e,
        w qp.1 qp.2 *
          ((plaqStaple4 U e qp.1 qp.2.1 qp.2.2).1 - (plaqStaple4 V e qp.1 qp.2.1 qp.2.2).1) k))
        ≤ ∑ qp ∈ incidentPlaqs4 e, Real.sqrt (qnormSq (fun k =>
            w qp.1 qp.2 *
              ((plaqStaple4 U e qp.1 qp.2.1 qp.2.2).1 - (plaqStaple4 V e qp.1 qp.2.1 qp.2.2).1) k)) :=
          sqrt_qnormSq_finset_sum_le (incidentPlaqs4 e) _
    _ = ∑ qp ∈ incidentPlaqs4 e, |w qp.1 qp.2| *
          su2ChordDist (plaqStaple4 U e qp.1 qp.2.1 qp.2.2) (plaqStaple4 V e qp.1 qp.2.1 qp.2.2) := by
          refine Finset.sum_congr rfl fun qp _ => ?_
          rw [sqrt_qnormSq_smul]
          rfl
    _ ≤ ∑ qp ∈ incidentPlaqs4 e,
          β * (if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
            su2ChordDist (U e') (V e') := by
          refine Finset.sum_le_sum fun qp hqp => ?_
          obtain ⟨he_mem, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
          have hμν : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp).2
          have hst := plaqStaple4_chordDist_le hL hT hUV hμν he_mem
          have hβ_nn : 0 ≤ β := (abs_nonneg _).trans (hw qp.1 qp.2)
          calc
            |w qp.1 qp.2| *
                su2ChordDist (plaqStaple4 U e qp.1 qp.2.1 qp.2.2) (plaqStaple4 V e qp.1 qp.2.1 qp.2.2)
                ≤ β * (if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then su2ChordDist (U e') (V e') else 0) :=
                  mul_le_mul (hw qp.1 qp.2) hst (su2ChordDist_nonneg _ _) hβ_nn
            _ = β * (if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
                  su2ChordDist (U e') (V e') := by split_ifs <;> ring
    _ = (β * ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
          su2ChordDist (U e') (V e') := by
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Sharp `β / 4` chordal Dobrushin matrix on `Link4 L T` for 4D `SU(2)` Wilson lattice gauge theory. -/
def wilson4DChordalMatrix {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (e e' : Link4 L T) : ℝ :=
  if e' = e then 0
  else (β / 4) * ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then 1 else 0

lemma wilson4DChordalMatrix_nonneg {L T : ℕ} [NeZero L] [NeZero T]
    {β : ℝ} (hβ : 0 ≤ β) (e e' : Link4 L T) :
    0 ≤ wilson4DChordalMatrix β e e' := by
  unfold wilson4DChordalMatrix
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by linarith) (Finset.sum_nonneg fun qp _ => ?_)
    split_ifs <;> norm_num

lemma wilson4DChordalMatrix_diag {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (e : Link4 L T) :
    wilson4DChordalMatrix β e e = 0 := by
  simp [wilson4DChordalMatrix]

/-- Every link in 4D belongs to at most `6` plaquettes, each with at most `3` other links,
giving the sharp isotropic row sum bound `∑_{e'} C_ch(e, e') ≤ (9 / 2) * β`. -/
lemma wilson4DChordalMatrix_row_sum_le {L T : ℕ} [NeZero L] [NeZero T]
    {β : ℝ} (hβ : 0 ≤ β) (e : Link4 L T) :
    ∑ e' : Link4 L T, wilson4DChordalMatrix β e e' ≤ (9 / 2) * β := by
  have hrew : ∀ e' : Link4 L T, wilson4DChordalMatrix β e e' =
      ∑ qp ∈ incidentPlaqs4 e,
        if e' ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e then β / 4 else 0 := fun e' => by
    unfold wilson4DChordalMatrix
    by_cases he' : e' = e
    · subst he'; simp
    · simp only [he', ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun qp _ => ?_
      simp [Finset.mem_erase, he']
  simp_rw [hrew]
  rw [Finset.sum_comm]
  calc
    (∑ qp ∈ incidentPlaqs4 e,
        ∑ e' : Link4 L T, if e' ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e then β / 4 else 0)
        = ∑ qp ∈ incidentPlaqs4 e,
            (((plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e).card : ℝ) * (β / 4) := by
          refine Finset.sum_congr rfl fun qp _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _qp ∈ incidentPlaqs4 e, (3 : ℝ) * (β / 4) := by
          refine Finset.sum_le_sum fun qp hqp => ?_
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have hmem := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).1
          have hcard4 := card_plaqLinks4_le qp.1 qp.2.1 qp.2.2
          have hcard3 : ((plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e).card ≤ 3 := by
            rw [Finset.card_erase_of_mem hmem]; omega
          exact_mod_cast hcard3
    _ = ((incidentPlaqs4 e).card : ℝ) * (3 * (β / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * (3 * (β / 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast card_incidentPlaqs4_le e
    _ = (9 / 2) * β := by ring

lemma siteDist4_of_wilson4DChordalMatrix_ne_zero {L T : ℕ} [NeZero L] [NeZero T]
    {β : ℝ} {e e' : Link4 L T} (hne : wilson4DChordalMatrix β e e' ≠ 0) :
    siteDist4 e.1 e'.1 ≤ 1 := by
  unfold wilson4DChordalMatrix at hne
  by_cases heq : e' = e
  · simp [heq] at hne
  · simp only [heq, ↓reduceIte] at hne
    have hsum_ne : (∑ qp ∈ incidentPlaqs4 e,
        if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) ≠ 0 :=
      right_ne_zero_of_mul hne
    obtain ⟨qp, hqp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have he'_mem : e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
      by_contra hnot; simp [hnot] at hterm
    obtain ⟨he_mem, hpair⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
    have hpne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hpair).2
    exact siteDist4_le_one_of_mem_plaqLinks4 hpne he_mem he'_mem

/-- **Sharp `β / 4` Single-Link Chordal Lipschitz Transfer for `wilsonWeightedAction4 w`**:
for `2 ≤ L, 2 ≤ T`, `|w x p| ≤ β`, and ANY `IsChordalLip F v`,
`IsChordalLip (singleLinkCond (wilsonWeightedAction4 w) e F) (dobrushinUpdate (wilson4DChordalMatrix β) e v)`. -/
theorem singleLinkCond_wilsonWeightedAction4_chordalLip {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {w : Site4 L T → Fin 4 × Fin 4 → ℝ} {β : ℝ}
    (hw : ∀ x p, |w x p| ≤ β) (e : Link4 L T)
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ} (hF_lip : IsChordalLip F v) :
    IsChordalLip (singleLinkCond (wilsonWeightedAction4 w) e F)
      (dobrushinUpdate (wilson4DChordalMatrix β) e v) := by
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans (hw ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T)) (0, 1))
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · dsimp only [dobrushinUpdate]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e')
        (mul_nonneg (wilson4DChordalMatrix_nonneg hβ_nn e e') (hF_lip.1 e))
  · dsimp only [dobrushinUpdate]
    by_cases he' : e' = e
    · subst e'
      simp only [↓reduceIte, zero_mul]
      have hU_eq : U = Function.update V e (U e) := by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x hx]
      rw [hU_eq, singleLinkCond_update_indep, sub_self, abs_zero]
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonWeightedAction4_eq_su2Expect hL hT w e F U,
        singleLinkCond_wilsonWeightedAction4_eq_su2Expect hL hT w e F V]
      let VU := wilsonWeightedStaple4 w U e
      let VV := wilsonWeightedStaple4 w V e
      let fU : SU2 → ℝ := fun u => F (Function.update U e u)
      let fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_lip : ∀ u₁ u₂ : SU2, |fU u₁ - fU u₂| ≤ v e * su2ChordDist u₁ u₂ := fun u₁ u₂ => by
        have h := hF_lip.2 (Function.update U e u₁) (Function.update U e u₂) e fun x hx => by
          simp [Function.update, hx]
        simpa [fU] using h
      have hfV_lip : ∀ u₁ u₂ : SU2, |fV u₁ - fV u₂| ≤ v e * su2ChordDist u₁ u₂ := fun u₁ u₂ => by
        have h := hF_lip.2 (Function.update V e u₁) (Function.update V e u₂) e fun x hx => by
          simp [Function.update, hx]
        simpa [fV] using h
      have hfU_cont : Continuous fU := continuous_of_su2ChordDist_lip hfU_lip
      have hfV_cont : Continuous fV := continuous_of_su2ChordDist_lip hfV_lip
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' * su2ChordDist (U e') (V e') := by
        refine abs_su2Expect_sub_le_of_uniform VU hfU_cont hfV_cont fun u => ?_
        have h := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => by
          by_cases hxe : x = e
          · subst hxe; simp
          · simp [Function.update, hxe, hUV x hx]
        simpa [fU, fV, Function.update, he'] using h
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilson4DChordalMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
        have hw1 := su2_boltzmann_chordal_lipschitz_quarter_of_lip VV VU (hF_lip.1 e) hfV_lip
        have hst := sqrt_qnormSq_wilsonWeightedStaple4_sub_le hL hT hw e e' hUV
        calc
          |su2Expect VU fV - su2Expect VV fV|
              ≤ (v e / 4) * Real.sqrt (qnormSq (VU - VV)) := hw1
          _ ≤ (v e / 4) * ((β * ∑ qp ∈ incidentPlaqs4 e,
                  if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
                su2ChordDist (U e') (V e')) :=
                mul_le_mul_of_nonneg_left hst (div_nonneg (hF_lip.1 e) (by norm_num))
          _ = wilson4DChordalMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
                unfold wilson4DChordalMatrix
                simp only [he', ↓reduceIte]
                ring
      calc
        |su2Expect VU fU - su2Expect VV fV|
            ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| :=
              abs_sub_le _ _ _
        _ ≤ v e' * su2ChordDist (U e') (V e') +
              wilson4DChordalMatrix β e e' * v e * su2ChordDist (U e') (V e') :=
              add_le_add hterm1 hterm2
        _ = (v e' + wilson4DChordalMatrix β e e' * v e) * su2ChordDist (U e') (V e') := by ring

/-- **Sharp `β / 4` Measurable Chordal TV Bound for `wilsonWeightedAction4 w`**:
directly from `su2_boltzmann_tv_measurable_le`, giving the EXACT same matrix
`C_TV = wilson4DChordalMatrix β` for 1-sweep regularization of arbitrary bounded measurable
observables! -/
theorem hasSingleLinkChordalTVBound_wilsonWeightedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {w : Site4 L T → Fin 4 × Fin 4 → ℝ} {β : ℝ}
    (hw : ∀ x p, |w x p| ≤ β) (e : Link4 L T) :
    HasSingleLinkChordalTVBound (wilsonWeightedAction4 w) (wilson4DChordalMatrix β) e := by
  intro e' he' F M hF_meas hFM U V hUV hF_eq
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hFM U)
  rw [singleLinkCond_wilsonWeightedAction4_eq_su2Expect hL hT w e F U,
    singleLinkCond_wilsonWeightedAction4_eq_su2Expect hL hT w e F V]
  have hf_eq : (fun u : SU2 => F (Function.update U e u)) = fun u => F (Function.update V e u) :=
    funext hF_eq
  rw [hf_eq]
  have hfV_meas : Measurable (fun u : SU2 => F (Function.update V e u)) :=
    hF_meas.comp ((measurable_update_prod e).comp (measurable_const.prodMk measurable_id))
  have htv := su2_boltzmann_tv_measurable_le
    (wilsonWeightedStaple4 w V e) (wilsonWeightedStaple4 w U e) hM_nn hfV_meas (fun u => hFM _)
  have hst := sqrt_qnormSq_wilsonWeightedStaple4_sub_le hL hT hw e e' hUV
  calc
    |su2Expect (wilsonWeightedStaple4 w U e) (fun u => F (Function.update V e u)) -
        su2Expect (wilsonWeightedStaple4 w V e) (fun u => F (Function.update V e u))|
        ≤ (M / 2) * Real.sqrt (qnormSq (wilsonWeightedStaple4 w U e - wilsonWeightedStaple4 w V e)) := htv
    _ ≤ (M / 2) * ((β * ∑ qp ∈ incidentPlaqs4 e,
            if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
          su2ChordDist (U e') (V e')) :=
          mul_le_mul_of_nonneg_left hst (div_nonneg hM_nn (by norm_num))
    _ = 2 * M * wilson4DChordalMatrix β e e' * su2ChordDist (U e') (V e') := by
          unfold wilson4DChordalMatrix
          simp only [he', ↓reduceIte]
          ring

/-! ### Temporal-Gauge Single-Link Chordal Transfer (`TempLink4 L T tSeam`) -/

lemma embedTempConfig_update {L T : ℕ} (tSeam : Fin T)
    (U : TempLink4 L T tSeam → SU2) (e : TempLink4 L T tSeam) (u : SU2) :
    embedTempConfig tSeam (Function.update U e u) =
      Function.update (embedTempConfig tSeam U) e.1 u := by
  funext l
  by_cases hle : l = e.1
  · subst hle
    simp [embedTempConfig, e.2, Function.update]
  · unfold embedTempConfig
    split_ifs with h
    · have hne : (⟨l, h⟩ : TempLink4 L T tSeam) ≠ e := fun heq => hle (congrArg Subtype.val heq)
      simp [Function.update, hle, hne, h]
    · simp [Function.update, hle, h]

/-- Sharp `β / 4` temporal-gauge chordal Dobrushin matrix on `TempLink4 L T tSeam`. -/
def wilsonTempChordalMatrix {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) (e e' : TempLink4 L T tSeam) : ℝ :=
  if e' = e then 0
  else (β / 4) * ∑ qp ∈ incidentPlaqs4 e.1,
    if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then 1 else 0

lemma wilsonTempChordalMatrix_nonneg {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) {β : ℝ} (hβ : 0 ≤ β) (e e' : TempLink4 L T tSeam) :
    0 ≤ wilsonTempChordalMatrix tSeam β e e' := by
  unfold wilsonTempChordalMatrix
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by linarith) (Finset.sum_nonneg fun qp _ => ?_)
    split_ifs <;> norm_num

lemma wilsonTempChordalMatrix_diag {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) (e : TempLink4 L T tSeam) :
    wilsonTempChordalMatrix tSeam β e e = 0 := by
  simp [wilsonTempChordalMatrix]

/-- **Sharp Bulk Temporal-Gauge Row Sum Bound (`≤ (7 / 2) * β`)**:
via `tempBulk_incident_plaq_link_sum_le_14`, every bulk spatial link away from `tSeam` and
`finSuccMod tSeam` has temporal-gauge chordal Dobrushin row sum `≤ 14 * (β / 4) = (7 / 2) * β`. -/
theorem wilsonTempChordalMatrix_bulk_row_sum_le {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) {β : ℝ} (hβ : 0 ≤ β) (e : TempLink4 L T tSeam)
    (hμ : e.1.2 ≠ 3) (ht1 : e.1.1.2.2.2 ≠ tSeam) (ht2 : e.1.1.2.2.2 ≠ finSuccMod tSeam) :
    ∑ e' : TempLink4 L T tSeam, wilsonTempChordalMatrix tSeam β e e' ≤ (7 / 2) * β := by
  classical
  have hrew : ∀ e' : TempLink4 L T tSeam, wilsonTempChordalMatrix tSeam β e e' =
      ∑ qp ∈ incidentPlaqs4 e.1,
        if e' ∈ (tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e then β / 4 else 0 := fun e' => by
    unfold wilsonTempChordalMatrix
    by_cases he' : e' = e
    · subst he'; simp
    · simp only [he', ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun qp _ => ?_
      simp [Finset.mem_erase, he']
  simp_rw [hrew]
  rw [Finset.sum_comm]
  calc
    (∑ qp ∈ incidentPlaqs4 e.1,
        ∑ e' : TempLink4 L T tSeam,
          if e' ∈ (tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e then β / 4 else 0)
        = ∑ qp ∈ incidentPlaqs4 e.1,
            (((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e).card : ℝ) * (β / 4) := by
          refine Finset.sum_congr rfl fun qp _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = ((∑ qp ∈ incidentPlaqs4 e.1,
            ((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e).card : ℕ) : ℝ) * (β / 4) := by
          rw [← Finset.sum_mul, Nat.cast_sum]
    _ ≤ (14 : ℝ) * (β / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast tempBulk_incident_plaq_link_sum_le_14 tSeam e hμ ht1 ht2
    _ = (7 / 2) * β := by ring

/-- Exact temporal-gauge single-link conditional Boltzmann identification. -/
theorem singleLinkCond_wilsonTempAction4_eq_su2Expect {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (β : ℝ)
    (e : TempLink4 L T tSeam) (F : (TempLink4 L T tSeam → SU2) → ℝ)
    (U : TempLink4 L T tSeam → SU2) :
    singleLinkCond (wilsonTempAction4 tSeam β) e F U =
      su2Expect (wilsonWeightedStaple4 (fun _ _ => β) (embedTempConfig tSeam U) e.1)
        (fun u => F (Function.update U e u)) := by
  let Ufull : Config4 L T := embedTempConfig tSeam U
  let C : ℝ := ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    if (x, p) ∈ incidentPlaqs4 e.1 then 0
    else β * SU2.normTrace (plaquetteHol4 Ufull x p.1 p.2)
  have hexp : ∀ u : SU2, Real.exp (wilsonTempAction4 tSeam β (Function.update U e u)) =
      Real.exp C * Real.exp (qdot u.1 (wilsonWeightedStaple4 (fun _ _ => β) Ufull e.1)) := fun u => by
    unfold wilsonTempAction4
    rw [embedTempConfig_update tSeam U e u, wilsonAction4_eq_weighted,
      wilsonWeightedAction4_update_eq_const_add_qdot hL hT (fun _ _ => β) Ufull e.1 u, Real.exp_add]
  unfold singleLinkCond singleLinkZ su2Expect su2Z
  simp_rw [hexp]
  have hmul : (fun u : SU2 => F (Function.update U e u) *
        (Real.exp C * Real.exp (qdot u.1 (wilsonWeightedStaple4 (fun _ _ => β) Ufull e.1)))) =
      fun u => Real.exp C *
        (F (Function.update U e u) *
          Real.exp (qdot u.1 (wilsonWeightedStaple4 (fun _ _ => β) Ufull e.1))) := by
    funext u; ring
  rw [hmul, integral_const_mul, integral_const_mul, ← div_eq_inv_mul,
    mul_div_mul_left _ _ (Real.exp_pos C).ne']

/-- **Sharp `β / 4` Single-Link Chordal Lipschitz Transfer in Temporal Gauge**:
for `2 ≤ L, 2 ≤ T`, `0 ≤ β`, and ANY `IsChordalLip F v` on `TempLink4 L T tSeam`,
`IsChordalLip (singleLinkCond (wilsonTempAction4 tSeam β) e F) (dobrushinUpdate (wilsonTempChordalMatrix tSeam β) e v)`. -/
theorem singleLinkCond_wilsonTempAction4_chordalLip {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) {β : ℝ} (hβ : 0 ≤ β)
    (e : TempLink4 L T tSeam)
    {F : (TempLink4 L T tSeam → SU2) → ℝ} {v : TempLink4 L T tSeam → ℝ}
    (hF_lip : IsChordalLip F v) :
    IsChordalLip (singleLinkCond (wilsonTempAction4 tSeam β) e F)
      (dobrushinUpdate (wilsonTempChordalMatrix tSeam β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · dsimp only [dobrushinUpdate]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e')
        (mul_nonneg (wilsonTempChordalMatrix_nonneg tSeam hβ e e') (hF_lip.1 e))
  · dsimp only [dobrushinUpdate]
    by_cases he' : e' = e
    · subst e'
      simp only [↓reduceIte, zero_mul]
      have hU_eq : U = Function.update V e (U e) := by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x hx]
      rw [hU_eq, singleLinkCond_update_indep, sub_self, abs_zero]
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonTempAction4_eq_su2Expect hL hT tSeam β e F U,
        singleLinkCond_wilsonTempAction4_eq_su2Expect hL hT tSeam β e F V]
      let VU := wilsonWeightedStaple4 (fun _ _ => β) (embedTempConfig tSeam U) e.1
      let VV := wilsonWeightedStaple4 (fun _ _ => β) (embedTempConfig tSeam V) e.1
      let fU : SU2 → ℝ := fun u => F (Function.update U e u)
      let fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_lip : ∀ u₁ u₂ : SU2, |fU u₁ - fU u₂| ≤ v e * su2ChordDist u₁ u₂ := fun u₁ u₂ => by
        have h := hF_lip.2 (Function.update U e u₁) (Function.update U e u₂) e fun x hx => by
          simp [Function.update, hx]
        simpa [fU] using h
      have hfV_lip : ∀ u₁ u₂ : SU2, |fV u₁ - fV u₂| ≤ v e * su2ChordDist u₁ u₂ := fun u₁ u₂ => by
        have h := hF_lip.2 (Function.update V e u₁) (Function.update V e u₂) e fun x hx => by
          simp [Function.update, hx]
        simpa [fV] using h
      have hfU_cont : Continuous fU := continuous_of_su2ChordDist_lip hfU_lip
      have hfV_cont : Continuous fV := continuous_of_su2ChordDist_lip hfV_lip
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' * su2ChordDist (U e') (V e') := by
        refine abs_su2Expect_sub_le_of_uniform VU hfU_cont hfV_cont fun u => ?_
        have h := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => by
          by_cases hxe : x = e
          · subst hxe; simp
          · simp [Function.update, hxe, hUV x hx]
        simpa [fU, fV, Function.update, he'] using h
      have hUV_embed : ∀ l : Link4 L T, l ≠ e'.1 →
          embedTempConfig tSeam U l = embedTempConfig tSeam V l := fun l hl => by
        unfold embedTempConfig
        split_ifs with h
        · exact hUV ⟨l, h⟩ (fun heq => hl (congrArg Subtype.val heq))
        · rfl
      have hval_U : embedTempConfig tSeam U e'.1 = U e' := by simp [embedTempConfig, e'.2]
      have hval_V : embedTempConfig tSeam V e'.1 = V e' := by simp [embedTempConfig, e'.2]
      have hst := sqrt_qnormSq_wilsonWeightedStaple4_sub_le hL hT
        (w := fun _ _ => β) (β := β) (fun _ _ => by rw [abs_of_nonneg hβ]) e.1 e'.1 hUV_embed
      rw [hval_U, hval_V] at hst
      have hsum_eq : (∑ qp ∈ incidentPlaqs4 e.1,
            if e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) =
          ∑ qp ∈ incidentPlaqs4 e.1,
            if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun qp _ => ?_
        simp [tempPlaqLinks4]
      rw [hsum_eq] at hst
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilsonTempChordalMatrix tSeam β e e' * v e * su2ChordDist (U e') (V e') := by
        have hw1 := su2_boltzmann_chordal_lipschitz_quarter_of_lip VV VU (hF_lip.1 e) hfV_lip
        calc
          |su2Expect VU fV - su2Expect VV fV|
              ≤ (v e / 4) * Real.sqrt (qnormSq (VU - VV)) := hw1
          _ ≤ (v e / 4) * ((β * ∑ qp ∈ incidentPlaqs4 e.1,
                  if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) *
                su2ChordDist (U e') (V e')) :=
                mul_le_mul_of_nonneg_left hst (div_nonneg (hF_lip.1 e) (by norm_num))
          _ = wilsonTempChordalMatrix tSeam β e e' * v e * su2ChordDist (U e') (V e') := by
                unfold wilsonTempChordalMatrix
                simp only [he', ↓reduceIte]
                ring
      calc
        |su2Expect VU fU - su2Expect VV fV|
            ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| :=
              abs_sub_le _ _ _
        _ ≤ v e' * su2ChordDist (U e') (V e') +
              wilsonTempChordalMatrix tSeam β e e' * v e * su2ChordDist (U e') (V e') :=
              add_le_add hterm1 hterm2
        _ = (v e' + wilsonTempChordalMatrix tSeam β e e' * v e) * su2ChordDist (U e') (V e') := by ring

end SingleLinkStaple

/-! ## Part 2: 16.0× Isotropic Upgrade (`0 < β < 2 / 9`, ZERO Gauge Fixing!) -/

section IsotropicUpgrade29

/-- **Unconditional 4D Isotropic Chordal-Lipschitz Exponential Covariance Decay (`0 < β < 2 / 9`)**:
16.0× upgrade over `wilson4D_strong_coupling_decay` (`1 / 72 → 2 / 9`) with ZERO gauge fixing! -/
theorem wilson4D_chordal_decay_2_9 (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (9 * β / 2)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  have hS_eq := wilsonAction4_eq_weighted (L := L) (T := T) β
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ B0 := by
    rw [hS_eq]; exact bounded_wilsonWeightedAction4 _
  have hα_pos : 0 < 9 * β / 2 := by linarith
  have hα_lt : 9 * β / 2 < 1 := by linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e, e ∉ B → ∀ e', wilson4DChordalMatrix β e e' ≠ 0 → d e' ≤ d e + 1 := by
    intro e _ e' hne
    have hstep : linkDist4 e e' ≤ 1 := siteDist4_of_wilson4DChordalMatrix_ne_zero hne
    have hnat := linkSetDist4_lip A hA hstep
    dsimp only [d]
    exact_mod_cast hnat
  have hD : ∀ e ∈ B, (linkFinsetDist4 A B hA hB : ℝ) ≤ d e := fun e he => by
    dsimp only [d]
    exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hsingle : ∀ e, e ∉ B → ∀ (F' : Config4 L T → ℝ) (v' : Link4 L T → ℝ),
      Measurable F' → (∃ MF' : ℝ, ∀ U, |F' U| ≤ MF') → IsChordalLip F' v' →
      IsChordalLip (singleLinkCond (wilsonAction4 β) e F')
        (dobrushinUpdate (wilson4DChordalMatrix β) e v') := fun e _ F' v' _ _ hFl => by
    rw [hS_eq]
    exact singleLinkCond_wilsonWeightedAction4_chordalLip hL hT
      (fun _ _ => by rw [abs_of_pos hβ_pos]) e hFl
  have hdec := singleLink_dobrushin_chordal_cov_exp_decay hS_meas hS_bd B hα_pos hα_lt
    (wilson4DChordalMatrix_nonneg hβ_pos.le) (wilson4DChordalMatrix_diag β)
    hsingle
    (fun e _ => by
      have h := wilson4DChordalMatrix_row_sum_le hβ_pos.le e
      linarith)
    hd_lip hD hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG
  have hpref : ∑ e : Link4 L T, Real.exp ((-Real.log (9 * β / 2)) * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have hd0 : d e = 0 := by
        dsimp only [d]
        exact_mod_cast linkSetDist4_eq_zero_of_mem hA he
      simp [hd0]
    · intro e _ heA
      simp [hv_supp e heA]
  rwa [hpref] at hdec

/-- **Unconditional 4D Isotropic Measurable Exponential Covariance Decay (`0 < β < 2 / 9`)**:
handles ARBITRARY bounded measurable observables `F, G` (ZERO continuity or Lipschitz hypothesis!)
via 1-sweep regularization (`single_sweep_regularize_chordalLip`). -/
theorem wilson4D_measurable_decay_2_9 (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) {MF : ℝ} (hF_bd : ∀ U, |F U| ≤ MF)
    (hF_dep : ∀ U V, (∀ e ∈ A, U e = V e) → F U = F V)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      4 * max MF 0 * (A.card : ℝ) * oscG *
        Real.exp (-(-Real.log (9 * β / 2)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  have hS_eq := wilsonAction4_eq_weighted (L := L) (T := T) β
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ B0 := by
    rw [hS_eq]; exact bounded_wilsonWeightedAction4 _
  have hM_nn : 0 ≤ max MF 0 := le_max_right MF 0
  have hF_bd' : ∀ U, |F U| ≤ max MF 0 := fun U => (hF_bd U).trans (le_max_left _ _)
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
  by_cases hdist0 : linkFinsetDist4 A B hA hB = 0
  · rw [hdist0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    let U0 : Config4 L T := fun _ => 1
    rw [gibbsCov_eq_expect_centered hS_meas hS_bd hF_meas ⟨max MF 0, hF_bd'⟩ hG_meas hG_bd (F U0)]
    have hcard_ge : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    refine abs_gibbsExpect_le hS_meas hS_bd
      ((hF_meas.sub measurable_const).mul (hG_meas.sub measurable_const)) fun U => ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [abs_mul]
    have h1 : |F U - F U0| ≤ 2 * max MF 0 := by
      calc |F U - F U0| ≤ |F U| + |F U0| := abs_sub _ _
        _ ≤ max MF 0 + max MF 0 := add_le_add (hF_bd' U) (hF_bd' U0)
        _ = 2 * max MF 0 := by ring
    have h2 := gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_meas hG_bd hoscG U
    calc
      |F U - F U0| * |G U - gibbsExpect (wilsonAction4 β) G|
          ≤ (2 * max MF 0) * oscG := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ 4 * max MF 0 * (A.card : ℝ) * oscG := by
            have hA4 : 2 * max MF 0 ≤ 4 * max MF 0 * (A.card : ℝ) := by nlinarith
            exact mul_le_mul_of_nonneg_right hA4 hoscG_nn
  · -- `1 ≤ linkFinsetDist4 A B hA hB`, so `A` and `B` are disjoint!
    have hdisj : ∀ e ∈ A, e ∉ B := fun e heA heB => by
      have hle : linkFinsetDist4 A B hA hB ≤ linkSetDist4 A hA e :=
        Finset.inf'_le (fun b => linkSetDist4 A hA b) heB
      rw [linkSetDist4_eq_zero_of_mem hA heA] at hle
      exact hdist0 (Nat.le_zero.mp hle)
    have hTV : ∀ e ∈ A, HasSingleLinkChordalTVBound (wilsonAction4 β)
        (wilson4DChordalMatrix β) e := fun e _ => by
      rw [hS_eq]
      exact hasSingleLinkChordalTVBound_wilsonWeightedAction4 hL hT
        (fun _ _ => by rw [abs_of_pos hβ_pos]) e
    obtain ⟨F_reg, v_reg, hreg_meas, hreg_bd, hreg_lip, hv_le, hv_zero, _, hreg_cov, _⟩ :=
      single_sweep_regularize_chordalLip hS_meas hS_bd A
        (fun e _ e' => wilson4DChordalMatrix_nonneg hβ_pos.le e e') hTV
        hF_meas hF_bd' hF_dep
    have hG_indep : ∀ e ∈ A, ∀ U u, G (Function.update U e u) = G U := fun e he U u =>
      hG_dep _ _ fun b hb => by
        have hne : b ≠ e := fun h => hdisj e he (h ▸ hb)
        simp [Function.update, hne]
    rw [← hreg_cov G hG_meas hG_bd hG_indep]
    have hα_pos : 0 < 9 * β / 2 := by linarith
    have hα_lt : 9 * β / 2 < 1 := by linarith
    let lam : ℝ := -Real.log (9 * β / 2)
    have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
    let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
    have hd_lip : ∀ e, e ∉ B → ∀ e', wilson4DChordalMatrix β e e' ≠ 0 → d e' ≤ d e + 1 := by
      intro e _ e' hne
      have hstep : linkDist4 e e' ≤ 1 := siteDist4_of_wilson4DChordalMatrix_ne_zero hne
      have hnat := linkSetDist4_lip A hA hstep
      dsimp only [d]
      exact_mod_cast hnat
    have hD : ∀ e ∈ B, (linkFinsetDist4 A B hA hB : ℝ) ≤ d e := fun e he => by
      dsimp only [d]
      exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
    have hsingle : ∀ e, e ∉ B → ∀ (F' : Config4 L T → ℝ) (v' : Link4 L T → ℝ),
        Measurable F' → (∃ MF' : ℝ, ∀ U, |F' U| ≤ MF') → IsChordalLip F' v' →
        IsChordalLip (singleLinkCond (wilsonAction4 β) e F')
          (dobrushinUpdate (wilson4DChordalMatrix β) e v') := fun e _ F' v' _ _ hFl => by
      rw [hS_eq]
      exact singleLinkCond_wilsonWeightedAction4_chordalLip hL hT
        (fun _ _ => by rw [abs_of_pos hβ_pos]) e hFl
    have hdec := singleLink_dobrushin_chordal_cov_exp_decay hS_meas hS_bd B hα_pos hα_lt
      (wilson4DChordalMatrix_nonneg hβ_pos.le) (wilson4DChordalMatrix_diag β)
      hsingle
      (fun e _ => by have h := wilson4DChordalMatrix_row_sum_le hβ_pos.le e; linarith)
      hd_lip hD hreg_meas ⟨max MF 0, hreg_bd⟩ hreg_lip hG_meas hG_bd hG_dep hoscG
    -- Every `e'` with `v_reg e' ≠ 0` has `d e' ≤ 1`, and `exp(lam) * (9 β / 2) = 1` cancels!
    have hpref : ∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e' ≤
        2 * max MF 0 * (A.card : ℝ) := by
      have hstep1 : ∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e' ≤
          Real.exp lam * ∑ e' : Link4 L T, v_reg e' := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e' _ => ?_
        by_cases hv0 : v_reg e' = 0
        · simp [hv0]
        · have hex : ∃ e ∈ A, wilson4DChordalMatrix β e e' ≠ 0 := by
            by_contra hnot
            push Not at hnot
            exact hv0 (hv_zero e' hnot)
          rcases hex with ⟨e, heA, hne⟩
          have hd1 : d e' ≤ 1 := by
            have hstep : linkDist4 e e' ≤ 1 := siteDist4_of_wilson4DChordalMatrix_ne_zero hne
            have hnat : linkSetDist4 A hA e' ≤ 1 := by
              have hle := linkSetDist4_lip A hA hstep
              rw [linkSetDist4_eq_zero_of_mem hA heA] at hle
              omega
            dsimp only [d]; exact_mod_cast hnat
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hreg_lip.1 e')
          nlinarith
      have hstep2 : ∑ e' : Link4 L T, v_reg e' ≤
          2 * max MF 0 * (A.card : ℝ) * (9 * β / 2) := by
        calc
          ∑ e' : Link4 L T, v_reg e'
              ≤ ∑ e' : Link4 L T, 2 * max MF 0 * ∑ e ∈ A, wilson4DChordalMatrix β e e' :=
                Finset.sum_le_sum fun e' _ => hv_le e'
          _ = 2 * max MF 0 * ∑ e ∈ A, ∑ e' : Link4 L T, wilson4DChordalMatrix β e e' := by
                rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ 2 * max MF 0 * ∑ _e ∈ A, (9 * β / 2) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
                have h := wilson4DChordalMatrix_row_sum_le hβ_pos.le e; linarith
          _ = 2 * max MF 0 * (A.card : ℝ) * (9 * β / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hexp_lam : Real.exp lam = (9 * β / 2)⁻¹ := by
        dsimp only [lam]; rw [Real.exp_neg, Real.exp_log hα_pos]
      calc
        ∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e'
            ≤ Real.exp lam * ∑ e' : Link4 L T, v_reg e' := hstep1
        _ ≤ Real.exp lam * (2 * max MF 0 * (A.card : ℝ) * (9 * β / 2)) :=
              mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
        _ = 2 * max MF 0 * (A.card : ℝ) := by
              rw [hexp_lam]; field_simp [ne_of_gt hα_pos]
    calc
      |gibbsCov (wilsonAction4 β) F_reg G|
          ≤ 2 * (∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e') * oscG *
              Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
      _ ≤ 2 * (2 * max MF 0 * (A.card : ℝ)) * oscG *
              Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref (by norm_num)) hoscG_nn)
              (Real.exp_pos _).le
      _ = 4 * max MF 0 * (A.card : ℝ) * oscG *
              Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) := by ring

/-- **Master Isotropic Finite-Box vs. Free-Boundary Cube Comparison (`0 < β < 2 / 9`)**:
for ANY weighted 4D Wilson action `wilsonWeightedAction4 w` (`|w| ≤ β < 2 / 9`, `2 ≤ L, 2 ≤ T`)
agreeing with `β` on `[-K, K]⁴` and ANY bounded measurable local observable `F` supported in
`[-R, R]⁴` (`R < K`), via 1-sweep regularization + sharp `β / 4` chordal Dobrushin comparison! -/
theorem wilsonWeighted_cube_comparison_2_9 {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    {K R : ℕ} (hRK : R < K)
    {π : SiteZ4 → Site4 L T}
    (hπ_step : ∀ z μ, π (stepSiteZ4 z μ) = stepSite4 (π z) μ)
    (hπ_inj : ∀ z₁ z₂, siteZ4Norm z₁ ≤ K → siteZ4Norm z₂ ≤ K → π z₁ = π z₂ → z₁ = z₂)
    {w : Site4 L T → Fin 4 × Fin 4 → ℝ}
    (hw_le : ∀ x p, |w x p| ≤ β)
    (hw_cube : ∀ c : CubeSite K, ∀ p ∈ plaqPairs4,
      isCubePlaq K (cubeToZ4 K c) p → w (π (cubeToZ4 K c)) p = β)
    {F : ConfigZ4 → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V) :
    |gibbsExpect (wilsonWeightedAction4 w) (fun U => F (pullbackConfig π U)) -
        wilsonCubeExpect K β F| ≤
      (4 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp (-(-Real.log (9 * β / 2)) * ((K : ℝ) - (R : ℝ))) := by
  classical
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hM_le : ∀ U, |F U| ≤ max M 0 := fun U => (hF_bd U).trans (le_max_left _ _)
  let ιSite : CubeSite K ↪ Site4 L T :=
    ⟨fun c => π (cubeToZ4 K c), fun c₁ c₂ h =>
      cubeToZ4_injective K (hπ_inj _ _ (siteZ4Norm_cubeToZ4_le K c₁)
        (siteZ4Norm_cubeToZ4_le K c₂) h)⟩
  have hιSite : ∀ c : CubeSite K, ιSite c = π (cubeToZ4 K c) := fun _ => rfl
  let ι : CubeLink K ↪ Link4 L T :=
    ⟨fun c => (ιSite c.1, c.2), fun ⟨c₁, μ₁⟩ ⟨c₂, μ₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ιSite.injective h.1) h.2⟩
  have hι : ∀ c : CubeLink K, ι c = (π (cubeToZ4 K c.1), c.2) := fun _ => rfl
  let wCube : Site4 L T → Fin 4 × Fin 4 → ℝ := fun x p =>
    if ∃ c : CubeSite K, ιSite c = x ∧ isCubePlaq K (cubeToZ4 K c) p then β else 0
  have hS2_eq : ∀ U : Config4 L T,
      wilsonWeightedAction4 wCube U = wilsonCubeAction K β (fun c => U (ι c)) := by
    intro U
    unfold wilsonWeightedAction4 wilsonCubeAction
    let imS : Finset (Site4 L T) := Finset.univ.image ιSite
    rw [← Finset.sum_subset (Finset.subset_univ imS)]
    · rw [Finset.sum_image (fun a _ b _ h => ιSite.injective h)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => ?_
      have hex_iff : (∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p) ↔
          isCubePlaq K (cubeToZ4 K c) p :=
        ⟨fun ⟨c', h1, h2⟩ => (ιSite.injective h1) ▸ h2, fun h => ⟨c, rfl, h⟩⟩
      by_cases hcp : isCubePlaq K (cubeToZ4 K c) p
      · have hex : ∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p :=
          hex_iff.mpr hcp
        simp only [wCube, hex, hcp, ↓reduceIte]
        congr 2
        unfold plaquetteHol4 plaquetteHolZ4
        have hlink : ∀ (z : SiteZ4) (α : Fin 4), siteZ4Norm z ≤ K →
            U (π z, α) = extendCubeConfig K (fun l => U (ι l)) (z, α) := fun z α hz => by
          simp only [extendCubeConfig, hz, ↓reduceDIte, hι, cubeToZ4_z4ToCube K z hz]
        rcases hcp with ⟨hz0, hz1, hz2⟩
        rw [hιSite c, ← hπ_step, ← hπ_step, hlink _ _ hz0, hlink _ _ hz1, hlink _ _ hz2,
          hlink _ _ hz0]
      · have hnex : ¬∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p :=
          fun h => hcp (hex_iff.mp h)
        simp only [wCube, hnex, hcp, ↓reduceIte, zero_mul]
    · intro x _ hx
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnex : ¬∃ c : CubeSite K, ιSite c = x ∧ isCubePlaq K (cubeToZ4 K c) p := by
        rintro ⟨c, hc, _⟩
        exact hx (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      simp only [wCube, hnex, ↓reduceIte, zero_mul]
  have hF_eq : ∀ U : Config4 L T,
      F (pullbackConfig π U) = F (extendCubeConfig K (fun c => U (ι c))) := fun U =>
    hF_dep _ _ fun ⟨z, α⟩ hz => by
      dsimp only at hz
      have hzK : siteZ4Norm z ≤ K := by omega
      simp only [pullbackConfig, extendCubeConfig, hzK, ↓reduceDIte, hι, cubeToZ4_z4ToCube K z hzK]
  have hcube_eq : gibbsExpect (wilsonWeightedAction4 wCube) (fun U => F (pullbackConfig π U)) =
      wilsonCubeExpect K β F := by
    have hSfun : wilsonWeightedAction4 wCube = fun U => wilsonCubeAction K β (fun c => U (ι c)) :=
      funext hS2_eq
    have hFfun : (fun U => F (pullbackConfig π U)) =
        fun U => F (extendCubeConfig K (fun c => U (ι c))) := funext hF_eq
    rw [hSfun, hFfun]
    exact gibbsExpect_comp_emb ι (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
      (hF_meas.comp (measurable_extendCubeConfig K)) ⟨M, fun W => hF_bd _⟩
  rw [← hcube_eq]
  let Bset : Finset (Link4 L T) :=
    Finset.univ.filter fun e => ¬∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1
  have hinc_cube : ∀ e : Link4 L T, e ∉ Bset →
      ∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1 ∧
        ∀ qp ∈ incidentPlaqs4 e,
          ∃ z₀ : SiteZ4, π z₀ = qp.1 ∧ isCubePlaq K z₀ qp.2 ∧
            ∀ e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
              ∃ z' : SiteZ4, π z' = e'.1 ∧ siteZ4Norm z' ≤ siteZ4Norm z + 1 := by
    intro e he
    have hex : ∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1 := by
      by_contra hnot
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnot⟩)
    rcases hex with ⟨z, hzK, hze⟩
    refine ⟨z, hzK, hze, fun qp hqp => ?_⟩
    simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hqp
    rcases hqp with ⟨γ, hγ, rfl | rfl⟩
    · let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
      refine ⟨z, hze, ?_, fun e' he' => ?_⟩
      · refine ⟨by omega, ?_, ?_⟩
        · exact (siteZ4Norm_stepSiteZ4_le z p.1).trans (by omega)
        · exact (siteZ4Norm_stepSiteZ4_le z p.2).trans (by omega)
      · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact ⟨z, hze, by omega⟩
        · exact ⟨stepSiteZ4 z p.1, by rw [hπ_step, hze], siteZ4Norm_stepSiteZ4_le z p.1⟩
        · exact ⟨stepSiteZ4 z p.2, by rw [hπ_step, hze], siteZ4Norm_stepSiteZ4_le z p.2⟩
        · exact ⟨z, hze, by omega⟩
    · let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
      have hback : π (backSiteZ4 z γ) = backSite4 e.1 γ := by
        rw [backSite4_proj_of_step hπ_step, hze]
      have hnorm_p1 : siteZ4Norm (stepSiteZ4 (backSiteZ4 z γ) p.1) ≤ siteZ4Norm z + 1 := by
        dsimp only [p]
        split_ifs
        · exact siteZ4Norm_step_back_le z hγ.symm
        · rw [stepSiteZ4_backSiteZ4]; omega
      have hnorm_p2 : siteZ4Norm (stepSiteZ4 (backSiteZ4 z γ) p.2) ≤ siteZ4Norm z + 1 := by
        dsimp only [p]
        split_ifs
        · rw [stepSiteZ4_backSiteZ4]; omega
        · exact siteZ4Norm_step_back_le z hγ.symm
      refine ⟨backSiteZ4 z γ, hback, ?_, fun e' he' => ?_⟩
      · refine ⟨(siteZ4Norm_backSiteZ4_le z γ).trans (by omega),
          hnorm_p1.trans (by omega), hnorm_p2.trans (by omega)⟩
      · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact ⟨backSiteZ4 z γ, hback, siteZ4Norm_backSiteZ4_le z γ⟩
        · exact ⟨stepSiteZ4 (backSiteZ4 z γ) p.1, by rw [hπ_step, hback], hnorm_p1⟩
        · exact ⟨stepSiteZ4 (backSiteZ4 z γ) p.2, by rw [hπ_step, hback], hnorm_p2⟩
        · exact ⟨backSiteZ4 z γ, hback, siteZ4Norm_backSiteZ4_le z γ⟩
  have hdiff : ∀ e, e ∉ Bset → ∀ U u v,
      wilsonWeightedAction4 w (Function.update U e u) -
          wilsonWeightedAction4 w (Function.update U e v) =
        wilsonWeightedAction4 wCube (Function.update U e u) -
          wilsonWeightedAction4 wCube (Function.update U e v) := by
    intro e he U u v
    obtain ⟨z, hzK, hze, hinc⟩ := hinc_cube e he
    unfold wilsonWeightedAction4
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hmem : (x, p) ∈ incidentPlaqs4 e
    · obtain ⟨z₀, hz₀_eq, hz₀_cp, _⟩ := hinc (x, p) hmem
      let c₀ : CubeSite K := z4ToCube K z₀ hz₀_cp.1
      have hc₀_eq : cubeToZ4 K c₀ = z₀ := cubeToZ4_z4ToCube K z₀ hz₀_cp.1
      have hιc₀ : ιSite c₀ = x := by rw [hιSite, hc₀_eq]; exact hz₀_eq
      have hw1 : w x p = β := by
        rw [← hιc₀, hιSite]
        exact hw_cube c₀ p hp (by rwa [hc₀_eq])
      have hw2 : wCube x p = β := by
        have hex : ∃ c : CubeSite K, ιSite c = x ∧ isCubePlaq K (cubeToZ4 K c) p :=
          ⟨c₀, hιc₀, by rwa [hc₀_eq]⟩
        simp only [wCube, hex, ↓reduceIte]
      rw [hw1, hw2]
    · have he_not : e ∉ plaqLinks4 x p.1 p.2 := fun h =>
        hmem (mem_incidentPlaqs4_of_mem_plaqLinks4 hp h)
      have hhol : plaquetteHol4 (Function.update U e u) x p.1 p.2 =
          plaquetteHol4 (Function.update U e v) x p.1 p.2 :=
        plaquetteHol4_congr_plaqLinks4 fun l hl => by
          have hne : l ≠ e := fun h => he_not (h ▸ hl)
          simp [Function.update, hne]
      rw [hhol, sub_self, sub_self]
  let d : Link4 L T → ℝ := fun e =>
    if h : ∃ c : CubeSite K, ιSite c = e.1 then
      (siteZ4Norm (cubeToZ4 K (Classical.choose h)) : ℝ)
    else (K : ℝ)
  have hd_val : ∀ (z : SiteZ4) (hz : siteZ4Norm z ≤ K) (α : Fin 4),
      d (π z, α) = (siteZ4Norm z : ℝ) := fun z hz α => by
    let c : CubeSite K := z4ToCube K z hz
    have hc : ιSite c = π z := by rw [hιSite]; simp [c, cubeToZ4_z4ToCube K z hz]
    have hex : ∃ c' : CubeSite K, ιSite c' = π z := ⟨c, hc⟩
    have hch : Classical.choose hex = c := ιSite.injective ((Classical.choose_spec hex).trans hc.symm)
    dsimp only [d]
    simp only [hex, ↓reduceDIte, hch, c, cubeToZ4_z4ToCube K z hz]
  have hd_lip : ∀ e, e ∉ Bset → ∀ e', wilson4DChordalMatrix β e e' ≠ 0 → d e' ≤ d e + 1 := by
    intro e he e' hne
    obtain ⟨z, hzK, hze, hinc⟩ := hinc_cube e he
    have hde : d e = (siteZ4Norm z : ℝ) := by
      rcases e with ⟨x, α⟩
      dsimp only at hze
      rw [← hze, hd_val z (by omega) α]
    unfold wilson4DChordalMatrix at hne
    by_cases heq : e' = e
    · simp [heq] at hne
    · simp only [heq, ↓reduceIte] at hne
      have hsum_ne : (∑ qp ∈ incidentPlaqs4 e,
          if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) ≠ 0 :=
        right_ne_zero_of_mul hne
      obtain ⟨qp, hqp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have he'_mem : e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
        by_contra hnot; simp [hnot] at hterm
      obtain ⟨_, _, _, hlinks⟩ := hinc qp hqp
      obtain ⟨z', hz'_eq, hz'_le⟩ := hlinks e' he'_mem
      have hde' : d e' = (siteZ4Norm z' : ℝ) := by
        rcases e' with ⟨x', α'⟩
        dsimp only at hz'_eq
        rw [← hz'_eq, hd_val z' (by omega) α']
      rw [hde, hde']
      exact_mod_cast hz'_le
  have hD : ∀ e ∈ Bset, (K : ℝ) ≤ d e := by
    intro e he
    have hnot : ¬∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1 := (Finset.mem_filter.mp he).2
    dsimp only [d]
    split_ifs with hex
    · have hnorm_le : siteZ4Norm (cubeToZ4 K (Classical.choose hex)) ≤ K :=
        siteZ4Norm_cubeToZ4_le K _
      have hnotlt : ¬siteZ4Norm (cubeToZ4 K (Classical.choose hex)) < K := fun hlt =>
        hnot ⟨cubeToZ4 K (Classical.choose hex), hlt, Classical.choose_spec hex⟩
      have heqK : siteZ4Norm (cubeToZ4 K (Classical.choose hex)) = K := by omega
      exact_mod_cast heqK.ge
    · exact le_rfl
  let AR : Finset (Link4 L T) :=
    Finset.univ.image fun c : CubeLink R => (π (cubeToZ4 R c.1), c.2)
  have hAR_notB : ∀ e ∈ AR, e ∉ Bset := fun e he => by
    rcases Finset.mem_image.mp he with ⟨⟨c, α⟩, _, rfl⟩
    intro hB
    have hnot := (Finset.mem_filter.mp hB).2
    exact hnot ⟨cubeToZ4 R c, (siteZ4Norm_cubeToZ4_le R c).trans_lt hRK, rfl⟩
  have hF_pull_dep : ∀ U V : Config4 L T, (∀ e ∈ AR, U e = V e) →
      F (pullbackConfig π U) = F (pullbackConfig π V) := fun U V hUV =>
    hF_dep _ _ fun ⟨z, α⟩ hz => by
      dsimp only at hz
      let c : CubeLink R := (z4ToCube R z hz, α)
      have hc_mem : (π z, α) ∈ AR := Finset.mem_image.mpr
        ⟨c, Finset.mem_univ c, by simp [c, cubeToZ4_z4ToCube R z hz]⟩
      exact hUV (π z, α) hc_mem
  -- 1-sweep regularize `F ∘ pullbackConfig π` on `AR` (all inside `E \ Bset`, preserving BOTH expectations!)
  obtain ⟨F_reg, v_reg, hreg_meas, hreg_bd, hreg_lip, hv_le, hv_zero, hreg_S1, _, hreg_S2⟩ :=
    single_sweep_regularize_chordalLip
      (continuous_wilsonWeightedAction4 w).measurable (bounded_wilsonWeightedAction4 w)
      AR (fun e _ e' => wilson4DChordalMatrix_nonneg hβ_pos.le e e')
      (fun e _ => hasSingleLinkChordalTVBound_wilsonWeightedAction4 hL hT hw_le e)
      (hF_meas.comp (measurable_pullbackConfig π)) (fun U => hM_le _) hF_pull_dep
  have hS1_reg : gibbsExpect (wilsonWeightedAction4 w) F_reg =
      gibbsExpect (wilsonWeightedAction4 w) (fun U => F (pullbackConfig π U)) := hreg_S1
  have hS2_reg : gibbsExpect (wilsonWeightedAction4 wCube) F_reg =
      gibbsExpect (wilsonWeightedAction4 wCube) (fun U => F (pullbackConfig π U)) :=
    hreg_S2 (wilsonWeightedAction4 wCube) (continuous_wilsonWeightedAction4 wCube).measurable
      (bounded_wilsonWeightedAction4 wCube) (fun e he => hdiff e (hAR_notB e he))
  rw [← hS1_reg, ← hS2_reg]
  have hα_pos : 0 < 9 * β / 2 := by linarith
  have hα_lt : 9 * β / 2 < 1 := by linarith
  let lam : ℝ := -Real.log (9 * β / 2)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hcomp := singleLink_dobrushin_chordal_boundary_comparison
    (continuous_wilsonWeightedAction4 w).measurable (bounded_wilsonWeightedAction4 w)
    (continuous_wilsonWeightedAction4 wCube).measurable (bounded_wilsonWeightedAction4 wCube)
    Bset hdiff hα_pos hα_lt
    (wilson4DChordalMatrix_nonneg hβ_pos.le) (wilson4DChordalMatrix_diag β)
    (fun e _ F' v' _ _ hFl => singleLinkCond_wilsonWeightedAction4_chordalLip hL hT hw_le e hFl)
    (fun e _ => by have h := wilson4DChordalMatrix_row_sum_le hβ_pos.le e; linarith)
    hd_lip hD hreg_meas ⟨max M 0, hreg_bd⟩ hreg_lip
  have hpref : ∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e' ≤
      (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) * Real.exp (lam * (R : ℝ)) := by
    have hstep1 : ∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e' ≤
        Real.exp (lam * (R : ℝ)) * Real.exp lam * ∑ e' : Link4 L T, v_reg e' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e' _ => ?_
      by_cases hv0 : v_reg e' = 0
      · simp [hv0]
      · have hex : ∃ e ∈ AR, wilson4DChordalMatrix β e e' ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hv0 (hv_zero e' hnot)
        rcases hex with ⟨e, heAR, hne⟩
        have hde_le : d e ≤ (R : ℝ) := by
          rcases Finset.mem_image.mp heAR with ⟨⟨c, α⟩, _, rfl⟩
          have hcR := siteZ4Norm_cubeToZ4_le R c
          rw [hd_val (cubeToZ4 R c) (by omega) α]
          exact_mod_cast hcR
        have hde'_le : d e' ≤ (R : ℝ) + 1 :=
          (hd_lip e (hAR_notB e heAR) e' hne).trans (by linarith)
        refine mul_le_mul_of_nonneg_right ?_ (hreg_lip.1 e')
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith
    have hAR_card : (AR.card : ℝ) ≤ (Fintype.card (CubeLink R) : ℝ) := by
      have hcard : AR.card ≤ Fintype.card (CubeLink R) :=
        Finset.card_image_le.trans (le_of_eq Finset.card_univ)
      exact_mod_cast hcard
    have hstep2 : ∑ e' : Link4 L T, v_reg e' ≤
        2 * max M 0 * (Fintype.card (CubeLink R) : ℝ) * (9 * β / 2) := by
      calc
        ∑ e' : Link4 L T, v_reg e'
            ≤ ∑ e' : Link4 L T, 2 * max M 0 * ∑ e ∈ AR, wilson4DChordalMatrix β e e' :=
              Finset.sum_le_sum fun e' _ => hv_le e'
        _ = 2 * max M 0 * ∑ e ∈ AR, ∑ e' : Link4 L T, wilson4DChordalMatrix β e e' := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 2 * max M 0 * ∑ _e ∈ AR, (9 * β / 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
              have h := wilson4DChordalMatrix_row_sum_le hβ_pos.le e; linarith
        _ = 2 * max M 0 * (AR.card : ℝ) * (9 * β / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * max M 0 * (Fintype.card (CubeLink R) : ℝ) * (9 * β / 2) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hAR_card (by positivity)) (by linarith)
    have hexp_lam : Real.exp lam = (9 * β / 2)⁻¹ := by
      dsimp only [lam]; rw [Real.exp_neg, Real.exp_log hα_pos]
    calc
      ∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e'
          ≤ Real.exp (lam * (R : ℝ)) * Real.exp lam * ∑ e' : Link4 L T, v_reg e' := hstep1
      _ ≤ Real.exp (lam * (R : ℝ)) * Real.exp lam *
            (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ) * (9 * β / 2)) :=
            mul_le_mul_of_nonneg_left hstep2 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) * Real.exp (lam * (R : ℝ)) := by
            rw [hexp_lam]; field_simp [ne_of_gt hα_pos]
  calc
    |gibbsExpect (wilsonWeightedAction4 w) F_reg - gibbsExpect (wilsonWeightedAction4 wCube) F_reg|
        ≤ 2 * (∑ e' : Link4 L T, Real.exp (lam * d e') * v_reg e') * Real.exp (-lam * (K : ℝ)) := hcomp
    _ ≤ 2 * ((2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) * Real.exp (lam * (R : ℝ))) *
          Real.exp (-lam * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref (by norm_num))
            (Real.exp_pos _).le
    _ = (4 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
          Real.exp (-lam * ((K : ℝ) - (R : ℝ))) := by
          have h1 : 2 * ((2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) * Real.exp (lam * (R : ℝ))) *
              Real.exp (-lam * (K : ℝ)) =
            (4 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
              (Real.exp (lam * (R : ℝ)) * Real.exp (-lam * (K : ℝ))) := by ring
          rw [h1, ← Real.exp_add]
          congr 2; ring

/-- Periodic 4D box expectation vs. free-boundary cube expectation bound for `0 < β < 2 / 9`. -/
theorem wilsonPeriodic_cube_comparison_2_9 (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    {K R : ℕ} (hRK : R < K) (hKL : 2 * K + 1 ≤ L) (hKT : 2 * K + 1 ≤ T)
    {F : ConfigZ4 → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V) :
    |wilsonExpect4 L T β (fun U => F (pullbackConfig (projPeriodic L T) U)) -
        wilsonCubeExpect K β F| ≤
      (4 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp (-(-Real.log (9 * β / 2)) * ((K : ℝ) - (R : ℝ))) := by
  rw [wilsonExpect4_eq_gibbsExpect, wilsonAction4_eq_weighted]
  refine wilsonWeighted_cube_comparison_2_9 (by omega) (by omega) hβ_pos hβ_lt hRK
    (stepSite4_projPeriodic L T) ?_ (fun _ _ => by rw [abs_of_pos hβ_pos]) (fun _ _ _ _ => rfl)
    hF_meas hF_bd hF_dep
  intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb heq
  have ⟨ha0, ha1, ha2, ha3⟩ := (siteZ4Norm_le_iff (a0, a1, a2, a3) K).mp ha
  have ⟨hb0, hb1, hb2, hb3⟩ := (siteZ4Norm_le_iff (b0, b1, b2, b3) K).mp hb
  simp only [projPeriodic, Prod.mk.injEq] at heq
  exact Prod.ext (intModFin_inj_on_ball hKL ha0 hb0 heq.1)
    (Prod.ext (intModFin_inj_on_ball hKL ha1 hb1 heq.2.1)
      (Prod.ext (intModFin_inj_on_ball hKL ha2 hb2 heq.2.2.1)
        (intModFin_inj_on_ball hKT ha3 hb3 heq.2.2.2)))

/-- Open-time 4D slab expectation vs. free-boundary cube expectation bound for `0 < β < 2 / 9`. -/
theorem wilsonOpen_cube_comparison_2_9 (L M : ℕ) [NeZero L] [NeZero (2 * M)]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    {K R : ℕ} (hRK : R < K) (hKL : 2 * K + 1 ≤ L) (hKM : K + 2 ≤ M)
    {F : ConfigZ4 → ℝ} (hF_meas : Measurable F) {MF : ℝ} (hF_bd : ∀ U, |F U| ≤ MF)
    (hF_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V) :
    |wilsonOpenExpect4 L M β (fun U => F (pullbackConfig (projShifted L M) U)) -
        wilsonCubeExpect K β F| ≤
      (4 * max MF 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp (-(-Real.log (9 * β / 2)) * ((K : ℝ) - (R : ℝ))) := by
  rw [wilsonOpenExpect4_eq_gibbsExpect, wilsonOpenAction4_eq_weighted]
  refine wilsonWeighted_cube_comparison_2_9 (by omega) (by omega) hβ_pos hβ_lt hRK
    (stepSite4_projShifted L M) ?_ ?_ ?_ hF_meas hF_bd hF_dep
  · intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb heq
    have ⟨ha0, ha1, ha2, ha3⟩ := (siteZ4Norm_le_iff (a0, a1, a2, a3) K).mp ha
    have ⟨hb0, hb1, hb2, hb3⟩ := (siteZ4Norm_le_iff (b0, b1, b2, b3) K).mp hb
    simp only [projShifted, Prod.mk.injEq] at heq
    exact Prod.ext (intModFin_inj_on_ball hKL ha0 hb0 heq.1)
      (Prod.ext (intModFin_inj_on_ball hKL ha1 hb1 heq.2.1)
        (Prod.ext (intModFin_inj_on_ball hKL ha2 hb2 heq.2.2.1)
          (intModFin_shift_inj_on_ball (by omega) ha3 hb3 heq.2.2.2)))
  · intro x p
    split_ifs
    · rw [abs_of_pos hβ_pos]
    · rw [abs_zero]; exact hβ_pos.le
  · intro c p _ _
    have ht_norm : (cubeToZ4 K c).2.2.2.natAbs ≤ K :=
      ((siteZ4Norm_le_iff _ K).mp (siteZ4Norm_cubeToZ4_le K c)).2.2.2
    have hlt_open : (projShifted L M (cubeToZ4 K c)).2.2.2.val < 2 * M - 1 := by
      dsimp only [projShifted, intModFin]
      have hnn : 0 ≤ (cubeToZ4 K c).2.2.2 + (M : ℤ) := by omega
      have hlt : (cubeToZ4 K c).2.2.2 + (M : ℤ) < ((2 * M : ℕ) : ℤ) := by omega
      rw [Int.emod_eq_of_lt hnn hlt]
      omega
    simp [hlt_open]

/-! ### Infinite-Volume Thermodynamic Limit & Genuine Hilbert-Space Mass Gap (`0 < β < 2 / 9`) -/

lemma cauchySeq_wilsonCubeExpect_2_9 {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    CauchySeq (fun K => wilsonCubeExpect K β F) := by
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  let lam : ℝ := -Real.log (9 * β / 2)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let C0 : ℝ := 4 * max MF 0 * (Fintype.card (CubeLink R) : ℝ)
  have hC0_nn : 0 ≤ C0 := by positivity
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun K : ℕ => 2 * C0 * Real.exp (-lam * ((K : ℝ) - (R : ℝ))))
      atTop (nhds 0) := by
    have h1 : (fun K : ℕ => 2 * C0 * Real.exp (-lam * ((K : ℝ) - (R : ℝ)))) =
        fun K : ℕ => (2 * C0 * Real.exp (lam * (R : ℝ))) * (Real.exp (-lam)) ^ K := by
      funext K
      rw [← Real.exp_natCast_mul, mul_assoc (2 * C0), ← Real.exp_add]
      congr 2; ring
    rw [h1]
    have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul
        (2 * C0 * Real.exp (lam * (R : ℝ)))
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend ε hε
  refine ⟨max N₀ (R + 1), fun m hm n hn => ?_⟩
  have hmR : R < m := by omega
  have hnR : R < n := by omega
  let Lbig : ℕ := 2 * max m n + 1
  have : NeZero Lbig := ⟨by dsimp only [Lbig]; omega⟩
  have hbm := wilsonPeriodic_cube_comparison_2_9 Lbig Lbig hβ.1 hβ.2 hmR
    (by dsimp only [Lbig]; omega) (by dsimp only [Lbig]; omega) hFm hFb hFd
  have hbn := wilsonPeriodic_cube_comparison_2_9 Lbig Lbig hβ.1 hβ.2 hnR
    (by dsimp only [Lbig]; omega) (by dsimp only [Lbig]; omega) hFm hFb hFd
  have hmin_ge : N₀ ≤ min m n := by omega
  have hexp_m : Real.exp (-lam * ((m : ℝ) - (R : ℝ))) ≤
      Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : ((min m n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m n
    nlinarith
  have hexp_n : Real.exp (-lam * ((n : ℝ) - (R : ℝ))) ≤
      Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : ((min m n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right m n
    nlinarith
  have hbound_eps : 2 * C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) < ε := by
    have h := hN₀ (min m n) hmin_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  rw [Real.dist_eq]
  let eBig : ℝ :=
    wilsonExpect4 Lbig Lbig β (fun U => F (pullbackConfig (projPeriodic Lbig Lbig) U))
  calc
    |wilsonCubeExpect m β F - wilsonCubeExpect n β F|
        ≤ |wilsonCubeExpect m β F - eBig| + |eBig - wilsonCubeExpect n β F| := abs_sub_le _ _ _
    _ = |eBig - wilsonCubeExpect m β F| + |eBig - wilsonCubeExpect n β F| := by
          rw [abs_sub_comm (wilsonCubeExpect m β F)]
    _ ≤ C0 * Real.exp (-lam * ((m : ℝ) - (R : ℝ))) +
        C0 * Real.exp (-lam * ((n : ℝ) - (R : ℝ))) := add_le_add hbm hbn
    _ ≤ C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) +
        C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_m hC0_nn)
            (mul_le_mul_of_nonneg_left hexp_n hC0_nn)
    _ = 2 * C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) := by ring
    _ < ε := hbound_eps

/-- **Infinite-Volume 4D `SU(2)` Wilson Gibbs Expectation for `0 < β < 2 / 9`**,
defined as the unique thermodynamic limit of finite-box expectations. -/
def wilson4DInfExpect_2_9 (β : ℝ) (hβ : 0 < β ∧ β < 2 / 9) (F : ConfigZ4 → ℝ) : ℝ := by
  classical
  exact if hF : IsLocalObs4 F then
    Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_wilsonCubeExpect_2_9 hβ hF))
  else 0

lemma wilson4DInfExpect_2_9_tendsto_cube {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    Tendsto (fun K => wilsonCubeExpect K β F) atTop (nhds (wilson4DInfExpect_2_9 β hβ F)) := by
  classical
  unfold wilson4DInfExpect_2_9
  simp only [hF, ↓reduceDIte]
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_wilsonCubeExpect_2_9 hβ hF))

/-- **Existence & Boundary-Condition Independence of the Infinite-Volume 4D `SU(2)` Thermodynamic
Limit for `0 < β < 2 / 9`**: periodic boxes, open-time slabs, and free-boundary cubes ALL converge
to the EXACT SAME infinite-volume expectation `wilson4DInfExpect_2_9 β hβ F`! -/
theorem wilson4D_infinite_volume_exists_2_9 {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    Tendsto (fun N : ℕ => wilsonPeriodicBoxExpect N β F)
      atTop (nhds (wilson4DInfExpect_2_9 β hβ F)) ∧
    Tendsto (fun N : ℕ => wilsonOpenBoxExpect N β F)
      atTop (nhds (wilson4DInfExpect_2_9 β hβ F)) := by
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  have hFloc : IsLocalObs4 F := ⟨R, MF, hFm, hFb, hFd⟩
  have hcube := wilson4DInfExpect_2_9_tendsto_cube hβ hFloc
  let lam : ℝ := -Real.log (9 * β / 2)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let C0 : ℝ := 4 * max MF 0 * (Fintype.card (CubeLink R) : ℝ)
  have hdiff_zero : Tendsto (fun N : ℕ => C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ))))
      atTop (nhds 0) := by
    have h1 : (fun N : ℕ => C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ)))) =
        fun N : ℕ => (C0 * Real.exp (lam * (R : ℝ))) * (Real.exp (-lam)) ^ N := by
      funext N
      rw [← Real.exp_natCast_mul, mul_assoc C0, ← Real.exp_add]
      congr 2; ring
    rw [h1]
    have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul
        (C0 * Real.exp (lam * (R : ℝ)))
  constructor
  · rw [Metric.tendsto_atTop] at hcube hdiff_zero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcube (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdiff_zero (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) (R + 1), fun N hN => ?_⟩
    have hNR : R < N := by omega
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hcomp : |wilsonPeriodicBoxExpect N β F - wilsonCubeExpect N β F| ≤
        C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ))) :=
      wilsonPeriodic_cube_comparison_2_9 (2 * N + 3) (2 * (N + 2)) hβ.1 hβ.2 hNR
        (by omega) (by omega) hFm hFb hFd
    have hc1 := hN₁ N (by omega)
    have hc2 := hN₂ N (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc2
    rw [Real.dist_eq] at hc1 ⊢
    calc
      |wilsonPeriodicBoxExpect N β F - wilson4DInfExpect_2_9 β hβ F|
          ≤ |wilsonPeriodicBoxExpect N β F - wilsonCubeExpect N β F| +
            |wilsonCubeExpect N β F - wilson4DInfExpect_2_9 β hβ F| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hcomp hc2) hc1
      _ = ε := add_halves ε
  · rw [Metric.tendsto_atTop] at hcube hdiff_zero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcube (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdiff_zero (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) (R + 1), fun N hN => ?_⟩
    have hNR : R < N := by omega
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hcomp : |wilsonOpenBoxExpect N β F - wilsonCubeExpect N β F| ≤
        C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ))) :=
      wilsonOpen_cube_comparison_2_9 (2 * N + 3) (N + 2) hβ.1 hβ.2 hNR
        (by omega) (by omega) hFm hFb hFd
    have hc1 := hN₁ N (by omega)
    have hc2 := hN₂ N (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc2
    rw [Real.dist_eq] at hc1 ⊢
    calc
      |wilsonOpenBoxExpect N β F - wilson4DInfExpect_2_9 β hβ F|
          ≤ |wilsonOpenBoxExpect N β F - wilsonCubeExpect N β F| +
            |wilsonCubeExpect N β F - wilson4DInfExpect_2_9 β hβ F| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hcomp hc2) hc1
      _ = ε := add_halves ε

lemma wilson4DInfExpect_2_9_const {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9) (c : ℝ) :
    wilson4DInfExpect_2_9 β hβ (fun _ => c) = c := by
  have h1 := (wilson4D_infinite_volume_exists_2_9 hβ (isLocalObs4_const c)).1
  have hconst : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun _ => c)) = fun _ => c := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    rw [wilsonExpect4_eq_gibbsExpect]
    exact gibbsExpect_const (continuous_wilsonAction4 β).measurable
      (by rw [wilsonAction4_eq_weighted]; exact bounded_wilsonWeightedAction4 _) c
  rw [hconst] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma wilson4DInfExpect_2_9_add {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G) :
    wilson4DInfExpect_2_9 β hβ (fun U => F U + G U) =
      wilson4DInfExpect_2_9 β hβ F + wilson4DInfExpect_2_9 β hβ G := by
  have hlimFG := (wilson4D_infinite_volume_exists_2_9 hβ (isLocalObs4_add hF hG)).1
  have hlimF := (wilson4D_infinite_volume_exists_2_9 hβ hF).1
  have hlimG := (wilson4D_infinite_volume_exists_2_9 hβ hG).1
  rcases hF with ⟨_, MF, hFm, hFb, _⟩
  rcases hG with ⟨_, MG, hGm, hGb, _⟩
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => F U + G U)) =
      fun N : ℕ => wilsonPeriodicBoxExpect N β F + wilsonPeriodicBoxExpect N β G := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    rw [wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
    exact gibbsExpect_add (continuous_wilsonAction4 β).measurable
      (by rw [wilsonAction4_eq_weighted]; exact bounded_wilsonWeightedAction4 _)
      (hFm.comp (measurable_pullbackConfig _)) ⟨MF, fun _ => hFb _⟩
      (hGm.comp (measurable_pullbackConfig _)) ⟨MG, fun _ => hGb _⟩
  rw [heq] at hlimFG
  exact tendsto_nhds_unique hlimFG (hlimF.add hlimG)

lemma wilson4DInfExpect_2_9_const_mul {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9) (c : ℝ)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect_2_9 β hβ (fun U => c * F U) = c * wilson4DInfExpect_2_9 β hβ F := by
  have hlimcF := (wilson4D_infinite_volume_exists_2_9 hβ (isLocalObs4_const_mul c hF)).1
  have hlimF := (wilson4D_infinite_volume_exists_2_9 hβ hF).1
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => c * F U)) =
      fun N : ℕ => c * wilsonPeriodicBoxExpect N β F := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    rw [wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
    exact gibbsExpect_const_mul c
  rw [heq] at hlimcF
  exact tendsto_nhds_unique hlimcF (hlimF.const_mul c)

lemma abs_wilson4DInfExpect_2_9_le {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    |wilson4DInfExpect_2_9 β hβ F| ≤ M := by
  have hlim := (wilson4D_infinite_volume_exists_2_9 hβ hF).1
  rcases hF with ⟨_, _, hFm, _, _⟩
  refine le_of_tendsto hlim.abs (Filter.Eventually.of_forall fun N => ?_)
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  rw [wilsonExpect4_eq_gibbsExpect]
  exact abs_gibbsExpect_le (continuous_wilsonAction4 β).measurable
    (by rw [wilsonAction4_eq_weighted]; exact bounded_wilsonWeightedAction4 _)
    (hFm.comp (measurable_pullbackConfig _)) (fun U => hM _)

lemma wilson4DInfExpect_2_9_timeShift {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9) (k : ℤ)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect_2_9 β hβ (fun U => F (timeShiftZ4 k U)) = wilson4DInfExpect_2_9 β hβ F := by
  have hlim1 := (wilson4D_infinite_volume_exists_2_9 hβ (isLocalObs4_timeShiftZ4 k hF)).1
  have hlim2 := (wilson4D_infinite_volume_exists_2_9 hβ hF).1
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => F (timeShiftZ4 k U))) =
      fun N : ℕ => wilsonPeriodicBoxExpect N β F := by
    funext N
    unfold wilsonPeriodicBoxExpect
    dsimp only
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hpull : (fun U : Config4 (2 * N + 3) (2 * (N + 2)) =>
        F (timeShiftZ4 k (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))) =
        fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) (timeShift4 k U)) := by
      funext U; rw [pullbackConfig_timeShift4]
    rw [hpull]
    exact wilsonExpect4_timeShift4 (2 * N + 3) (2 * (N + 2)) β k
      (fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

lemma wilson4DInfExpect_2_9_thetaSite {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect_2_9 β hβ (fun U => F (thetaSiteZ4 U)) = wilson4DInfExpect_2_9 β hβ F := by
  have hlim1 := (wilson4D_infinite_volume_exists_2_9 hβ (isLocalObs4_thetaSiteZ4 hF)).1
  have hlim2 := (wilson4D_infinite_volume_exists_2_9 hβ hF).1
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => F (thetaSiteZ4 U))) =
      fun N : ℕ => wilsonPeriodicBoxExpect N β F := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hM : 1 ≤ N + 2 := by omega
    have hpull : (fun U : Config4 (2 * N + 3) (2 * (N + 2)) =>
        F (thetaSiteZ4 (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))) =
        fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2)))
          (thetaLinkSite hM U)) := by
      funext U; rw [pullbackConfig_thetaLinkSite hM]
    rw [hpull]
    have hmp := measurePreserving_linkTimeReflect (L := 2 * N + 3) (T := 2 * (N + 2))
      (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)
    unfold wilsonExpect4
    congr 1
    have hcomp := hmp.integral_comp'
      (g := fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U) *
        wilsonWeight4 β U)
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hact : wilsonAction4 β (thetaLinkSite hM U) = wilsonAction4 β U :=
      wilsonAction4_linkTimeReflect (thetaSite_involutive hM) (thetaSite_step hM) β U
    change F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) (thetaLinkSite hM U)) *
        Real.exp (wilsonAction4 β U) =
      F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) (thetaLinkSite hM U)) *
        Real.exp (wilsonAction4 β (thetaLinkSite hM U))
    rw [hact]
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

lemma wilson4DInfExpect_2_9_site_rp {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V) :
    0 ≤ wilson4DInfExpect_2_9 β hβ (fun U => F (thetaSiteZ4 U) * F U) := by
  have hprod : IsLocalObs4 (fun U => F (thetaSiteZ4 U) * F U) :=
    isLocalObs4_mul (isLocalObs4_thetaSiteZ4 hF) hF
  have hlim := (wilson4D_infinite_volume_exists_2_9 hβ hprod).1
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  refine ge_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  refine ⟨R, fun N hN => ?_⟩
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hM : 1 ≤ N + 2 := by omega
  let π := projPeriodic (2 * N + 3) (2 * (N + 2))
  let Fbox : Config4 (2 * N + 3) (2 * (N + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaSiteZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkSite hM U) := by
    funext U
    dsimp only [Fbox]
    rw [pullbackConfig_thetaLinkSite hM, mul_comm]
  rw [hfun]
  refine wilson4D_site_reflection_positive (2 * N + 3) (N + 2) hM β
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_
  intro U V hUV
  dsimp only [Fbox]
  let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
  have h1 : F (pullbackConfig π U) = F W :=
    hF_pos _ _ fun e he => by simp [W, he]
  have h2 : F W = F (pullbackConfig π V) := by
    refine hFd _ _ fun ⟨z, α⟩ hz => ?_
    dsimp only at hz
    by_cases ht : 0 ≤ z.2.2.2
    · simp only [W, ht, ↓reduceIte, pullbackConfig]
      refine hUV (π z, α) ?_
      have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
      have ht_val : (π z).2.2.2.val < N + 2 := by
        dsimp only [π, projPeriodic, intModFin]
        have hlt : z.2.2.2 < ((2 * (N + 2) : ℕ) : ℤ) := by omega
        rw [Int.emod_eq_of_lt ht hlt]
        omega
      dsimp only [isSiteNegLink]
      omega
    · simp only [W, ht, ↓reduceIte]
  exact h1.trans h2

lemma wilson4DInfExpect_2_9_link_rp {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hF_ginv : ∀ g U, F (gaugeTransformZ4 g U) = F U) :
    0 ≤ wilson4DInfExpect_2_9 β hβ (fun U => F (thetaLinkZ4 U) * F U) := by
  have hprod : IsLocalObs4 (fun U => F (thetaLinkZ4 U) * F U) :=
    isLocalObs4_mul (isLocalObs4_thetaLinkZ4 hF) hF
  have hlim := (wilson4D_infinite_volume_exists_2_9 hβ hprod).2
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  refine ge_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  refine ⟨R, fun N hN => ?_⟩
  unfold wilsonOpenBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hM : 1 ≤ N + 2 := by omega
  let π := projShifted (2 * N + 3) (N + 2)
  let Fbox : Config4 (2 * N + 3) (2 * (N + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaLinkZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkPlane hM U) := by
    funext U
    dsimp only [Fbox]
    rw [pullbackConfig_thetaLinkPlane hM, mul_comm]
  rw [hfun]
  refine wilson4D_link_reflection_positive (2 * N + 3) (N + 2) hM hβ.1.le
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_ ?_
  · intro U V hUV
    dsimp only [Fbox]
    let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
    have h1 : F (pullbackConfig π U) = F W :=
      hF_pos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (pullbackConfig π V) := by
      refine hFd _ _ fun ⟨z, α⟩ hz => ?_
      dsimp only at hz
      by_cases ht : 0 ≤ z.2.2.2
      · simp only [W, ht, ↓reduceIte, pullbackConfig]
        refine hUV (π z, α) ?_
        have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
        have ht_val : N + 2 ≤ (π z).2.2.2.val ∧ (π z).2.2.2.val < 2 * (N + 2) - 1 := by
          dsimp only [π, projShifted, intModFin]
          have hnn : 0 ≤ z.2.2.2 + ((N + 2 : ℕ) : ℤ) := by omega
          have hlt : z.2.2.2 + ((N + 2 : ℕ) : ℤ) < ((2 * (N + 2) : ℕ) : ℤ) := by omega
          rw [Int.emod_eq_of_lt hnn hlt]
          omega
        by_cases hα : α.val < 3
        · exact Or.inl ⟨hα, ht_val.1⟩
        · exact Or.inr ⟨hα, ht_val.1, ht_val.2⟩
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  · intro g U
    dsimp only [Fbox]
    rw [pullbackConfig_gaugeTransform4 (stepSite4_projShifted (2 * N + 3) (N + 2)), hF_ginv]

/-- Infinite-volume connected Euclidean time correlation exponential decay at uniform rate
`Δ(β) = -log(9 β / 2) > 0` for all `0 < β < 2 / 9`. -/
lemma wilson4DInfExpect_2_9_time_cov_decay {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9)
    {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hG_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → G U = G V) :
    ∃ C : ℝ, ∀ k : ℕ,
      |wilson4DInfExpect_2_9 β hβ (fun U => F (thetaSiteZ4 U) * G (timeShiftZ4 (k : ℤ) U)) -
          wilson4DInfExpect_2_9 β hβ F * wilson4DInfExpect_2_9 β hβ G| ≤
        C * Real.exp (-(-Real.log (9 * β / 2)) * (k : ℝ)) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  have hFloc : IsLocalObs4 F := ⟨RF, MF, hFm, hFb, hFd⟩
  have hGloc : IsLocalObs4 G := ⟨RG, MG, hGm, hGb, hGd⟩
  let lam : ℝ := -Real.log (9 * β / 2)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  refine ⟨4 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ) * (2 * max MG 0), fun k => ?_⟩
  let Fth : ConfigZ4 → ℝ := fun U => F (thetaSiteZ4 U)
  let Gsh : ConfigZ4 → ℝ := fun U => G (timeShiftZ4 (k : ℤ) U)
  have hFth_loc : IsLocalObs4 Fth := isLocalObs4_thetaSiteZ4 hFloc
  have hGsh_loc : IsLocalObs4 Gsh := isLocalObs4_timeShiftZ4 (k : ℤ) hGloc
  have hlim_prod := (wilson4D_infinite_volume_exists_2_9 hβ (isLocalObs4_mul hFth_loc hGsh_loc)).1
  have hlim_Fth := (wilson4D_infinite_volume_exists_2_9 hβ hFth_loc).1
  have hlim_Gsh := (wilson4D_infinite_volume_exists_2_9 hβ hGsh_loc).1
  rw [wilson4DInfExpect_2_9_thetaSite hβ hFloc] at hlim_Fth
  rw [wilson4DInfExpect_2_9_timeShift hβ (k : ℤ) hGloc] at hlim_Gsh
  have hlim_cov :
      Tendsto (fun N : ℕ =>
          |wilsonPeriodicBoxExpect N β (fun U => Fth U * Gsh U) -
            wilsonPeriodicBoxExpect N β Fth * wilsonPeriodicBoxExpect N β Gsh|)
        atTop
        (nhds |wilson4DInfExpect_2_9 β hβ (fun U => Fth U * Gsh U) -
          wilson4DInfExpect_2_9 β hβ F * wilson4DInfExpect_2_9 β hβ G|) :=
    (hlim_prod.sub (hlim_Fth.mul hlim_Gsh)).abs
  refine le_of_tendsto hlim_cov ?_
  rw [Filter.eventually_atTop]
  refine ⟨RF + RG + k + 2, fun N hN => ?_⟩
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  let L := 2 * N + 3
  let T := 2 * (N + 2)
  let π := projPeriodic L T
  let Fbox : Config4 L T → ℝ := fun U => Fth (pullbackConfig π U)
  let Gbox : Config4 L T → ℝ := fun U => Gsh (pullbackConfig π U)
  change |wilsonCov4 L T β Fbox Gbox| ≤ _
  let A : Finset (Link4 L T) :=
    (Finset.univ.filter fun c : CubeLink (RF + 1) => (cubeToZ4 (RF + 1) c.1).2.2.2 ≤ 0).image
      fun c => (π (cubeToZ4 (RF + 1) c.1), c.2)
  let B : Finset (Link4 L T) :=
    (Finset.univ.filter fun c : CubeLink RG => 0 ≤ (cubeToZ4 RG c.1).2.2.2).image
      fun c =>
        let z := cubeToZ4 RG c.1
        (π (z.1, z.2.1, z.2.2.1, z.2.2.2 + (k : ℤ)), c.2)
  have hA : A.Nonempty := by
    let z0 : SiteZ4 := (0, 0, 0, 0)
    have hz0 : siteZ4Norm z0 ≤ RF + 1 := by simp [siteZ4Norm, z0]
    let c0 : CubeLink (RF + 1) := (z4ToCube (RF + 1) z0 hz0, 0)
    refine ⟨(π (cubeToZ4 (RF + 1) c0.1), c0.2), Finset.mem_image.mpr ⟨c0, ?_, rfl⟩⟩
    simp [c0, cubeToZ4_z4ToCube (RF + 1) z0 hz0, z0]
  have hB : B.Nonempty := by
    let z0 : SiteZ4 := (0, 0, 0, 0)
    have hz0 : siteZ4Norm z0 ≤ RG := by simp [siteZ4Norm, z0]
    let c0 : CubeLink RG := (z4ToCube RG z0 hz0, 0)
    refine ⟨(π (0, 0, 0, (0 : ℤ) + (k : ℤ)), (0 : Fin 4)), Finset.mem_image.mpr ⟨c0, ?_, ?_⟩⟩
    · simp [c0, cubeToZ4_z4ToCube RG z0 hz0, z0]
    · simp [c0, cubeToZ4_z4ToCube RG z0 hz0, z0]
  have hFbox_dep : ∀ U V : Config4 L T, (∀ e ∈ A, U e = V e) → Fbox U = Fbox V := by
    intro U V hUV
    dsimp only [Fbox, Fth]
    let W : ConfigZ4 := fun e =>
      if 0 ≤ e.1.2.2.2 then thetaSiteZ4 (pullbackConfig π U) e
      else thetaSiteZ4 (pullbackConfig π V) e
    have h1 : F (thetaSiteZ4 (pullbackConfig π U)) = F W :=
      hF_pos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (thetaSiteZ4 (pullbackConfig π V)) := by
      refine hFd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ hz => ?_
      have ⟨h0, h1', h2', h3⟩ := (siteZ4Norm_le_iff (x0, x1, x2, t) RF).mp hz
      dsimp only at h0 h1' h2' h3
      by_cases ht : 0 ≤ t
      · simp only [W, ht, ↓reduceIte, thetaSiteZ4, pullbackConfig]
        by_cases hμ : μ.val < 3
        · simp only [hμ, ↓reduceIte]
          let z' : SiteZ4 := (x0, x1, x2, -t)
          have hz' : siteZ4Norm z' ≤ RF + 1 := by
            rw [siteZ4Norm_le_iff]; dsimp only [z']; exact ⟨by omega, by omega, by omega, by omega⟩
          let c' : CubeLink (RF + 1) := (z4ToCube (RF + 1) z' hz', μ)
          have hc'_mem : (π z', μ) ∈ A := by
            refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
                cubeToZ4_z4ToCube (RF + 1) z' hz', z']
              omega
            · simp [c', cubeToZ4_z4ToCube (RF + 1) z' hz']
          exact hUV (π z', μ) hc'_mem
        · simp only [hμ, ↓reduceIte]
          congr 1
          let z' : SiteZ4 := (x0, x1, x2, -(t + 1))
          have hz' : siteZ4Norm z' ≤ RF + 1 := by
            rw [siteZ4Norm_le_iff]; dsimp only [z']; exact ⟨by omega, by omega, by omega, by omega⟩
          let c' : CubeLink (RF + 1) := (z4ToCube (RF + 1) z' hz', 3)
          have hc'_mem : (π z', 3) ∈ A := by
            refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
                cubeToZ4_z4ToCube (RF + 1) z' hz', z']
              omega
            · simp [c', cubeToZ4_z4ToCube (RF + 1) z' hz']
          exact hUV (π z', 3) hc'_mem
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  have hGbox_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → Gbox U = Gbox V := by
    intro U V hUV
    dsimp only [Gbox, Gsh]
    let W : ConfigZ4 := fun e =>
      if 0 ≤ e.1.2.2.2 then timeShiftZ4 (k : ℤ) (pullbackConfig π U) e
      else timeShiftZ4 (k : ℤ) (pullbackConfig π V) e
    have h1 : G (timeShiftZ4 (k : ℤ) (pullbackConfig π U)) = G W :=
      hG_pos _ _ fun e he => by simp [W, he]
    have h2 : G W = G (timeShiftZ4 (k : ℤ) (pullbackConfig π V)) := by
      refine hGd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ hz => ?_
      dsimp only at hz
      by_cases ht : 0 ≤ t
      · simp only [W, ht, ↓reduceIte, timeShiftZ4, pullbackConfig]
        let c' : CubeLink RG := (z4ToCube RG (x0, x1, x2, t) hz, μ)
        have hc'_mem : (π (x0, x1, x2, t + (k : ℤ)), μ) ∈ B := by
          refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
              cubeToZ4_z4ToCube RG (x0, x1, x2, t) hz]
            exact ht
          · simp [c', cubeToZ4_z4ToCube RG (x0, x1, x2, t) hz]
        exact hUV _ hc'_mem
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  have hFbox_bd : ∀ U : Config4 L T, |Fbox U| ≤ max MF 0 := fun U =>
    (hFb _).trans (le_max_left _ _)
  have hGbox_bd : ∀ U : Config4 L T, |Gbox U| ≤ max MG 0 := fun U =>
    (hGb _).trans (le_max_left _ _)
  have hoscG : ∀ U V : Config4 L T, |Gbox U - Gbox V| ≤ 2 * max MG 0 := fun U V => by
    calc
      |Gbox U - Gbox V| ≤ |Gbox U| + |Gbox V| := abs_sub _ _
      _ ≤ max MG 0 + max MG 0 := add_le_add (hGbox_bd U) (hGbox_bd V)
      _ = 2 * max MG 0 := by ring
  have hdec := wilson4D_measurable_decay_2_9 L T (by dsimp only [L]; omega) (by dsimp only [T]; omega)
    hβ.1 hβ.2 A B hA hB
    (hFm.comp (measurable_thetaSiteZ4.comp (measurable_pullbackConfig π))) hFbox_bd hFbox_dep
    (hGm.comp ((measurable_timeShiftZ4 (k : ℤ)).comp (measurable_pullbackConfig π)))
    ⟨max MG 0, hGbox_bd⟩ hGbox_dep hoscG
  have hdist : k ≤ linkFinsetDist4 A B hA hB := by
    refine Finset.le_inf' hB _ fun b hb => ?_
    refine Finset.le_inf' hA _ fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨ca, hca, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, hcb, rfl⟩
    have hta_le : (cubeToZ4 (RF + 1) ca.1).2.2.2 ≤ 0 := (Finset.mem_filter.mp hca).2
    have hta_abs : (cubeToZ4 (RF + 1) ca.1).2.2.2.natAbs ≤ RF + 1 :=
      ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le (RF + 1) ca.1)).2.2.2
    have htb_ge : 0 ≤ (cubeToZ4 RG cb.1).2.2.2 := (Finset.mem_filter.mp hcb).2
    have htb_abs : (cubeToZ4 RG cb.1).2.2.2.natAbs ≤ RG :=
      ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le RG cb.1)).2.2.2
    have htd : k ≤ torusDist (intModFin T (cubeToZ4 (RF + 1) ca.1).2.2.2)
        (intModFin T ((cubeToZ4 RG cb.1).2.2.2 + (k : ℤ))) := by
      let t1 : ℤ := (cubeToZ4 (RF + 1) ca.1).2.2.2
      let t2 : ℤ := (cubeToZ4 RG cb.1).2.2.2 + (k : ℤ)
      have ht2_val : (intModFin T t2).val = t2.toNat := by
        dsimp only [intModFin, T, t2]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
      by_cases ht1_zero : t1 = 0
      · have ht1_val : (intModFin T t1).val = 0 := by simp [intModFin, ht1_zero]
        unfold torusDist
        rw [ht1_val, ht2_val]
        dsimp only [T, t2]
        split_ifs <;> omega
      · have ht1_neg : t1 < 0 := lt_of_le_of_ne hta_le ht1_zero
        have ht1_val : (intModFin T t1).val = (t1 + (T : ℤ)).toNat := by
          dsimp only [intModFin]
          have hmod : t1 % (T : ℤ) = t1 + (T : ℤ) := by
            have h1 : t1 = (T : ℤ) * (-1) + (t1 + (T : ℤ)) := by ring
            conv_lhs => rw [h1]
            rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (by dsimp only [T, t1]; omega) (by dsimp only [T, t1]; omega)]
          rw [hmod]
        unfold torusDist
        rw [ht1_val, ht2_val]
        dsimp only [T, t1, t2]
        split_ifs <;> omega
    exact htd.trans (by
      simpa [linkDist4, π, projPeriodic] using
        torusDist_time_le_siteDist4 (L := L) (T := T)
          (π (cubeToZ4 (RF + 1) ca.1))
          (π ((cubeToZ4 RG cb.1).1, (cubeToZ4 RG cb.1).2.1, (cubeToZ4 RG cb.1).2.2.1,
            (cubeToZ4 RG cb.1).2.2.2 + (k : ℤ))))
  have hcard : (A.card : ℝ) ≤ (Fintype.card (CubeLink (RF + 1)) : ℝ) := by
    have hc : A.card ≤ Fintype.card (CubeLink (RF + 1)) := by
      calc
        A.card ≤ (Finset.univ.filter fun c : CubeLink (RF + 1) =>
            (cubeToZ4 (RF + 1) c.1).2.2.2 ≤ 0).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (CubeLink (RF + 1))).card := Finset.card_filter_le _ _
        _ = Fintype.card (CubeLink (RF + 1)) := Finset.card_univ
    exact_mod_cast hc
  have hexp_le : Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) ≤
      Real.exp (-lam * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
    nlinarith
  have hmax_idem : max (max MF 0) 0 = max MF 0 := max_eq_left (le_max_right MF 0)
  rw [hmax_idem] at hdec
  calc
    |wilsonCov4 L T β Fbox Gbox|
        ≤ 4 * max MF 0 * (A.card : ℝ) * (2 * max MG 0) *
            Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ 4 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ) * (2 * max MG 0) *
            Real.exp (-lam * (k : ℝ)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity))
            hexp_le (Real.exp_pos _).le (by positivity)

/-- **Infinite-Volume 4D `SU(2)` Osterwalder–Schrader System for `0 < β < 2 / 9`** (ZERO gauge fixing!). -/
def wilson4DInfiniteOS_2_9 (β : ℝ) (hβ : 0 < β ∧ β < 2 / 9) : DiscreteOSSystem where
  Obs := PosLocalGaugeObs4
  vac := posLocalGaugeVac4
  osForm F G := wilson4DInfExpect_2_9 β hβ (fun U => F.1 (thetaSiteZ4 U) * G.1 U)
  osForm_add_left F G H := by
    have hfun : (fun U => (F + G).1 (thetaSiteZ4 U) * H.1 U) =
        fun U => F.1 (thetaSiteZ4 U) * H.1 U + G.1 (thetaSiteZ4 U) * H.1 U := by
      funext U; change (F.1 (thetaSiteZ4 U) + G.1 (thetaSiteZ4 U)) * H.1 U = _; ring
    rw [hfun]
    exact wilson4DInfExpect_2_9_add hβ
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) H.2.1)
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 G.2.1) H.2.1)
  osForm_smul_left c F G := by
    have hfun : (fun U => (c • F).1 (thetaSiteZ4 U) * G.1 U) =
        fun U => c * (F.1 (thetaSiteZ4 U) * G.1 U) := by
      funext U; change (c * F.1 (thetaSiteZ4 U)) * G.1 U = _; ring
    rw [hfun]
    exact wilson4DInfExpect_2_9_const_mul hβ c
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) G.2.1)
  osForm_symm F G := by
    have h1 := wilson4DInfExpect_2_9_thetaSite hβ
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) G.2.1)
    have hfun : (fun U => F.1 (thetaSiteZ4 (thetaSiteZ4 U)) * G.1 (thetaSiteZ4 U)) =
        fun U => G.1 (thetaSiteZ4 U) * F.1 U := by
      funext U; rw [thetaSiteZ4_involutive, mul_comm]
    rw [hfun] at h1
    exact h1.symm
  osForm_nonneg F := wilson4DInfExpect_2_9_site_rp hβ F.2.1 F.2.2.1
  osForm_vac := by
    have hfun : (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
        fun _ => (1 : ℝ) := by funext U; simp [posLocalGaugeVac4]
    rw [hfun]
    exact wilson4DInfExpect_2_9_const hβ 1
  shift := posLocalGaugeShift4
  shift_vac := by apply Subtype.ext; funext U; rfl
  shift_symm F G := by
    have hloc : IsLocalObs4 (fun U => (posLocalGaugeShift4 F).1 (thetaSiteZ4 U) * G.1 U) :=
      isLocalObs4_mul (isLocalObs4_thetaSiteZ4 (posLocalGaugeShift4 F).2.1) G.2.1
    have h1 := wilson4DInfExpect_2_9_timeShift hβ 1 hloc
    have hfun : (fun U => (posLocalGaugeShift4 F).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
          G.1 (timeShiftZ4 1 U)) =
        fun U => F.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 G).1 U := by
      funext U
      dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    exact h1.symm
  shift_nonneg F := by
    have hloc : IsLocalObs4 (fun U => F.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 F).1 U) :=
      isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) (posLocalGaugeShift4 F).2.1
    have h1 := wilson4DInfExpect_2_9_timeShift hβ (-1) hloc
    have hfun : (fun U => F.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
          (posLocalGaugeShift4 F).1 (timeShiftZ4 (-1) U)) =
        fun U => F.1 (thetaLinkZ4 U) * F.1 U := by
      funext U
      dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
      have h0 : (1 : ℤ) + (-1) = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    rw [← h1]
    exact wilson4DInfExpect_2_9_link_rp hβ F.2.1 F.2.2.1 F.2.2.2
  shift_le F := by
    let B : PosLocalGaugeObs4 → PosLocalGaugeObs4 → ℝ :=
      fun X Y => wilson4DInfExpect_2_9 β hβ (fun U => X.1 (thetaSiteZ4 U) * Y.1 U)
    have hB_add : ∀ X Y Z, B (X + Y) Z = B X Z + B Y Z := fun X Y Z => by
      dsimp only [B]
      have hfun : (fun U => (X + Y).1 (thetaSiteZ4 U) * Z.1 U) =
          fun U => X.1 (thetaSiteZ4 U) * Z.1 U + Y.1 (thetaSiteZ4 U) * Z.1 U := by
        funext U; change (X.1 (thetaSiteZ4 U) + Y.1 (thetaSiteZ4 U)) * Z.1 U = _; ring
      rw [hfun]
      exact wilson4DInfExpect_2_9_add hβ
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Z.2.1)
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 Y.2.1) Z.2.1)
    have hB_smul : ∀ (c : ℝ) X Y, B (c • X) Y = c * B X Y := fun c X Y => by
      dsimp only [B]
      have hfun : (fun U => (c • X).1 (thetaSiteZ4 U) * Y.1 U) =
          fun U => c * (X.1 (thetaSiteZ4 U) * Y.1 U) := by
        funext U; change (c * X.1 (thetaSiteZ4 U)) * Y.1 U = _; ring
      rw [hfun]
      exact wilson4DInfExpect_2_9_const_mul hβ c
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Y.2.1)
    have hB_symm : ∀ X Y, B X Y = B Y X := fun X Y => by
      dsimp only [B]
      have h1 := wilson4DInfExpect_2_9_thetaSite hβ
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Y.2.1)
      have hfun : (fun U => X.1 (thetaSiteZ4 (thetaSiteZ4 U)) * Y.1 (thetaSiteZ4 U)) =
          fun U => Y.1 (thetaSiteZ4 U) * X.1 U := by
        funext U; rw [thetaSiteZ4_involutive, mul_comm]
      rw [hfun] at h1
      exact h1.symm
    have hB_nn : ∀ X, 0 ≤ B X X := fun X => wilson4DInfExpect_2_9_site_rp hβ X.2.1 X.2.2.1
    have hB_shift_symm : ∀ X Y, B (posLocalGaugeShift4 X) Y = B X (posLocalGaugeShift4 Y) := by
      intro X Y
      dsimp only [B]
      have hloc : IsLocalObs4 (fun U => (posLocalGaugeShift4 X).1 (thetaSiteZ4 U) * Y.1 U) :=
        isLocalObs4_mul (isLocalObs4_thetaSiteZ4 (posLocalGaugeShift4 X).2.1) Y.2.1
      have h1 := wilson4DInfExpect_2_9_timeShift hβ 1 hloc
      have hfun : (fun U => (posLocalGaugeShift4 X).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
            Y.1 (timeShiftZ4 1 U)) =
          fun U => X.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 Y).1 U := by
        funext U
        dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
        have h0 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1
      exact h1.symm
    have hB_shift_nn : ∀ X, 0 ≤ B X (posLocalGaugeShift4 X) := by
      intro X
      dsimp only [B]
      have hloc : IsLocalObs4 (fun U => X.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 X).1 U) :=
        isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) (posLocalGaugeShift4 X).2.1
      have h1 := wilson4DInfExpect_2_9_timeShift hβ (-1) hloc
      have hfun : (fun U => X.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
            (posLocalGaugeShift4 X).1 (timeShiftZ4 (-1) U)) =
          fun U => X.1 (thetaLinkZ4 U) * X.1 U := by
        funext U
        dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
        have h0 : (1 : ℤ) + (-1) = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1
      rw [← h1]
      exact wilson4DInfExpect_2_9_link_rp hβ X.2.1 X.2.2.1 X.2.2.2
    have hiter_symm : ∀ (m n : ℕ) (X Y : PosLocalGaugeObs4),
        B (posLocalGaugeShift4^[m] X) (posLocalGaugeShift4^[n] Y) =
          B X (posLocalGaugeShift4^[m + n] Y) := by
      intro m
      induction m with
      | zero => intro n X Y; simp
      | succ m ih =>
        intro n X Y
        rw [Function.iterate_succ_apply', hB_shift_symm]
        have h1 : posLocalGaugeShift4 (posLocalGaugeShift4^[n] Y) =
            posLocalGaugeShift4^[n + 1] Y := (Function.iterate_succ_apply' _ _ _).symm
        rw [h1, ih (n + 1) X Y]
        have h2 : m + (n + 1) = m + 1 + n := by omega
        rw [h2]
    let a : ℕ → ℝ := fun k => B F (posLocalGaugeShift4^[k] F)
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
      intro k
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        change 0 ≤ B F (posLocalGaugeShift4^[q + q] F)
        rw [← hiter_symm q q F F]
        exact hB_nn _
      · subst hq
        change 0 ≤ B F (posLocalGaugeShift4^[2 * q + 1] F)
        have h2q : 2 * q + 1 = q + (q + 1) := by omega
        rw [h2q, ← hiter_symm q (q + 1) F F, Function.iterate_succ_apply']
        exact hB_shift_nn _
    have hcs : ∀ m : ℕ, (a m) ^ 2 ≤ a 0 * a (2 * m) := by
      intro m
      dsimp only [a]
      rw [Function.iterate_zero_apply]
      have h := psdBilin_cauchy_schwarz B hB_add hB_smul hB_symm hB_nn F (posLocalGaugeShift4^[m] F)
      rw [hiter_symm m m F F, ← two_mul] at h
      exact h
    rcases F.2.1 with ⟨_, MF, _, hFb, _⟩
    have hbd : ∀ k : ℕ, a k ≤ (max MF 0) ^ 2 * Real.exp (-0 * (k : ℝ)) := by
      intro k
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      dsimp only [a, B]
      rw [posLocalGaugeShift4_iterate]
      refine (le_abs_self _).trans ?_
      refine abs_wilson4DInfExpect_2_9_le hβ
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) (isLocalObs4_timeShiftZ4 (k : ℤ) F.2.1))
        fun U => ?_
      rw [abs_mul, sq]
      exact mul_le_mul ((hFb _).trans (le_max_left _ _)) ((hFb _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    have hle := psd_one_le_exp_of_exp_decay ha_nn hcs hbd
    simpa only [a, Function.iterate_one, Function.iterate_zero_apply, neg_zero, Real.exp_zero,
      one_mul] using hle

/-- **HEADLINE ISOTROPIC INFINITE-VOLUME MASS GAP (`0 < β < 2 / 9`, 16.0× `1 / 72`, ZERO Gauge Fixing)**:
for EVERY `0 < β < 2 / 9`, the reconstructed infinite-volume 4D `SU(2)` Wilson OS Hilbert-space
transfer operator `osTransfer (wilson4DInfiniteOS_2_9 β hβ)` has a strictly positive mass gap
`Δ(β) = -log(9 β / 2) > 0`. -/
theorem wilson4D_mass_gap_2_9 {β : ℝ} (hβ : 0 < β ∧ β < 2 / 9) :
    HasTransferGap (osTransfer (wilson4DInfiniteOS_2_9 β hβ))
      (osVac (wilson4DInfiniteOS_2_9 β hβ)) (-Real.log (9 * β / 2)) ∧
    0 < -Real.log (9 * β / 2) := by
  have hΔ : 0 < -Real.log (9 * β / 2) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  refine ⟨hasTransferGap_of_connected_exp_decay_const (wilson4DInfiniteOS_2_9 β hβ) hΔ
    fun (F : PosLocalGaugeObs4) => ?_, hΔ⟩
  obtain ⟨C, hC⟩ := wilson4DInfExpect_2_9_time_cov_decay hβ F.2.1 F.2.1 F.2.2.1 F.2.2.1
  refine ⟨C, fun k => ?_⟩
  have hconn : OSConnectedTwoPoint (wilson4DInfiniteOS_2_9 β hβ) F F k =
      wilson4DInfExpect_2_9 β hβ (fun U => F.1 (thetaSiteZ4 U) * F.1 (timeShiftZ4 (k : ℤ) U)) -
        wilson4DInfExpect_2_9 β hβ F.1 * wilson4DInfExpect_2_9 β hβ F.1 := by
    unfold OSConnectedTwoPoint wilson4DInfiniteOS_2_9
    dsimp only
    rw [posLocalGaugeShift4_iterate k F]
    have hvacL : wilson4DInfExpect_2_9 β hβ (fun U => F.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
        wilson4DInfExpect_2_9 β hβ F.1 := by
      have h1 : (fun U => F.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
          fun U => F.1 (thetaSiteZ4 U) := by funext U; simp [posLocalGaugeVac4]
      rw [h1]
      exact wilson4DInfExpect_2_9_thetaSite hβ F.2.1
    have hvacR : wilson4DInfExpect_2_9 β hβ (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * F.1 U) =
        wilson4DInfExpect_2_9 β hβ F.1 := by
      have h1 : (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * F.1 U) = F.1 := by
        funext U; simp [posLocalGaugeVac4]
      rw [h1]
    rw [hvacL, hvacR]
  rw [hconn]
  exact hC k

/-! ### Isotropic `0 ≤ β < 2 / 9` Volume-Uniform `TransferGap` & `SelectedSectorGap` -/

private lemma tendsto_poly_geom_decay_shift (s : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * r ^ ((n - s) / 2 - 1)) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (s + 4)] with n hn
    have hpos : 0 < (n - s) / 2 - 1 := by omega
    rw [zero_pow hpos.ne', mul_zero]
  · let q : ℝ := Real.sqrt r
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hr_pos
    have hq_lt : q < 1 := by
      have : q ^ 2 = r := Real.sq_sqrt hr0
      nlinarith [sq_nonneg (q - 1)]
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * q ^ n) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 4 hq_pos.le hq_lt
    let p : ℕ := s + 2
    have hlim_scaled : Tendsto (fun n : ℕ => (r⁻¹ ^ p) * ((n : ℝ) ^ 4 * q ^ n)) atTop (nhds 0) := by
      simpa only [mul_zero] using hlim.const_mul (r⁻¹ ^ p)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim_scaled
    filter_upwards [eventually_ge_atTop (s + 4)] with n hn
    have hpow : r ^ ((n - s) / 2 - 1) ≤ r⁻¹ ^ p * q ^ n := by
      have hsq : r = q ^ 2 := (Real.sq_sqrt hr0).symm
      have h2k : n ≤ 2 * ((n - s) / 2 - 1) + 2 * p := by dsimp only [p]; omega
      have h1 : q ^ (2 * ((n - s) / 2 - 1) + 2 * p) ≤ q ^ n :=
        pow_le_pow_of_le_one hq_pos.le hq_lt.le h2k
      have h2 : q ^ (2 * ((n - s) / 2 - 1) + 2 * p) = r ^ p * r ^ ((n - s) / 2 - 1) := by
        rw [pow_add, pow_mul, ← hsq, pow_mul, ← hsq]; ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r⁻¹ ^ p)
      have hcancel : r⁻¹ ^ p * (r ^ p * r ^ ((n - s) / 2 - 1)) = r ^ ((n - s) / 2 - 1) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
      linarith
    have h4 := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
    linarith

/-- Explicit constant `8 * |CubeLink 1|` for isotropic `0 ≤ x < 2 / 9` two-box plaquette comparison. -/
def strongCouplingConst29 : ℝ := 8 * (Fintype.card (CubeLink 1) : ℝ)

lemma strongCouplingConst29_pos : 0 < strongCouplingConst29 := by
  unfold strongCouplingConst29
  have : Nonempty (CubeLink 1) := ⟨((⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩), 0)⟩
  have hc : 0 < Fintype.card (CubeLink 1) := Fintype.card_pos
  positivity

/-- Two-box isotropic plaquette-mean difference bound for `0 ≤ x < 2 / 9`. -/
theorem meanRect_diff_2_9
    {L₁ T₁ L₂ T₂ K : ℕ} [NeZero L₁] [NeZero T₁] [NeZero L₂] [NeZero T₂]
    (hK : 2 ≤ K) (hL₁ : 2 * K + 1 ≤ L₁) (hT₁ : 2 * K + 1 ≤ T₁)
    (hL₂ : 2 * K + 1 ≤ L₂) (hT₂ : 2 * K + 1 ≤ T₂)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 2 / 9) :
    |meanRect L₁ L₁ L₁ T₁ x - meanRect L₂ L₂ L₂ T₂ x| ≤
      strongCouplingConst29 * (9 * x / 2) ^ (K - 1) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u → u < 2 / 9 →
      |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u| ≤
        strongCouplingConst29 * (9 * u / 2) ^ (K - 1) := by
    intro u hu0 hu1
    have h1 := wilsonPeriodic_cube_comparison_2_9 L₁ T₁ hu0 hu1 (by omega : 1 < K) hL₁ hT₁
      measurable_originPlaqAvg abs_originPlaqAvg_le_one originPlaqAvg_dep_one
    have h2 := wilsonPeriodic_cube_comparison_2_9 L₂ T₂ hu0 hu1 (by omega : 1 < K) hL₂ hT₂
      measurable_originPlaqAvg abs_originPlaqAvg_le_one originPlaqAvg_dep_one
    rw [← meanRect_eq_wilsonExpect4_originPlaqAvg] at h1 h2
    have hexp : Real.exp (-(-Real.log (9 * u / 2)) * ((K : ℝ) - (1 : ℕ))) =
        (9 * u / 2) ^ (K - 1) := by
      have hcast : ((K : ℝ) - (1 : ℕ)) = ((K - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [neg_neg, hcast, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith)]
    rw [hexp, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h1 h2
    have htri : |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u| ≤
        |meanRect L₁ L₁ L₁ T₁ u - wilsonCubeExpect K u originPlaqAvg| +
        |meanRect L₂ L₂ L₂ T₂ u - wilsonCubeExpect K u originPlaqAvg| := by
      have := abs_sub_le (meanRect L₁ L₁ L₁ T₁ u) (wilsonCubeExpect K u originPlaqAvg)
        (meanRect L₂ L₂ L₂ T₂ u)
      rwa [abs_sub_comm (wilsonCubeExpect K u originPlaqAvg)] at this
    unfold strongCouplingConst29
    linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hlim_lhs : Tendsto (fun u => |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |meanRect L₁ L₁ L₁ T₁ 0 - meanRect L₂ L₂ L₂ T₂ 0|) :=
      (((meanRect_cont L₁ L₁ L₁ T₁).sub (meanRect_cont L₂ L₂ L₂ T₂)).abs.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun u : ℝ => strongCouplingConst29 * (9 * u / 2) ^ (K - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (strongCouplingConst29 * (9 * 0 / 2) ^ (K - 1))) :=
      (continuous_const.mul (((continuous_const.mul continuous_id).div_const 2).pow (K - 1))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2 / 9)] with u hu
    exact hpos_case hu.1 hu.2
  · exact hpos_case hx_pos hx

/-- Explicit isotropic rectangular defect bound for `0 ≤ β < 2 / 9`. -/
theorem rectDefect_le_2_9 {t : ℕ} (ht : 5 ≤ t) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 / 9) :
    rectDefect t β ≤
      324 * (t : ℝ) ^ 4 * strongCouplingConst29 * β * (9 * β / 2) ^ ((t - 1) / 2 - 1) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (3 * t) := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [← rectDefect_identity t β]
  have hbound_int : (∫ x in (0 : ℝ)..β,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x) ≤
      strongCouplingConst29 * (9 * β / 2) ^ ((t - 1) / 2 - 1) * β := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) β,
        meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x ≤
          strongCouplingConst29 * (9 * β / 2) ^ ((t - 1) / 2 - 1) := by
      intro x hx
      refine (le_abs_self _).trans ?_
      have hdiff := meanRect_diff_2_9 (L₁ := 3 * t) (T₁ := t)
        (L₂ := 3 * t) (T₂ := 2 * t) (K := (t - 1) / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx.1 (hx.2.trans_lt hβ)
      refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ strongCouplingConst29_pos.le)
      exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hβ0
      (((meanRect_cont _ _ _ _).sub (meanRect_cont _ _ _ _)).intervalIntegrable 0 β)
      (continuous_const.intervalIntegrable 0 β) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 324 * (t : ℝ) ^ 4)
  linarith

/-- Unconditional isotropic Route 2 rectangular defect bound (`0 ≤ β < 2 / 9`). -/
theorem wilson_strong_coupling_defect_2_9 {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 / 9) :
    ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → rectDefect t β ≤ 1 / 1000 := by
  have hlim : Tendsto (fun t : ℕ =>
      324 * strongCouplingConst29 * β * ((t : ℝ) ^ 4 * (9 * β / 2) ^ ((t - 1) / 2 - 1)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_poly_geom_decay_shift 1 (by linarith) (by linarith)).const_mul
      (324 * strongCouplingConst29 * β)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)))
  refine ⟨max 5 N, le_trans (by decide) (le_max_left 5 N), fun t ht => ?_⟩
  have h1 := rectDefect_le_2_9 (le_trans (le_max_left 5 N) ht) hβ0 hβ
  have h2 := (hN t (le_trans (le_max_right 5 N) ht)).le
  linarith

/-- **HEADLINE ISOTROPIC VOLUME-UNIFORM `TransferGap` (`0 ≤ β < 2 / 9`, ZERO Gauge Fixing)**:
for every `0 ≤ β < 2 / 9` and `a_time > 0`, the genuine gauge-invariant Lüscher transfer operator
`wilsonPhysTransfer n n n β` has a uniform spectral gap `m > 0` for ALL spatial cubes `n ≥ n₀`. -/
theorem wilson_volume_gap_2_9 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < 2 / 9) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (_ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (_ : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect_2_9 hβ0 hβ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn => ?_⟩
  exact wilson_transferGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl)

/-- **HEADLINE ISOTROPIC `SelectedSectorGap` (`0 ≤ β < 2 / 9`, ZERO Gauge Fixing)**:
uniform spectral gap on all 7 non-trivial `ℤ₂³` electric-flux sectors for all `n ≥ n₀`. -/
theorem wilson_fluxSector_gap_2_9 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < 2 / 9) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (_ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (_ : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect_2_9 hβ0 hβ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn e he => ?_⟩
  exact wilson_fluxSectorGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl) e he

end IsotropicUpgrade29

/-! ## Part 3: 20.57× Exact Temporal-Gauge Upgrade (`0 ≤ β < 2 / 7`, ZERO Gauge-Fixing Caveat!) -/

section TemporalGaugeUpgrade27

/-- Sharp 1-Lipschitz chordal bound for a single plaquette holonomy under a single-link update
when `2 ≤ L, 2 ≤ T` (all 4 links of the plaquette are pairwise distinct). -/
private lemma plaquetteHol4_chordDist_le_one_of_update {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {U V : Config4 L T} {e' : Link4 L T}
    (hUV : ∀ l, l ≠ e' → U l = V l) {x : Site4 L T} {μ ν : Fin 4} (hμν : μ ≠ ν) :
    su2ChordDist (plaquetteHol4 U x μ ν) (plaquetteHol4 V x μ ν) ≤
      if e' ∈ plaqLinks4 x μ ν then su2ChordDist (U e') (V e') else 0 := by
  by_cases hmem : e' ∈ plaqLinks4 x μ ν
  · simp only [hmem, ↓reduceIte]
    have hslot : ∀ l : Link4 L T,
        su2ChordDist (U l) (V l) ≤ if l = e' then su2ChordDist (U e') (V e') else 0 := fun l => by
      by_cases h : l = e'
      · subst h; simp
      · simp [h, hUV l h, su2ChordDist_self]
    have h4 : su2ChordDist (plaquetteHol4 U x μ ν) (plaquetteHol4 V x μ ν) ≤
        su2ChordDist (U (x, μ)) (V (x, μ)) +
        su2ChordDist (U (stepSite4 x μ, ν)) (V (stepSite4 x μ, ν)) +
        su2ChordDist (U (stepSite4 x ν, μ)) (V (stepSite4 x ν, μ)) +
        su2ChordDist (U (x, ν)) (V (x, ν)) := by
      unfold plaquetteHol4
      have h1 := su2ChordDist_mul_le
        (U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹)
        (V (x, μ) * V (stepSite4 x μ, ν) * (V (stepSite4 x ν, μ))⁻¹)
        (U (x, ν))⁻¹ (V (x, ν))⁻¹
      have h2 := su2ChordDist_mul_le
        (U (x, μ) * U (stepSite4 x μ, ν)) (V (x, μ) * V (stepSite4 x μ, ν))
        (U (stepSite4 x ν, μ))⁻¹ (V (stepSite4 x ν, μ))⁻¹
      have h3 := su2ChordDist_mul_le
        (U (x, μ)) (V (x, μ)) (U (stepSite4 x μ, ν)) (V (stepSite4 x μ, ν))
      rw [(su2_chordal_metric_biinvariant 1 _ _).2.2.1] at h1 h2
      linarith
    have hstep_μ : stepSite4 x μ ≠ x := stepSite4_ne_self hL hT x μ
    have hstep_ν : stepSite4 x ν ≠ x := stepSite4_ne_self hL hT x ν
    have hd12 : (x, μ) ≠ (stepSite4 x μ, ν) := fun h => hμν (congrArg Prod.snd h)
    have hd13 : (x, μ) ≠ (stepSite4 x ν, μ) := fun h => hstep_ν (congrArg Prod.fst h).symm
    have hd14 : (x, μ) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
    have hd23 : (stepSite4 x μ, ν) ≠ (stepSite4 x ν, μ) := fun h => hμν (congrArg Prod.snd h).symm
    have hd24 : (stepSite4 x μ, ν) ≠ (x, ν) := fun h => hstep_μ (congrArg Prod.fst h)
    have hd34 : (stepSite4 x ν, μ) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
    have hs1 := hslot (x, μ)
    have hs2 := hslot (stepSite4 x μ, ν)
    have hs3 := hslot (stepSite4 x ν, μ)
    have hs4 := hslot (x, ν)
    have hsum : (if (x, μ) = e' then su2ChordDist (U e') (V e') else 0) +
        (if (stepSite4 x μ, ν) = e' then su2ChordDist (U e') (V e') else 0) +
        (if (stepSite4 x ν, μ) = e' then su2ChordDist (U e') (V e') else 0) +
        (if (x, ν) = e' then su2ChordDist (U e') (V e') else 0) ≤
        su2ChordDist (U e') (V e') := by
      by_cases h1 : (x, μ) = e'
      · subst h1; simp [hd12.symm, hd13.symm, hd14.symm]
      · by_cases h2 : (stepSite4 x μ, ν) = e'
        · subst h2; simp [h1, hd23.symm, hd24.symm]
        · by_cases h3 : (stepSite4 x ν, μ) = e'
          · subst h3; simp [h1, h2, hd34.symm]
          · by_cases h4 : (x, ν) = e'
            · subst h4; simp [h1, h2, h3]
            · simp [h1, h2, h3, h4, su2ChordDist_nonneg]
    linarith
  · simp only [hmem, ↓reduceIte]
    have heq : plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν :=
      plaquetteHol4_congr_plaqLinks4 fun l hl => hUV l (fun h => hmem (h ▸ hl))
    rw [heq, su2ChordDist_self]

/-- Explicit chordal-Lipschitz weight vector for `originPlaqAvg ∘ pullbackConfig (projPeriodic L T) ∘ embedTempConfig tSeam`. -/
def originPlaqTempLipVec {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (e : TempLink4 L T tSeam) : ℝ :=
  (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
    if e.1 ∈ plaqLinks4 ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T)) p.1 p.2 then 1 else 0

/-- `originPlaqAvg ∘ pullbackConfig (projPeriodic L T) ∘ embedTempConfig tSeam` is ALREADY
explicitly chordal-Lipschitz (`v e ≤ 1 / 2 ≤ 2 / 3`, supported on the 6 plaquettes at the origin,
with total weight `∑ e, v e ≤ 4`, requiring ZERO 1-sweep regularization!). -/
theorem originPlaqAvg_pullback_chordalLip {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) :
    IsChordalLip
      (fun U : TempLink4 L T tSeam → SU2 =>
        originPlaqAvg (pullbackConfig (projPeriodic L T) (embedTempConfig tSeam U)))
      (originPlaqTempLipVec tSeam) ∧
    (∀ e : TempLink4 L T tSeam, originPlaqTempLipVec tSeam e ≤ 2 / 3) ∧
    (∑ e : TempLink4 L T tSeam, originPlaqTempLipVec tSeam e ≤ 4) := by
  let originSite : Site4 L T := ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T))
  have hproj0 : projPeriodic L T (0, 0, 0, 0) = originSite := by
    simp [projPeriodic, intModFin, originSite]
  have hpull : ∀ U : TempLink4 L T tSeam → SU2,
      originPlaqAvg (pullbackConfig (projPeriodic L T) (embedTempConfig tSeam U)) =
        (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
          SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) originSite p.1 p.2) := by
    intro U
    unfold originPlaqAvg pullbackConfig plaquetteHol4
    refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    simp only [stepSite4_projPeriodic, hproj0]
  refine ⟨⟨fun e => ?_, fun U V e hUV => ?_⟩, fun e => ?_, ?_⟩
  · unfold originPlaqTempLipVec
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => ?_)
    split_ifs <;> norm_num
  · dsimp only
    rw [hpull U, hpull V, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      ← Finset.sum_sub_distrib]
    have hUV_embed : ∀ l : Link4 L T, l ≠ e.1 →
        embedTempConfig tSeam U l = embedTempConfig tSeam V l := fun l hl => by
      unfold embedTempConfig
      split_ifs with h
      · exact hUV ⟨l, h⟩ (fun heq => hl (congrArg Subtype.val heq))
      · rfl
    have hval_U : embedTempConfig tSeam U e.1 = U e := by simp [embedTempConfig, e.2]
    have hval_V : embedTempConfig tSeam V e.1 = V e := by simp [embedTempConfig, e.2]
    calc
      (1 / 6 : ℝ) * |∑ p ∈ plaqPairs4,
          (SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) originSite p.1 p.2) -
            SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam V) originSite p.1 p.2))|
          ≤ (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
              |SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) originSite p.1 p.2) -
                SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam V) originSite p.1 p.2)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
            (if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) *
              su2ChordDist (U e) (V e) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by norm_num)
            have hμν : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
            have h1 := abs_normTrace_sub_le_su2ChordDist
              (plaquetteHol4 (embedTempConfig tSeam U) originSite p.1 p.2)
              (plaquetteHol4 (embedTempConfig tSeam V) originSite p.1 p.2)
            have h2 := plaquetteHol4_chordDist_le_one_of_update hL hT hUV_embed hμν (x := originSite)
            rw [hval_U, hval_V] at h2
            refine (h1.trans h2).trans (le_of_eq ?_)
            split_ifs <;> ring
      _ = originPlaqTempLipVec tSeam e * su2ChordDist (U e) (V e) := by
            unfold originPlaqTempLipVec
            rw [← Finset.sum_mul, mul_assoc]
  · -- Each link direction `μ` belongs to at most 3 of the 6 plaquette pairs in `plaqPairs4`.
    unfold originPlaqTempLipVec
    have hdir : ∀ p ∈ plaqPairs4,
        (if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) ≤
          if e.1.2 = p.1 ∨ e.1.2 = p.2 then 1 else 0 := fun p _ => by
      by_cases hm : e.1 ∈ plaqLinks4 originSite p.1 p.2
      · simp only [hm, ↓reduceIte]
        have hhd : e.1.2 = p.1 ∨ e.1.2 = p.2 := by
          simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h <;> simp [h]
        simp [hhd]
      · simp only [hm, ↓reduceIte]
        split_ifs <;> norm_num
    have hcard3 : ∀ μ : Fin 4,
        (plaqPairs4.filter fun p : Fin 4 × Fin 4 => μ = p.1 ∨ μ = p.2).card = 3 := by
      intro μ; fin_cases μ <;> decide
    have hsum3 : (∑ p ∈ plaqPairs4, if e.1.2 = p.1 ∨ e.1.2 = p.2 then (1 : ℝ) else 0) = 3 := by
      rw [← Finset.sum_filter, Finset.sum_const, hcard3 e.1.2]
      norm_num
    have hle := Finset.sum_le_sum hdir
    linarith
  · -- Total sum `∑ e, originPlaqTempLipVec tSeam e ≤ 4`.
    unfold originPlaqTempLipVec
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcard_plaq : ∀ p ∈ plaqPairs4,
        (∑ e : TempLink4 L T tSeam,
          if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) ≤ 4 := fun p _ => by
      have heq : (∑ e : TempLink4 L T tSeam,
            if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) =
          ((tempPlaqLinks4 tSeam originSite p.1 p.2).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      rw [heq]
      have hinj : (tempPlaqLinks4 tSeam originSite p.1 p.2).card =
          ((tempPlaqLinks4 tSeam originSite p.1 p.2).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      have hsub : (tempPlaqLinks4 tSeam originSite p.1 p.2).image Subtype.val ⊆
          plaqLinks4 originSite p.1 p.2 := by
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
        exact (Finset.mem_filter.mp hl').2
      have hle4 : (tempPlaqLinks4 tSeam originSite p.1 p.2).card ≤ 4 := by
        rw [hinj]; exact (Finset.card_le_card hsub).trans (card_plaqLinks4_le originSite p.1 p.2)
      exact_mod_cast hle4
    have hcard6 : plaqPairs4.card = 6 := by decide
    have hsum24 : (∑ p ∈ plaqPairs4,
        ∑ e : TempLink4 L T tSeam,
          if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) ≤ 24 := by
      calc
        _ ≤ ∑ _p ∈ plaqPairs4, (4 : ℝ) := Finset.sum_le_sum hcard_plaq
        _ = 24 := by rw [Finset.sum_const, hcard6]; norm_num
    linarith

/-- Spatial links inside the free-boundary temporal-gauge hypercube `[-K, K]⁴`. -/
abbrev TempCubeLink (K : ℕ) : Type := { c : CubeLink K // c.2 ≠ 3 }

/-- Extend a temporal-gauge cube configuration `W : TempCubeLink K → SU2` to `ConfigZ4` by setting
all temporal links (`μ = 3`) and all outer spatial links to `1 : SU2`. -/
def extendTempCubeConfig (K : ℕ) (W : TempCubeLink K → SU2) : ConfigZ4 :=
  fun e =>
    if h : siteZ4Norm e.1 ≤ K then
      if h3 : e.2 ≠ 3 then W ⟨(z4ToCube K e.1 h, e.2), h3⟩ else 1
    else 1

lemma measurable_extendTempCubeConfig (K : ℕ) : Measurable (extendTempCubeConfig K) :=
  measurable_pi_iff.mpr fun e => by
    change Measurable (fun W : TempCubeLink K → SU2 =>
      if h : siteZ4Norm e.1 ≤ K then
        if h3 : e.2 ≠ 3 then W ⟨(z4ToCube K e.1 h, e.2), h3⟩ else 1
      else 1)
    by_cases h : siteZ4Norm e.1 ≤ K
    · simp only [h, ↓reduceDIte]
      by_cases h3 : e.2 ≠ 3
      · have hfun : (fun W : TempCubeLink K → SU2 =>
            if h3' : e.2 ≠ 3 then W ⟨(z4ToCube K e.1 h, e.2), h3'⟩ else 1) =
            fun W => W ⟨(z4ToCube K e.1 h, e.2), h3⟩ := funext fun W => by simp [h3]
        rw [hfun]; exact measurable_pi_apply _
      · have hfun : (fun W : TempCubeLink K → SU2 =>
            if h3' : e.2 ≠ 3 then W ⟨(z4ToCube K e.1 h, e.2), h3'⟩ else 1) =
            fun _ => (1 : SU2) := funext fun W => by simp [h3]
        rw [hfun]; exact measurable_const
    · simp only [h, ↓reduceDIte]; exact measurable_const

/-- Common free-boundary temporal-gauge cube action `wilsonTempCubeAction K β` on `[-K, K]⁴`
(all plaquettes contained in `[-K, K]⁴`, with every temporal link set to `1 : SU2`). -/
def wilsonTempCubeAction (K : ℕ) (β : ℝ) (W : TempCubeLink K → SU2) : ℝ :=
  ∑ c : CubeSite K, ∑ p ∈ plaqPairs4,
    if isCubePlaq K (cubeToZ4 K c) p then
      β * SU2.normTrace (plaquetteHolZ4 (extendTempCubeConfig K W) (cubeToZ4 K c) p.1 p.2)
    else 0

lemma measurable_wilsonTempCubeAction (K : ℕ) (β : ℝ) : Measurable (wilsonTempCubeAction K β) := by
  unfold wilsonTempCubeAction
  refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun p _ => ?_
  by_cases h : isCubePlaq K (cubeToZ4 K c) p
  · simp only [h, ↓reduceIte]
    refine measurable_const.mul (SU2.continuous_normTrace.measurable.comp ?_)
    unfold plaquetteHolZ4
    have hm : ∀ e : LinkZ4, Measurable (fun W : TempCubeLink K → SU2 => extendTempCubeConfig K W e) :=
      fun e => (measurable_pi_apply e).comp (measurable_extendTempCubeConfig K)
    exact (((hm _).mul (hm _)).mul (continuous_inv.measurable.comp (hm _))).mul
      (continuous_inv.measurable.comp (hm _))
  · simp only [h, ↓reduceIte]; exact measurable_const

lemma bounded_wilsonTempCubeAction (K : ℕ) (β : ℝ) :
    ∃ B : ℝ, ∀ W : TempCubeLink K → SU2, |wilsonTempCubeAction K β W| ≤ B := by
  refine ⟨∑ _c : CubeSite K, ∑ _p ∈ plaqPairs4, |β|, fun W => ?_⟩
  let term : CubeSite K → Fin 4 × Fin 4 → ℝ := fun c p =>
    if isCubePlaq K (cubeToZ4 K c) p then
      β * SU2.normTrace (plaquetteHolZ4 (extendTempCubeConfig K W) (cubeToZ4 K c) p.1 p.2)
    else 0
  change |∑ c : CubeSite K, ∑ p ∈ plaqPairs4, term c p| ≤ _
  calc
    |∑ c : CubeSite K, ∑ p ∈ plaqPairs4, term c p|
        ≤ ∑ c : CubeSite K, |∑ p ∈ plaqPairs4, term c p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : CubeSite K, ∑ p ∈ plaqPairs4, |term c p| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : CubeSite K, ∑ _p ∈ plaqPairs4, |β| := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun p _ => ?_
          dsimp only [term]
          by_cases h : isCubePlaq K (cubeToZ4 K c) p
          · simp only [h, ↓reduceIte, abs_mul]
            calc
              |β| * |SU2.normTrace (plaquetteHolZ4 (extendTempCubeConfig K W) (cubeToZ4 K c) p.1 p.2)|
                  ≤ |β| * 1 :=
                mul_le_mul_of_nonneg_left (SU2.abs_normTrace_le_one _) (abs_nonneg _)
              _ = |β| := mul_one _
          · simp only [h, ↓reduceIte, abs_zero]; exact abs_nonneg _

/-- Free-boundary temporal-gauge cube expectation `𝔼_{tempCube, K, β}[F]`. -/
def wilsonTempCubeExpect (K : ℕ) (β : ℝ) (F : ConfigZ4 → ℝ) : ℝ :=
  gibbsExpect (wilsonTempCubeAction K β) (fun W => F (extendTempCubeConfig K W))

/-- Seam avoidance lemma: for `2 * K + 4 ≤ T` and `tSeam = T / 2`, every integer time coordinate
`t` with `|t| ≤ K` maps under `intModFin T` to a time slice disjoint from `{tSeam, finSuccMod tSeam}`. -/
private lemma intModFin_ne_seam_and_succ {T K : ℕ} [NeZero T]
    (hKT : 2 * K + 4 ≤ T) {t : ℤ} (ht : t.natAbs ≤ K) :
    let tSeam : Fin T := ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩
    intModFin T t ≠ tSeam ∧ intModFin T t ≠ finSuccMod tSeam := by
  intro tSeam
  have hSeam_val : tSeam.val = T / 2 := rfl
  have hSucc_val : (finSuccMod tSeam).val = T / 2 + 1 := by
    simp only [finSuccMod, hSeam_val]
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (intModFin T t).val ≤ K ∨ T - K ≤ (intModFin T t).val := by
    by_cases ht0 : 0 ≤ t
    · left
      dsimp only [intModFin]
      rw [Int.emod_eq_of_lt ht0 (by omega)]
      omega
    · right
      dsimp only [intModFin]
      have hmod : t % (T : ℤ) = t + (T : ℤ) := by
        have h1 : t = (T : ℤ) * (-1) + (t + (T : ℤ)) := by ring
        conv_lhs => rw [h1]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]
      omega
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    rw [hSeam_val] at hv
    omega
  · intro heq
    have hv := congrArg Fin.val heq
    rw [hSucc_val] at hv
    omega

/-- **20.57× Exact Temporal-Gauge Periodic-Box vs. Free-Boundary Cube Comparison (`0 < x < 2 / 7`)**:
via exact temporal-gauge Haar reduction (`wilsonExpect4_eq_temporalGaugeExpect`), bulk neighbor
multiplicity `≤ 14` (`wilsonTempChordalMatrix_bulk_row_sum_le`), and sharp `β / 4` chordal
Dobrushin comparison (`singleLink_dobrushin_chordal_boundary_comparison`)! -/
theorem wilsonPeriodic_tempCube_comparison_2_7 (L T K : ℕ) [NeZero L] [NeZero T]
    (hK : 2 ≤ K) (hKL : 2 * K + 1 ≤ L) (hKT : 2 * K + 4 ≤ T)
    {x : ℝ} (hx_pos : 0 < x) (hx_lt : x < 2 / 7) :
    |meanRect L L L T x - wilsonTempCubeExpect K x originPlaqAvg| ≤
      8 * (7 * x / 2) ^ (K - 1) := by
  classical
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  let tSeam : Fin T := ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩
  let π : SiteZ4 → Site4 L T := projPeriodic L T
  have hπ_step : ∀ z μ, π (stepSiteZ4 z μ) = stepSite4 (π z) μ := stepSite4_projPeriodic L T
  have hπ_inj : ∀ z₁ z₂, siteZ4Norm z₁ ≤ K → siteZ4Norm z₂ ≤ K → π z₁ = π z₂ → z₁ = z₂ := by
    intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb heq
    have ⟨ha0, ha1, ha2, ha3⟩ := (siteZ4Norm_le_iff (a0, a1, a2, a3) K).mp ha
    have ⟨hb0, hb1, hb2, hb3⟩ := (siteZ4Norm_le_iff (b0, b1, b2, b3) K).mp hb
    simp only [π, projPeriodic, Prod.mk.injEq] at heq
    exact Prod.ext (intModFin_inj_on_ball hKL ha0 hb0 heq.1)
      (Prod.ext (intModFin_inj_on_ball hKL ha1 hb1 heq.2.1)
        (Prod.ext (intModFin_inj_on_ball hKL ha2 hb2 heq.2.2.1)
          (intModFin_inj_on_ball (by omega) ha3 hb3 heq.2.2.2)))
  have hseam_avoid : ∀ z : SiteZ4, siteZ4Norm z ≤ K →
      (π z).2.2.2 ≠ tSeam ∧ (π z).2.2.2 ≠ finSuccMod tSeam := fun z hz =>
    intModFin_ne_seam_and_succ hKT ((siteZ4Norm_le_iff z K).mp hz).2.2.2
  -- Step 1: Exact temporal-gauge Haar reduction on literal `meanRect L L L T x`.
  let originSite : Site4 L T := ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T))
  have hproj0 : π (0, 0, 0, 0) = originSite := by simp [π, projPeriodic, intModFin, originSite]
  have hF_ginv : ∀ (g : Site4 L T → SU2) (U : Config4 L T),
      originPlaqAvg (pullbackConfig π (gaugeTransform4 g U)) = originPlaqAvg (pullbackConfig π U) := by
    intro g U
    have hpull : ∀ W : Config4 L T,
        originPlaqAvg (pullbackConfig π W) =
          (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 W originSite p.1 p.2) := by
      intro W
      unfold originPlaqAvg pullbackConfig plaquetteHol4
      refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
      simp only [hπ_step, hproj0]
    rw [hpull, hpull]
    refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
  rw [meanRect_eq_wilsonExpect4_originPlaqAvg]
  have htemp_eq : wilsonExpect4 L T x (fun U => originPlaqAvg (pullbackConfig (projPeriodic L T) U)) =
      gibbsExpect (wilsonTempAction4 (L := L) (T := T) tSeam x)
        (fun U => originPlaqAvg (pullbackConfig π (embedTempConfig tSeam U))) :=
    wilsonExpect4_eq_temporalGaugeExpect L T tSeam x
      (F := fun U => originPlaqAvg (pullbackConfig π U))
      (measurable_originPlaqAvg.comp (measurable_pullbackConfig π))
      ⟨1, fun U => abs_originPlaqAvg_le_one _⟩ hF_ginv
  rw [htemp_eq]
  -- Step 2: Embed `TempCubeLink K ↪ TempLink4 L T tSeam` and marginalize `wilsonTempCubeExpect`.
  let ιSite : CubeSite K ↪ Site4 L T :=
    ⟨fun c => π (cubeToZ4 K c), fun c₁ c₂ h =>
      cubeToZ4_injective K (hπ_inj _ _ (siteZ4Norm_cubeToZ4_le K c₁)
        (siteZ4Norm_cubeToZ4_le K c₂) h)⟩
  have hιSite : ∀ c : CubeSite K, ιSite c = π (cubeToZ4 K c) := fun _ => rfl
  let ιTemp : TempCubeLink K ↪ TempLink4 L T tSeam :=
    ⟨fun c => ⟨(ιSite c.1.1, c.1.2), Or.inl c.2⟩, fun ⟨⟨c₁, μ₁⟩, h₁⟩ ⟨⟨c₂, μ₂⟩, h₂⟩ h => by
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (ιSite.injective hv.1) hv.2)⟩
  have hlink_eq : ∀ (U : TempLink4 L T tSeam → SU2) (z : SiteZ4) (α : Fin 4),
      siteZ4Norm z ≤ K →
      embedTempConfig tSeam U (π z, α) =
        extendTempCubeConfig K (fun c => U (ιTemp c)) (z, α) := fun U z α hz => by
    by_cases hα : α ≠ 3
    · unfold embedTempConfig extendTempCubeConfig
      split_ifs with h1
      · congr 1
        apply Subtype.ext
        simp only [ιTemp, Function.Embedding.coeFn_mk, hιSite, cubeToZ4_z4ToCube K z hz]
      · exact absurd (Or.inl hα) h1
    · push Not at hα
      have hts : (π z).2.2.2 ≠ tSeam := (hseam_avoid z hz).1
      simp only [embedTempConfig, extendTempCubeConfig, hz, hα, ne_eq, not_true_eq_false,
        false_or, hts, ↓reduceDIte]
  let wCube : Site4 L T → Fin 4 × Fin 4 → ℝ := fun y p =>
    if ∃ c : CubeSite K, ιSite c = y ∧ isCubePlaq K (cubeToZ4 K c) p then x else 0
  let S₂ : (TempLink4 L T tSeam → SU2) → ℝ := fun U =>
    wilsonWeightedAction4 wCube (embedTempConfig tSeam U)
  have hS2_meas : Measurable S₂ :=
    (continuous_wilsonWeightedAction4 wCube).measurable.comp (continuous_embedTempConfig tSeam).measurable
  have hS2_bd : ∃ B : ℝ, ∀ U, |S₂ U| ≤ B := by
    obtain ⟨B, hB⟩ := bounded_wilsonWeightedAction4 wCube
    exact ⟨B, fun U => hB _⟩
  have hS2_eq : ∀ U : TempLink4 L T tSeam → SU2,
      S₂ U = wilsonTempCubeAction K x (fun c => U (ιTemp c)) := by
    intro U
    dsimp only [S₂]
    unfold wilsonWeightedAction4 wilsonTempCubeAction
    let imS : Finset (Site4 L T) := Finset.univ.image ιSite
    rw [← Finset.sum_subset (Finset.subset_univ imS)]
    · rw [Finset.sum_image (fun a _ b _ h => ιSite.injective h)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => ?_
      have hex_iff : (∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p) ↔
          isCubePlaq K (cubeToZ4 K c) p :=
        ⟨fun ⟨c', h1, h2⟩ => (ιSite.injective h1) ▸ h2, fun h => ⟨c, rfl, h⟩⟩
      by_cases hcp : isCubePlaq K (cubeToZ4 K c) p
      · have hex : ∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p :=
          hex_iff.mpr hcp
        simp only [wCube, hex, hcp, ↓reduceIte]
        congr 2
        unfold plaquetteHol4 plaquetteHolZ4
        rcases hcp with ⟨hz0, hz1, hz2⟩
        rw [hιSite c, ← hπ_step, ← hπ_step,
          hlink_eq U _ _ hz0, hlink_eq U _ _ hz1, hlink_eq U _ _ hz2, hlink_eq U _ _ hz0]
      · have hnex : ¬∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p :=
          fun h => hcp (hex_iff.mp h)
        simp only [wCube, hnex, hcp, ↓reduceIte, zero_mul]
    · intro y _ hy
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnex : ¬∃ c : CubeSite K, ιSite c = y ∧ isCubePlaq K (cubeToZ4 K c) p := by
        rintro ⟨c, hc, _⟩
        exact hy (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      simp only [wCube, hnex, ↓reduceIte, zero_mul]
  let Ftemp : (TempLink4 L T tSeam → SU2) → ℝ := fun U =>
    originPlaqAvg (pullbackConfig π (embedTempConfig tSeam U))
  have hF_eq : ∀ U : TempLink4 L T tSeam → SU2,
      Ftemp U = originPlaqAvg (extendTempCubeConfig K (fun c => U (ιTemp c))) := fun U =>
    originPlaqAvg_dep_one _ _ fun ⟨z, α⟩ hz => by
      dsimp only at hz
      exact hlink_eq U z α (by omega)
  have hcube_eq : gibbsExpect S₂ Ftemp = wilsonTempCubeExpect K x originPlaqAvg := by
    have hSfun : S₂ = fun U => wilsonTempCubeAction K x (fun c => U (ιTemp c)) := funext hS2_eq
    have hFfun : Ftemp = fun U => originPlaqAvg (extendTempCubeConfig K (fun c => U (ιTemp c))) :=
      funext hF_eq
    rw [hSfun, hFfun]
    exact gibbsExpect_comp_emb ιTemp (measurable_wilsonTempCubeAction K x)
      (bounded_wilsonTempCubeAction K x)
      (measurable_originPlaqAvg.comp (measurable_extendTempCubeConfig K))
      ⟨1, fun W => abs_originPlaqAvg_le_one _⟩
  change |gibbsExpect (wilsonTempAction4 tSeam x) Ftemp - wilsonTempCubeExpect K x originPlaqAvg| ≤ _
  rw [← hcube_eq]
  -- Step 3: Boundary set `Bset` of temporal-gauge links NOT strictly inside `[-K+1, K-1]⁴`.
  let Bset : Finset (TempLink4 L T tSeam) :=
    Finset.univ.filter fun e => ¬∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1.1
  have hinc_cube : ∀ e : TempLink4 L T tSeam, e ∉ Bset →
      ∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1.1 ∧
        ∀ qp ∈ incidentPlaqs4 e.1,
          ∃ z₀ : SiteZ4, π z₀ = qp.1 ∧ isCubePlaq K z₀ qp.2 ∧
            ∀ e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
              ∃ z' : SiteZ4, π z' = e'.1 ∧ siteZ4Norm z' ≤ siteZ4Norm z + 1 := by
    intro e he
    have hex : ∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1.1 := by
      by_contra hnot
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnot⟩)
    rcases hex with ⟨z, hzK, hze⟩
    refine ⟨z, hzK, hze, fun qp hqp => ?_⟩
    simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hqp
    rcases hqp with ⟨γ, hγ, rfl | rfl⟩
    · let p : Fin 4 × Fin 4 := if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2)
      refine ⟨z, hze, ?_, fun e' he' => ?_⟩
      · refine ⟨by omega, ?_, ?_⟩
        · exact (siteZ4Norm_stepSiteZ4_le z p.1).trans (by omega)
        · exact (siteZ4Norm_stepSiteZ4_le z p.2).trans (by omega)
      · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact ⟨z, hze, by omega⟩
        · exact ⟨stepSiteZ4 z p.1, by rw [hπ_step, hze], siteZ4Norm_stepSiteZ4_le z p.1⟩
        · exact ⟨stepSiteZ4 z p.2, by rw [hπ_step, hze], siteZ4Norm_stepSiteZ4_le z p.2⟩
        · exact ⟨z, hze, by omega⟩
    · let p : Fin 4 × Fin 4 := if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2)
      have hback : π (backSiteZ4 z γ) = backSite4 e.1.1 γ := by
        rw [backSite4_proj_of_step hπ_step, hze]
      have hnorm_p1 : siteZ4Norm (stepSiteZ4 (backSiteZ4 z γ) p.1) ≤ siteZ4Norm z + 1 := by
        dsimp only [p]
        split_ifs
        · exact siteZ4Norm_step_back_le z hγ.symm
        · rw [stepSiteZ4_backSiteZ4]; omega
      have hnorm_p2 : siteZ4Norm (stepSiteZ4 (backSiteZ4 z γ) p.2) ≤ siteZ4Norm z + 1 := by
        dsimp only [p]
        split_ifs
        · rw [stepSiteZ4_backSiteZ4]; omega
        · exact siteZ4Norm_step_back_le z hγ.symm
      refine ⟨backSiteZ4 z γ, hback, ?_, fun e' he' => ?_⟩
      · refine ⟨(siteZ4Norm_backSiteZ4_le z γ).trans (by omega),
          hnorm_p1.trans (by omega), hnorm_p2.trans (by omega)⟩
      · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact ⟨backSiteZ4 z γ, hback, siteZ4Norm_backSiteZ4_le z γ⟩
        · exact ⟨stepSiteZ4 (backSiteZ4 z γ) p.1, by rw [hπ_step, hback], hnorm_p1⟩
        · exact ⟨stepSiteZ4 (backSiteZ4 z γ) p.2, by rw [hπ_step, hback], hnorm_p2⟩
        · exact ⟨backSiteZ4 z γ, hback, siteZ4Norm_backSiteZ4_le z γ⟩
  -- Every `e ∉ Bset` is a bulk spatial link away from `{tSeam, finSuccMod tSeam}`!
  have hbulk : ∀ e : TempLink4 L T tSeam, e ∉ Bset →
      e.1.2 ≠ 3 ∧ e.1.1.2.2.2 ≠ tSeam ∧ e.1.1.2.2.2 ≠ finSuccMod tSeam := by
    intro e he
    obtain ⟨z, hzK, hze, _⟩ := hinc_cube e he
    have hav := hseam_avoid z (by omega)
    rw [hze] at hav
    have hμ : e.1.2 ≠ 3 := by
      rcases e.2 with h1 | h2
      · exact h1
      · exact absurd h2 hav.1
    exact ⟨hμ, hav.1, hav.2⟩
  have hdiff : ∀ e, e ∉ Bset → ∀ U u v,
      wilsonTempAction4 tSeam x (Function.update U e u) -
          wilsonTempAction4 tSeam x (Function.update U e v) =
        S₂ (Function.update U e u) - S₂ (Function.update U e v) := by
    intro e he U u v
    obtain ⟨z, hzK, hze, hinc⟩ := hinc_cube e he
    dsimp only [wilsonTempAction4, S₂]
    rw [embedTempConfig_update, embedTempConfig_update, wilsonAction4_eq_weighted]
    unfold wilsonWeightedAction4
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hmem : (y, p) ∈ incidentPlaqs4 e.1
    · obtain ⟨z₀, hz₀_eq, hz₀_cp, _⟩ := hinc (y, p) hmem
      let c₀ : CubeSite K := z4ToCube K z₀ hz₀_cp.1
      have hc₀_eq : cubeToZ4 K c₀ = z₀ := cubeToZ4_z4ToCube K z₀ hz₀_cp.1
      have hιc₀ : ιSite c₀ = y := by rw [hιSite, hc₀_eq]; exact hz₀_eq
      have hw2 : wCube y p = x := by
        have hex : ∃ c : CubeSite K, ιSite c = y ∧ isCubePlaq K (cubeToZ4 K c) p :=
          ⟨c₀, hιc₀, by rwa [hc₀_eq]⟩
        simp only [wCube, hex, ↓reduceIte]
      rw [hw2]
    · have he_not : e.1 ∉ plaqLinks4 y p.1 p.2 := fun h =>
        hmem (mem_incidentPlaqs4_of_mem_plaqLinks4 hp h)
      have hhol : plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u) y p.1 p.2 =
          plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 v) y p.1 p.2 :=
        plaquetteHol4_congr_plaqLinks4 fun l hl => by
          have hne : l ≠ e.1 := fun h => he_not (h ▸ hl)
          simp [Function.update, hne]
      rw [hhol, sub_self, sub_self]
  let d : TempLink4 L T tSeam → ℝ := fun e =>
    if h : ∃ c : CubeSite K, ιSite c = e.1.1 then
      (siteZ4Norm (cubeToZ4 K (Classical.choose h)) : ℝ)
    else (K : ℝ)
  have hd_val : ∀ (z : SiteZ4) (hz : siteZ4Norm z ≤ K) (e : TempLink4 L T tSeam),
      e.1.1 = π z → d e = (siteZ4Norm z : ℝ) := fun z hz e hez => by
    let c : CubeSite K := z4ToCube K z hz
    have hc : ιSite c = e.1.1 := by rw [hez, hιSite]; simp [c, cubeToZ4_z4ToCube K z hz]
    have hex : ∃ c' : CubeSite K, ιSite c' = e.1.1 := ⟨c, hc⟩
    have hch : Classical.choose hex = c := ιSite.injective ((Classical.choose_spec hex).trans hc.symm)
    dsimp only [d]
    simp only [hex, ↓reduceDIte, hch, c, cubeToZ4_z4ToCube K z hz]
  have hd_lip : ∀ e, e ∉ Bset → ∀ e', wilsonTempChordalMatrix tSeam x e e' ≠ 0 →
      d e' ≤ d e + 1 := by
    intro e he e' hne
    obtain ⟨z, hzK, hze, hinc⟩ := hinc_cube e he
    have hde : d e = (siteZ4Norm z : ℝ) := hd_val z (by omega) e hze.symm
    unfold wilsonTempChordalMatrix at hne
    by_cases heq : e' = e
    · simp [heq] at hne
    · simp only [heq, ↓reduceIte] at hne
      have hsum_ne : (∑ qp ∈ incidentPlaqs4 e.1,
          if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) ≠ 0 :=
        right_ne_zero_of_mul hne
      obtain ⟨qp, hqp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have he'_mem : e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
        have htm : e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 := by
          by_contra hnot; simp [hnot] at hterm
        exact (Finset.mem_filter.mp htm).2
      obtain ⟨_, _, _, hlinks⟩ := hinc qp hqp
      obtain ⟨z', hz'_eq, hz'_le⟩ := hlinks e'.1 he'_mem
      have hde' : d e' = (siteZ4Norm z' : ℝ) := hd_val z' (by omega) e' hz'_eq.symm
      rw [hde, hde']
      exact_mod_cast hz'_le
  have hD : ∀ e ∈ Bset, (K : ℝ) ≤ d e := by
    intro e he
    have hnot : ¬∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1.1 := (Finset.mem_filter.mp he).2
    dsimp only [d]
    split_ifs with hex
    · have hnorm_le : siteZ4Norm (cubeToZ4 K (Classical.choose hex)) ≤ K :=
        siteZ4Norm_cubeToZ4_le K _
      have hnotlt : ¬siteZ4Norm (cubeToZ4 K (Classical.choose hex)) < K := fun hlt =>
        hnot ⟨cubeToZ4 K (Classical.choose hex), hlt, Classical.choose_spec hex⟩
      have heqK : siteZ4Norm (cubeToZ4 K (Classical.choose hex)) = K := by omega
      exact_mod_cast heqK.ge
    · exact le_rfl
  -- Step 4: Apply `singleLink_dobrushin_chordal_boundary_comparison` directly to `Ftemp` (already chordal-Lip!).
  obtain ⟨hF_lip, _, hsum_v⟩ := originPlaqAvg_pullback_chordalLip hL2 hT2 tSeam
  have hα_pos : 0 < 7 * x / 2 := by linarith
  have hα_lt : 7 * x / 2 < 1 := by linarith
  let lam : ℝ := -Real.log (7 * x / 2)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hcomp := singleLink_dobrushin_chordal_boundary_comparison
    (measurable_wilsonTempAction4 tSeam x) (bounded_wilsonTempAction4 tSeam x)
    hS2_meas hS2_bd Bset hdiff hα_pos hα_lt
    (wilsonTempChordalMatrix_nonneg tSeam hx_pos.le) (wilsonTempChordalMatrix_diag tSeam x)
    (fun e _ F' v' _ _ hFl =>
      singleLinkCond_wilsonTempAction4_chordalLip hL2 hT2 tSeam hx_pos.le e hFl)
    (fun e he => by
      obtain ⟨hμ, ht1, ht2⟩ := hbulk e he
      have h := wilsonTempChordalMatrix_bulk_row_sum_le tSeam hx_pos.le e hμ ht1 ht2
      linarith)
    hd_lip hD
    (measurable_originPlaqAvg.comp ((measurable_pullbackConfig π).comp (continuous_embedTempConfig tSeam).measurable))
    ⟨1, fun U => abs_originPlaqAvg_le_one _⟩
    hF_lip
  -- Every `e` with `originPlaqTempLipVec tSeam e ≠ 0` has `d e ≤ 1`!
  have hpref : ∑ e : TempLink4 L T tSeam, Real.exp (lam * d e) * originPlaqTempLipVec tSeam e ≤
      4 * Real.exp lam := by
    have hstep1 : ∑ e : TempLink4 L T tSeam, Real.exp (lam * d e) * originPlaqTempLipVec tSeam e ≤
        Real.exp lam * ∑ e : TempLink4 L T tSeam, originPlaqTempLipVec tSeam e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hv0 : originPlaqTempLipVec tSeam e = 0
      · simp [hv0]
      · unfold originPlaqTempLipVec at hv0
        have hsum_ne : (∑ p ∈ plaqPairs4,
            if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) ≠ 0 :=
          right_ne_zero_of_mul hv0
        obtain ⟨p, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have he_mem : e.1 ∈ plaqLinks4 originSite p.1 p.2 := by
          by_contra hnot; simp [hnot] at hterm
        have hde1 : d e ≤ 1 := by
          simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he_mem
          rcases he_mem with h1 | h2 | h3 | h4
          · have hez : e.1.1 = π (0, 0, 0, 0) := by rw [congrArg Prod.fst h1, hproj0]
            rw [hd_val (0, 0, 0, 0) (by simp [siteZ4Norm]) e hez]
            simp [siteZ4Norm]
          · have hez : e.1.1 = π (stepSiteZ4 (0, 0, 0, 0) p.1) := by
              rw [congrArg Prod.fst h2, hπ_step, hproj0]
            have hn1 : siteZ4Norm (stepSiteZ4 (0, 0, 0, 0) p.1) ≤ 1 := by
              simpa [siteZ4Norm] using siteZ4Norm_stepSiteZ4_le (0, 0, 0, 0) p.1
            rw [hd_val _ (by omega) e hez]
            exact_mod_cast hn1
          · have hez : e.1.1 = π (stepSiteZ4 (0, 0, 0, 0) p.2) := by
              rw [congrArg Prod.fst h3, hπ_step, hproj0]
            have hn1 : siteZ4Norm (stepSiteZ4 (0, 0, 0, 0) p.2) ≤ 1 := by
              simpa [siteZ4Norm] using siteZ4Norm_stepSiteZ4_le (0, 0, 0, 0) p.2
            rw [hd_val _ (by omega) e hez]
            exact_mod_cast hn1
          · have hez : e.1.1 = π (0, 0, 0, 0) := by rw [congrArg Prod.fst h4, hproj0]
            rw [hd_val (0, 0, 0, 0) (by simp [siteZ4Norm]) e hez]
            simp [siteZ4Norm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hF_lip.1 e)
        nlinarith
    calc
      ∑ e : TempLink4 L T tSeam, Real.exp (lam * d e) * originPlaqTempLipVec tSeam e
          ≤ Real.exp lam * ∑ e : TempLink4 L T tSeam, originPlaqTempLipVec tSeam e := hstep1
      _ ≤ Real.exp lam * 4 := mul_le_mul_of_nonneg_left hsum_v (Real.exp_pos _).le
      _ = 4 * Real.exp lam := mul_comm _ _
  have hexp_pow : Real.exp lam * Real.exp (-lam * (K : ℝ)) = (7 * x / 2) ^ (K - 1) := by
    rw [← Real.exp_add]
    have hcast : lam + -lam * (K : ℝ) = ((K - 1 : ℕ) : ℝ) * (-lam) := by
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hK1]; ring
    rw [hcast, Real.exp_natCast_mul]
    dsimp only [lam]
    rw [neg_neg, Real.exp_log hα_pos]
  calc
    |gibbsExpect (wilsonTempAction4 tSeam x) Ftemp - gibbsExpect S₂ Ftemp|
        ≤ 2 * (∑ e : TempLink4 L T tSeam, Real.exp (lam * d e) * originPlaqTempLipVec tSeam e) *
            Real.exp (-lam * (K : ℝ)) := hcomp
    _ ≤ 2 * (4 * Real.exp lam) * Real.exp (-lam * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref (by norm_num))
            (Real.exp_pos _).le
    _ = 8 * (Real.exp lam * Real.exp (-lam * (K : ℝ))) := by ring
    _ = 8 * (7 * x / 2) ^ (K - 1) := by rw [hexp_pow]

/-- **20.57× Two-Box Plaquette-Mean Difference Bound (`0 ≤ x < 2 / 7`)**:
for any `0 ≤ x < 2 / 7` and any two periodic 4-tori `L₁³ × T₁` and `L₂³ × T₂` with
`2 ≤ K`, `2 * K + 1 ≤ L₁, L₂`, `2 * K + 4 ≤ T₁, T₂`,
`|meanRect L₁ L₁ L₁ T₁ x - meanRect L₂ L₂ L₂ T₂ x| ≤ 16 * (7 * x / 2) ^ (K - 1)`. -/
theorem meanRect_diff_2_7
    {L₁ T₁ L₂ T₂ K : ℕ} [NeZero L₁] [NeZero T₁] [NeZero L₂] [NeZero T₂]
    (hK : 2 ≤ K) (hL₁ : 2 * K + 1 ≤ L₁) (hT₁ : 2 * K + 4 ≤ T₁)
    (hL₂ : 2 * K + 1 ≤ L₂) (hT₂ : 2 * K + 4 ≤ T₂)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 2 / 7) :
    |meanRect L₁ L₁ L₁ T₁ x - meanRect L₂ L₂ L₂ T₂ x| ≤
      16 * (7 * x / 2) ^ (K - 1) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u → u < 2 / 7 →
      |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u| ≤
        16 * (7 * u / 2) ^ (K - 1) := by
    intro u hu0 hu1
    have h1 := wilsonPeriodic_tempCube_comparison_2_7 L₁ T₁ K hK hL₁ hT₁ hu0 hu1
    have h2 := wilsonPeriodic_tempCube_comparison_2_7 L₂ T₂ K hK hL₂ hT₂ hu0 hu1
    have htri : |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u| ≤
        |meanRect L₁ L₁ L₁ T₁ u - wilsonTempCubeExpect K u originPlaqAvg| +
        |meanRect L₂ L₂ L₂ T₂ u - wilsonTempCubeExpect K u originPlaqAvg| := by
      have := abs_sub_le (meanRect L₁ L₁ L₁ T₁ u) (wilsonTempCubeExpect K u originPlaqAvg)
        (meanRect L₂ L₂ L₂ T₂ u)
      rwa [abs_sub_comm (wilsonTempCubeExpect K u originPlaqAvg)] at this
    linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hlim_lhs : Tendsto (fun u => |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |meanRect L₁ L₁ L₁ T₁ 0 - meanRect L₂ L₂ L₂ T₂ 0|) :=
      (((meanRect_cont L₁ L₁ L₁ T₁).sub (meanRect_cont L₂ L₂ L₂ T₂)).abs.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun u : ℝ => (16 : ℝ) * (7 * u / 2) ^ (K - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((16 : ℝ) * (7 * 0 / 2) ^ (K - 1))) :=
      (continuous_const.mul (((continuous_const.mul continuous_id).div_const 2).pow (K - 1))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2 / 7)] with u hu
    exact hpos_case hu.1 hu.2
  · exact hpos_case hx_pos hx

/-- Explicit 20.57× rectangular defect bound on literal `rectDefect t β` for `0 ≤ β < 2 / 7`. -/
theorem rectDefect_le_2_7 {t : ℕ} (ht : 8 ≤ t) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 / 7) :
    rectDefect t β ≤
      324 * (t : ℝ) ^ 4 * 16 * β * (7 * β / 2) ^ ((t - 4) / 2 - 1) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (3 * t) := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [← rectDefect_identity t β]
  have hbound_int : (∫ x in (0 : ℝ)..β,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x) ≤
      16 * (7 * β / 2) ^ ((t - 4) / 2 - 1) * β := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) β,
        meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x ≤
          16 * (7 * β / 2) ^ ((t - 4) / 2 - 1) := by
      intro x hx
      refine (le_abs_self _).trans ?_
      have hdiff := meanRect_diff_2_7 (L₁ := 3 * t) (T₁ := t)
        (L₂ := 3 * t) (T₂ := 2 * t) (K := (t - 4) / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx.1 (hx.2.trans_lt hβ)
      refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hβ0
      (((meanRect_cont _ _ _ _).sub (meanRect_cont _ _ _ _)).intervalIntegrable 0 β)
      (continuous_const.intervalIntegrable 0 β) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 324 * (t : ℝ) ^ 4)
  linarith

/-- Explicit 20.57× symmetric-cube Wilson pressure bound on literal `ThermalBridge.Wilson.P L β`
for `0 ≤ β < 2 / 7`. -/
theorem wilson_P_le_2_7 {L : ℕ} (hL : 8 ≤ L) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 / 7) :
    ThermalBridge.Wilson.P L β ≤
      486 * (L : ℝ) ^ 4 * 16 * β * (7 * β / 2) ^ ((L - 4) / 2 - 1) := by
  have : NeZero L := ⟨by omega⟩
  have : NeZero (3 * L) := ⟨by omega⟩
  rw [← ThermalBridge.Wilson.identity L β]
  have hbound_int : (∫ x in (0 : ℝ)..β,
      ThermalBridge.Wilson.mean L x - ThermalBridge.Wilson.mean (3 * L) x) ≤
      16 * (7 * β / 2) ^ ((L - 4) / 2 - 1) * β := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) β,
        ThermalBridge.Wilson.mean L x - ThermalBridge.Wilson.mean (3 * L) x ≤
          16 * (7 * β / 2) ^ ((L - 4) / 2 - 1) := by
      intro x hx
      rw [wilson_mean_eq_meanRect, wilson_mean_eq_meanRect]
      refine (le_abs_self _).trans ?_
      have hdiff := meanRect_diff_2_7 (L₁ := L) (T₁ := L)
        (L₂ := 3 * L) (T₂ := 3 * L) (K := (L - 4) / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx.1 (hx.2.trans_lt hβ)
      refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hβ0
      (((ThermalBridge.Wilson.mean_cont L).sub
        (ThermalBridge.Wilson.mean_cont (3 * L))).intervalIntegrable 0 β)
      (continuous_const.intervalIntegrable 0 β) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 486 * (L : ℝ) ^ 4)
  linarith

/-- Unconditional 20.57× Route 2 rectangular defect bound (`0 ≤ β < 2 / 7`):
`rectDefect t β ≤ 1 / 1000` for all `t ≥ t₀`. -/
theorem wilson_strong_coupling_defect_2_7 {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 / 7) :
    ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → rectDefect t β ≤ 1 / 1000 := by
  have hlim : Tendsto (fun t : ℕ =>
      324 * 16 * β * ((t : ℝ) ^ 4 * (7 * β / 2) ^ ((t - 4) / 2 - 1)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_poly_geom_decay_shift 4 (by linarith) (by linarith)).const_mul
      (324 * 16 * β)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)))
  refine ⟨max 8 N, le_trans (by decide) (le_max_left 8 N), fun t ht => ?_⟩
  have h1 := rectDefect_le_2_7 (le_trans (le_max_left 8 N) ht) hβ0 hβ
  have h2 := (hN t (le_trans (le_max_right 8 N) ht)).le
  linarith

/-- Unconditional 20.57× Route 1 symmetric-cube Wilson pressure bound (`0 ≤ β < 2 / 7`):
`ThermalBridge.Wilson.P L β ≤ 3 / 2000` for all `L ≥ L₀`. -/
theorem wilson_strong_coupling_pressure_2_7 {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 / 7) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ThermalBridge.Wilson.P L β ≤ 3 / 2000 := by
  have hlim : Tendsto (fun L : ℕ =>
      486 * 16 * β * ((L : ℝ) ^ 4 * (7 * β / 2) ^ ((L - 4) / 2 - 1)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_poly_geom_decay_shift 4 (by linarith) (by linarith)).const_mul
      (486 * 16 * β)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2000)))
  refine ⟨max 8 N, le_trans (by decide) (le_max_left 8 N), fun L hL => ?_⟩
  have h1 := wilson_P_le_2_7 (le_trans (le_max_left 8 N) hL) hβ0 hβ
  have h2 := (hN L (le_trans (le_max_right 8 N) hL)).le
  linarith

/-- **HEADLINE 20.57× LITERAL VOLUME-UNIFORM `TransferGap` (`0 ≤ β < 2 / 7`, ZERO Gauge-Fixing Caveat!)**:
for EVERY `0 ≤ β < 2 / 7` (`≈ 0.28571`, a `20.57×` upgrade over `1 / 72`) and EVERY `a_time > 0`,
there exist `n₀ ≥ 3` and `m > 0` such that for ALL spatial cube sizes `n ≥ n₀`, the genuine
gauge-invariant Lüscher transfer operator `wilsonPhysTransfer n n n β` on `physSpace n n n`
satisfies `TransferGap` with uniform mass gap `m`. -/
theorem wilson_volume_gap_2_7 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < 2 / 7) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (_ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (_ : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect_2_7 hβ0 hβ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn => ?_⟩
  exact wilson_transferGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl)

/-- **HEADLINE 20.57× LITERAL `SelectedSectorGap` (`0 ≤ β < 2 / 7`, ZERO Gauge-Fixing Caveat!)**:
uniform spectral gap on all 7 non-trivial `ℤ₂³` electric-flux sectors `fluxSector n n n e`
(`e ≠ fun _ => false`) for ALL spatial cube sizes `n ≥ n₀`. -/
theorem wilson_fluxSector_gap_2_7 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < 2 / 7) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (_ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (_ : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect_2_7 hβ0 hβ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn e he => ?_⟩
  exact wilson_fluxSectorGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl) e he

end TemporalGaugeUpgrade27

end Results.YMLiteral4DSU2
end
