module

public import ym_literal_4d.su2_w1_lip
public import ym_literal_4d.temporal_gauge_and_blocks
public import ym_literal_4d.plaq_nonadditive_cert
public import ym_literal_4d.plaq_marginal_literal
public import ym_literal_4d.plaq4_nonadditive_kernel
public import ym_literal_4d.literal_single_link_gap

/-!
# Literal 4D `SU(2)` 4-Link Plaquette Block Mass Gap (`0 ≤ β ≤ 31 / 100 = 0.310`, `22.32×` Past `1/72`)

Zero-hypothesis, pure-Lean 4 proof directly on the genuine literal 4D `SU(2)` Wilson lattice
integrals and transfer operator (`YMMassGap.SU2`, `su2Haar`, `wilsonAction4`, `wilsonExpect4`,
`meanRect`, `rectDefect`, `wilsonPhysTransfer n n n β`, `TransferGap`, `SelectedSectorGap`):

1. **Unconditional 4-slot non-additive 4-link plaquette sensitivity (`Section 1`)**:
   - Discharges the `hW1` parameter of `plaq4_nonadditive_sensitivity_le` directly via the
     unconditional chordal `W₁ ≤ 1/4` theorem `su2_boltzmann_chordal_lipschitz_quarter_of_lip`.
   - Identifies `plaq4Expect` with the product-Haar Gibbs expectation `plaq4PiExpect` on
     `Fin 4 → SU2`, rotates all 4 plaquette slots via a single measure-preserving cyclic-inversion
     automorphism `plaq4Rot`, and proves the 4-staple telescoping bound
     `plaq4PiExpect_shift_all_le` for all `0 < β ≤ 31 / 100`.
2. **Literal 4D spatial-plaquette block conditional kernel (`Section 2`)**:
   - On any 4D periodic torus `L³ × T` (`3 ≤ L`, `2 ≤ T`) in exact temporal gauge
     `TempLink4 L T tSeam`, proves that no external plaquette `qp ≠ q` can contain two distinct
     links of a spatial plaquette `q` (`no_two_spatialPlaqLinks_in_ext_plaq`).
   - Decomposes `wilsonTempAction4 tSeam β` on `blockUpdate U (spatialPlaqSupp tSeam q) u` into
     `C_ext + plaq4Action β (extPlaqStaple tSeam β U q) u` with exact `M = 5` external staple norm
     bound (`≤ 5 * β`) and exact external staple shift bound via
     `sqrt_qnormSq_wilsonWeightedStaple4_sub_le`.
   - Proves `blockCond_wilsonTempAction4_chordalLip` directly on literal `blockCond`.
3. **Spatially-periodic temporal slab comparison & `22.32×` literal mass gap (`Section 3`)**:
   - Covers every interior spatial link (`timeDistT < K`) with exact multiplicity `m = 4` by
     purely spatial 4-link plaquettes (`ιInt`), achieving exact external link count `≤ 11`
     (`14 - 3`) and aggregated block Dobrushin row-sum `≤ plaqNonAddLoadL2 β 11 5 ≤ 995 / 1000 < 1`
     for all `0 < β ≤ 31 / 100` with step-1 temporal distance `d e' ≤ d e + 1`.
   - Compares `meanRect L L L T x` to the `T`-independent open-time spatial slab expectation
     `wilsonTempSlabExpect L K x`, proving `|meanRect L L L T₁ x - meanRect L L L T₂ x| ≤ 16 * (995 / 1000) ^ (K - 1)`
     for `3 ≤ L`, `2 ≤ K`, `2 * K + 4 ≤ T₁, T₂`, `0 ≤ x ≤ 31 / 100`.
   - Feeds `rectDefect_identity` + `wilson_transferGap_of_defect` + `wilson_fluxSectorGap_of_defect`
     to prove **`wilson_volume_gap_31_100`** (`TransferGap`) and **`wilson_fluxSector_gap_31_100`**
     (`SelectedSectorGap`) for ALL **`0 ≤ β ≤ 31 / 100 = 0.310`** (`22.32×` past `1/72`) with
     ZERO abstract `BlockGlauberW1System` hypothesis, ZERO `C¹` hypothesis, ZERO additive-observable
     restriction, and ZERO gauge-fixing caveat in the final gauge-invariant statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators
open YMMassGap
open YMMassGap.VolumeGap
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open Results.YMSU2PlaquetteDobrushin

namespace Results.YMLiteral4DSU2

local instance instDecidableEqTempLink4 {L T : ℕ} (tSeam : Fin T) :
    DecidableEq (TempLink4 L T tSeam) := Subtype.instDecidableEq

/-! ## Section 1. Unconditional 4-Slot Non-Additive 4-Link Plaquette Sensitivity -/

section Plaq4AllSlots

/-- Unconditional single-link `W₁ ≤ 1/4` bridge matching the signature expected by
`plaq4_nonadditive_sensitivity_le`. -/
private lemma literal_su2_w1_quarter (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    |su2Expect V' f - su2Expect V f| ≤
      (1 / 4) * L * Real.sqrt (qnormSq (fun k => V' k - V k)) := by
  have h := su2_boltzmann_chordal_lipschitz_quarter_of_lip V V' hL hlip
  have heq : (V' - V) = fun k => V' k - V k := rfl
  rw [heq] at h
  linarith

/-- Explicit regime certificates for `0 ≤ β ≤ 31 / 100` at `M = 5`:
`plaqS1 β 5 ≤ 1/2`, `plaqDelta β 5 < 1`, and the 3-way chord domination inequality. -/
lemma plaq_regime_31_100_certs {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100) :
    plaqS1 β 5 ≤ 1 / 2 ∧
    plaqDelta β 5 < 1 ∧
    (3 - Real.sqrt 2 * (1 + β / 4)) * plaqAL2 β 5 ≤ β / 4 := by
  have hexpB : Real.exp (17 / 50 : ℝ) ≤ 141 / 100 := by
    have hinv := Real.exp_bound (x := (17 / 50 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    rw [abs_le] at hinv
    have h7 := hinv.2
    simp [Finset.sum_range_succ, Nat.factorial] at h7
    linarith
  have hcert34 := plaq_endpoint_cert (β := 17 / 50) (M := 5)
    (s9_lb := 344 / 100) (s4_ub := 263 / 100) (s3_lb := 173 / 100)
    (expB_ub := 141 / 100) (expS1_ub := 102 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hexpB (by
      intro m hm m2 hm2 s1 hs1 s2 hs2 s3 hs3 r4 hr4
      subst hm hm2 hs1 hs2 hs3 hr4
      refine ⟨(exp_le_inv_one_sub (by unfold c1 c0; norm_num)).trans (by unfold c1 c0; norm_num),
        by unfold c1 c0; norm_num, by unfold c1 c0; norm_num⟩)
  have hs1_34 : plaqS1 (17 / 50) 5 ≤ 1 / 2 := by
    unfold plaqS1 mUB c1 c0
    have hsq3 : (3 : ℝ) ≤ Real.sqrt (9 + (5 * (17 / 50 : ℝ)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hm_le : 5 * (17 / 50 : ℝ) / (1 + Real.sqrt (9 + (5 * (17 / 50 : ℝ)) ^ 2)) ≤ 17 / 40 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hm_nn : 0 ≤ 5 * (17 / 50 : ℝ) / (1 + Real.sqrt (9 + (5 * (17 / 50 : ℝ)) ^ 2)) := by positivity
    have hpow := pow_le_pow_left₀ hm_nn hm_le 3
    have hc_le : ((17 / 50 : ℝ) + (17 / 50) ^ 3 / 12) / (1 + (17 / 50) ^ 2 / 8) ≤ 1 := by norm_num
    have hmul := mul_le_mul hc_le hpow (by positivity) (by norm_num)
    exact hmul.trans (by norm_num)
  have hs1 : plaqS1 β 5 ≤ 1 / 2 :=
    (plaqS1_mono hβ0 (hβ1.trans (by norm_num)) (by norm_num)).trans hs1_34
  have hδ : plaqDelta β 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono hβ0 (hβ1.trans (by norm_num)) (by norm_num)) hcert34.2.1
  have hdom : (3 - Real.sqrt 2 * (1 + β / 4)) * plaqAL2 β 5 ≤ β / 4 :=
    plaqAL2_dom_cert hβ0 hβ1
  exact ⟨hs1, hδ, hdom⟩

/-- 4-link plaquette Gibbs action on `Fin 4 → SU2` with external staple fields `V : Fin 4 → Fin 4 → ℝ`. -/
def plaq4Action (β : ℝ) (V : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → SU2) : ℝ :=
  β * plaqTrace4 (u 0) (u 1) (u 2) (u 3) + ∑ a : Fin 4, qdot (u a).1 (V a)

/-- 4-link plaquette Gibbs expectation on `Fin 4 → SU2` under `piHaar (Fin 4)`. -/
def plaq4PiExpect (β : ℝ) (V : Fin 4 → Fin 4 → ℝ) (F : (Fin 4 → SU2) → ℝ) : ℝ :=
  gibbsExpect (plaq4Action β V) F

private lemma continuous_plaq4Action (β : ℝ) (V : Fin 4 → Fin 4 → ℝ) :
    Continuous (plaq4Action β V) := by
  unfold plaq4Action plaqTrace4
  have htr : Continuous (fun u : Fin 4 → SU2 =>
      β * (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹).normTrace) := by
    have hm : Continuous (fun u : Fin 4 → SU2 => u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) :=
      ((((continuous_apply (0 : Fin 4)).mul (continuous_apply (1 : Fin 4))).mul
        (continuous_apply (2 : Fin 4)).inv).mul (continuous_apply (3 : Fin 4)).inv)
    exact continuous_const.mul (SU2.continuous_normTrace.comp hm)
  have hsum : Continuous (fun u : Fin 4 → SU2 => ∑ a : Fin 4, qdot (u a).1 (V a)) := by
    refine continuous_finsetSum _ fun a _ => ?_
    unfold qdot
    have hc : ∀ k : Fin 4, Continuous (fun u : Fin 4 → SU2 => (u a).1 k * V a k) := fun k =>
      ((continuous_su2_coord k).comp (continuous_apply a)).mul continuous_const
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  exact htr.add hsum

/-- Canonical measurable equivalence `(Fin 4 → SU2) ≃ᵐ SU2 × (SU2 × (SU2 × SU2))`. -/
private def fin4ToProd4 : (Fin 4 → SU2) ≃ᵐ SU2 × (SU2 × (SU2 × SU2)) where
  toFun u := (u 0, (u 1, (u 2, u 3)))
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  measurable_toFun :=
    (measurable_pi_apply (0 : Fin 4)).prodMk
      ((measurable_pi_apply (1 : Fin 4)).prodMk
        ((measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply (3 : Fin 4))))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurePreserving_fin4ToProd4_symm :
    MeasurePreserving fin4ToProd4.symm
      (su2Haar.prod (su2Haar.prod (su2Haar.prod su2Haar))) (piHaar (Fin 4)) := by
  refine ⟨fin4ToProd4.symm.measurable, ?_⟩
  unfold piHaar
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply fin4ToProd4.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : fin4ToProd4.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ (s 2 ×ˢ s 3)) := by
    ext ⟨a, b, c, d⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    change (∀ i : Fin 4, (![a, b, c, d] : Fin 4 → SU2) i ∈ s i) ↔ a ∈ s 0 ∧ b ∈ s 1 ∧ c ∈ s 2 ∧ d ∈ s 3
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i <;> assumption
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
  ring

private lemma integral_piHaar_fin4 {H : (Fin 4 → SU2) → ℝ} (hH : Continuous H) :
    ∫ u : Fin 4 → SU2, H u ∂piHaar (Fin 4) =
      ∫ u₀ : SU2, ∫ u₁ : SU2, ∫ u₂ : SU2, ∫ u₃ : SU2,
        H ![u₀, u₁, u₂, u₃] ∂su2Haar ∂su2Haar ∂su2Haar ∂su2Haar := by
  have hcomp := measurePreserving_fin4ToProd4_symm.integral_comp' (g := H)
  rw [← hcomp]
  have hcont_symm : Continuous (fin4ToProd4.symm : SU2 × (SU2 × (SU2 × SU2)) → Fin 4 → SU2) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hint1 : Integrable (fun p : SU2 × (SU2 × (SU2 × SU2)) => H (fin4ToProd4.symm p))
      (su2Haar.prod (su2Haar.prod (su2Haar.prod su2Haar))) :=
    (hH.comp hcont_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  change ∫ q : SU2 × (SU2 × SU2), H ![u₀, q.1, q.2.1, q.2.2] ∂(su2Haar.prod (su2Haar.prod su2Haar)) = _
  have hc2 : Continuous (fun q : SU2 × (SU2 × SU2) => H ![u₀, q.1, q.2.1, q.2.2]) :=
    hH.comp (hcont_symm.comp (continuous_const.prodMk continuous_id))
  have hint2 : Integrable (fun q : SU2 × (SU2 × SU2) => H ![u₀, q.1, q.2.1, q.2.2])
      (su2Haar.prod (su2Haar.prod su2Haar)) :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
  change ∫ r : SU2 × SU2, H ![u₀, u₁, r.1, r.2] ∂(su2Haar.prod su2Haar) = _
  have hc3 : Continuous (fun r : SU2 × SU2 => H ![u₀, u₁, r.1, r.2]) :=
    hc2.comp (continuous_const.prodMk continuous_id)
  have hint3 : Integrable (fun r : SU2 × SU2 => H ![u₀, u₁, r.1, r.2]) (su2Haar.prod su2Haar) :=
    hc3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_prod _ hint3

private lemma su2Z_pos_pb (W : Fin 4 → ℝ) : 0 < su2Z W := by
  have hc : Continuous (fun u : SU2 => Real.exp (qdot u.1 W)) := by
    unfold qdot
    have hk : ∀ k : Fin 4, Continuous (fun u : SU2 => u.1 k * W k) := fun k =>
      (continuous_su2_coord k).mul continuous_const
    exact ((((hk 0).add (hk 1)).add (hk 2)).add (hk 3)).rexp
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SU2)) hc.continuousOn
  have hle := integral_mono (integrable_const (μ := su2Haar) (Real.exp (qdot u0.1 W)))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun u => hu0 (Set.mem_univ u)
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Exact identification of `plaq4PiExpect` (Gibbs expectation under `piHaar (Fin 4)`) with
`plaq4Expect` (iterated `su2Expect3` over `u₁, u₂, u₃` inside `su2Haar` over `u₀`). -/
lemma plaq4PiExpect_eq_plaq4Expect (β : ℝ) (V : Fin 4 → Fin 4 → ℝ)
    {F : (Fin 4 → SU2) → ℝ} (hF : Continuous F) :
    plaq4PiExpect β V F =
      plaq4Expect β (V 0) (V 1) (V 2) (V 3) (fun u₀ u₁ u₂ u₃ => F ![u₀, u₁, u₂, u₃]) := by
  have hZ1 : 0 < su2Z (V 1) := su2Z_pos_pb (V 1)
  have hZ2 : 0 < su2Z (V 2) := su2Z_pos_pb (V 2)
  have hZ3 : 0 < su2Z (V 3) := su2Z_pos_pb (V 3)
  have hZprod_ne : su2Z (V 1) * su2Z (V 2) * su2Z (V 3) ≠ 0 := by positivity
  have hact_c : Continuous (plaq4Action β V) := continuous_plaq4Action β V
  have hfact : ∀ (G : (Fin 4 → SU2) → ℝ), Continuous G →
      (∫ u : Fin 4 → SU2, G u * Real.exp (plaq4Action β V u) ∂piHaar (Fin 4)) =
        (su2Z (V 1) * su2Z (V 2) * su2Z (V 3)) *
          ∫ u₀ : SU2,
            su2Expect3 (V 1) (V 2) (V 3)
              (fun u₁ u₂ u₃ => G ![u₀, u₁, u₂, u₃] * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) *
              Real.exp (qdot u₀.1 (V 0)) ∂su2Haar := by
    intro G hG
    have hGc : Continuous (fun u : Fin 4 → SU2 => G u * Real.exp (plaq4Action β V u)) :=
      hG.mul hact_c.rexp
    rw [integral_piHaar_fin4 hGc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
    have hsplit : ∀ u₁ u₂ u₃ : SU2,
        G ![u₀, u₁, u₂, u₃] * Real.exp (plaq4Action β V ![u₀, u₁, u₂, u₃]) =
          ((G ![u₀, u₁, u₂, u₃] * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) *
            Real.exp (qdot u₃.1 (V 3))) * Real.exp (qdot u₂.1 (V 2)) *
              Real.exp (qdot u₁.1 (V 1)) * Real.exp (qdot u₀.1 (V 0)) := fun u₁ u₂ u₃ => by
      unfold plaq4Action
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    simp_rw [hsplit]
    simp_rw [integral_mul_const]
    unfold su2Expect3 su2Expect
    simp only [div_eq_inv_mul, mul_assoc, integral_const_mul]
    field_simp [hZ1.ne', hZ2.ne', hZ3.ne']
  unfold plaq4PiExpect gibbsExpect gibbsPartition gibbsWeight plaq4Expect
  rw [inv_mul_eq_div]
  have hnum := hfact F hF
  have hden := hfact (fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at hden
  rw [hnum, hden, mul_div_mul_left _ _ hZprod_ne]

/-- Cyclic-inversion measure-preserving automorphism of `Fin 4 → SU2` rotating slot `1 → 0`
while preserving `plaqTrace4`. -/
private def plaq4Rot : (Fin 4 → SU2) ≃ᵐ (Fin 4 → SU2) where
  toFun u := ![u 1, (u 2)⁻¹, u 3, (u 0)⁻¹]
  invFun v := ![(v 3)⁻¹, v 0, (v 1)⁻¹, v 2]
  left_inv u := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_pi_apply (1 : Fin 4)
    · exact continuous_inv.measurable.comp (measurable_pi_apply (2 : Fin 4))
    · exact measurable_pi_apply (3 : Fin 4)
    · exact continuous_inv.measurable.comp (measurable_pi_apply (0 : Fin 4))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact continuous_inv.measurable.comp (measurable_pi_apply (3 : Fin 4))
    · exact measurable_pi_apply (0 : Fin 4)
    · exact continuous_inv.measurable.comp (measurable_pi_apply (1 : Fin 4))
    · exact measurable_pi_apply (2 : Fin 4)

private lemma measurePreserving_plaq4Rot :
    MeasurePreserving plaq4Rot (piHaar (Fin 4)) (piHaar (Fin 4)) := by
  let σ : Fin 4 ≃ Fin 4 :=
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  let p : Fin 4 → Prop := fun i => i = 1 ∨ i = 3
  have h1 : MeasurePreserving (piPermEquiv σ) (piHaar (Fin 4)) (piHaar (Fin 4)) :=
    measurePreserving_piHaar_perm σ
  have h2 : MeasurePreserving (piInvOnEquiv p) (piHaar (Fin 4)) (piHaar (Fin 4)) :=
    measurePreserving_piHaar_invOn p
  have hcomp : (plaq4Rot : (Fin 4 → SU2) → (Fin 4 → SU2)) =
      (piInvOnEquiv p) ∘ (piPermEquiv σ) := by
    funext u i
    fin_cases i <;> simp [plaq4Rot, piInvOnEquiv, piPermEquiv, σ, p]
  rw [hcomp]
  exact h2.comp h1

/-- Rotated external staple fields matching `plaq4Rot`. -/
private def rotFields (V : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![V 1, SU2.qconj (V 2), V 3, SU2.qconj (V 0)]

private lemma plaq4Action_rot (β : ℝ) (V : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → SU2) :
    plaq4Action β (rotFields V) (plaq4Rot u) = plaq4Action β V u := by
  unfold plaq4Action plaqTrace4
  have htr : (plaq4Rot u 0 * plaq4Rot u 1 * (plaq4Rot u 2)⁻¹ * (plaq4Rot u 3)⁻¹).normTrace =
      (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹).normTrace := by
    change (u 1 * (u 2)⁻¹ * (u 3)⁻¹ * ((u 0)⁻¹)⁻¹).normTrace = _
    rw [inv_inv, SU2.normTrace_mul_comm]
    congr 1; group
  have hq : ∀ (g : SU2) (W : Fin 4 → ℝ), qdot g⁻¹.1 (SU2.qconj W) = qdot g.1 W := fun g W => by
    change qdot (SU2.qconj g.1) (SU2.qconj W) = qdot g.1 W
    unfold qdot SU2.qconj; ring
  rw [htr, Fin.sum_univ_four, Fin.sum_univ_four]
  change β * (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹).normTrace +
      (qdot (u 1).1 (V 1) + qdot (u 2)⁻¹.1 (SU2.qconj (V 2)) + qdot (u 3).1 (V 3) +
        qdot (u 0)⁻¹.1 (SU2.qconj (V 0))) = _
  rw [hq (u 2) (V 2), hq (u 0) (V 0)]
  ring

private lemma plaq4PiExpect_rot (β : ℝ) (V : Fin 4 → Fin 4 → ℝ) (F : (Fin 4 → SU2) → ℝ) :
    plaq4PiExpect β V F =
      plaq4PiExpect β (rotFields V) (fun v => F (plaq4Rot.symm v)) := by
  unfold plaq4PiExpect gibbsExpect gibbsPartition gibbsWeight
  have hnum := measurePreserving_plaq4Rot.integral_comp'
    (g := fun v => F (plaq4Rot.symm v) * Real.exp (plaq4Action β (rotFields V) v))
  have hden := measurePreserving_plaq4Rot.integral_comp'
    (g := fun v => Real.exp (plaq4Action β (rotFields V) v))
  rw [← hnum, ← hden]
  simp_rw [MeasurableEquiv.symm_apply_apply, plaq4Action_rot]

private lemma continuous_of_isChordalLip_fin4 {F : (Fin 4 → SU2) → ℝ} {v : Fin 4 → ℝ}
    (hF : IsChordalLip F v) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hbd_c : Continuous (fun w : Fin 4 → SU2 => ∑ a : Fin 4, v a * su2ChordDist (w a) (u a)) := by
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    unfold su2ChordDist qnormSq qdot
    have hk : ∀ k : Fin 4, Continuous (fun w : Fin 4 → SU2 => ((w a).1 k - (u a).1 k) * ((w a).1 k - (u a).1 k)) :=
      fun k => (((continuous_su2_coord k).comp (continuous_apply a)).sub continuous_const).mul
        (((continuous_su2_coord k).comp (continuous_apply a)).sub continuous_const)
    exact ((((hk 0).add (hk 1)).add (hk 2)).add (hk 3)).sqrt
  have hbd_0 : (∑ a : Fin 4, v a * su2ChordDist (u a) (u a)) = 0 := by
    simp [su2ChordDist_self]
  have hnhds : {w : Fin 4 → SU2 | ∑ a : Fin 4, v a * su2ChordDist (w a) (u a) < ε} ∈ 𝓝 u :=
    hbd_c.continuousAt.preimage_mem_nhds (by rw [hbd_0]; exact Iio_mem_nhds hε)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  rw [Real.dist_eq]
  -- Telescope `F w - F u` across coordinates `0, 1, 2, 3`:
  let p0 : Fin 4 → SU2 := u
  let p1 : Fin 4 → SU2 := Function.update p0 0 (w 0)
  let p2 : Fin 4 → SU2 := Function.update p1 1 (w 1)
  let p3 : Fin 4 → SU2 := Function.update p2 2 (w 2)
  let p4 : Fin 4 → SU2 := Function.update p3 3 (w 3)
  have hp4 : p4 = w := by funext i; fin_cases i <;> simp [p4, p3, p2, p1, p0]
  have h0 : |F p1 - F p0| ≤ v 0 * su2ChordDist (w 0) (u 0) := by
    have h := hF.2 p1 p0 0 fun j hj => by fin_cases j <;> simp_all [p1, p0]
    simpa [p1, p0] using h
  have h1 : |F p2 - F p1| ≤ v 1 * su2ChordDist (w 1) (u 1) := by
    have h := hF.2 p2 p1 1 fun j hj => by fin_cases j <;> simp_all [p2, p1, p0]
    simpa [p2, p1, p0] using h
  have h2 : |F p3 - F p2| ≤ v 2 * su2ChordDist (w 2) (u 2) := by
    have h := hF.2 p3 p2 2 fun j hj => by fin_cases j <;> simp_all [p3, p2, p1, p0]
    simpa [p3, p2, p1, p0] using h
  have h3 : |F p4 - F p3| ≤ v 3 * su2ChordDist (w 3) (u 3) := by
    have h := hF.2 p4 p3 3 fun j hj => by fin_cases j <;> simp_all [p4, p3, p2, p1, p0]
    simpa [p4, p3, p2, p1, p0] using h
  have htri : |F w - F u| ≤ |F p1 - F p0| + |F p2 - F p1| + |F p3 - F p2| + |F p4 - F p3| := by
    rw [← hp4]
    have t1 := abs_sub_le (F p4) (F p3) (F p0)
    have t2 := abs_sub_le (F p3) (F p2) (F p0)
    have t3 := abs_sub_le (F p2) (F p1) (F p0)
    linarith
  have hlt : ∑ a : Fin 4, v a * su2ChordDist (w a) (u a) < ε := hball hw
  rw [Fin.sum_univ_four] at hlt
  linarith

private lemma plaq4PiExpect_shift_slot0 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100)
    (V₀ V₀' : Fin 4 → ℝ) (V₁ V₂ V₃ : Fin 4 → ℝ)
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ 5 * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ 5 * β)
    (hV₃ : Real.sqrt (qnormSq V₃) ≤ 5 * β)
    {F : (Fin 4 → SU2) → ℝ} {v : Fin 4 → ℝ} (hF : IsChordalLip F v) :
    |plaq4PiExpect β ![V₀', V₁, V₂, V₃] F - plaq4PiExpect β ![V₀, V₁, V₂, V₃] F| ≤
      plaqW1Coeff β 5 * (v 0 + plaqIndL2 β 5 * (v 1 + v 2 + v 3)) *
        Real.sqrt (qnormSq (fun k => V₀' k - V₀ k)) := by
  obtain ⟨hs1, hδ, hdom⟩ := plaq_regime_31_100_certs hβ0 hβ1
  have hFc : Continuous F := continuous_of_isChordalLip_fin4 hF
  rw [plaq4PiExpect_eq_plaq4Expect β ![V₀', V₁, V₂, V₃] hFc,
    plaq4PiExpect_eq_plaq4Expect β ![V₀, V₁, V₂, V₃] hFc]
  change |plaq4Expect β V₀' V₁ V₂ V₃ (fun u₀ u₁ u₂ u₃ => F ![u₀, u₁, u₂, u₃]) -
      plaq4Expect β V₀ V₁ V₂ V₃ (fun u₀ u₁ u₂ u₃ => F ![u₀, u₁, u₂, u₃])| ≤ _
  refine plaq4_nonadditive_sensitivity_le hβ0 (hβ1.trans (by norm_num)) (by norm_num)
    hs1 hδ hdom literal_su2_w1_quarter V₀ V₀' hV₁ hV₂ hV₃
    (hF.1 0) (hF.1 1) (hF.1 2) (hF.1 3) ?_ ?_ ?_ ?_
  · intro u₀ u₀' u₁ u₂ u₃
    exact hF.2 ![u₀, u₁, u₂, u₃] ![u₀', u₁, u₂, u₃] 0 fun i hi => by fin_cases i <;> simp_all
  · intro u₀ u₁ u₁' u₂ u₃
    exact hF.2 ![u₀, u₁, u₂, u₃] ![u₀, u₁', u₂, u₃] 1 fun i hi => by fin_cases i <;> simp_all
  · intro u₀ u₁ u₂ u₂' u₃
    exact hF.2 ![u₀, u₁, u₂, u₃] ![u₀, u₁, u₂', u₃] 2 fun i hi => by fin_cases i <;> simp_all
  · intro u₀ u₁ u₂ u₃ u₃'
    exact hF.2 ![u₀, u₁, u₂, u₃] ![u₀, u₁, u₂, u₃'] 3 fun i hi => by fin_cases i <;> simp_all

private lemma isChordalLip_comp_plaq4Rot_symm {F : (Fin 4 → SU2) → ℝ} {v : Fin 4 → ℝ}
    (hF : IsChordalLip F v) :
    IsChordalLip (fun u => F (plaq4Rot.symm u)) ![v 1, v 2, v 3, v 0] := by
  refine ⟨fun i => by fin_cases i <;> exact hF.1 _, fun u u' i hu => ?_⟩
  have hinv_d : ∀ a b : SU2, su2ChordDist a⁻¹ b⁻¹ = su2ChordDist a b := fun a b =>
    (su2_chordal_metric_biinvariant 1 a b).2.2.1
  fin_cases i
  · have h := hF.2 (plaq4Rot.symm u) (plaq4Rot.symm u') 1 fun j hj => by
      fin_cases j <;> simp_all [plaq4Rot]
    simpa [plaq4Rot] using h
  · have h := hF.2 (plaq4Rot.symm u) (plaq4Rot.symm u') 2 fun j hj => by
      fin_cases j <;> simp_all [plaq4Rot]
    simpa [plaq4Rot, hinv_d] using h
  · have h := hF.2 (plaq4Rot.symm u) (plaq4Rot.symm u') 3 fun j hj => by
      fin_cases j <;> simp_all [plaq4Rot]
    simpa [plaq4Rot] using h
  · have h := hF.2 (plaq4Rot.symm u) (plaq4Rot.symm u') 0 fun j hj => by
      fin_cases j <;> simp_all [plaq4Rot]
    simpa [plaq4Rot, hinv_d] using h

private lemma qnormSq_qconj_sub (W W' : Fin 4 → ℝ) :
    qnormSq (fun k => SU2.qconj W' k - SU2.qconj W k) = qnormSq (fun k => W' k - W k) := by
  unfold qnormSq qdot SU2.qconj; ring

private lemma plaq4PiExpect_shift_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100)
    (a : Fin 4) (V : Fin 4 → Fin 4 → ℝ) (W' : Fin 4 → ℝ)
    (hV : ∀ b : Fin 4, b ≠ a → Real.sqrt (qnormSq (V b)) ≤ 5 * β)
    {F : (Fin 4 → SU2) → ℝ} {v : Fin 4 → ℝ} (hF : IsChordalLip F v) :
    |plaq4PiExpect β (Function.update V a W') F - plaq4PiExpect β V F| ≤
      plaqW1Coeff β 5 * (v a + plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a, v b) *
        Real.sqrt (qnormSq (fun k => W' k - V a k)) := by
  fin_cases a
  · -- Slot 0
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    have hVeq : V = ![V 0, V 1, V 2, V 3] := by funext i; fin_cases i <;> rfl
    have hUeq : Function.update V 0 W' = ![W', V 1, V 2, V 3] := by funext i; fin_cases i <;> simp
    have hsum : ∑ b ∈ Finset.univ.erase (0 : Fin 4), v b = v 1 + v 2 + v 3 := by
      have : (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} := by decide
      rw [this]; simp [add_assoc]
    rw [hUeq, hsum]; conv_lhs => rw [hVeq]
    exact plaq4PiExpect_shift_slot0 hβ0 hβ1 (V 0) W' (V 1) (V 2) (V 3)
      (hV 1 (by decide)) (hV 2 (by decide)) (hV 3 (by decide)) hF
  · -- Slot 1: apply `plaq4Rot` once!
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    rw [plaq4PiExpect_rot β (Function.update V 1 W') F, plaq4PiExpect_rot β V F]
    have hF1 := isChordalLip_comp_plaq4Rot_symm hF
    have hr1 : rotFields (Function.update V 1 W') = ![W', SU2.qconj (V 2), V 3, SU2.qconj (V 0)] := by
      funext i; fin_cases i <;> simp [rotFields]
    have hr0 : rotFields V = ![V 1, SU2.qconj (V 2), V 3, SU2.qconj (V 0)] := by
      funext i; fin_cases i <;> simp [rotFields]
    rw [hr1, hr0]
    have hbd := plaq4PiExpect_shift_slot0 hβ0 hβ1 (V 1) W' (SU2.qconj (V 2)) (V 3) (SU2.qconj (V 0))
      (by rw [qnormSq_qconj]; exact hV 2 (by decide))
      (hV 3 (by decide))
      (by rw [qnormSq_qconj]; exact hV 0 (by decide)) hF1
    have hsum : ∑ b ∈ Finset.univ.erase (1 : Fin 4), v b = v 2 + v 3 + v 0 := by
      have : (Finset.univ.erase (1 : Fin 4) : Finset (Fin 4)) = {0, 2, 3} := by decide
      rw [this]; simp; ring
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum] using hbd
  · -- Slot 2: apply `plaq4Rot` twice!
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    rw [plaq4PiExpect_rot β (Function.update V 2 W') F, plaq4PiExpect_rot β V F,
      plaq4PiExpect_rot β (rotFields (Function.update V 2 W')), plaq4PiExpect_rot β (rotFields V)]
    have hF2 := isChordalLip_comp_plaq4Rot_symm (isChordalLip_comp_plaq4Rot_symm hF)
    have hqq : ∀ W : Fin 4 → ℝ, SU2.qconj (SU2.qconj W) = W := fun W => by
      funext k; fin_cases k <;> simp [SU2.qconj]
    have hr1 : rotFields (rotFields (Function.update V 2 W')) =
        ![SU2.qconj W', SU2.qconj (V 3), SU2.qconj (V 0), SU2.qconj (V 1)] := by
      funext i; fin_cases i <;> simp [rotFields]
    have hr0 : rotFields (rotFields V) =
        ![SU2.qconj (V 2), SU2.qconj (V 3), SU2.qconj (V 0), SU2.qconj (V 1)] := by
      funext i; fin_cases i <;> simp [rotFields]
    rw [hr1, hr0]
    have hbd := plaq4PiExpect_shift_slot0 hβ0 hβ1 (SU2.qconj (V 2)) (SU2.qconj W')
      (SU2.qconj (V 3)) (SU2.qconj (V 0)) (SU2.qconj (V 1))
      (by rw [qnormSq_qconj]; exact hV 3 (by decide))
      (by rw [qnormSq_qconj]; exact hV 0 (by decide))
      (by rw [qnormSq_qconj]; exact hV 1 (by decide)) hF2
    rw [qnormSq_qconj_sub] at hbd
    have hsum : ∑ b ∈ Finset.univ.erase (2 : Fin 4), v b = v 3 + v 0 + v 1 := by
      have : (Finset.univ.erase (2 : Fin 4) : Finset (Fin 4)) = {0, 1, 3} := by decide
      rw [this]; simp; ring
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum] using hbd
  · -- Slot 3: apply `plaq4Rot` three times!
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    rw [plaq4PiExpect_rot β (Function.update V 3 W') F, plaq4PiExpect_rot β V F,
      plaq4PiExpect_rot β (rotFields (Function.update V 3 W')), plaq4PiExpect_rot β (rotFields V),
      plaq4PiExpect_rot β (rotFields (rotFields (Function.update V 3 W'))),
      plaq4PiExpect_rot β (rotFields (rotFields V))]
    have hF3 := isChordalLip_comp_plaq4Rot_symm
      (isChordalLip_comp_plaq4Rot_symm (isChordalLip_comp_plaq4Rot_symm hF))
    have hqq : ∀ W : Fin 4 → ℝ, SU2.qconj (SU2.qconj W) = W := fun W => by
      funext k; fin_cases k <;> simp [SU2.qconj]
    have hr1 : rotFields (rotFields (rotFields (Function.update V 3 W'))) =
        ![SU2.qconj W', V 0, SU2.qconj (V 1), V 2] := by
      funext i; fin_cases i <;> simp [rotFields, hqq]
    have hr0 : rotFields (rotFields (rotFields V)) =
        ![SU2.qconj (V 3), V 0, SU2.qconj (V 1), V 2] := by
      funext i; fin_cases i <;> simp [rotFields, hqq]
    rw [hr1, hr0]
    have hbd := plaq4PiExpect_shift_slot0 hβ0 hβ1 (SU2.qconj (V 3)) (SU2.qconj W')
      (V 0) (SU2.qconj (V 1)) (V 2)
      (hV 0 (by decide))
      (by rw [qnormSq_qconj]; exact hV 1 (by decide))
      (hV 2 (by decide)) hF3
    rw [qnormSq_qconj_sub] at hbd
    have hsum : ∑ b ∈ Finset.univ.erase (3 : Fin 4), v b = v 0 + v 1 + v 2 := by
      have : (Finset.univ.erase (3 : Fin 4) : Finset (Fin 4)) = {0, 1, 2} := by decide
      rw [this]; simp [add_assoc]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum] using hbd

/-- **Unconditional 4-Staple Simultaneous Non-Additive Plaquette Sensitivity Theorem**:
shifting ALL FOUR external staple fields `V → V'` (each bounded by `5 β`) on `Fin 4 → SU2`
shifts `plaq4PiExpect β V F` by at most the 4-slot telescoping sum. -/
theorem plaq4PiExpect_shift_all_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100)
    (V V' : Fin 4 → Fin 4 → ℝ)
    (hV : ∀ a : Fin 4, Real.sqrt (qnormSq (V a)) ≤ 5 * β)
    (hV' : ∀ a : Fin 4, Real.sqrt (qnormSq (V' a)) ≤ 5 * β)
    {F : (Fin 4 → SU2) → ℝ} {v : Fin 4 → ℝ} (hF : IsChordalLip F v) :
    |plaq4PiExpect β V' F - plaq4PiExpect β V F| ≤
      plaqW1Coeff β 5 * ∑ a : Fin 4,
        (v a + plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a, v b) *
          Real.sqrt (qnormSq (fun k => V' a k - V a k)) := by
  let W0 : Fin 4 → Fin 4 → ℝ := V
  let W1 : Fin 4 → Fin 4 → ℝ := Function.update W0 0 (V' 0)
  let W2 : Fin 4 → Fin 4 → ℝ := Function.update W1 1 (V' 1)
  let W3 : Fin 4 → Fin 4 → ℝ := Function.update W2 2 (V' 2)
  let W4 : Fin 4 → Fin 4 → ℝ := Function.update W3 3 (V' 3)
  have hW4 : W4 = V' := by funext a; fin_cases a <;> simp [W4, W3, W2, W1, W0]
  have h0 := plaq4PiExpect_shift_one hβ0 hβ1 0 W0 (V' 0) (fun b _ => hV b) hF
  have h1 := plaq4PiExpect_shift_one hβ0 hβ1 1 W1 (V' 1)
    (fun b _ => by fin_cases b <;> first | exact hV' 0 | exact hV 1 | exact hV 2 | exact hV 3) hF
  have h2 := plaq4PiExpect_shift_one hβ0 hβ1 2 W2 (V' 2)
    (fun b _ => by fin_cases b <;> first | exact hV' 0 | exact hV' 1 | exact hV 2 | exact hV 3) hF
  have h3 := plaq4PiExpect_shift_one hβ0 hβ1 3 W3 (V' 3)
    (fun b _ => by fin_cases b <;> first | exact hV' 0 | exact hV' 1 | exact hV' 2 | exact hV 3) hF
  have hW1_1 : W1 1 = V 1 := by simp [W1, W0]
  have hW2_2 : W2 2 = V 2 := by simp [W2, W1, W0]
  have hW3_3 : W3 3 = V 3 := by simp [W3, W2, W1, W0]
  rw [hW1_1] at h1; rw [hW2_2] at h2; rw [hW3_3] at h3
  have htri : |plaq4PiExpect β W4 F - plaq4PiExpect β W0 F| ≤
      |plaq4PiExpect β W1 F - plaq4PiExpect β W0 F| +
      |plaq4PiExpect β W2 F - plaq4PiExpect β W1 F| +
      |plaq4PiExpect β W3 F - plaq4PiExpect β W2 F| +
      |plaq4PiExpect β W4 F - plaq4PiExpect β W3 F| := by
    have t1 := abs_sub_le (plaq4PiExpect β W4 F) (plaq4PiExpect β W3 F) (plaq4PiExpect β W0 F)
    have t2 := abs_sub_le (plaq4PiExpect β W3 F) (plaq4PiExpect β W2 F) (plaq4PiExpect β W0 F)
    have t3 := abs_sub_le (plaq4PiExpect β W2 F) (plaq4PiExpect β W1 F) (plaq4PiExpect β W0 F)
    linarith
  have hsum_le : |plaq4PiExpect β W4 F - plaq4PiExpect β V F| ≤
      plaqW1Coeff β 5 * ∑ a : Fin 4,
        (v a + plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a, v b) *
          Real.sqrt (qnormSq (fun k => V' a k - V a k)) := by
    rw [Fin.sum_univ_four, mul_add, mul_add, mul_add]
    simp_rw [← mul_assoc]
    dsimp only [W0] at h0 htri
    change |plaq4PiExpect β W1 F - plaq4PiExpect β V F| ≤ _ at h0
    change |plaq4PiExpect β W2 F - plaq4PiExpect β W1 F| ≤ _ at h1
    change |plaq4PiExpect β W3 F - plaq4PiExpect β W2 F| ≤ _ at h2
    change |plaq4PiExpect β W4 F - plaq4PiExpect β W3 F| ≤ _ at h3
    linarith
  rwa [hW4] at hsum_le

end Plaq4AllSlots

/-! ## Section 2. Literal 4D Spatial-Plaquette Block Geometry & Exact Block Kernel (`3 ≤ L`, `2 ≤ T`) -/

section SpatialPlaqBlock

/-- Index type for all elementary spatial plaquettes `(x, j)` on `L³ × T`. -/
abbrev SpatialPlaq4 (L T : ℕ) : Type := Site4 L T × Fin 3

/-- Canonical spatial direction pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
def spatialPair : Fin 3 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

lemma spatialPair_mem_plaqPairs4 (j : Fin 3) : spatialPair j ∈ plaqPairs4 := by
  fin_cases j <;> decide

lemma spatialPair_fst_ne_three (j : Fin 3) : (spatialPair j).1 ≠ 3 := by
  fin_cases j <;> decide

lemma spatialPair_snd_ne_three (j : Fin 3) : (spatialPair j).2 ≠ 3 := by
  fin_cases j <;> decide

lemma spatialPair_lt (j : Fin 3) : (spatialPair j).1 < (spatialPair j).2 := by
  fin_cases j <;> decide

/-- Ordered 4 links `(e₀, e₁, e₂, e₃)` of a spatial plaquette `q = (x, j)` in `TempLink4 L T tSeam`. -/
def plaqSlotLink {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (q : SpatialPlaq4 L T) : Fin 4 → TempLink4 L T tSeam
  | ⟨0, _⟩ => ⟨(q.1, (spatialPair q.2).1), Or.inl (spatialPair_fst_ne_three q.2)⟩
  | ⟨1, _⟩ => ⟨(stepSite4 q.1 (spatialPair q.2).1, (spatialPair q.2).2),
      Or.inl (spatialPair_snd_ne_three q.2)⟩
  | ⟨2, _⟩ => ⟨(stepSite4 q.1 (spatialPair q.2).2, (spatialPair q.2).1),
      Or.inl (spatialPair_fst_ne_three q.2)⟩
  | ⟨3, _⟩ => ⟨(q.1, (spatialPair q.2).2), Or.inl (spatialPair_snd_ne_three q.2)⟩

/-- 4-link support finset of a spatial plaquette `q` in `TempLink4 L T tSeam`. -/
def spatialPlaqSupp {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (q : SpatialPlaq4 L T) : Finset (TempLink4 L T tSeam) :=
  Finset.univ.image (plaqSlotLink tSeam q)

private lemma plaqSlotLink_time {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (q : SpatialPlaq4 L T) (a : Fin 4) :
    (plaqSlotLink tSeam q a).1.1.2.2.2 = q.1.2.2.2 := by
  have hst : ∀ (x : Site4 L T) {μ : Fin 4}, μ ≠ 3 → (stepSite4 x μ).2.2.2 = x.2.2.2 := fun x {μ} hμ => by
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hμ
  fin_cases a
  · rfl
  · exact hst q.1 (spatialPair_fst_ne_three q.2)
  · exact hst q.1 (spatialPair_snd_ne_three q.2)
  · rfl

lemma plaqSlotLink_injective {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (q : SpatialPlaq4 L T) :
    Function.Injective (plaqSlotLink tSeam q) := by
  have hμν : (spatialPair q.2).1 ≠ (spatialPair q.2).2 := ne_of_lt (spatialPair_lt q.2)
  have hs1 : stepSite4 q.1 (spatialPair q.2).1 ≠ q.1 := stepSite4_ne_self hL hT q.1 _
  have hs2 : stepSite4 q.1 (spatialPair q.2).2 ≠ q.1 := stepSite4_ne_self hL hT q.1 _
  intro a b h
  have hv := congrArg Subtype.val h
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | (simp only [plaqSlotLink, Prod.mk.injEq] at hv; exact absurd hv.2 hμν)
    | (simp only [plaqSlotLink, Prod.mk.injEq] at hv; exact absurd hv.2.symm hμν)
    | (simp only [plaqSlotLink, Prod.mk.injEq] at hv; exact absurd hv.1 hs1)
    | (simp only [plaqSlotLink, Prod.mk.injEq] at hv; exact absurd hv.1.symm hs1)
    | (simp only [plaqSlotLink, Prod.mk.injEq] at hv; exact absurd hv.1 hs2)
    | (simp only [plaqSlotLink, Prod.mk.injEq] at hv; exact absurd hv.1.symm hs2)

private lemma card_spatialPlaqSupp {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (q : SpatialPlaq4 L T) :
    (spatialPlaqSupp tSeam q).card = 4 := by
  unfold spatialPlaqSupp
  rw [Finset.card_image_of_injective _ (plaqSlotLink_injective hL hT tSeam q), Finset.card_fin]

private lemma spatialPlaqSupp_eq_tempPlaqLinks4 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (q : SpatialPlaq4 L T) :
    spatialPlaqSupp tSeam q =
      tempPlaqLinks4 tSeam q.1 (spatialPair q.2).1 (spatialPair q.2).2 := by
  ext e
  simp only [spatialPlaqSupp, Finset.mem_image, Finset.mem_univ, true_and,
    tempPlaqLinks4, Finset.mem_filter, plaqLinks4, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp [plaqSlotLink]
  · rintro (h | h | h | h)
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
    · exact ⟨3, Subtype.ext h.symm⟩

private lemma plaq_mem_incidentPlaqs4_of_slot {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (q : SpatialPlaq4 L T) (a : Fin 4) :
    (q.1, spatialPair q.2) ∈ incidentPlaqs4 (plaqSlotLink tSeam q a).1 := by
  refine mem_incidentPlaqs4_of_mem_plaqLinks4 (spatialPair_mem_plaqPairs4 q.2) ?_
  have hm : plaqSlotLink tSeam q a ∈ spatialPlaqSupp tSeam q :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  rw [spatialPlaqSupp_eq_tempPlaqLinks4] at hm
  exact (Finset.mem_filter.mp hm).2

private lemma finSuccMod_finSuccMod_ne_self {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) :
    finSuccMod (finSuccMod a) ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSuccMod, Nat.mod_add_mod] at hv
  have ha := a.isLt
  by_cases h1 : a.val + 2 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : a.val + 2 = n + (a.val + 2 - n) := by omega
    have hlt : a.val + 2 - n < n := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at hv
    omega

private lemma stepSite4_stepSite4_ne_self_spatial {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (x : Site4 L T) {μ : Fin 4} (hμ : μ ≠ 3) :
    stepSite4 (stepSite4 x μ) μ ≠ x := by
  intro h
  fin_cases μ
  · exact finSuccMod_finSuccMod_ne_self hL x.1 (congrArg Prod.fst h)
  · exact finSuccMod_finSuccMod_ne_self hL x.2.1 (congrArg (fun s => s.2.1) h)
  · exact finSuccMod_finSuccMod_ne_self hL x.2.2.1 (congrArg (fun s => s.2.2.1) h)
  · exact hμ rfl

private lemma stepSite4_eq_stepSite4_iff_dir {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {α γ : Fin 4}
    (h : stepSite4 x α = stepSite4 x γ) : α = γ := by
  by_contra hne
  fin_cases α <;> fin_cases γ
  all_goals first
    | exact hne rfl
    | exact finSuccMod_ne_self hL x.1 (congrArg Prod.fst h)
    | exact finSuccMod_ne_self hL x.2.1 (congrArg (fun s => s.2.1) h)
    | exact finSuccMod_ne_self hL x.2.2.1 (congrArg (fun s => s.2.2.1) h)
    | exact finSuccMod_ne_self hT x.2.2.2 (congrArg (fun s => s.2.2.2) h)

private lemma stepSite4_stepSite4_eq_self_false_spatial {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (x : Site4 L T) {ν : Fin 4} (hν : ν ≠ 3) (γ : Fin 4)
    (h : stepSite4 (stepSite4 x ν) γ = x) : False := by
  have hL2 : 2 ≤ L := by omega
  by_cases hγ : γ = ν
  · subst hγ; exact stepSite4_stepSite4_ne_self_spatial hL x hν h
  · rcases x with ⟨x0, x1, x2, x3⟩
    fin_cases ν <;> fin_cases γ
    all_goals first
      | exact hν rfl
      | exact hγ rfl
      | exact finSuccMod_ne_self hL2 x0 (congrArg Prod.fst h)
      | exact finSuccMod_ne_self hL2 x1 (congrArg (fun s => s.2.1) h)
      | exact finSuccMod_ne_self hL2 x2 (congrArg (fun s => s.2.2.1) h)

/-- **Exact Non-Co-Occurrence Lemma (`3 ≤ L`, `2 ≤ T`)**: NO external plaquette `qp ≠ q`
contains two distinct links of a spatial plaquette `q`! -/
lemma no_two_spatialPlaqLinks_in_ext_plaq {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (q : SpatialPlaq4 L T)
    {y : Site4 L T} {p : Fin 4 × Fin 4} (hp : p ∈ plaqPairs4)
    (hne : (y, p) ≠ (q.1, spatialPair q.2))
    {a b : Fin 4}
    (ha : (plaqSlotLink tSeam q a).1 ∈ plaqLinks4 y p.1 p.2)
    (hb : (plaqSlotLink tSeam q b).1 ∈ plaqLinks4 y p.1 p.2) : a = b := by
  have hL2 : 2 ≤ L := by omega
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
  set x := q.1
  set μ := (spatialPair q.2).1
  set ν := (spatialPair q.2).2
  have hμ3 : μ ≠ 3 := spatialPair_fst_ne_three q.2
  have hν3 : ν ≠ 3 := spatialPair_snd_ne_three q.2
  have hμν_lt : μ < ν := spatialPair_lt q.2
  have hμν : μ ≠ ν := ne_of_lt hμν_lt
  -- Helper: parallel-pair exclusion (`(x, d)` and `(stepSite4 x o, d)` both in `plaqLinks4 y p.1 p.2` forces `(y, p) = (x, pair(d, o))`).
  have hpar : ∀ (x₀ : Site4 L T) (d o : Fin 4), d ≠ o → o ≠ 3 →
      (x₀, d) ∈ plaqLinks4 y p.1 p.2 → (stepSite4 x₀ o, d) ∈ plaqLinks4 y p.1 p.2 →
      y = x₀ ∧ ((p.1 = d ∧ p.2 = o) ∨ (p.1 = o ∧ p.2 = d)) := by
    intro x₀ d o hdo ho3 h1 h2
    simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    -- Either `p.1 = d` or `p.2 = d`.
    by_cases hp1 : p.1 = d
    · have hp2ne : p.2 ≠ d := hp1 ▸ hp_ne.symm
      have h1' : y = x₀ ∨ stepSite4 y p.2 = x₀ := by
        rcases h1 with ⟨rfl, _⟩ | ⟨_, hd⟩ | ⟨rfl, _⟩ | ⟨_, hd⟩
        · exact Or.inl rfl
        · exact absurd hd.symm hp2ne
        · exact Or.inr rfl
        · exact absurd hd.symm hp2ne
      have h2' : y = stepSite4 x₀ o ∨ stepSite4 y p.2 = stepSite4 x₀ o := by
        rcases h2 with ⟨hEq, _⟩ | ⟨_, hd⟩ | ⟨hEq, _⟩ | ⟨_, hd⟩
        · exact Or.inl hEq.symm
        · exact absurd hd.symm hp2ne
        · exact Or.inr hEq.symm
        · exact absurd hd.symm hp2ne
      rcases h1' with rfl | h1b
      · rcases h2' with hbad | hgood
        · exact absurd hbad.symm (stepSite4_ne_self hL2 hT y o)
        · exact ⟨rfl, Or.inl ⟨hp1, stepSite4_eq_stepSite4_iff_dir hL2 hT y hgood⟩⟩
      · rcases h2' with rfl | hbad
        · exact absurd h1b (stepSite4_stepSite4_eq_self_false_spatial hL x₀ ho3 p.2)
        · exact absurd (h1b.symm.trans hbad) (stepSite4_ne_self hL2 hT x₀ o).symm
    · have hp2 : p.2 = d := by
        rcases h1 with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩
        · exact absurd hd.symm hp1
        · exact hd.symm
        · exact absurd hd.symm hp1
        · exact hd.symm
      have h1' : stepSite4 y p.1 = x₀ ∨ y = x₀ := by
        rcases h1 with ⟨_, hd⟩ | ⟨rfl, _⟩ | ⟨_, hd⟩ | ⟨rfl, _⟩
        · exact absurd hd.symm hp1
        · exact Or.inl rfl
        · exact absurd hd.symm hp1
        · exact Or.inr rfl
      have h2' : stepSite4 y p.1 = stepSite4 x₀ o ∨ y = stepSite4 x₀ o := by
        rcases h2 with ⟨_, hd⟩ | ⟨hEq, _⟩ | ⟨_, hd⟩ | ⟨hEq, _⟩
        · exact absurd hd.symm hp1
        · exact Or.inl hEq.symm
        · exact absurd hd.symm hp1
        · exact Or.inr hEq.symm
      rcases h1' with h1b | rfl
      · rcases h2' with hbad | rfl
        · exact absurd (h1b.symm.trans hbad) (stepSite4_ne_self hL2 hT x₀ o).symm
        · exact absurd h1b (stepSite4_stepSite4_eq_self_false_spatial hL x₀ ho3 p.1)
      · rcases h2' with hgood | hbad
        · exact ⟨rfl, Or.inr ⟨stepSite4_eq_stepSite4_iff_dir hL2 hT y hgood, hp2⟩⟩
        · exact absurd hbad.symm (stepSite4_ne_self hL2 hT y o)
  -- Helper: perpendicular-pair exclusion: if both a `μ`-link and a `ν`-link of `q` lie in `plaqLinks4 y p.1 p.2`, then `(y, p) = (x, (μ, ν))`!
  have hperp : ∀ {l1 l2 : Link4 L T},
      l1.2 = μ → l2.2 = ν →
      (l1.1 = x ∨ l1.1 = stepSite4 x ν) → (l2.1 = x ∨ l2.1 = stepSite4 x μ) →
      l1 ∈ plaqLinks4 y p.1 p.2 → l2 ∈ plaqLinks4 y p.1 p.2 → False := by
    intro l1 l2 hd1 hd2 hs1 hs2 hm1 hm2
    have hdir1 : l1.2 = p.1 ∨ l1.2 = p.2 := by
      simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hm1
      rcases hm1 with rfl | rfl | rfl | rfl <;> simp
    have hdir2 : l2.2 = p.1 ∨ l2.2 = p.2 := by
      simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hm2
      rcases hm2 with rfl | rfl | rfl | rfl <;> simp
    have hp_eq : p = (μ, ν) := by
      rw [hd1] at hdir1; rw [hd2] at hdir2
      rcases p with ⟨p1, p2⟩; dsimp only at hp_lt hdir1 hdir2 ⊢
      rcases hdir1 with h1 | h1 <;> rcases hdir2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hμν
      · exact Prod.ext h1.symm h2.symm
      · rw [← h1, ← h2] at hp_lt; exact absurd (lt_trans hμν_lt hp_lt) (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) hμν
    subst hp_eq
    have hy_ne : y ≠ x := fun hy => hne (Prod.ext hy rfl)
    simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have h1y : l1.1 = y ∨ l1.1 = stepSite4 y ν := by
      rcases hm1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hd1 hμν.symm
      · exact Or.inr rfl
      · exact absurd hd1 hμν.symm
    have h2y : l2.1 = y ∨ l2.1 = stepSite4 y μ := by
      rcases hm2 with rfl | rfl | rfl | rfl
      · exact absurd hd2 hμν
      · exact Or.inr rfl
      · exact absurd hd2 hμν
      · exact Or.inl rfl
    -- Eliminate `l1.1` and `l2.1` via 4 tiny coordinate checks!
    have hν_coord_step : ∀ z : Site4 L T, stepSite4 z ν ≠ z := fun z => stepSite4_ne_self hL2 hT z ν
    have hμ_coord_step : ∀ z : Site4 L T, stepSite4 z μ ≠ z := fun z => stepSite4_ne_self hL2 hT z μ
    have hback_ne_step : ∀ (z : Site4 L T) {d : Fin 4}, d ≠ 3 → stepSite4 (stepSite4 z d) d ≠ z :=
      fun z {d} hd => stepSite4_stepSite4_ne_self_spatial hL z hd
    rcases hs1 with hs1 | hs1 <;> rw [hs1] at h1y <;>
    rcases hs2 with hs2 | hs2 <;> rw [hs2] at h2y <;>
    rcases h1y with h1 | h1 <;> rcases h2y with h2 | h2
    all_goals first
      | exact hy_ne h1.symm
      | exact hy_ne h2.symm
      | exact hμν (stepSite4_eq_stepSite4_iff_dir hL2 hT y (h2.symm.trans h1))
      | exact hμν (stepSite4_eq_stepSite4_iff_dir hL2 hT x (h2.trans h1.symm))
      | exact stepSite4_stepSite4_eq_self_false_spatial hL x hμ3 ν (by rw [h2]; exact h1.symm)
      | exact stepSite4_stepSite4_eq_self_false_spatial hL x hν3 μ (by rw [h1]; exact h2.symm)
      | (have heq : x = y := by
           have h := congrArg (fun z => backSite4 z μ) h2
           simpa [backSite4_stepSite4] using h
         exact hy_ne heq.symm)
      | (have heq : x = y := by
           have h := congrArg (fun z => backSite4 z ν) h1
           simpa [backSite4_stepSite4] using h
         exact hy_ne heq.symm)
  -- Now finish all 16 cases `(a, b) : Fin 4 × Fin 4`!
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; exact hperp rfl rfl (Or.inl rfl) (Or.inr rfl) ha hb
  · exfalso
    obtain ⟨hy, hp12⟩ := hpar x μ ν hμν hν3 ha hb
    rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext hy (Prod.ext h1 h2))
    · exact absurd (lt_trans (h1 ▸ h2 ▸ hp_lt) hμν_lt) (lt_irrefl _)
  · exfalso; exact hperp rfl rfl (Or.inl rfl) (Or.inl rfl) ha hb
  · exfalso; exact hperp rfl rfl (Or.inl rfl) (Or.inr rfl) hb ha
  · rfl
  · exfalso; exact hperp rfl rfl (Or.inr rfl) (Or.inr rfl) hb ha
  · exfalso
    obtain ⟨hy, hp12⟩ := hpar x ν μ hμν.symm hμ3 hb ha
    rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (lt_trans hμν_lt (h1 ▸ h2 ▸ hp_lt)) (lt_irrefl _)
    · exact hne (Prod.ext hy (Prod.ext h1 h2))
  · exfalso
    obtain ⟨hy, hp12⟩ := hpar x μ ν hμν hν3 hb ha
    rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext hy (Prod.ext h1 h2))
    · exact absurd (lt_trans (h1 ▸ h2 ▸ hp_lt) hμν_lt) (lt_irrefl _)
  · exfalso; exact hperp rfl rfl (Or.inr rfl) (Or.inr rfl) ha hb
  · rfl
  · exfalso; exact hperp rfl rfl (Or.inr rfl) (Or.inl rfl) ha hb
  · exfalso; exact hperp rfl rfl (Or.inl rfl) (Or.inl rfl) hb ha
  · exfalso
    obtain ⟨hy, hp12⟩ := hpar x ν μ hμν.symm hμ3 ha hb
    rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (lt_trans hμν_lt (h1 ▸ h2 ▸ hp_lt)) (lt_irrefl _)
    · exact hne (Prod.ext hy (Prod.ext h1 h2))
  · exfalso; exact hperp rfl rfl (Or.inr rfl) (Or.inl rfl) hb ha
  · rfl

/-- Canonical bijection `Fin 4 ≃ spatialPlaqSupp tSeam q` for `2 ≤ L, 2 ≤ T`. -/
def plaqSlotEquiv {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (q : SpatialPlaq4 L T) :
    Fin 4 ≃ spatialPlaqSupp tSeam q :=
  Equiv.ofBijective
    (fun a => ⟨plaqSlotLink tSeam q a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
    ⟨fun a b h => plaqSlotLink_injective hL hT tSeam q (congrArg Subtype.val h),
     fun ⟨e, he⟩ => by
       rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
       exact ⟨a, rfl⟩⟩

private lemma plaqSlotEquiv_symm_slot {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (q : SpatialPlaq4 L T) (a : Fin 4)
    (hm : plaqSlotLink tSeam q a ∈ spatialPlaqSupp tSeam q) :
    (plaqSlotEquiv hL hT tSeam q).symm ⟨plaqSlotLink tSeam q a, hm⟩ = a := by
  apply (plaqSlotEquiv hL hT tSeam q).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply]
  rfl

/-- External plaquette weight function `wExt q β`: equals `β` on every plaquette other than `q`,
and `0` on `q`. -/
def wExtPlaq {L T : ℕ} [NeZero L] [NeZero T] (q : SpatialPlaq4 L T) (β : ℝ)
    (y : Site4 L T) (p : Fin 4 × Fin 4) : ℝ :=
  if (y, p) = (q.1, spatialPair q.2) then 0 else β

/-- External 5-staple field coupled to slot `a : Fin 4` of spatial plaquette `q`. -/
def extPlaqStaple {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T) (β : ℝ)
    (U : TempLink4 L T tSeam → SU2) (q : SpatialPlaq4 L T) (a : Fin 4) : Fin 4 → ℝ :=
  wilsonWeightedStaple4 (wExtPlaq q β) (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1

private lemma sqrt_qnormSq_finset_sum_le_pb {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Fin 4 → ℝ) :
    Real.sqrt (qnormSq (fun k => ∑ i ∈ s, f i k)) ≤
      ∑ i ∈ s, Real.sqrt (qnormSq (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [qnormSq, qdot]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h2 : ∀ v w : Fin 4 → ℝ,
        Real.sqrt (qnormSq (fun k => v k + w k)) ≤
          Real.sqrt (qnormSq v) + Real.sqrt (qnormSq w) := fun v w => by
      have hv := Real.sqrt_nonneg (qnormSq v)
      have hw := Real.sqrt_nonneg (qnormSq w)
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg hv hw, ?_⟩
      have hdot : qdot v w ≤ Real.sqrt (qnormSq v) * Real.sqrt (qnormSq w) := by
        have hsq := qdot_sq_le v w
        have h1 : |qdot v w| ≤ Real.sqrt (qnormSq v) * Real.sqrt (qnormSq w) := by
          rw [← Real.sqrt_mul (qnormSq_nonneg v), ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq
        exact (le_abs_self _).trans h1
      have hexp : qnormSq (fun k => v k + w k) = qnormSq v + 2 * qdot v w + qnormSq w := by
        unfold qnormSq qdot; ring
      rw [hexp, add_sq, Real.sq_sqrt (qnormSq_nonneg v), Real.sq_sqrt (qnormSq_nonneg w)]
      linarith
    exact (h2 (f a) (fun k => ∑ i ∈ s, f i k)).trans (add_le_add le_rfl ih)

private lemma sqrt_qnormSq_smul_pb (c : ℝ) (v : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (fun k => c * v k)) = |c| * Real.sqrt (qnormSq v) := by
  have h : qnormSq (fun k => c * v k) = c ^ 2 * qnormSq v := by unfold qnormSq qdot; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Exact `M = 5` External Staple Norm Bound**: every slot `a : Fin 4` of any spatial plaquette
`q` has external staple norm `√(qnormSq (extPlaqStaple tSeam β U q a)) ≤ 5 * β`. -/
lemma sqrt_qnormSq_extPlaqStaple_le_five_mul {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) {β : ℝ} (hβ0 : 0 ≤ β)
    (U : TempLink4 L T tSeam → SU2) (q : SpatialPlaq4 L T) (a : Fin 4) :
    Real.sqrt (qnormSq (extPlaqStaple tSeam β U q a)) ≤ 5 * β := by
  unfold extPlaqStaple wilsonWeightedStaple4
  have hmem : (q.1, spatialPair q.2) ∈ incidentPlaqs4 (plaqSlotLink tSeam q a).1 :=
    plaq_mem_incidentPlaqs4_of_slot tSeam q a
  have hsum_er : (fun k => ∑ qp ∈ incidentPlaqs4 (plaqSlotLink tSeam q a).1,
        wExtPlaq q β qp.1 qp.2 *
          (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 k) =
      fun k => ∑ qp ∈ (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2),
        β * (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 k := by
    funext k
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [wExtPlaq, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun qp hqp => ?_
    have hne : qp ≠ (q.1, spatialPair q.2) := (Finset.mem_erase.mp hqp).1
    simp [hne]
  rw [hsum_er]
  calc
    Real.sqrt (qnormSq (fun k => ∑ qp ∈ (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2),
        β * (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 k))
        ≤ ∑ qp ∈ (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2),
            Real.sqrt (qnormSq (fun k =>
              β * (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 k)) :=
          sqrt_qnormSq_finset_sum_le_pb _ _
    _ = ∑ _qp ∈ (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2), β := by
          refine Finset.sum_congr rfl fun qp _ => ?_
          rw [sqrt_qnormSq_smul_pb, abs_of_nonneg hβ0, qnormSq_su2, Real.sqrt_one, mul_one]
    _ = (((incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2)).card : ℝ) * β := by
          simp
    _ ≤ 5 * β := by
          refine mul_le_mul_of_nonneg_right ?_ hβ0
          have hc6 : (incidentPlaqs4 (plaqSlotLink tSeam q a).1).card ≤ 6 :=
            card_incidentPlaqs4_le _
          have hc5 : ((incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2)).card ≤ 5 := by
            rw [Finset.card_erase_of_mem hmem]; omega
          exact_mod_cast hc5

/-- Number of external plaquettes `qp ≠ q` containing both `e` and `e'`. -/
def extPlaqMult {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (q : SpatialPlaq4 L T) (e e' : TempLink4 L T tSeam) : ℕ :=
  (((incidentPlaqs4 e.1).erase (q.1, spatialPair q.2)).filter
    fun qp => e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).card

/-- Exact external staple shift bound reusing `sqrt_qnormSq_wilsonWeightedStaple4_sub_le`. -/
lemma sqrt_qnormSq_extPlaqStaple_sub_le {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) {β : ℝ} (hβ0 : 0 ≤ β)
    (q : SpatialPlaq4 L T) (a : Fin 4)
    {e' : TempLink4 L T tSeam} (he' : e' ∉ spatialPlaqSupp tSeam q)
    {U V : TempLink4 L T tSeam → SU2} (hUV : ∀ l, l ≠ e' → U l = V l) :
    Real.sqrt (qnormSq (fun k => extPlaqStaple tSeam β V q a k - extPlaqStaple tSeam β U q a k)) ≤
      β * (extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' : ℝ) * su2ChordDist (U e') (V e') := by
  have hw : ∀ x p, |wExtPlaq q β x p| ≤ β := fun x p => by
    unfold wExtPlaq; split_ifs <;> simp [abs_of_nonneg hβ0, hβ0]
  have hUV_e : ∀ l : Link4 L T, l ≠ e'.1 →
      embedTempConfig tSeam V l = embedTempConfig tSeam U l := fun l hl => by
    unfold embedTempConfig
    split_ifs with h
    · exact (hUV ⟨l, h⟩ (fun heq => hl (congrArg Subtype.val heq))).symm
    · rfl
  have hsub := sqrt_qnormSq_wilsonWeightedStaple4_sub_le hL hT hw
    (plaqSlotLink tSeam q a).1 e'.1 hUV_e
  have hval : su2ChordDist (embedTempConfig tSeam V e'.1) (embedTempConfig tSeam U e'.1) =
      su2ChordDist (U e') (V e') := by
    simp [embedTempConfig, e'.2, su2ChordDist_symm]
  rw [hval] at hsub
  have he'_not_q : e'.1 ∉ plaqLinks4 q.1 (spatialPair q.2).1 (spatialPair q.2).2 := by
    intro hm
    apply he'
    rw [spatialPlaqSupp_eq_tempPlaqLinks4]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hsum_eq : (∑ qp ∈ incidentPlaqs4 (plaqSlotLink tSeam q a).1,
        if e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then (1 : ℝ) else 0) =
      (extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' : ℝ) := by
    have hmem := plaq_mem_incidentPlaqs4_of_slot tSeam q a
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [he'_not_q, ↓reduceIte, zero_add]
    unfold extPlaqMult
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext qp
    simp [tempPlaqLinks4]
  rw [hsum_eq] at hsub
  exact hsub

/-- **Exact 4-Link Block Action Decomposition on Literal 4D Tori (`3 ≤ L`, `2 ≤ T`)**:
`wilsonTempAction4 tSeam β (blockUpdate U (spatialPlaqSupp tSeam q) (u ∘ (plaqSlotEquiv ...).symm))`
equals a `u`-independent exterior constant `C_ext` plus `plaq4Action β (extPlaqStaple tSeam β U q) u`. -/
theorem wilsonTempAction4_blockUpdate_decomp {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (β : ℝ)
    (U : TempLink4 L T tSeam → SU2) (q : SpatialPlaq4 L T) :
    ∃ C_ext : ℝ, ∀ u : Fin 4 → SU2,
      wilsonTempAction4 tSeam β
        (blockUpdate U (spatialPlaqSupp tSeam q) (u ∘ (plaqSlotEquiv (by omega) hT tSeam q).symm)) =
        C_ext + plaq4Action β (extPlaqStaple tSeam β U q) u := by
  have hL2 : 2 ≤ L := by omega
  let B : Finset (TempLink4 L T tSeam) := spatialPlaqSupp tSeam q
  let eB : Fin 4 ≃ B := plaqSlotEquiv hL2 hT tSeam q
  let qP : Site4 L T × (Fin 4 × Fin 4) := (q.1, spatialPair q.2)
  let allPlaqs : Finset (Site4 L T × (Fin 4 × Fin 4)) := Finset.univ ×ˢ plaqPairs4
  let incA : Fin 4 → Finset (Site4 L T × (Fin 4 × Fin 4)) := fun a =>
    (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase qP
  let touched : Finset (Site4 L T × (Fin 4 × Fin 4)) :=
    insert qP (Finset.univ.biUnion incA)
  -- Helper: evaluate `embedTempConfig` on `blockUpdate`.
  let Ublk : (Fin 4 → SU2) → Config4 L T := fun u =>
    embedTempConfig tSeam (blockUpdate U B (u ∘ eB.symm))
  have hUblk_slot : ∀ (u : Fin 4 → SU2) (a : Fin 4),
      Ublk u (plaqSlotLink tSeam q a).1 = u a := fun u a => by
    have hmem : plaqSlotLink tSeam q a ∈ B := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hsymm : eB.symm ⟨plaqSlotLink tSeam q a, hmem⟩ = a := by
      apply eB.injective
      rw [eB.apply_symm_apply]; rfl
    dsimp only [Ublk]
    simp [embedTempConfig, (plaqSlotLink tSeam q a).2, blockUpdate, hmem, hsymm]
  have hUblk_out : ∀ (u : Fin 4 → SU2) (l : Link4 L T),
      (∀ a : Fin 4, l ≠ (plaqSlotLink tSeam q a).1) →
      Ublk u l = embedTempConfig tSeam U l := fun u l hl => by
    dsimp only [Ublk]
    unfold embedTempConfig
    split_ifs with h
    · have hnot : (⟨l, h⟩ : TempLink4 L T tSeam) ∉ B := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
        exact hl a (congrArg Subtype.val ha).symm
      simp [blockUpdate, hnot]
    · rfl
  -- External plaquettes `incA a` are pairwise disjoint by `no_two_spatialPlaqLinks_in_ext_plaq`!
  have hdisjA : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) incA := by
    intro a _ b _ hab
    change Disjoint (incA a) (incA b)
    rw [Finset.disjoint_left]
    intro qp hqa hqb
    have ha1 := Finset.mem_erase.mp hqa
    have hb1 := Finset.mem_erase.mp hqb
    have ha2 := mem_plaqLinks4_of_mem_incidentPlaqs4 ha1.2
    have hb2 := mem_plaqLinks4_of_mem_incidentPlaqs4 hb1.2
    exact hab (no_two_spatialPlaqLinks_in_ext_plaq hL hT tSeam q ha2.2 ha1.1 ha2.1 hb2.1)
  have hqP_not_bi : qP ∉ Finset.univ.biUnion incA := by
    simp [incA]
  have hsub_all : touched ⊆ allPlaqs := by
    intro qp hqp
    simp only [touched, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      incA, Finset.mem_erase] at hqp
    rcases hqp with rfl | ⟨a, _, ha⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, spatialPair_mem_plaqPairs4 q.2⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_plaqLinks4_of_mem_incidentPlaqs4 ha).2⟩
  -- Choose `C_ext` as the sum over `allPlaqs \ touched`:
  refine ⟨∑ qp ∈ allPlaqs \ touched,
      β * SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) qp.1 qp.2.1 qp.2.2), fun u => ?_⟩
  have hact_sum : wilsonTempAction4 tSeam β (blockUpdate U B (u ∘ eB.symm)) =
      ∑ qp ∈ allPlaqs, β * SU2.normTrace (plaquetteHol4 (Ublk u) qp.1 qp.2.1 qp.2.2) := by
    unfold wilsonTempAction4 wilsonAction4
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
  rw [hact_sum, ← Finset.sum_sdiff hsub_all]
  -- Exterior sum `allPlaqs \ touched` does not depend on `u`:
  have hout : ∑ qp ∈ allPlaqs \ touched,
        β * SU2.normTrace (plaquetteHol4 (Ublk u) qp.1 qp.2.1 qp.2.2) =
      ∑ qp ∈ allPlaqs \ touched,
        β * SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) qp.1 qp.2.1 qp.2.2) := by
    refine Finset.sum_congr rfl fun qp hqp => ?_
    have hmem_all := (Finset.mem_sdiff.mp hqp).1
    have hnot_t := (Finset.mem_sdiff.mp hqp).2
    have hpair : qp.2 ∈ plaqPairs4 := (Finset.mem_product.mp hmem_all).2
    congr 2
    refine plaquetteHol4_congr_plaqLinks4 fun l hl => hUblk_out u l fun a hEq => ?_
    apply hnot_t
    by_cases hqp_q : qp = qP
    · exact Finset.mem_insert.mpr (Or.inl hqp_q)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩))
      refine Finset.mem_erase.mpr ⟨hqp_q, ?_⟩
      exact mem_incidentPlaqs4_of_mem_plaqLinks4 hpair (hEq ▸ hl)
  rw [hout]
  congr 1
  -- Interior sum `touched` = `qP` + `∑ a : Fin 4, ∑ qp ∈ incA a, ...`:
  rw [Finset.sum_insert hqP_not_bi, Finset.sum_biUnion hdisjA]
  -- 1. Plaquette `qP` itself equals `β * plaqTrace4 (u 0) (u 1) (u 2) (u 3)`:
  have hqP_eq : β * SU2.normTrace (plaquetteHol4 (Ublk u) qP.1 qP.2.1 qP.2.2) =
      β * plaqTrace4 (u 0) (u 1) (u 2) (u 3) := by
    unfold plaquetteHol4 plaqTrace4
    have h0 := hUblk_slot u 0
    have h1 := hUblk_slot u 1
    have h2 := hUblk_slot u 2
    have h3 := hUblk_slot u 3
    dsimp only [plaqSlotLink, qP] at h0 h1 h2 h3 ⊢
    rw [h0, h1, h2, h3]
  -- 2. For each `a : Fin 4`, sum over `incA a` equals `qdot (u a).1 (extPlaqStaple tSeam β U q a)`:
  have hslot_eq : ∀ a : Fin 4,
      ∑ qp ∈ incA a, β * SU2.normTrace (plaquetteHol4 (Ublk u) qp.1 qp.2.1 qp.2.2) =
        qdot (u a).1 (extPlaqStaple tSeam β U q a) := fun a => by
    have hterm : ∀ qp ∈ incA a,
        β * SU2.normTrace (plaquetteHol4 (Ublk u) qp.1 qp.2.1 qp.2.2) =
          β * qdot (u a).1
            (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 := by
      intro qp hqp
      have hne_q := (Finset.mem_erase.mp hqp).1
      have hinc := (Finset.mem_erase.mp hqp).2
      obtain ⟨ha_mem, hp_mem⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hinc
      have hμν : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp_mem).2
      have hhol : plaquetteHol4 (Ublk u) qp.1 qp.2.1 qp.2.2 =
          plaquetteHol4 (Function.update (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 (u a))
            qp.1 qp.2.1 qp.2.2 := by
        refine plaquetteHol4_congr_plaqLinks4 fun l hl => ?_
        by_cases hla : l = (plaqSlotLink tSeam q a).1
        · subst hla; rw [Function.update_self, hUblk_slot]
        · rw [Function.update_of_ne hla]
          refine hUblk_out u l fun b hlb => ?_
          have hba : b = a :=
            no_two_spatialPlaqLinks_in_ext_plaq hL hT tSeam q hp_mem hne_q (hlb ▸ hl) ha_mem
          exact hla (hba ▸ hlb)
      rw [hhol, normTrace_plaquetteHol4_update_eq_qdot hL2 hT _ _ _ hμν ha_mem]
    rw [Finset.sum_congr rfl hterm]
    unfold extPlaqStaple wilsonWeightedStaple4 qdot
    have hmem_a := plaq_mem_incidentPlaqs4_of_slot tSeam q a
    have hsum_er : ∀ k : Fin 4,
        (∑ qp ∈ incidentPlaqs4 (plaqSlotLink tSeam q a).1,
          wExtPlaq q β qp.1 qp.2 *
            (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 k) =
        ∑ qp ∈ incA a,
          β * (plaqStaple4 (embedTempConfig tSeam U) (plaqSlotLink tSeam q a).1 qp.1 qp.2.1 qp.2.2).1 k := by
      intro k
      rw [← Finset.add_sum_erase _ _ hmem_a]
      simp only [wExtPlaq, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun qp hqp => ?_
      have hne_q : qp ≠ qP := (Finset.mem_erase.mp hqp).1
      simp [hne_q, qP]
    simp_rw [hsum_er, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun qp _ => by ring
  unfold plaq4Action
  rw [hqP_eq]
  congr 1
  exact Finset.sum_congr rfl fun a _ => hslot_eq a

/-- Exact identification of `blockCond (wilsonTempAction4 tSeam β) (spatialPlaqSupp tSeam q) F U`
with `plaq4PiExpect β (extPlaqStaple tSeam β U q) ...`. -/
lemma blockCond_wilsonTempAction4_eq_plaq4PiExpect {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T) (β : ℝ)
    (q : SpatialPlaq4 L T) (F : (TempLink4 L T tSeam → SU2) → ℝ) (U : TempLink4 L T tSeam → SU2) :
    blockCond (wilsonTempAction4 (L := L) (T := T) tSeam β) (spatialPlaqSupp tSeam q) F U =
      plaq4PiExpect β (extPlaqStaple tSeam β U q)
        (fun u => F (blockUpdate U (spatialPlaqSupp tSeam q)
          (u ∘ (plaqSlotEquiv (by omega) hT tSeam q).symm))) := by
  have hL2 : 2 ≤ L := by omega
  let B := spatialPlaqSupp tSeam q
  let eB : Fin 4 ≃ B := plaqSlotEquiv hL2 hT tSeam q
  obtain ⟨C_ext, hdec⟩ := wilsonTempAction4_blockUpdate_decomp hL hT tSeam β U q
  have hmp : MeasurePreserving (piEquiv eB.symm) (piHaar (Fin 4)) (piHaar B) :=
    YMMassGap.VolumeGap.measurePreserving_piHaar_equiv eB.symm
  unfold blockCond blockZ plaq4PiExpect gibbsExpect gibbsPartition gibbsWeight
  rw [inv_mul_eq_div]
  rw [← hmp.integral_comp' (g := fun v : B → SU2 =>
        F (blockUpdate U B v) * Real.exp (wilsonTempAction4 tSeam β (blockUpdate U B v))),
    ← hmp.integral_comp' (g := fun v : B → SU2 =>
        Real.exp (wilsonTempAction4 tSeam β (blockUpdate U B v)))]
  have hrew_num : (∫ u : Fin 4 → SU2,
        F (blockUpdate U B (piEquiv eB.symm u)) *
          Real.exp (wilsonTempAction4 tSeam β (blockUpdate U B (piEquiv eB.symm u))) ∂piHaar (Fin 4)) =
      Real.exp C_ext * ∫ u : Fin 4 → SU2,
        F (blockUpdate U B (u ∘ eB.symm)) *
          Real.exp (plaq4Action β (extPlaqStaple tSeam β U q) u) ∂piHaar (Fin 4) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change F (blockUpdate U B (u ∘ eB.symm)) *
        Real.exp (wilsonTempAction4 tSeam β (blockUpdate U B (u ∘ eB.symm))) = _
    rw [hdec u, Real.exp_add]; ring
  have hrew_den : (∫ u : Fin 4 → SU2,
        Real.exp (wilsonTempAction4 tSeam β (blockUpdate U B (piEquiv eB.symm u))) ∂piHaar (Fin 4)) =
      Real.exp C_ext * ∫ u : Fin 4 → SU2,
        Real.exp (plaq4Action β (extPlaqStaple tSeam β U q) u) ∂piHaar (Fin 4) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change Real.exp (wilsonTempAction4 tSeam β (blockUpdate U B (u ∘ eB.symm))) = _
    rw [hdec u, Real.exp_add]
  rw [hrew_num, hrew_den, mul_div_mul_left _ _ (Real.exp_pos C_ext).ne']

/-- Non-additive 4-link spatial-plaquette block Dobrushin matrix on `TempLink4 L T tSeam`
at `M = 5`. -/
def plaqBlockCB {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T) (β : ℝ)
    (q : SpatialPlaq4 L T) (e e' : TempLink4 L T tSeam) : ℝ :=
  if e ∈ spatialPlaqSupp tSeam q ∧ e' ∉ spatialPlaqSupp tSeam q then
    β * plaqW1Coeff β 5 *
      ((extPlaqMult tSeam q e e' : ℝ) +
        plaqIndL2 β 5 * ∑ e_b ∈ (spatialPlaqSupp tSeam q).erase e, (extPlaqMult tSeam q e_b e' : ℝ))
  else 0

lemma plaqBlockCB_nonneg {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100)
    (q : SpatialPlaq4 L T) (e e' : TempLink4 L T tSeam) :
    0 ≤ plaqBlockCB tSeam β q e e' := by
  unfold plaqBlockCB
  split_ifs
  · obtain ⟨_, hδ, _⟩ := plaq_regime_31_100_certs hβ0 hβ1
    have hw : 0 < plaqW1Coeff β 5 := plaqW1Coeff_pos hβ0 hδ
    have hi : 0 ≤ plaqIndL2 β 5 := by unfold plaqIndL2 plaqAL2; positivity
    exact mul_nonneg (mul_nonneg hβ0 hw.le)
      (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hi (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
  · exact le_rfl

/-- **MAIN LITERAL 4-LINK PLAQUETTE BLOCK CHORDAL-LIPSCHITZ CONTRACTION THEOREM**:
for ALL `0 ≤ β ≤ 31 / 100`, `3 ≤ L`, `2 ≤ T`, every spatial plaquette `q`, and every bounded
measurable chordal-Lipschitz observable `F` with vector `v`, the literal 4-link block conditional
`blockCond (wilsonTempAction4 tSeam β) (spatialPlaqSupp tSeam q) F` is chordal-Lipschitz with
`blockDobrushinUpdate (plaqBlockCB tSeam β) q (spatialPlaqSupp tSeam q) v`! -/
theorem blockCond_wilsonTempAction4_chordalLip {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hT : 2 ≤ T) (tSeam : Fin T)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100)
    (q : SpatialPlaq4 L T)
    {F : (TempLink4 L T tSeam → SU2) → ℝ} {v : TempLink4 L T tSeam → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hF_lip : IsChordalLip F v) :
    IsChordalLip
      (blockCond (wilsonTempAction4 (L := L) (T := T) tSeam β) (spatialPlaqSupp tSeam q) F)
      (blockDobrushinUpdate (plaqBlockCB tSeam β) q (spatialPlaqSupp tSeam q) v) := by
  have hL2 : 2 ≤ L := by omega
  let B := spatialPlaqSupp tSeam q
  let eB : Fin 4 ≃ B := plaqSlotEquiv hL2 hT tSeam q
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold blockDobrushinUpdate
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e')
        (Finset.sum_nonneg fun e _ =>
          mul_nonneg (plaqBlockCB_nonneg tSeam hβ0 hβ1 q e e') (hF_lip.1 e))
  · by_cases he' : e' ∈ spatialPlaqSupp tSeam q
    · unfold blockDobrushinUpdate
      simp only [he', ↓reduceIte, zero_mul]
      have hUeq : V = Function.update U e' (V e') := by
        funext l
        by_cases hl : l = e'
        · subst hl; simp
        · simp [Function.update, hl, hUV l hl]
      rw [hUeq, blockCond_single_update_indep _ B F U he' (V e'), sub_self, abs_zero]
    · unfold blockDobrushinUpdate
      simp only [he', ↓reduceIte]
      rw [blockCond_wilsonTempAction4_eq_plaq4PiExpect hL hT tSeam β q F U,
        blockCond_wilsonTempAction4_eq_plaq4PiExpect hL hT tSeam β q F V]
      let FU : (Fin 4 → SU2) → ℝ := fun u => F (blockUpdate U B (u ∘ eB.symm))
      let FV : (Fin 4 → SU2) → ℝ := fun u => F (blockUpdate V B (u ∘ eB.symm))
      have hFU_FV : ∀ u : Fin 4 → SU2, |FU u - FV u| ≤ v e' * su2ChordDist (U e') (V e') := fun u => by
        dsimp only [FU, FV]
        have hdiff_u : ∀ l, l ≠ e' →
            blockUpdate U B (u ∘ eB.symm) l = blockUpdate V B (u ∘ eB.symm) l := fun l hl => by
          unfold blockUpdate
          split_ifs
          · rfl
          · exact hUV l hl
        have h1 := hF_lip.2 (blockUpdate U B (u ∘ eB.symm)) (blockUpdate V B (u ∘ eB.symm)) e' hdiff_u
        have hnotB : e' ∉ B := he'
        simpa [blockUpdate, hnotB] using h1
      have hS_meas : Measurable (plaq4Action β (extPlaqStaple tSeam β U q)) :=
        (continuous_plaq4Action β _).measurable
      have hS_bd : ∃ Bbd : ℝ, ∀ u, |plaq4Action β (extPlaqStaple tSeam β U q) u| ≤ Bbd := by
        obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Fin 4 → SU2))
          (continuous_plaq4Action β (extPlaqStaple tSeam β U q)).abs.continuousOn
        exact ⟨|plaq4Action β (extPlaqStaple tSeam β U q) u0|, fun u => hu0 (Set.mem_univ u)⟩
      have hFV_lip : IsChordalLip FV (fun a => v (plaqSlotLink tSeam q a)) := by
        refine ⟨fun a => hF_lip.1 _, fun u u' a hu => ?_⟩
        dsimp only [FV]
        have hdiff_a : ∀ l, l ≠ plaqSlotLink tSeam q a →
            blockUpdate V B (u ∘ eB.symm) l = blockUpdate V B (u' ∘ eB.symm) l := fun l hl => by
          unfold blockUpdate
          split_ifs with hm
          · have hne_a : eB.symm ⟨l, hm⟩ ≠ a := fun heq => by
              apply hl
              have h2 := congrArg (fun x => (eB x).1) heq
              rw [Equiv.apply_symm_apply] at h2
              exact h2
            exact congrArg (fun x => x) (hu _ hne_a)
          · rfl
        have h1 := hF_lip.2 (blockUpdate V B (u ∘ eB.symm)) (blockUpdate V B (u' ∘ eB.symm))
          (plaqSlotLink tSeam q a) hdiff_a
        have hmem_a : plaqSlotLink tSeam q a ∈ B := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        have hsymm_a : eB.symm ⟨plaqSlotLink tSeam q a, hmem_a⟩ = a :=
          plaqSlotEquiv_symm_slot hL2 hT tSeam q a hmem_a
        simpa [blockUpdate, hmem_a, hsymm_a] using h1
      have hFU_meas : Measurable FU := by
        have hc : Continuous (fun u : Fin 4 → SU2 => blockUpdate U B (u ∘ eB.symm)) := by
          refine continuous_pi fun l => ?_
          dsimp only [blockUpdate]
          split_ifs with hm
          · exact continuous_apply (eB.symm ⟨l, hm⟩)
          · exact continuous_const
        exact hF_meas.comp hc.measurable
      have hFV_meas : Measurable FV := (continuous_of_isChordalLip_fin4 hFV_lip).measurable
      rcases hF_bd with ⟨MF, hMF⟩
      -- Piece 1: `|plaq4PiExpect β V_U FU - plaq4PiExpect β V_U FV| ≤ v e' * su2ChordDist (U e') (V e')`:
      have hterm1 : |plaq4PiExpect β (extPlaqStaple tSeam β U q) FU -
            plaq4PiExpect β (extPlaqStaple tSeam β U q) FV| ≤
          v e' * su2ChordDist (U e') (V e') := by
        unfold plaq4PiExpect
        rw [← gibbsExpect_sub hS_meas hS_bd hFU_meas ⟨MF, fun u => hMF _⟩ hFV_meas ⟨MF, fun u => hMF _⟩]
        exact abs_gibbsExpect_le hS_meas hS_bd (hFU_meas.sub hFV_meas) hFU_FV
      -- Piece 2: `|plaq4PiExpect β V_U FV - plaq4PiExpect β V_V FV|`:
      have hterm2 : |plaq4PiExpect β (extPlaqStaple tSeam β U q) FV -
            plaq4PiExpect β (extPlaqStaple tSeam β V q) FV| ≤
          (∑ e ∈ B, plaqBlockCB tSeam β q e e' * v e) * su2ChordDist (U e') (V e') := by
        rw [abs_sub_comm]
        have hsh := plaq4PiExpect_shift_all_le hβ0 hβ1
          (extPlaqStaple tSeam β U q) (extPlaqStaple tSeam β V q)
          (fun a => sqrt_qnormSq_extPlaqStaple_le_five_mul tSeam hβ0 U q a)
          (fun a => sqrt_qnormSq_extPlaqStaple_le_five_mul tSeam hβ0 V q a)
          hFV_lip
        obtain ⟨_, hδ, _⟩ := plaq_regime_31_100_certs hβ0 hβ1
        have hw_nn : 0 ≤ plaqW1Coeff β 5 := (plaqW1Coeff_pos hβ0 hδ).le
        have hi_nn : 0 ≤ plaqIndL2 β 5 := by unfold plaqIndL2 plaqAL2; positivity
        have hstep : plaqW1Coeff β 5 * ∑ a : Fin 4,
              (v (plaqSlotLink tSeam q a) +
                plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a, v (plaqSlotLink tSeam q b)) *
                Real.sqrt (qnormSq (fun k => extPlaqStaple tSeam β V q a k -
                  extPlaqStaple tSeam β U q a k)) ≤
            plaqW1Coeff β 5 * ∑ a : Fin 4,
              (v (plaqSlotLink tSeam q a) +
                plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a, v (plaqSlotLink tSeam q b)) *
                (β * (extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' : ℝ) *
                  su2ChordDist (U e') (V e')) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hw_nn
          refine mul_le_mul_of_nonneg_left
            (sqrt_qnormSq_extPlaqStaple_sub_le hL2 hT tSeam hβ0 q a he' hUV) ?_
          exact add_nonneg (hF_lip.1 _)
            (mul_nonneg hi_nn (Finset.sum_nonneg fun b _ => hF_lip.1 _))
        -- Swap the `a, b` double sum to match `∑ e ∈ B, plaqBlockCB tSeam β q e e' * v e`!
        have hswap : plaqW1Coeff β 5 * ∑ a : Fin 4,
              (v (plaqSlotLink tSeam q a) +
                plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a, v (plaqSlotLink tSeam q b)) *
                (β * (extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' : ℝ) *
                  su2ChordDist (U e') (V e')) =
            (∑ e ∈ B, plaqBlockCB tSeam β q e e' * v e) * su2ChordDist (U e') (V e') := by
          have hinj := plaqSlotLink_injective hL2 hT tSeam q
          have hB_sum : ∑ e ∈ B, plaqBlockCB tSeam β q e e' * v e =
              ∑ a : Fin 4,
                β * plaqW1Coeff β 5 *
                  ((extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' : ℝ) +
                    plaqIndL2 β 5 * ∑ b ∈ Finset.univ.erase a,
                      (extPlaqMult tSeam q (plaqSlotLink tSeam q b) e' : ℝ)) *
                  v (plaqSlotLink tSeam q a) := by
            dsimp only [B, spatialPlaqSupp]
            rw [Finset.sum_image (fun x _ y _ h => hinj h)]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hmem_a : plaqSlotLink tSeam q a ∈ spatialPlaqSupp tSeam q :=
              Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
            unfold plaqBlockCB
            simp only [hmem_a, he', not_false_eq_true, and_self, ↓reduceIte]
            have her_eq : (spatialPlaqSupp tSeam q).erase (plaqSlotLink tSeam q a) =
                (Finset.univ.erase a).image (plaqSlotLink tSeam q) := by
              ext l
              simp only [spatialPlaqSupp, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
                true_and, and_true]
              constructor
              · rintro ⟨hne_l, b, rfl⟩
                exact ⟨b, fun hba => hne_l (by rw [hba]), rfl⟩
              · rintro ⟨b, hba, rfl⟩
                exact ⟨fun h => hba (hinj h), b, rfl⟩
            rw [her_eq, Finset.sum_image (fun x _ y _ h => hinj h)]
          rw [hB_sum]
          let m : Fin 4 → ℝ := fun a => (extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' : ℝ)
          let vv : Fin 4 → ℝ := fun a => v (plaqSlotLink tSeam q a)
          have hdouble : (∑ a : Fin 4, (∑ b ∈ Finset.univ.erase a, vv b) * m a) =
              ∑ a : Fin 4, (∑ b ∈ Finset.univ.erase a, m b) * vv a := by
            have h1 : ∀ a : Fin 4, (∑ b ∈ Finset.univ.erase a, vv b) * m a =
                ∑ b : Fin 4, if b ≠ a then vv b * m a else 0 := fun a => by
              rw [Finset.sum_mul, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun b _ => rfl
              ext b; simp
            have h2 : ∀ a : Fin 4, (∑ b ∈ Finset.univ.erase a, m b) * vv a =
                ∑ b : Fin 4, if b ≠ a then m b * vv a else 0 := fun a => by
              rw [Finset.sum_mul, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun b _ => rfl
              ext b; simp
            simp_rw [h1, h2]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            by_cases h : a ≠ b
            · simp [h, h.symm, mul_comm]
            · push Not at h; subst h; simp
          let Svv : Fin 4 → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, vv b
          let Sm : Fin 4 → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, m b
          have hL_eq : plaqW1Coeff β 5 * ∑ a : Fin 4,
                (vv a + plaqIndL2 β 5 * Svv a) * (β * m a * su2ChordDist (U e') (V e')) =
              β * plaqW1Coeff β 5 *
                ((∑ a : Fin 4, vv a * m a) + plaqIndL2 β 5 * ∑ a : Fin 4, Svv a * m a) *
                su2ChordDist (U e') (V e') := by
            have h1 : ∀ a : Fin 4,
                (vv a + plaqIndL2 β 5 * Svv a) * (β * m a * su2ChordDist (U e') (V e')) =
                  β * su2ChordDist (U e') (V e') * (vv a * m a) +
                    β * plaqIndL2 β 5 * su2ChordDist (U e') (V e') * (Svv a * m a) := fun a => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
          have hR_eq : (∑ a : Fin 4,
                β * plaqW1Coeff β 5 * (m a + plaqIndL2 β 5 * Sm a) * vv a) *
                su2ChordDist (U e') (V e') =
              β * plaqW1Coeff β 5 *
                ((∑ a : Fin 4, vv a * m a) + plaqIndL2 β 5 * ∑ a : Fin 4, Sm a * vv a) *
                su2ChordDist (U e') (V e') := by
            have h1 : ∀ a : Fin 4,
                β * plaqW1Coeff β 5 * (m a + plaqIndL2 β 5 * Sm a) * vv a =
                  β * plaqW1Coeff β 5 * (vv a * m a) +
                    β * plaqW1Coeff β 5 * plaqIndL2 β 5 * (Sm a * vv a) := fun a => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
          change plaqW1Coeff β 5 * ∑ a : Fin 4,
                (vv a + plaqIndL2 β 5 * Svv a) * (β * m a * su2ChordDist (U e') (V e')) =
              (∑ a : Fin 4,
                β * plaqW1Coeff β 5 * (m a + plaqIndL2 β 5 * Sm a) * vv a) *
                su2ChordDist (U e') (V e')
          rw [hL_eq, hR_eq]
          change β * plaqW1Coeff β 5 *
                ((∑ a : Fin 4, vv a * m a) +
                  plaqIndL2 β 5 * ∑ a : Fin 4, (∑ b ∈ Finset.univ.erase a, vv b) * m a) *
                su2ChordDist (U e') (V e') =
              β * plaqW1Coeff β 5 *
                ((∑ a : Fin 4, vv a * m a) +
                  plaqIndL2 β 5 * ∑ a : Fin 4, (∑ b ∈ Finset.univ.erase a, m b) * vv a) *
                su2ChordDist (U e') (V e')
          rw [hdouble]
        exact (hsh.trans hstep).trans (le_of_eq hswap)
      calc
        |plaq4PiExpect β (extPlaqStaple tSeam β U q) FU -
            plaq4PiExpect β (extPlaqStaple tSeam β V q) FV|
            ≤ |plaq4PiExpect β (extPlaqStaple tSeam β U q) FU -
                plaq4PiExpect β (extPlaqStaple tSeam β U q) FV| +
              |plaq4PiExpect β (extPlaqStaple tSeam β U q) FV -
                plaq4PiExpect β (extPlaqStaple tSeam β V q) FV| := abs_sub_le _ _ _
        _ ≤ v e' * su2ChordDist (U e') (V e') +
              (∑ e ∈ B, plaqBlockCB tSeam β q e e' * v e) * su2ChordDist (U e') (V e') :=
            add_le_add hterm1 hterm2
        _ = (v e' + ∑ e ∈ B, plaqBlockCB tSeam β q e e' * v e) * su2ChordDist (U e') (V e') := by ring

end SpatialPlaqBlock

/-! ## Section 3. Spatially-Periodic Temporal Slab Comparison & `22.32×` Literal Mass Gap (`0 ≤ β ≤ 31 / 100`) -/

section TemporalSlabAndMassGap

/-- Periodic 1D temporal distance from `0` on `Fin T`: `min τ.val (T - τ.val)`. -/
def timeDistT {T : ℕ} (τ : Fin T) : ℕ := min τ.val (T - τ.val)

private lemma timeDistT_zero {T : ℕ} [NeZero T] : timeDistT (0 : Fin T) = 0 := by
  simp [timeDistT]

private lemma timeDistT_finSuccMod_le {T : ℕ} [NeZero T] (τ : Fin T) :
    timeDistT (finSuccMod τ) ≤ timeDistT τ + 1 := by
  unfold timeDistT finSuccMod
  dsimp only
  have hτ := τ.isLt
  by_cases h : τ.val + 1 < T
  · rw [Nat.mod_eq_of_lt h]; omega
  · have heq : τ.val + 1 = T := by omega
    rw [heq, Nat.mod_self]; omega

private lemma timeDistT_finPredMod_le {T : ℕ} [NeZero T] (τ : Fin T) :
    timeDistT (finPredMod τ) ≤ timeDistT τ + 1 := by
  unfold timeDistT finPredMod
  dsimp only
  have hτ := τ.isLt
  by_cases h : τ.val = 0
  · simp [h, Nat.mod_eq_of_lt (show T - 1 < T by omega)]; omega
  · have hrew : (τ.val + T - 1) % T = τ.val - 1 := by
      have h1 : τ.val + T - 1 = (τ.val - 1) + T := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hrew]; omega

private lemma timeDistT_seam_ge {T K : ℕ} [NeZero T] (hTK : 2 * K + 4 ≤ T) :
    K + 2 ≤ timeDistT (⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩ : Fin T) ∧
    K + 1 ≤ timeDistT (finSuccMod (⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩ : Fin T)) := by
  constructor
  · unfold timeDistT; dsimp only; omega
  · unfold timeDistT finSuccMod; dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Exact multiplicity `m = 4`: every spatial link `e` (`timeDistT < K`) lies in exactly `4`
spatial plaquettes `q ∈ ιInt`. -/
private lemma card_spatial_plaqs_containing_link {L T K : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hTK : 2 * K + 4 ≤ T)
    (e : TempLink4 L T ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩)
    (heK : timeDistT e.1.1.2.2.2 < K) :
    let tSeam : Fin T := ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩
    let ιInt : Finset (SpatialPlaq4 L T) :=
      Finset.univ.filter fun q => timeDistT q.1.2.2.2 < K
    (ιInt.filter fun q => e ∈ spatialPlaqSupp tSeam q).card = 4 := by
  intro tSeam ιInt
  have hT2 : 2 ≤ T := by omega
  have hse1 : K + 2 ≤ timeDistT tSeam := (timeDistT_seam_ge hTK).1
  rcases e with ⟨⟨x, μ⟩, he2⟩
  dsimp only at heK
  have hne_seam : x.2.2.2 ≠ tSeam := fun h => by
    have : timeDistT x.2.2.2 = timeDistT tSeam := congrArg timeDistT h
    omega
  have hμ3 : μ ≠ 3 := by
    rcases he2 with h | h
    · exact h
    · exact absurd h hne_seam
  have hback_t : ∀ (y : Site4 L T) {ν : Fin 4}, ν ≠ 3 → (backSite4 y ν).2.2.2 = y.2.2.2 :=
    fun y {ν} hν => by
      fin_cases ν
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hν
  have hback_ne : ∀ (y : Site4 L T) {ν : Fin 4}, ν ≠ 3 → backSite4 y ν ≠ y := fun y {ν} hν h => by
    have h2 := congrArg (fun z => stepSite4 z ν) h
    rw [stepSite4_backSite4] at h2
    exact stepSite4_ne_self hL hT2 y ν h2.symm
  have hmem_iff : ∀ q : SpatialPlaq4 L T,
      q ∈ ιInt.filter (fun q => (⟨(x, μ), he2⟩ : TempLink4 L T tSeam) ∈ spatialPlaqSupp tSeam q) ↔
        ((spatialPair q.2).1 = μ ∧ (q.1 = x ∨ q.1 = backSite4 x (spatialPair q.2).2)) ∨
        ((spatialPair q.2).2 = μ ∧ (q.1 = x ∨ q.1 = backSite4 x (spatialPair q.2).1)) := by
    intro q
    simp only [ιInt, Finset.mem_filter, Finset.mem_univ, true_and, spatialPlaqSupp_eq_tempPlaqLinks4,
      tempPlaqLinks4, plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h | h | h | h⟩
      · exact Or.inl ⟨h.2.symm, Or.inl h.1.symm⟩
      · refine Or.inr ⟨h.2.symm, Or.inr ?_⟩
        have hb := congrArg (fun y => backSite4 y (spatialPair q.2).1) h.1
        simpa [backSite4_stepSite4] using hb.symm
      · refine Or.inl ⟨h.2.symm, Or.inr ?_⟩
        have hb := congrArg (fun y => backSite4 y (spatialPair q.2).2) h.1
        simpa [backSite4_stepSite4] using hb.symm
      · exact Or.inr ⟨h.2.symm, Or.inl h.1.symm⟩
    · rintro (⟨hd, hq1 | hq1⟩ | ⟨hd, hq1 | hq1⟩)
      · exact ⟨hq1 ▸ heK, Or.inl ⟨hq1.symm, hd.symm⟩⟩
      · refine ⟨by rw [hq1, hback_t _ (spatialPair_snd_ne_three q.2)]; exact heK,
          Or.inr (Or.inr (Or.inl ⟨by rw [hq1, stepSite4_backSite4], hd.symm⟩))⟩
      · exact ⟨hq1 ▸ heK, Or.inr (Or.inr (Or.inr ⟨hq1.symm, hd.symm⟩))⟩
      · refine ⟨by rw [hq1, hback_t _ (spatialPair_fst_ne_three q.2)]; exact heK,
          Or.inr (Or.inl ⟨by rw [hq1, stepSite4_backSite4], hd.symm⟩)⟩
  have hcase : ∀ (j₁ j₂ : Fin 3) (d₁ d₂ : Fin 4),
      j₁ ≠ j₂ → d₁ ≠ 3 → d₂ ≠ 3 →
      (∀ q : SpatialPlaq4 L T,
        q ∈ ιInt.filter (fun q => (⟨(x, μ), he2⟩ : TempLink4 L T tSeam) ∈ spatialPlaqSupp tSeam q) ↔
        q = (x, j₁) ∨ q = (backSite4 x d₁, j₁) ∨ q = (x, j₂) ∨ q = (backSite4 x d₂, j₂)) →
      (ιInt.filter fun q => (⟨(x, μ), he2⟩ : TempLink4 L T tSeam) ∈ spatialPlaqSupp tSeam q).card = 4 := by
    intro j₁ j₂ d₁ d₂ hj hd1 hd2 hiff
    have heq : ιInt.filter (fun q => (⟨(x, μ), he2⟩ : TempLink4 L T tSeam) ∈ spatialPlaqSupp tSeam q) =
        {(x, j₁), (backSite4 x d₁, j₁), (x, j₂), (backSite4 x d₂, j₂)} := by
      ext q; simp [hiff]
    rw [heq]
    have hn1 : (x, j₁) ∉ ({(backSite4 x d₁, j₁), (x, j₂), (backSite4 x d₂, j₂)} : Finset _) := by
      simp [hj, (hback_ne x hd1).symm]
    have hn2 : (backSite4 x d₁, j₁) ∉ ({(x, j₂), (backSite4 x d₂, j₂)} : Finset _) := by
      simp [hj]
    have hn3 : (x, j₂) ∉ ({(backSite4 x d₂, j₂)} : Finset _) := by
      simp [(hback_ne x hd2).symm]
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_singleton]
  have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp_all
  rcases hμ_cases with rfl | rfl | rfl
  · refine hcase 0 1 1 2 (by decide) (by decide) (by decide) fun ⟨y, j⟩ => ?_
    rw [hmem_iff]
    fin_cases j <;> simp [spatialPair]
  · refine hcase 0 2 0 2 (by decide) (by decide) (by decide) fun ⟨y, j⟩ => ?_
    rw [hmem_iff]
    fin_cases j <;> simp [spatialPair]
  · refine hcase 1 2 0 1 (by decide) (by decide) (by decide) fun ⟨y, j⟩ => ?_
    rw [hmem_iff]
    fin_cases j <;> simp [spatialPair]

/-- Exact external link count `≤ 11` for any link `e` of any interior spatial plaquette `q ∈ ιInt`. -/
private lemma sum_extPlaqMult_le_11 {L T K : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hTK : 2 * K + 4 ≤ T)
    (q : SpatialPlaq4 L T) (hqK : timeDistT q.1.2.2.2 < K)
    {e : TempLink4 L T ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩}
    (he : e ∈ spatialPlaqSupp ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩ q) :
    let tSeam : Fin T := ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩
    ∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q, extPlaqMult tSeam q e e' ≤ 11 := by
  intro tSeam
  have hT2 : 2 ≤ T := by omega
  rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
  have htime : (plaqSlotLink tSeam q a).1.1.2.2.2 = q.1.2.2.2 := plaqSlotLink_time tSeam q a
  have hse1 : K + 2 ≤ timeDistT tSeam := (timeDistT_seam_ge hTK).1
  have hse2 : K + 1 ≤ timeDistT (finSuccMod tSeam) := (timeDistT_seam_ge hTK).2
  have ht1 : (plaqSlotLink tSeam q a).1.1.2.2.2 ≠ tSeam := fun h => by
    have := congrArg timeDistT (htime.symm.trans h); omega
  have ht2 : (plaqSlotLink tSeam q a).1.1.2.2.2 ≠ finSuccMod tSeam := fun h => by
    have := congrArg timeDistT (htime.symm.trans h); omega
  have hμ3 : (plaqSlotLink tSeam q a).1.2 ≠ 3 := by
    fin_cases a <;> first | exact spatialPair_fst_ne_three q.2 | exact spatialPair_snd_ne_three q.2
  have h14 := tempBulk_incident_plaq_link_sum_le_14 tSeam (plaqSlotLink tSeam q a) hμ3 ht1 ht2
  have hmem_q := plaq_mem_incidentPlaqs4_of_slot tSeam q a
  have hcard_q3 : ((tempPlaqLinks4 tSeam q.1 (spatialPair q.2).1 (spatialPair q.2).2).erase
      (plaqSlotLink tSeam q a)).card = 3 := by
    rw [← spatialPlaqSupp_eq_tempPlaqLinks4, Finset.card_erase_of_mem he,
      card_spatialPlaqSupp hL hT2 tSeam q]
  have h11 : ∑ qp ∈ (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2),
      ((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase (plaqSlotLink tSeam q a)).card ≤ 11 := by
    rw [← Finset.add_sum_erase _ _ hmem_q] at h14
    dsimp only at h14
    rw [hcard_q3] at h14
    omega
  -- Rewrite the LHS by swapping the finite sum over `e'` and `qp`!
  have hswap : ∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q,
        extPlaqMult tSeam q (plaqSlotLink tSeam q a) e' =
      ∑ qp ∈ (incidentPlaqs4 (plaqSlotLink tSeam q a).1).erase (q.1, spatialPair q.2),
        ((Finset.univ \ spatialPlaqSupp tSeam q).filter
          fun e' => e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).card := by
    unfold extPlaqMult
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  refine (Finset.sum_le_sum fun qp _ => Finset.card_le_card fun e' he' => ?_).trans h11
  rw [Finset.mem_filter, Finset.mem_sdiff] at he'
  exact Finset.mem_erase.mpr ⟨fun h => he'.1.2 (h ▸ he), he'.2⟩

/-- Exact aggregated block Dobrushin row-sum bound `≤ 995 / 1000 < 1` on the interior slab
for ALL `0 < β ≤ 31 / 100`! -/
private lemma blockAggMatrix_row_sum_le_995 {L T K : ℕ} [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hTK : 2 * K + 4 ≤ T)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) :
    let tSeam : Fin T := ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩
    let Bset : Finset (TempLink4 L T tSeam) :=
      Finset.univ.filter fun e => K ≤ timeDistT e.1.1.2.2.2
    let ιInt : Finset (SpatialPlaq4 L T) :=
      Finset.univ.filter fun q => timeDistT q.1.2.2.2 < K
    ∀ e : TempLink4 L T tSeam, e ∉ Bset →
      ∑ e' : TempLink4 L T tSeam,
        blockAggMatrix (spatialPlaqSupp tSeam) ιInt 4 (plaqBlockCB tSeam β) e e' ≤ 995 / 1000 := by
  intro tSeam Bset ιInt e he_notB
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have heK : timeDistT e.1.1.2.2.2 < K := by
    by_contra h
    exact he_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by omega⟩)
  obtain ⟨_, hδ, _⟩ := plaq_regime_31_100_certs hβ0.le hβ1
  have hw_nn : 0 ≤ plaqW1Coeff β 5 := (plaqW1Coeff_pos hβ0.le hδ).le
  have hi_nn : 0 ≤ plaqIndL2 β 5 := by unfold plaqIndL2 plaqAL2; positivity
  have hload := (plaqNonAddLoadL2_temporal_lt hβ0 hβ1).2.1
  have hload_eq : plaqNonAddLoadL2 β 11 5 =
      11 * β * plaqW1Coeff β 5 * (1 + 3 * plaqIndL2 β 5) :=
    (plaqNonAddLoadL2_eq_ind β 11 5 hβ0.le (by norm_num)).symm
  -- For each `q ∈ ιInt` containing `e`, `∑_{e' ∉ supp q} plaqBlockCB tSeam β q e e' ≤ plaqNonAddLoadL2 β 11 5`!
  have hper_q : ∀ q ∈ ιInt, e ∈ spatialPlaqSupp tSeam q →
      ∑ e' : TempLink4 L T tSeam,
        (if e ∈ spatialPlaqSupp tSeam q ∧ e' ∉ spatialPlaqSupp tSeam q then
          plaqBlockCB tSeam β q e e' else 0) ≤ 995 / 1000 := by
    intro q hq heq
    have hqK : timeDistT q.1.2.2.2 < K := (Finset.mem_filter.mp hq).2
    have hsum_sdiff : (∑ e' : TempLink4 L T tSeam,
          if e ∈ spatialPlaqSupp tSeam q ∧ e' ∉ spatialPlaqSupp tSeam q then
            plaqBlockCB tSeam β q e e' else 0) =
        ∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q,
          β * plaqW1Coeff β 5 *
            ((extPlaqMult tSeam q e e' : ℝ) +
              plaqIndL2 β 5 * ∑ e_b ∈ (spatialPlaqSupp tSeam q).erase e,
                (extPlaqMult tSeam q e_b e' : ℝ)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun e' => e ∈ spatialPlaqSupp tSeam q ∧
          e' ∉ spatialPlaqSupp tSeam q) = Finset.univ \ spatialPlaqSupp tSeam q := by
        ext e'; simp [heq]
      rw [hf]
      refine Finset.sum_congr rfl fun e' he' => ?_
      have he'_not := (Finset.mem_sdiff.mp he').2
      simp [plaqBlockCB, heq, he'_not]
    rw [hsum_sdiff, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hm_e : (∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q, (extPlaqMult tSeam q e e' : ℝ)) ≤ 11 := by
      exact_mod_cast sum_extPlaqMult_le_11 hL2 hTK q hqK heq
    have hm_b : (∑ e_b ∈ (spatialPlaqSupp tSeam q).erase e,
        ∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q, (extPlaqMult tSeam q e_b e' : ℝ)) ≤ 33 := by
      have hcard3 : ((spatialPlaqSupp tSeam q).erase e).card = 3 := by
        rw [Finset.card_erase_of_mem heq, card_spatialPlaqSupp hL2 hT2 tSeam q]
      calc
        ∑ e_b ∈ (spatialPlaqSupp tSeam q).erase e,
            ∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q, (extPlaqMult tSeam q e_b e' : ℝ)
            ≤ ∑ _e_b ∈ (spatialPlaqSupp tSeam q).erase e, (11 : ℝ) :=
              Finset.sum_le_sum fun e_b he_b => by
                exact_mod_cast sum_extPlaqMult_le_11 hL2 hTK q hqK (Finset.mem_of_mem_erase he_b)
        _ = 33 := by rw [Finset.sum_const, hcard3]; norm_num
    have hstep1 : β * plaqW1Coeff β 5 *
        ((∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q, (extPlaqMult tSeam q e e' : ℝ)) +
          plaqIndL2 β 5 * ∑ e_b ∈ (spatialPlaqSupp tSeam q).erase e,
            ∑ e' ∈ Finset.univ \ spatialPlaqSupp tSeam q, (extPlaqMult tSeam q e_b e' : ℝ)) ≤
        β * plaqW1Coeff β 5 * (11 + plaqIndL2 β 5 * 33) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ0.le hw_nn)
      exact add_le_add hm_e (mul_le_mul_of_nonneg_left hm_b hi_nn)
    have hstep2 : β * plaqW1Coeff β 5 * (11 + plaqIndL2 β 5 * 33) = plaqNonAddLoadL2 β 11 5 := by
      rw [hload_eq]; ring
    exact (hstep1.trans (le_of_eq hstep2)).trans hload
  -- Sum over `e'` and average over the `m = 4` interior spatial plaquettes containing `e`:
  unfold blockAggMatrix
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsplit : ∑ q ∈ ιInt, ∑ e' : TempLink4 L T tSeam,
        (if e ∈ spatialPlaqSupp tSeam q ∧ e' ∉ spatialPlaqSupp tSeam q then
          plaqBlockCB tSeam β q e e' else 0) ≤
      ∑ _q ∈ ιInt.filter (fun q => e ∈ spatialPlaqSupp tSeam q), (995 / 1000 : ℝ) := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun q hq => ?_
    split_ifs with heq
    · exact hper_q q hq heq
    · refine le_of_eq (Finset.sum_eq_zero fun _ _ => ?_)
      split_ifs with h
      · exact absurd h.1 heq
      · rfl
  have hcov := card_spatial_plaqs_containing_link hL2 hTK e heK
  calc
    (1 / ((4 : ℕ) : ℝ)) * ∑ q ∈ ιInt, ∑ e' : TempLink4 L T tSeam,
        (if e ∈ spatialPlaqSupp tSeam q ∧ e' ∉ spatialPlaqSupp tSeam q then
          plaqBlockCB tSeam β q e e' else 0)
        ≤ (1 / ((4 : ℕ) : ℝ)) * ∑ _q ∈ ιInt.filter (fun q => e ∈ spatialPlaqSupp tSeam q),
            (995 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsplit (by norm_num)
    _ = 995 / 1000 := by
          rw [Finset.sum_const, hcov, nsmul_eq_mul]; norm_num

/-- Step-1 temporal distance Lipschitz property for `blockAggMatrix` on spatial plaquettes:
every spatial plaquette `q` lives on a single time slice, so any external neighbor `e'` of any
link of `q` shifts `timeDistT` by at most `1`! -/
private lemma timeDistT_le_add_one_of_blockAggMatrix_ne_zero {L T K : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) :
    let ιInt : Finset (SpatialPlaq4 L T) :=
      Finset.univ.filter fun q => timeDistT q.1.2.2.2 < K
    ∀ e e' : TempLink4 L T tSeam,
      blockAggMatrix (spatialPlaqSupp tSeam) ιInt 4 (plaqBlockCB tSeam β) e e' ≠ 0 →
      (timeDistT e'.1.1.2.2.2 : ℝ) ≤ (timeDistT e.1.1.2.2.2 : ℝ) + 1 := by
  intro ιInt e e' hne
  unfold blockAggMatrix at hne
  have hsum_ne : (∑ q ∈ ιInt, if e ∈ spatialPlaqSupp tSeam q ∧ e' ∉ spatialPlaqSupp tSeam q then
      plaqBlockCB tSeam β q e e' else 0) ≠ 0 := fun h => hne (by
    rw [show (∑ i ∈ ιInt, if e ∈ spatialPlaqSupp tSeam i ∧ e' ∉ spatialPlaqSupp tSeam i then
      plaqBlockCB tSeam β i e e' else 0) = 0 from h, mul_zero])
  obtain ⟨q, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  split_ifs at hq_ne with hmem
  · rcases hmem with ⟨he_q, he'_not⟩
    -- Unpack `plaqBlockCB ≠ 0` → `∃ e_b ∈ spatialPlaqSupp tSeam q, extPlaqMult tSeam q e_b e' ≠ 0`!
    have hex_b : ∃ e_b ∈ spatialPlaqSupp tSeam q, extPlaqMult tSeam q e_b e' ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hz_e : extPlaqMult tSeam q e e' = 0 := hnot e he_q
      have hz_er : ∑ e_b ∈ (spatialPlaqSupp tSeam q).erase e, (extPlaqMult tSeam q e_b e' : ℝ) = 0 :=
        Finset.sum_eq_zero fun e_b he_b => by simp [hnot e_b (Finset.mem_of_mem_erase he_b)]
      apply hq_ne
      unfold plaqBlockCB
      simp [he_q, he'_not, hz_e, hz_er]
    rcases hex_b with ⟨e_b, heb_q, hmult_ne⟩
    -- Both `e` and `e_b` lie in the SAME spatial plaquette `q`, so they have the EXACT same time slice!
    have htime_eq : e_b.1.1.2.2.2 = e.1.1.2.2.2 := by
      rcases Finset.mem_image.mp he_q with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp heb_q with ⟨b, _, rfl⟩
      rw [plaqSlotLink_time, plaqSlotLink_time]
    -- `extPlaqMult ≠ 0` gives a plaquette `qp` containing BOTH `e_b` and `e'`!
    unfold extPlaqMult at hmult_ne
    obtain ⟨qp, hqp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmult_ne)
    rw [Finset.mem_filter, Finset.mem_erase] at hqp
    have hb_mem : e_b.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 :=
      (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp.1.2).1
    have he'_mem : e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := (Finset.mem_filter.mp hqp.2).2
    -- Any two links in the same plaquette `plaqLinks4 y μ ν` have time coordinates differing by `0` or `±1`!
    have htime_step : ∀ (y : Site4 L T) (μ ν : Fin 4) (l₁ l₂ : Link4 L T),
        l₁ ∈ plaqLinks4 y μ ν → l₂ ∈ plaqLinks4 y μ ν →
        timeDistT l₂.1.2.2.2 ≤ timeDistT l₁.1.2.2.2 + 1 := by
      intro y μ ν l₁ l₂ h1 h2
      have hcoord : ∀ l ∈ plaqLinks4 y μ ν,
          l.1.2.2.2 = y.2.2.2 ∨ l.1.2.2.2 = finSuccMod y.2.2.2 := fun l hl => by
        simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hl
        have hstep_t : ∀ d : Fin 4,
            (stepSite4 y d).2.2.2 = y.2.2.2 ∨ (stepSite4 y d).2.2.2 = finSuccMod y.2.2.2 := fun d => by
          fin_cases d <;> simp [stepSite4]
        rcases hl with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact hstep_t μ
        · exact hstep_t ν
        · exact Or.inl rfl
      rcases hcoord l₁ h1 with h1' | h1' <;> rcases hcoord l₂ h2 with h2' | h2'
      · rw [h1', h2']; omega
      · rw [h1', h2']; exact timeDistT_finSuccMod_le y.2.2.2
      · rw [h1', h2']
        have hp := timeDistT_finPredMod_le (finSuccMod y.2.2.2)
        rwa [finPredMod_finSuccMod] at hp
      · rw [h1', h2']; omega
    have hnat : timeDistT e'.1.1.2.2.2 ≤ timeDistT e.1.1.2.2.2 + 1 := by
      rw [← htime_eq]
      exact htime_step qp.1 qp.2.1 qp.2.2 e_b.1 e'.1 hb_mem he'_mem
    exact_mod_cast hnat
  · exact absurd rfl hq_ne

/-! ### Common `T`-Independent Open-Time Spatial Slab (`SlabSpatialLink L K`) -/

/-- Sites of the open-time spatially-periodic slab `(Fin L)³ × Fin (2 * K + 1)`. -/
abbrev SlabSite (L K : ℕ) : Type := Fin L × Fin L × Fin L × Fin (2 * K + 1)

/-- Spatial links of the open-time spatially-periodic slab `(Fin L)³ × Fin (2 * K + 1) × Fin 3`. -/
abbrev SlabSpatialLink (L K : ℕ) : Type := SlabSite L K × Fin 3

/-- Canonical embedding of slab time index `k ∈ {0, …, 2K}` as `intModFin T (k - K) : Fin T`. -/
def slabTime {T : ℕ} [NeZero T] (K : ℕ) (k : Fin (2 * K + 1)) : Fin T :=
  intModFin T ((k.val : ℤ) - (K : ℤ))

private lemma slabTime_injective {T K : ℕ} [NeZero T] (hTK : 2 * K + 4 ≤ T) :
    Function.Injective (slabTime (T := T) K) := by
  intro a b h
  have h1 := intModFin_inj_on_ball (n := T) (K := K) (by omega)
    (by have := a.isLt; omega) (by have := b.isLt; omega) h
  apply Fin.ext; omega

private lemma timeDistT_slabTime_le {T K : ℕ} [NeZero T] (hTK : 2 * K + 4 ≤ T)
    (k : Fin (2 * K + 1)) :
    timeDistT (slabTime (T := T) K k) ≤ K := by
  unfold timeDistT slabTime intModFin
  have hk := k.isLt
  by_cases h : K ≤ k.val
  · have hpos : (0 : ℤ) ≤ (k.val : ℤ) - (K : ℤ) := by omega
    have hmod : (((k.val : ℤ) - (K : ℤ)) % (T : ℤ)).toNat = k.val - K := by
      have hlt : (k.val : ℤ) - (K : ℤ) < (T : ℤ) := by omega
      rw [Int.emod_eq_of_lt hpos hlt]; omega
    simp only [hmod]; omega
  · have hneg : (k.val : ℤ) - (K : ℤ) < 0 := by omega
    have hrew : ((k.val : ℤ) - (K : ℤ)) % (T : ℤ) = ((T : ℤ) + ((k.val : ℤ) - (K : ℤ))) % (T : ℤ) := by
      rw [Int.add_emod_left]
    have hmod : (((k.val : ℤ) - (K : ℤ)) % (T : ℤ)).toNat = T - (K - k.val) := by
      rw [hrew, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    simp only [hmod]; omega

private lemma exists_slabTime_of_timeDistT_le {T K : ℕ} [NeZero T] (_hTK : 2 * K + 4 ≤ T)
    {τ : Fin T} (hτ : timeDistT τ ≤ K) :
    ∃ k : Fin (2 * K + 1), slabTime (T := T) K k = τ := by
  unfold timeDistT at hτ
  have hτlt := τ.isLt
  by_cases h : τ.val ≤ K
  · refine ⟨⟨K + τ.val, by omega⟩, ?_⟩
    apply Fin.ext
    unfold slabTime intModFin
    have h1 : ((K + τ.val : ℕ) : ℤ) - (K : ℤ) = (τ.val : ℤ) := by omega
    dsimp only; rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have h2 : T - τ.val ≤ K := by omega
    refine ⟨⟨K - (T - τ.val), by omega⟩, ?_⟩
    apply Fin.ext
    unfold slabTime intModFin
    have h1 : ((K - (T - τ.val) : ℕ) : ℤ) - (K : ℤ) = (τ.val : ℤ) - (T : ℤ) := by omega
    dsimp only; rw [h1, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega

private lemma slabTime_finSuccMod {T K : ℕ} [NeZero T] (hTK : 2 * K + 4 ≤ T)
    (k : Fin (2 * K + 1)) (hk : k.val < 2 * K) :
    finSuccMod (slabTime (T := T) K k) = slabTime (T := T) K ⟨k.val + 1, by omega⟩ := by
  apply Fin.ext
  unfold finSuccMod slabTime intModFin
  dsimp only
  set z : ℤ := (k.val : ℤ) - (K : ℤ)
  have hTne : (T : ℤ) ≠ 0 := by omega
  have hnn : 0 ≤ z % (T : ℤ) := Int.emod_nonneg z hTne
  have hnn1 : 0 ≤ (z % (T : ℤ) + 1) % (T : ℤ) := Int.emod_nonneg _ hTne
  have hnat_eq : ((z % (T : ℤ)).toNat + 1) % T = ((z % (T : ℤ) + 1) % (T : ℤ)).toNat := by
    have hcast : (((((z % (T : ℤ)).toNat + 1) % T : ℕ) : ℤ)) =
        (((z % (T : ℤ) + 1) % (T : ℤ)).toNat : ℤ) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hnn1]
      rfl
    exact_mod_cast hcast
  rw [hnat_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  congr 2; dsimp only [z]; push_cast; ring

private lemma slabTime_center {T K : ℕ} [NeZero T] :
    slabTime (T := T) K ⟨K, by omega⟩ = (0 : Fin T) := by
  apply Fin.ext; simp [slabTime, intModFin]

private lemma slabTime_center_succ {T K : ℕ} [NeZero T] (hK : 1 ≤ K) (hTK : 2 * K + 4 ≤ T) :
    slabTime (T := T) K ⟨K + 1, by omega⟩ = finSuccMod (0 : Fin T) := by
  have hk_lt : (⟨K, by omega⟩ : Fin (2 * K + 1)).val < 2 * K := by dsimp; omega
  rw [← slabTime_center (T := T) (K := K), slabTime_finSuccMod hTK ⟨K, by omega⟩ hk_lt]

/-- Spatial coordinate step on `SlabSite L K` for direction `μ3 : Fin 3`. -/
def stepSlabSpatial {L K : ℕ} [NeZero L] (s : SlabSite L K) (μ3 : Fin 3) : SlabSite L K :=
  match μ3 with
  | ⟨0, _⟩ => (finSuccMod s.1, s.2.1, s.2.2.1, s.2.2.2)
  | ⟨1, _⟩ => (s.1, finSuccMod s.2.1, s.2.2.1, s.2.2.2)
  | ⟨2, _⟩ => (s.1, s.2.1, finSuccMod s.2.2.1, s.2.2.2)

/-- Spatial pair indices in `Fin 3 × Fin 3` for the 3 spatial planes `(0,1), (0,2), (1,2)`. -/
def spatialPair3 : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

/-- Open-time spatially-periodic temporal-gauge Wilson action on `SlabSpatialLink L K`:
all spatial plaquettes at `k ∈ {0, …, 2K}` plus all temporal plaquettes between `k` and `k + 1`
for `k ∈ {0, …, 2K - 1}` (with bulk temporal links equal to `1`). -/
def wilsonTempSlabAction (L K : ℕ) [NeZero L] (β : ℝ)
    (W : SlabSpatialLink L K → SU2) : ℝ :=
  β * ((∑ s : SlabSite L K, ∑ j : Fin 3,
      let μ := (spatialPair3 j).1
      let ν := (spatialPair3 j).2
      SU2.normTrace (W (s, μ) * W (stepSlabSpatial s μ, ν) *
        (W (stepSlabSpatial s ν, μ))⁻¹ * (W (s, ν))⁻¹)) +
    (∑ x0 : Fin L, ∑ x1 : Fin L, ∑ x2 : Fin L, ∑ k : Fin (2 * K), ∑ μ : Fin 3,
      SU2.normTrace (W ((x0, x1, x2, ⟨k.val, by omega⟩), μ) *
        (W ((x0, x1, x2, ⟨k.val + 1, by omega⟩), μ))⁻¹)))

private lemma continuous_slab_plaq4 {L K : ℕ} [NeZero L]
    (l1 l2 l3 l4 : SlabSpatialLink L K) :
    Continuous (fun W : SlabSpatialLink L K → SU2 =>
      SU2.normTrace (W l1 * W l2 * (W l3)⁻¹ * (W l4)⁻¹)) :=
  SU2.continuous_normTrace.comp
    ((((continuous_apply l1).mul (continuous_apply l2)).mul (continuous_apply l3).inv).mul
      (continuous_apply l4).inv)

private lemma continuous_slab_plaq2 {L K : ℕ} [NeZero L]
    (l1 l2 : SlabSpatialLink L K) :
    Continuous (fun W : SlabSpatialLink L K → SU2 =>
      SU2.normTrace (W l1 * (W l2)⁻¹)) :=
  SU2.continuous_normTrace.comp ((continuous_apply l1).mul (continuous_apply l2).inv)

private lemma continuous_wilsonTempSlabAction (L K : ℕ) [NeZero L] (β : ℝ) :
    Continuous (wilsonTempSlabAction L K β) := by
  unfold wilsonTempSlabAction
  have hsp : Continuous (fun W : SlabSpatialLink L K → SU2 =>
      ∑ s : SlabSite L K, ∑ j : Fin 3,
        SU2.normTrace (W (s, (spatialPair3 j).1) * W (stepSlabSpatial s (spatialPair3 j).1, (spatialPair3 j).2) *
          (W (stepSlabSpatial s (spatialPair3 j).2, (spatialPair3 j).1))⁻¹ * (W (s, (spatialPair3 j).2))⁻¹)) :=
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun j _ =>
      continuous_slab_plaq4 _ _ _ _
  have htp : Continuous (fun W : SlabSpatialLink L K → SU2 =>
      ∑ x0 : Fin L, ∑ x1 : Fin L, ∑ x2 : Fin L, ∑ k : Fin (2 * K), ∑ μ : Fin 3,
        SU2.normTrace (W ((x0, x1, x2, ⟨k.val, by omega⟩), μ) *
          (W ((x0, x1, x2, ⟨k.val + 1, by omega⟩), μ))⁻¹)) :=
    continuous_finsetSum _ fun x0 _ => continuous_finsetSum _ fun x1 _ =>
      continuous_finsetSum _ fun x2 _ => continuous_finsetSum _ fun k _ =>
        continuous_finsetSum _ fun μ _ => continuous_slab_plaq2 _ _
  exact continuous_const.mul (hsp.add htp)

private lemma bounded_wilsonTempSlabAction (L K : ℕ) [NeZero L] (β : ℝ) :
    ∃ B : ℝ, ∀ W : SlabSpatialLink L K → SU2, |wilsonTempSlabAction L K β W| ≤ B := by
  obtain ⟨W0, _, hW0⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty (α := SlabSpatialLink L K → SU2))
    (continuous_wilsonTempSlabAction L K β).abs.continuousOn
  exact ⟨|wilsonTempSlabAction L K β W0|, fun W => hW0 (Set.mem_univ W)⟩

/-- Origin 6-plaquette average observable directly on `SlabSpatialLink L K` (`1 ≤ K`). -/
def slabOriginPlaqAvg (L K : ℕ) [NeZero L] (hK : 1 ≤ K)
    (W : SlabSpatialLink L K → SU2) : ℝ :=
  let o : SlabSite L K := ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨K, by omega⟩)
  let o1 : SlabSite L K := ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨K + 1, by omega⟩)
  (1 / 6 : ℝ) * ((∑ j : Fin 3,
      let μ := (spatialPair3 j).1
      let ν := (spatialPair3 j).2
      SU2.normTrace (W (o, μ) * W (stepSlabSpatial o μ, ν) *
        (W (stepSlabSpatial o ν, μ))⁻¹ * (W (o, ν))⁻¹)) +
    (∑ μ : Fin 3, SU2.normTrace (W (o, μ) * (W (o1, μ))⁻¹)))

private lemma continuous_slabOriginPlaqAvg (L K : ℕ) [NeZero L] (hK : 1 ≤ K) :
    Continuous (slabOriginPlaqAvg L K hK) := by
  unfold slabOriginPlaqAvg
  exact continuous_const.mul ((continuous_finsetSum _ fun _ _ => continuous_slab_plaq4 _ _ _ _).add
    (continuous_finsetSum _ fun _ _ => continuous_slab_plaq2 _ _))

private lemma abs_slabOriginPlaqAvg_le_one (L K : ℕ) [NeZero L] (hK : 1 ≤ K)
    (W : SlabSpatialLink L K → SU2) : |slabOriginPlaqAvg L K hK W| ≤ 1 := by
  unfold slabOriginPlaqAvg
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  let o : SlabSite L K := ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨K, by omega⟩)
  let o1 : SlabSite L K := ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨K + 1, by omega⟩)
  have h1 : |∑ j : Fin 3, SU2.normTrace
      (W (o, (spatialPair3 j).1) * W (stepSlabSpatial o (spatialPair3 j).1, (spatialPair3 j).2) *
        (W (stepSlabSpatial o (spatialPair3 j).2, (spatialPair3 j).1))⁻¹ *
        (W (o, (spatialPair3 j).2))⁻¹)| ≤ 3 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => SU2.abs_normTrace_le_one _).trans (by simp))
  have h2 : |∑ μ : Fin 3, SU2.normTrace (W (o, μ) * (W (o1, μ))⁻¹)| ≤ 3 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun μ _ => SU2.abs_normTrace_le_one _).trans (by simp))
  have h3 := abs_add_le
    (∑ j : Fin 3, SU2.normTrace
      (W (o, (spatialPair3 j).1) * W (stepSlabSpatial o (spatialPair3 j).1, (spatialPair3 j).2) *
        (W (stepSlabSpatial o (spatialPair3 j).2, (spatialPair3 j).1))⁻¹ *
        (W (o, (spatialPair3 j).2))⁻¹))
    (∑ μ : Fin 3, SU2.normTrace (W (o, μ) * (W (o1, μ))⁻¹))
  linarith

/-- Common `T`-independent open-time spatially-periodic temporal-gauge slab expectation. -/
def wilsonTempSlabExpect (L K : ℕ) [NeZero L] (hK : 1 ≤ K) (β : ℝ) : ℝ :=
  gibbsExpect (wilsonTempSlabAction L K β) (slabOriginPlaqAvg L K hK)

/-- **MAIN LITERAL 4-LINK PLAQUETTE BLOCK SLAB COMPARISON (`0 < x ≤ 31 / 100`)**:
for EVERY `3 ≤ L`, `2 ≤ K`, `2 * K + 4 ≤ T`, and `0 < x ≤ 31 / 100`:
`|meanRect L L L T x - wilsonTempSlabExpect L K (by omega) x| ≤ 8 * (995 / 1000) ^ (K - 1)`. -/
theorem wilsonPeriodic_tempSlab_comparison_31_100 (L T K : ℕ) [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hK : 2 ≤ K) (hTK : 2 * K + 4 ≤ T)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 31 / 100) :
    |meanRect L L L T x - wilsonTempSlabExpect L K (by omega) x| ≤
      8 * (995 / 1000 : ℝ) ^ (K - 1) := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have hK1 : 1 ≤ K := by omega
  let tSeam : Fin T := ⟨T / 2, Nat.div_lt_self (by omega) (by decide)⟩
  have hse1 : K + 2 ≤ timeDistT tSeam := (timeDistT_seam_ge hTK).1
  let proj : SiteZ4 → Site4 L T := projPeriodic L T
  let originSite : Site4 L T := ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T))
  have hproj0 : projPeriodic L T (0, 0, 0, 0) = originSite := by
    simp [projPeriodic, intModFin, originSite]
  have hpull_form : ∀ W : Config4 L T,
      originPlaqAvg (pullbackConfig proj W) =
        (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 W originSite p.1 p.2) := by
    intro W
    unfold originPlaqAvg pullbackConfig plaquetteHol4
    dsimp only [proj]
    refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    simp only [stepSite4_projPeriodic, hproj0]
  -- Step 1: Exact temporal-gauge Haar reduction on literal `meanRect L L L T x`.
  have hF_ginv : ∀ (g : Site4 L T → SU2) (U : Config4 L T),
      originPlaqAvg (pullbackConfig proj (gaugeTransform4 g U)) = originPlaqAvg (pullbackConfig proj U) := by
    intro g U
    rw [hpull_form, hpull_form]
    refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
  rw [meanRect_eq_wilsonExpect4_originPlaqAvg]
  let Ftemp : (TempLink4 L T tSeam → SU2) → ℝ := fun U =>
    originPlaqAvg (pullbackConfig proj (embedTempConfig tSeam U))
  have htemp_eq : wilsonExpect4 L T x (fun U => originPlaqAvg (pullbackConfig proj U)) =
      gibbsExpect (wilsonTempAction4 (L := L) (T := T) tSeam x) Ftemp :=
    wilsonExpect4_eq_temporalGaugeExpect L T tSeam x
      (measurable_originPlaqAvg.comp (measurable_pullbackConfig proj))
      ⟨1, fun U => abs_originPlaqAvg_le_one _⟩ hF_ginv
  rw [htemp_eq]
  -- Step 2: Embed `SlabSpatialLink L K ↪ TempLink4 L T tSeam` and define truncated action `S₂`.
  let ιSlabSite : SlabSite L K ↪ Site4 L T :=
    ⟨fun s => (s.1, s.2.1, s.2.2.1, slabTime K s.2.2.2), fun s₁ s₂ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (slabTime_injective hTK h.2.2.2)))⟩
  let dir3To4 : Fin 3 ↪ Fin 4 :=
    ⟨fun μ => ⟨μ.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hdir3_ne : ∀ μ : Fin 3, dir3To4 μ ≠ 3 := fun μ h => by
    have hv : μ.val = 3 := congrArg Fin.val h
    have := μ.isLt
    omega
  let ιSlab : SlabSpatialLink L K ↪ TempLink4 L T tSeam :=
    ⟨fun c => ⟨(ιSlabSite c.1, dir3To4 c.2), Or.inl (hdir3_ne c.2)⟩, fun c₁ c₂ h => by
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      exact Prod.ext (ιSlabSite.injective hv.1) (dir3To4.injective hv.2)⟩
  have hstep_slab : ∀ (s : SlabSite L K) (μ : Fin 3),
      stepSite4 (ιSlabSite s) (dir3To4 μ) = ιSlabSite (stepSlabSpatial s μ) := fun s μ => by
    fin_cases μ <;> rfl
  have hι_eval : ∀ (U : TempLink4 L T tSeam → SU2) (s : SlabSite L K) (μ : Fin 3),
      embedTempConfig tSeam U (ιSlabSite s, dir3To4 μ) = U (ιSlab (s, μ)) := fun U s μ => by
    unfold embedTempConfig
    split_ifs with h
    · rfl
    · exact absurd (Or.inl (hdir3_ne μ)) h
  have hsum_plaq6 : ∀ f : Fin 4 × Fin 4 → ℝ,
      ∑ p ∈ plaqPairs4, f p = f (0, 1) + f (0, 2) + f (1, 2) + f (0, 3) + f (1, 3) + f (2, 3) := by
    intro f
    have hplaq6 : plaqPairs4 = {(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)} := by decide
    rw [hplaq6, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hdir0 : dir3To4 0 = 0 := rfl
  have hdir1 : dir3To4 1 = 1 := rfl
  have hdir2 : dir3To4 2 = 2 := rfl
  let isSlabPlaq : Site4 L T → Fin 4 × Fin 4 → Prop := fun y p =>
    ∃ k : Fin (2 * K + 1), slabTime K k = y.2.2.2 ∧ (p.2 ≠ 3 ∨ k.val < 2 * K)
  let wSlab : Site4 L T → Fin 4 × Fin 4 → ℝ := fun y p =>
    if isSlabPlaq y p then x else 0
  let S₂ : (TempLink4 L T tSeam → SU2) → ℝ := fun U =>
    wilsonWeightedAction4 wSlab (embedTempConfig tSeam U)
  have hS2_meas : Measurable S₂ :=
    (continuous_wilsonWeightedAction4 wSlab).measurable.comp (continuous_embedTempConfig tSeam).measurable
  have hS2_bd : ∃ B : ℝ, ∀ U, |S₂ U| ≤ B := by
    obtain ⟨B, hB⟩ := bounded_wilsonWeightedAction4 wSlab
    exact ⟨B, fun U => hB _⟩
  -- Identify `S₂ U = wilsonTempSlabAction L K x (fun c => U (ιSlab c))`:
  have hS2_eq : ∀ U : TempLink4 L T tSeam → SU2,
      S₂ U = wilsonTempSlabAction L K x (fun c => U (ιSlab c)) := by
    intro U
    dsimp only [S₂]
    unfold wilsonWeightedAction4 wilsonTempSlabAction
    let imS : Finset (Site4 L T) := Finset.univ.image ιSlabSite
    rw [← Finset.sum_subset (Finset.subset_univ imS)]
    · rw [Finset.sum_image (fun a _ b _ h => ιSlabSite.injective h)]
      have hsplit_p : ∀ s : SlabSite L K,
          ∑ p ∈ plaqPairs4,
            wSlab (ιSlabSite s) p * SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) (ιSlabSite s) p.1 p.2) =
          x * ((∑ j : Fin 3,
              SU2.normTrace (U (ιSlab (s, (spatialPair3 j).1)) *
                U (ιSlab (stepSlabSpatial s (spatialPair3 j).1, (spatialPair3 j).2)) *
                (U (ιSlab (stepSlabSpatial s (spatialPair3 j).2, (spatialPair3 j).1)))⁻¹ *
                (U (ιSlab (s, (spatialPair3 j).2)))⁻¹)) +
            if hlt : s.2.2.2.val < 2 * K then
              ∑ μ : Fin 3,
                SU2.normTrace (U (ιSlab (s, μ)) *
                  (U (ιSlab ((s.1, s.2.1, s.2.2.1, ⟨s.2.2.2.val + 1, by omega⟩), μ)))⁻¹)
            else 0) := by
        intro s
        have hk_eq : ∀ k : Fin (2 * K + 1), slabTime (T := T) K k = (ιSlabSite s).2.2.2 ↔ k = s.2.2.2 :=
          fun k => ⟨fun h => slabTime_injective hTK h, fun h => by rw [h]; rfl⟩
        have hts : (ιSlabSite s).2.2.2 ≠ tSeam := fun h => by
          have hd := timeDistT_slabTime_le hTK s.2.2.2
          have : timeDistT (slabTime K s.2.2.2) = timeDistT tSeam := congrArg timeDistT h
          omega
        have htemp_one : ∀ (s' : SlabSite L K), (ιSlabSite s').2.2.2 ≠ tSeam →
            embedTempConfig tSeam U (ιSlabSite s', 3) = 1 := fun s' hne => by
          simp [embedTempConfig, hne]
        have hsp_eval : ∀ j : Fin 3,
            plaquetteHol4 (embedTempConfig tSeam U) (ιSlabSite s) (spatialPair j).1 (spatialPair j).2 =
            U (ιSlab (s, (spatialPair3 j).1)) *
              U (ιSlab (stepSlabSpatial s (spatialPair3 j).1, (spatialPair3 j).2)) *
              (U (ιSlab (stepSlabSpatial s (spatialPair3 j).2, (spatialPair3 j).1)))⁻¹ *
              (U (ιSlab (s, (spatialPair3 j).2)))⁻¹ := fun j => by
          have h1 : (spatialPair j).1 = dir3To4 (spatialPair3 j).1 := by fin_cases j <;> rfl
          have h2 : (spatialPair j).2 = dir3To4 (spatialPair3 j).2 := by fin_cases j <;> rfl
          unfold plaquetteHol4
          rw [h1, h2, hstep_slab, hstep_slab, hι_eval, hι_eval, hι_eval, hι_eval]
        have htp_eval : ∀ (hlt : s.2.2.2.val < 2 * K) (μ : Fin 3),
            plaquetteHol4 (embedTempConfig tSeam U) (ιSlabSite s) (dir3To4 μ) 3 =
              U (ιSlab (s, μ)) *
                (U (ιSlab ((s.1, s.2.1, s.2.2.1, ⟨s.2.2.2.val + 1, by omega⟩), μ)))⁻¹ := fun hlt μ => by
          unfold plaquetteHol4
          have hs3 : stepSite4 (ιSlabSite s) 3 =
              ιSlabSite (s.1, s.2.1, s.2.2.1, ⟨s.2.2.2.val + 1, by omega⟩) := by
            dsimp only [ιSlabSite, stepSite4]
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (slabTime_finSuccMod hTK s.2.2.2 hlt)))
          have hst_t : (ιSlabSite (stepSlabSpatial s μ)).2.2.2 ≠ tSeam := by
            have hteq : (ιSlabSite (stepSlabSpatial s μ)).2.2.2 = (ιSlabSite s).2.2.2 := by
              fin_cases μ <;> rfl
            rw [hteq]; exact hts
          rw [hstep_slab, hs3, htemp_one (stepSlabSpatial s μ) hst_t, htemp_one s hts,
            hι_eval, hι_eval, mul_one, inv_one, mul_one]
        rw [hsum_plaq6]
        have hw_sp : ∀ p : Fin 4 × Fin 4, p.2 ≠ 3 → wSlab (ιSlabSite s) p = x := fun p hp => by
          have his : isSlabPlaq (ιSlabSite s) p := ⟨s.2.2.2, rfl, Or.inl hp⟩
          simp only [wSlab, his, ↓reduceIte]
        have hw_tp : ∀ μ : Fin 4, wSlab (ιSlabSite s) (μ, 3) =
            if s.2.2.2.val < 2 * K then x else 0 := fun μ => by
          by_cases hlt : s.2.2.2.val < 2 * K
          · have his : isSlabPlaq (ιSlabSite s) (μ, 3) := ⟨s.2.2.2, rfl, Or.inr hlt⟩
            simp only [wSlab, his, hlt, ↓reduceIte]
          · have hnot : ¬isSlabPlaq (ιSlabSite s) (μ, 3) := by
              rintro ⟨k, hk, h3 | hlt'⟩
              · exact h3 rfl
              · rw [(hk_eq k).mp hk] at hlt'; exact hlt hlt'
            simp only [wSlab, hnot, hlt, ↓reduceIte]
        rw [hw_sp (0, 1) (by decide), hw_sp (0, 2) (by decide), hw_tp 0]
        dsimp only
        have hsp0 := hsp_eval 0; have hsp1 := hsp_eval 1; have hsp2 := hsp_eval 2
        dsimp only [spatialPair] at hsp0 hsp1 hsp2
        rw [hsp0, hsp1, hsp2, Fin.sum_univ_three]
        by_cases hlt : s.2.2.2.val < 2 * K
        · simp only [hlt, ↓reduceIte, ↓reduceDIte]
          have htp0 := htp_eval hlt 0; have htp1 := htp_eval hlt 1; have htp2 := htp_eval hlt 2
          rw [hdir0] at htp0; rw [hdir1] at htp1; rw [hdir2] at htp2
          rw [htp0, htp1, htp2, Fin.sum_univ_three]
          ring
        · simp only [hlt, ↓reduceIte, ↓reduceDIte, zero_mul, add_zero]
          ring
      simp_rw [hsplit_p, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; congr 1
      -- Match the temporal sum over `SlabSite L K` (`s.2.2.2.val < 2*K`) with `∑ x0, ∑ x1, ∑ x2, ∑ k : Fin (2*K), ...`:
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
        Finset.sum_congr rfl fun x2 _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬((Fin.last (2 * K) : Fin (2 * K + 1)).val < 2 * K) := by simp
      simp only [hlast, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · exact absurd k.isLt hk
    · intro y _ hy
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnot : ¬isSlabPlaq y p := by
        rintro ⟨k, hk, _⟩
        apply hy
        refine Finset.mem_image.mpr ⟨(y.1, y.2.1, y.2.2.1, k), Finset.mem_univ _, ?_⟩
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hk))
      simp [wSlab, hnot]
  -- Identify `Ftemp U = slabOriginPlaqAvg L K hK1 (fun c => U (ιSlab c))`:
  have hF_eq : ∀ U : TempLink4 L T tSeam → SU2,
      Ftemp U = slabOriginPlaqAvg L K hK1 (fun c => U (ιSlab c)) := by
    intro U
    dsimp only [Ftemp]
    rw [hpull_form]
    unfold slabOriginPlaqAvg
    congr 1
    let o : SlabSite L K := ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨K, by omega⟩)
    let o1 : SlabSite L K := ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨K + 1, by omega⟩)
    have ho : ιSlabSite o = originSite := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl slabTime_center))
    have ho1 : ιSlabSite o1 = stepSite4 originSite 3 := by
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (slabTime_center_succ hK1 hTK)))
    have hts0 : originSite.2.2.2 ≠ tSeam := fun h => by
      have : timeDistT (0 : Fin T) = timeDistT tSeam := congrArg timeDistT h
      rw [timeDistT_zero] at this; omega
    have hsp_eval : ∀ j : Fin 3,
        plaquetteHol4 (embedTempConfig tSeam U) originSite (spatialPair j).1 (spatialPair j).2 =
        U (ιSlab (o, (spatialPair3 j).1)) *
          U (ιSlab (stepSlabSpatial o (spatialPair3 j).1, (spatialPair3 j).2)) *
          (U (ιSlab (stepSlabSpatial o (spatialPair3 j).2, (spatialPair3 j).1)))⁻¹ *
          (U (ιSlab (o, (spatialPair3 j).2)))⁻¹ := fun j => by
      have h1 : (spatialPair j).1 = dir3To4 (spatialPair3 j).1 := by fin_cases j <;> rfl
      have h2 : (spatialPair j).2 = dir3To4 (spatialPair3 j).2 := by fin_cases j <;> rfl
      unfold plaquetteHol4
      rw [← ho, h1, h2, hstep_slab, hstep_slab, hι_eval, hι_eval, hι_eval, hι_eval]
    have htp_eval : ∀ μ : Fin 3,
        plaquetteHol4 (embedTempConfig tSeam U) originSite (dir3To4 μ) 3 =
          U (ιSlab (o, μ)) * (U (ιSlab (o1, μ)))⁻¹ := fun μ => by
      unfold plaquetteHol4
      rw [← ho1, ← ho, hstep_slab]
      have hts_step : (ιSlabSite (stepSlabSpatial o μ)).2.2.2 ≠ tSeam := by
        have hteq : (ιSlabSite (stepSlabSpatial o μ)).2.2.2 = (ιSlabSite o).2.2.2 := by
          fin_cases μ <;> rfl
        rw [hteq, ho]; exact hts0
      have hts_o : (ιSlabSite o).2.2.2 ≠ tSeam := by rwa [ho]
      have h1 : embedTempConfig tSeam U (ιSlabSite (stepSlabSpatial o μ), 3) = 1 := by
        simp [embedTempConfig, hts_step]
      have h2 : embedTempConfig tSeam U (ιSlabSite o, 3) = 1 := by
        simp [embedTempConfig, hts_o]
      rw [h1, h2, hι_eval, hι_eval, mul_one, inv_one, mul_one]
    rw [hsum_plaq6]
    have hsp0 := hsp_eval 0; have hsp1 := hsp_eval 1; have hsp2 := hsp_eval 2
    have htp0 := htp_eval 0; have htp1 := htp_eval 1; have htp2 := htp_eval 2
    dsimp only [spatialPair] at hsp0 hsp1 hsp2
    rw [hdir0] at htp0; rw [hdir1] at htp1; rw [hdir2] at htp2
    rw [hsp0, hsp1, hsp2, htp0, htp1, htp2, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have hslab_eq : gibbsExpect S₂ Ftemp = wilsonTempSlabExpect L K hK1 x := by
    have hSfun : S₂ = fun U => wilsonTempSlabAction L K x (fun c => U (ιSlab c)) := funext hS2_eq
    have hFfun : Ftemp = fun U => slabOriginPlaqAvg L K hK1 (fun c => U (ιSlab c)) := funext hF_eq
    rw [hSfun, hFfun]
    exact gibbsExpect_comp_emb ιSlab (continuous_wilsonTempSlabAction L K x).measurable
      (bounded_wilsonTempSlabAction L K x)
      (continuous_slabOriginPlaqAvg L K hK1).measurable
      ⟨1, fun W => abs_slabOriginPlaqAvg_le_one L K hK1 W⟩
  rw [← hslab_eq]
  -- Step 3: Apply `block_dobrushin_chordal_boundary_comparison` on `TempLink4 L T tSeam`!
  let Bset : Finset (TempLink4 L T tSeam) :=
    Finset.univ.filter fun e => K ≤ timeDistT e.1.1.2.2.2
  let ιInt : Finset (SpatialPlaq4 L T) :=
    Finset.univ.filter fun q => timeDistT q.1.2.2.2 < K
  let d : TempLink4 L T tSeam → ℝ := fun e => (timeDistT e.1.1.2.2.2 : ℝ)
  have hdisj : ∀ q ∈ ιInt, Disjoint (spatialPlaqSupp tSeam q) Bset := by
    intro q hq
    rw [Finset.disjoint_left]
    intro e he heB
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    have hqK : timeDistT q.1.2.2.2 < K := (Finset.mem_filter.mp hq).2
    have heK : K ≤ timeDistT (plaqSlotLink tSeam q a).1.1.2.2.2 := (Finset.mem_filter.mp heB).2
    rw [plaqSlotLink_time] at heK
    omega
  have hcov : ∀ e : TempLink4 L T tSeam, e ∉ Bset →
      (ιInt.filter fun q => e ∈ spatialPlaqSupp tSeam q).card = 4 := fun e he => by
    have heK : timeDistT e.1.1.2.2.2 < K := by
      by_contra h; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by omega⟩)
    exact card_spatial_plaqs_containing_link hL2 hTK e heK
  -- Verify `hdiff`: every plaquette touching `spatialPlaqSupp tSeam q` (for `q ∈ ιInt`) has `wSlab = x`!
  have hdiff : ∀ q ∈ ιInt, ∀ (U : TempLink4 L T tSeam → SU2) (u v : spatialPlaqSupp tSeam q → SU2),
      wilsonTempAction4 tSeam x (blockUpdate U (spatialPlaqSupp tSeam q) u) -
        wilsonTempAction4 tSeam x (blockUpdate U (spatialPlaqSupp tSeam q) v) =
      S₂ (blockUpdate U (spatialPlaqSupp tSeam q) u) -
        S₂ (blockUpdate U (spatialPlaqSupp tSeam q) v) := by
    intro q hq U u v
    have hqK : timeDistT q.1.2.2.2 < K := (Finset.mem_filter.mp hq).2
    dsimp only [S₂]
    unfold wilsonTempAction4 wilsonAction4 wilsonWeightedAction4
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hw : isSlabPlaq y p
    · simp [wSlab, hw]
    · simp only [wSlab, hw, ↓reduceIte, zero_mul, sub_zero]
      -- Since `¬isSlabPlaq y p`, NO link of `spatialPlaqSupp tSeam q` can lie in `plaqLinks4 y p.1 p.2`!
      have hdisj_p : ∀ l ∈ plaqLinks4 y p.1 p.2,
          embedTempConfig tSeam (blockUpdate U (spatialPlaqSupp tSeam q) u) l =
            embedTempConfig tSeam (blockUpdate U (spatialPlaqSupp tSeam q) v) l := by
        intro l hl
        unfold embedTempConfig
        split_ifs with h
        · have hnot : (⟨l, h⟩ : TempLink4 L T tSeam) ∉ spatialPlaqSupp tSeam q := by
            intro hm
            apply hw
            rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
            have hl_t : l.1.2.2.2 = q.1.2.2.2 := by
              have h1 := congrArg (fun z : TempLink4 L T tSeam => z.1.1.2.2.2) ha
              rw [plaqSlotLink_time] at h1; exact h1.symm
            -- Any link `l ∈ plaqLinks4 y p.1 p.2` has `y.2.2.2 = l.1.2.2.2` OR (`p.2 = 3` and `finSuccMod y.2.2.2 = l.1.2.2.2`)!
            have hy_t : y.2.2.2 = q.1.2.2.2 ∨ (p.2 = 3 ∧ finSuccMod y.2.2.2 = q.1.2.2.2) := by
              rcases p with ⟨p1, p2⟩
              have hp_lt : p1 < p2 := (Finset.mem_filter.mp hp).2
              have hp1_ne3 : p1 ≠ 3 := by intro h3; rw [h3] at hp_lt; exact absurd hp_lt (not_lt_of_ge (Fin.le_last p2))
              have hst1 : (stepSite4 y p1).2.2.2 = y.2.2.2 := by
                fin_cases p1
                · rfl
                · rfl
                · rfl
                · exact absurd rfl hp1_ne3
              simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl | rfl
              · exact Or.inl hl_t
              · rw [hst1] at hl_t; exact Or.inl hl_t
              · by_cases hp2 : p2 = 3
                · rw [hp2] at hl_t; exact Or.inr ⟨hp2, hl_t⟩
                · have hst2 : (stepSite4 y p2).2.2.2 = y.2.2.2 := by
                    fin_cases p2
                    · rfl
                    · rfl
                    · rfl
                    · exact absurd rfl hp2
                  rw [hst2] at hl_t; exact Or.inl hl_t
              · exact Or.inl hl_t
            have hslab_last : slabTime (T := T) K ⟨2 * K, by omega⟩ = ⟨K, by omega⟩ := by
              apply Fin.ext
              unfold slabTime intModFin
              dsimp only
              have h1 : ((2 * K : ℕ) : ℤ) - (K : ℤ) = (K : ℤ) := by omega
              rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
              omega
            rcases hy_t with hy0 | ⟨hp2, hy1⟩
            · obtain ⟨k, hk⟩ := exists_slabTime_of_timeDistT_le hTK (by rw [hy0]; omega : timeDistT y.2.2.2 ≤ K)
              refine ⟨k, hk, ?_⟩
              by_cases hp2' : p.2 = 3
              · right
                -- `timeDistT (slabTime K k) = timeDistT q.1.2.2.2 < K` implies `k.val < 2 * K`!
                by_contra hge
                have hk_last : k = ⟨2 * K, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
                rw [hk_last, hslab_last] at hk
                have htd : timeDistT (⟨K, by omega⟩ : Fin T) = K := by
                  unfold timeDistT; dsimp only; omega
                rw [hk, hy0] at htd; omega
              · exact Or.inl hp2'
            · have hy_td : timeDistT y.2.2.2 ≤ K := by
                have hp := timeDistT_finPredMod_le (finSuccMod y.2.2.2)
                rw [finPredMod_finSuccMod, hy1] at hp; omega
              obtain ⟨k, hk⟩ := exists_slabTime_of_timeDistT_le hTK hy_td
              refine ⟨k, hk, Or.inr ?_⟩
              by_contra hge
              have hk_last : k = ⟨2 * K, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
              rw [hk_last, hslab_last] at hk
              have hsucc_td : timeDistT (finSuccMod (⟨K, by omega⟩ : Fin T)) = K + 1 := by
                unfold timeDistT finSuccMod; dsimp only
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hk, hy1] at hsucc_td; omega
          simp [blockUpdate, hnot]
        · rfl
      rw [plaquetteHol4_congr_plaqLinks4 hdisj_p, sub_self]
  obtain ⟨hF_lip, _, hF_sum4⟩ := originPlaqAvg_pullback_chordalLip hL2 hT2 tSeam
  have hF_meas : Measurable Ftemp :=
    (measurable_originPlaqAvg.comp (measurable_pullbackConfig proj)).comp
      (continuous_embedTempConfig tSeam).measurable
  have hcomp := block_dobrushin_chordal_boundary_comparison
    (S₁ := wilsonTempAction4 tSeam x) (S₂ := S₂)
    (measurable_wilsonTempAction4 tSeam x) (bounded_wilsonTempAction4 tSeam x)
    hS2_meas hS2_bd
    (spatialPlaqSupp tSeam) Bset ιInt (m := 4) (by decide)
    hdisj hcov hdiff
    (CB := plaqBlockCB tSeam x) (α := 995 / 1000) (by norm_num) (by norm_num)
    (fun q _ e e' => plaqBlockCB_nonneg tSeam hx0.le hx1 q e e')
    (fun q _ G v hG_meas hG_bd hG_lip =>
      blockCond_wilsonTempAction4_chordalLip hL hT2 tSeam hx0.le hx1 q hG_meas hG_bd hG_lip)
    (blockAggMatrix_row_sum_le_995 hL hTK hx0 hx1)
    (d := d) (fun e _ e' hne => timeDistT_le_add_one_of_blockAggMatrix_ne_zero tSeam x e e' hne)
    (D := (K : ℝ)) (fun e he => by dsimp only [d]; exact_mod_cast (Finset.mem_filter.mp he).2)
    hF_meas ⟨1, fun U => abs_originPlaqAvg_le_one _⟩ hF_lip
  -- Every link in the support of `originPlaqTempLipVec tSeam` has `d e ≤ 1`!
  let α : ℝ := 995 / 1000
  have hα_pos : 0 < α := by norm_num
  have hα_lt : α < 1 := by norm_num
  have hlam_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hpref : ∑ e : TempLink4 L T tSeam, Real.exp ((-Real.log α) * d e) * originPlaqTempLipVec tSeam e ≤
      Real.exp (-Real.log α) * 4 := by
    have hpt : ∀ e : TempLink4 L T tSeam,
        Real.exp ((-Real.log α) * d e) * originPlaqTempLipVec tSeam e ≤
          Real.exp (-Real.log α) * originPlaqTempLipVec tSeam e := fun e => by
      by_cases hv0 : originPlaqTempLipVec tSeam e = 0
      · simp [hv0]
      · have hd1 : d e ≤ 1 := by
          unfold originPlaqTempLipVec at hv0
          have hne_sum : (∑ p ∈ plaqPairs4,
              if e.1 ∈ plaqLinks4 originSite p.1 p.2 then (1 : ℝ) else 0) ≠ 0 :=
            fun h => hv0 (by rw [h, mul_zero])
          obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
          split_ifs at hp_ne with hm
          · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hm
            have htd : timeDistT e.1.1.2.2.2 ≤ 1 := by
              have hstep0 : ∀ γ : Fin 4, timeDistT (stepSite4 originSite γ).2.2.2 ≤ 1 := fun γ => by
                fin_cases γ
                · simp [stepSite4, originSite, timeDistT_zero]
                · simp [stepSite4, originSite, timeDistT_zero]
                · simp [stepSite4, originSite, timeDistT_zero]
                · simpa [stepSite4, originSite, timeDistT_zero] using timeDistT_finSuccMod_le (0 : Fin T)
              rcases hm with h | h | h | h
              · rw [h]; simp [originSite, timeDistT_zero]
              · rw [h]; exact hstep0 p.1
              · rw [h]; exact hstep0 p.2
              · rw [h]; simp [originSite, timeDistT_zero]
            dsimp only [d]
            exact_mod_cast htd
          · exact absurd rfl hp_ne
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hF_lip.1 e)
        nlinarith
    calc
      ∑ e : TempLink4 L T tSeam, Real.exp ((-Real.log α) * d e) * originPlaqTempLipVec tSeam e
          ≤ ∑ e : TempLink4 L T tSeam, Real.exp (-Real.log α) * originPlaqTempLipVec tSeam e :=
            Finset.sum_le_sum fun e _ => hpt e
      _ = Real.exp (-Real.log α) * ∑ e : TempLink4 L T tSeam, originPlaqTempLipVec tSeam e :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-Real.log α) * 4 :=
            mul_le_mul_of_nonneg_left hF_sum4 (Real.exp_pos _).le
  have hexp_eq : Real.exp (-Real.log α) * Real.exp (-(-Real.log α) * (K : ℝ)) = α ^ (K - 1) := by
    rw [← Real.exp_add]
    have harg : -Real.log α + -(-Real.log α) * (K : ℝ) = ((K - 1 : ℕ) : ℝ) * Real.log α := by
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK1, Nat.cast_one]
      rw [hcast]; ring
    rw [harg, Real.exp_natCast_mul, Real.exp_log hα_pos]
  calc
    |gibbsExpect (wilsonTempAction4 tSeam x) Ftemp - gibbsExpect S₂ Ftemp|
        ≤ 2 * (∑ e : TempLink4 L T tSeam, Real.exp ((-Real.log α) * d e) * originPlaqTempLipVec tSeam e) *
            Real.exp (-(-Real.log α) * (K : ℝ)) := hcomp
    _ ≤ 2 * (Real.exp (-Real.log α) * 4) * Real.exp (-(-Real.log α) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpref (by norm_num)) (Real.exp_pos _).le
    _ = 8 * (Real.exp (-Real.log α) * Real.exp (-(-Real.log α) * (K : ℝ))) := by ring
    _ = 8 * α ^ (K - 1) := by rw [hexp_eq]

/-- **Two-Box Plaquette-Mean Difference Bound (`0 ≤ x ≤ 31 / 100`)**:
for any common spatial size `3 ≤ L` and any two temporal extents `T₁, T₂ ≥ 2 * K + 4` (`2 ≤ K`),
`|meanRect L L L T₁ x - meanRect L L L T₂ x| ≤ 16 * (995 / 1000) ^ (K - 1)`. -/
theorem meanRect_diff_31_100
    {L T₁ T₂ K : ℕ} [NeZero L] [NeZero T₁] [NeZero T₂]
    (hL : 3 ≤ L) (hK : 2 ≤ K) (hT₁ : 2 * K + 4 ≤ T₁) (hT₂ : 2 * K + 4 ≤ T₂)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 31 / 100) :
    |meanRect L L L T₁ x - meanRect L L L T₂ x| ≤
      16 * (995 / 1000 : ℝ) ^ (K - 1) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hlim_lhs : Tendsto (fun u => |meanRect L L L T₁ u - meanRect L L L T₂ u|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |meanRect L L L T₁ 0 - meanRect L L L T₂ 0|) :=
      (((meanRect_cont L L L T₁).sub (meanRect_cont L L L T₂)).abs.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto hlim_lhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 31 / 100)] with u hu
    have h1 := wilsonPeriodic_tempSlab_comparison_31_100 L T₁ K hL hK hT₁ hu.1 hu.2.le
    have h2 := wilsonPeriodic_tempSlab_comparison_31_100 L T₂ K hL hK hT₂ hu.1 hu.2.le
    have htri := abs_sub_le (meanRect L L L T₁ u) (wilsonTempSlabExpect L K (by omega) u)
      (meanRect L L L T₂ u)
    rw [abs_sub_comm (wilsonTempSlabExpect L K (by omega) u)] at htri
    linarith
  · have h1 := wilsonPeriodic_tempSlab_comparison_31_100 L T₁ K hL hK hT₁ hx_pos hx1
    have h2 := wilsonPeriodic_tempSlab_comparison_31_100 L T₂ K hL hK hT₂ hx_pos hx1
    have htri := abs_sub_le (meanRect L L L T₁ x) (wilsonTempSlabExpect L K (by omega) x)
      (meanRect L L L T₂ x)
    rw [abs_sub_comm (wilsonTempSlabExpect L K (by omega) x)] at htri
    linarith

/-- Explicit upper bound on the genuine rectangular defect `rectDefect t β` for ALL
`0 ≤ β ≤ 31 / 100` (`22.32×` past `1/72`). -/
theorem rectDefect_le_31_100 {t : ℕ} (ht : 8 ≤ t) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100) :
    rectDefect t β ≤
      324 * (t : ℝ) ^ 4 * 16 * β * (995 / 1000 : ℝ) ^ ((t - 4) / 2 - 1) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (3 * t) := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [← rectDefect_identity t β]
  have hbound_int : (∫ x in (0 : ℝ)..β,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x) ≤
      16 * (995 / 1000 : ℝ) ^ ((t - 4) / 2 - 1) * β := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) β,
        meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x ≤
          16 * (995 / 1000 : ℝ) ^ ((t - 4) / 2 - 1) := by
      intro x hx
      exact (le_abs_self _).trans
        (meanRect_diff_31_100 (L := 3 * t) (T₁ := t) (T₂ := 2 * t) (K := (t - 4) / 2)
          (by omega) (by omega) (by omega) (by omega) hx.1 (hx.2.trans hβ1))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hβ0
      (((meanRect_cont _ _ _ _).sub (meanRect_cont _ _ _ _)).intervalIntegrable 0 β)
      (continuous_const.intervalIntegrable 0 β) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 324 * (t : ℝ) ^ 4)
  linarith

private lemma tendsto_poly_geom_decay_31_100 :
    Tendsto (fun t : ℕ => (t : ℝ) ^ 4 * (995 / 1000 : ℝ) ^ ((t - 4) / 2 - 1)) atTop (nhds 0) := by
  let r : ℝ := 995 / 1000
  have hr0 : 0 < r := by norm_num
  have hr1 : r < 1 := by norm_num
  let q : ℝ := Real.sqrt r
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hr0
  have hq_lt : q < 1 := by
    have : q ^ 2 = r := Real.sq_sqrt hr0.le
    nlinarith [sq_nonneg (q - 1)]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * q ^ n) atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 4 hq_pos.le hq_lt
  have hlim_scaled : Tendsto (fun n : ℕ => (r⁻¹ ^ 4) * ((n : ℝ) ^ 4 * q ^ n)) atTop (nhds 0) := by
    simpa only [mul_zero] using hlim.const_mul (r⁻¹ ^ 4)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim_scaled
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hpow : r ^ ((n - 4) / 2 - 1) ≤ r⁻¹ ^ 4 * q ^ n := by
    have hsq : r = q ^ 2 := (Real.sq_sqrt hr0.le).symm
    have h2k : n ≤ 2 * ((n - 4) / 2 - 1) + 8 := by omega
    have h1 : q ^ (2 * ((n - 4) / 2 - 1) + 8) ≤ q ^ n :=
      pow_le_pow_of_le_one hq_pos.le hq_lt.le h2k
    have h2 : q ^ (2 * ((n - 4) / 2 - 1) + 8) = r ^ 4 * r ^ ((n - 4) / 2 - 1) := by
      rw [pow_add, pow_mul, ← hsq, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, ← hsq]; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r⁻¹ ^ 4)
    have hcancel : r⁻¹ ^ 4 * (r ^ 4 * r ^ ((n - 4) / 2 - 1)) = r ^ ((n - 4) / 2 - 1) := by
      field_simp [hr0.ne']
    linarith
  have h4 := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
  linarith

/-- **Unconditional Route 2 rectangular defect at `0 ≤ β ≤ 31 / 100` (`22.32×` past `1/72`)**:
for every `0 ≤ β ≤ 31 / 100`, there exists `t₀ ≥ 3` such that `rectDefect t β ≤ 1 / 1000`
for ALL `t ≥ t₀`. -/
theorem wilson_strong_coupling_defect_31_100 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100) :
    ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → rectDefect t β ≤ 1 / 1000 := by
  have hlim : Tendsto (fun t : ℕ =>
      (324 * 16 * β) * ((t : ℝ) ^ 4 * (995 / 1000 : ℝ) ^ ((t - 4) / 2 - 1)))
      atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_poly_geom_decay_31_100.const_mul (324 * 16 * β)
  have hev : ∀ᶠ t : ℕ in atTop,
      (324 * 16 * β) * ((t : ℝ) ^ 4 * (995 / 1000 : ℝ) ^ ((t - 4) / 2 - 1)) < 1 / 1000 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 8 N, le_trans (by decide) (le_max_left 8 N), fun t ht => ?_⟩
  have ht8 : 8 ≤ t := le_trans (le_max_left 8 N) ht
  have htN : N ≤ t := le_trans (le_max_right 8 N) ht
  have h1 := rectDefect_le_31_100 ht8 hβ0 hβ1
  have h2 := (hN t htN).le
  linarith

/-- **MAIN `22.32×` LITERAL 4D `SU(2)` VOLUME-UNIFORM MASS GAP THEOREM (`0 ≤ β ≤ 31 / 100 = 0.310`)**:
for EVERY bare coupling `0 ≤ β ≤ 31 / 100` (`22.32×` past `1/72`) and EVERY temporal lattice
spacing `a_time > 0`, there exist a threshold box size `n₀ ≥ 3` and a single physical mass gap
`m > 0` such that for ALL spatial 3-torus sizes `n ≥ n₀`, the genuine gauge-invariant Lüscher
transfer operator `wilsonPhysTransfer n n n β` on `physSpace n n n` satisfies `TransferGap` with
rate `m` — with ZERO abstract `BlockGlauberW1System` hypothesis, ZERO `C¹` hypothesis, ZERO
additive-observable caveat, and ZERO gauge-fixing caveat! -/
theorem wilson_volume_gap_31_100 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect_31_100 hβ0 hβ1
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn => ?_⟩
  exact wilson_transferGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl)

/-- **MAIN `22.32×` LITERAL 4D `SU(2)` ELECTRIC-FLUX SECTOR MASS GAP (`0 ≤ β ≤ 31 / 100 = 0.310`)**:
unconditional `SelectedSectorGap` on all 7 non-trivial `ℤ₂³` electric-flux sectors for all
spatial cube sizes `n ≥ n₀` at every `0 ≤ β ≤ 31 / 100`! -/
theorem wilson_fluxSector_gap_31_100 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 31 / 100) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect_31_100 hβ0 hβ1
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn e he => ?_⟩
  exact wilson_fluxSectorGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl) e he

end TemporalSlabAndMassGap

end Results.YMLiteral4DSU2
end
