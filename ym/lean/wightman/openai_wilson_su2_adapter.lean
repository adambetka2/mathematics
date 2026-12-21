import YangMills.WilsonLattice
import ym_mass_gap.lattice.su2_matrix_iso
import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification
import ym_literal_cube12

/-!
# Exact Transport Adapter from Quaternion `SU2` to OpenAI's Matrix `YangMills.WilsonLattice`

Connects our repository's literal 4D `SU(2)` Wilson lattice formalization (`YMMassGap.SU2`,
`su2Haar`, `wilsonAction4`, `wilsonPartition4`, `wilsonExpect4`, `wilsonPhysTransfer`) directly
to the **actual, unmodified, git-blob-hash-verified** public lattice interface of
`OpenAI-YM-20261104` (`YangMills.Geometry`, `YangMills.WilsonLattice`, commit
`c1bb5a5566b2bad9d593980d470439f815895317`):

1. `openaiSU2 : YangMills.GaugeGroup` & `openaiSU2_isSimple : openaiSU2.IsSimple`:
   Exact `2 × 2` complex special unitary matrix group `SU(2) ≤ U(2)` with its real simple
   Lie algebra `su(2)` and exact matrix-exponential generation.
2. `su2ToOpenAI : SU2 ≃ₜ* openaiSU2.image` & `measurePreserving_configEquiv`:
   Exact topological-group isomorphism, trace match `Re Tr(U)/2 = SU2.normTrace`, and exact
   measure-preserving transport from `configHaar4 l l` to OpenAI's product Haar prior
   `Measure.pi fun _ => haar` for ANY normalized Haar probability measure `haar`.
3. `openai_plaquette_eq_su2` & `openai_wilsonEnergy_eq_action`:
   Exact plaquette holonomy match and exact Wilson energy shift identity
   `β * wilsonEnergy (configEquiv l U) = β * (6 * l⁴) - wilsonAction4 β U`.
4. `openai_wilsonLaw_expect_eq_wilsonExpect4` & `openai_wilsonLaw_complex_expect_eq`:
   Exact equality of Gibbs expectations under OpenAI's `YangMills.wilsonLaw openaiSU2 l β haar`
   and our `YMMassGap.wilsonExpect4 l l β` for EVERY `l : ℕ+`, EVERY `β : ℝ`, EVERY Haar
   probability measure `haar`, and EVERY real or complex observable `F`!
5. Direct transport of concrete 4D `SU(2)` theorems onto OpenAI's matrix lattice:
   - `openai_su2_plaquette_expect_eq` (plaquette expectation identity),
   - `openai_su2_polyakov_confinement_chordal_w1` (exponential Polyakov-loop confinement directly
     under `YangMills.wilsonLaw openaiSU2 l β haar` for `0 < β < 2 / (9 √3)`),
   - `openai_su2_wilson_mass_gap_17_50` (our pure-Lean `0 ≤ β ≤ 17/50 = 0.340` volume-uniform
     `TransferGap` and `SelectedSectorGap` paired with exact `YangMills.wilsonLaw` transport).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace YMMassGap.OpenAIWilsonSU2Adapter

open YangMills MeasureTheory Filter Set Complex Real
open YMMassGap YMMassGap.SU2Matrix YMMassGap.VolumeGap
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open Results.YMLiteralCube12
open scoped Topology BigOperators Matrix Matrix.Norms.Frobenius

/-! ## 1. Exact `SU(2)` Matrix `YangMills.GaugeGroup` & Haar Transport -/

/-- The `2 × 2` complex special unitary matrix group `SU(2) ≤ U(2)` as an exact
`YangMills.GaugeGroup` in `OpenAI-YM-20261104`. -/
def openaiSU2 : YangMills.GaugeGroup where
  n := 1
  image := su2Subgroup
  imageClosed := isClosed_su2Subgroup
  lieAlgebra := su2LieAlgebra
  generates := mem_su2LieAlgebra_iff_exp

/-- `openaiSU2` is a nonabelian compact simple Lie group (`YangMills.GaugeGroup.IsSimple`). -/
theorem openaiSU2_isSimple : openaiSU2.IsSimple :=
  su2LieAlgebra_isSimple

/-- Canonical topological-group isomorphism `SU2 ≃ₜ* openaiSU2.image`. -/
def su2ToOpenAI : SU2 ≃ₜ* openaiSU2.image :=
  su2EquivSubgroup

/-- Canonical measurable equivalence `SU2 ≃ᵐ openaiSU2.image` using OpenAI's `borel _` σ-algebra. -/
def su2ToOpenAIMeas : SU2 ≃ᵐ openaiSU2.image :=
  @su2MeasEquivSubgroup (inferInstance : MeasurableSpace openaiSU2.image)
    (inferInstance : BorelSpace openaiSU2.image)

lemma su2ToOpenAI_trace (q : SU2) :
    (((su2ToOpenAI q).val.val.trace).re) / ((openaiSU2.n + 1 : ℕ) : ℝ) = SU2.normTrace q := by
  change (((su2EquivSubgroup q).1.1.trace).re) / ((1 + 1 : ℕ) : ℝ) = SU2.normTrace q
  norm_num
  exact su2EquivSubgroup_trace_re_div_two q

theorem map_su2Haar_eq_openai_haar (haar : Measure openaiSU2.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] :
    Measure.map (su2ToOpenAI : SU2 → openaiSU2.image) su2Haar = haar :=
  @map_su2Haar_eq_haar (inferInstance : MeasurableSpace openaiSU2.image)
    (inferInstance : BorelSpace openaiSU2.image) haar hp hh

theorem measurePreserving_su2ToOpenAIMeas (haar : Measure openaiSU2.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] :
    MeasurePreserving su2ToOpenAIMeas su2Haar haar :=
  @measurePreserving_su2MeasEquivSubgroup (inferInstance : MeasurableSpace openaiSU2.image)
    (inferInstance : BorelSpace openaiSU2.image) haar hp hh

/-! ## 2. 4D Periodic Torus Site, Link, and Configuration Equivalences -/

instance instNeZeroPnat (l : ℕ+) : NeZero l.val := ⟨l.pos.ne'⟩

private lemma finToZMod_finSuccMod (l : ℕ+) (a : Fin l.val) :
    ((finSuccMod a).val : ZMod l.val) = (a.val : ZMod l.val) + 1 := by
  change (((a.val + 1) % l.val : ℕ) : ZMod l.val) = (a.val : ZMod l.val) + 1
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- Exact bijection between our 4D cubic torus `Site4 l.val l.val` and OpenAI's `YangMills.Site l`. -/
def siteEquiv (l : ℕ+) : Site4 l.val l.val ≃ YangMills.Site l where
  toFun x μ :=
    match μ with
    | 0 => (x.1.val : ZMod l.val)
    | 1 => (x.2.1.val : ZMod l.val)
    | 2 => (x.2.2.1.val : ZMod l.val)
    | 3 => (x.2.2.2.val : ZMod l.val)
  invFun y :=
    (⟨(y 0).val, (y 0).val_lt⟩,
     ⟨(y 1).val, (y 1).val_lt⟩,
     ⟨(y 2).val, (y 2).val_lt⟩,
     ⟨(y 3).val, (y 3).val_lt⟩)
  left_inv x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt]
  right_inv y := by
    funext μ
    fin_cases μ <;> simp

lemma siteEquiv_step (l : ℕ+) (x : Site4 l.val l.val) (μ : Fin 4) :
    siteEquiv l (stepSite4 x μ) = siteEquiv l x + Pi.single μ (1 : ZMod l.val) := by
  funext ν
  fin_cases μ <;> fin_cases ν <;>
    simp [siteEquiv, stepSite4, finToZMod_finSuccMod]

/-- Exact bijection between oriented links `Link4 l.val l.val` and `YangMills.Site l × YangMills.Axis`. -/
def linkEquiv (l : ℕ+) : Link4 l.val l.val ≃ YangMills.Site l × YangMills.Axis :=
  (siteEquiv l).prodCongr (Equiv.refl (Fin 4))

/-- Exact measurable equivalence between our quaternion gauge configurations `Config4 l.val l.val`
and OpenAI's matrix gauge configurations `YangMills.Configuration openaiSU2 l`. -/
def configEquiv (l : ℕ+) : Config4 l.val l.val ≃ᵐ YangMills.Configuration openaiSU2 l :=
  (MeasurableEquiv.piCongrRight (fun _ : Link4 l.val l.val => su2ToOpenAIMeas)).trans
    (MeasurableEquiv.piCongrLeft (fun _ : YangMills.Site l × YangMills.Axis => openaiSU2.image)
      (linkEquiv l))

lemma configEquiv_apply (l : ℕ+) (U : Config4 l.val l.val) (x : Site4 l.val l.val) (μ : Fin 4) :
    configEquiv l U (siteEquiv l x, μ) = su2ToOpenAI (U (x, μ)) := by
  have hlink : linkEquiv l (x, μ) = (siteEquiv l x, μ) := rfl
  rw [← hlink]
  simp only [configEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Exact measure-preserving transport from `configHaar4 l.val l.val` to OpenAI's product Haar
prior `Measure.pi fun _ => haar` for ANY normalized Haar probability measure `haar`. -/
theorem measurePreserving_configEquiv (l : ℕ+) (haar : Measure openaiSU2.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    MeasurePreserving (configEquiv l) (configHaar4 l.val l.val) (Measure.pi fun _ => haar) := by
  have hmap_haar : Measure.map (su2ToOpenAIMeas : SU2 → openaiSU2.image) su2Haar = haar :=
    map_su2Haar_eq_openai_haar haar
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : Link4 l.val l.val => su2ToOpenAIMeas))
      (configHaar4 l.val l.val) (Measure.pi fun _ : Link4 l.val l.val => haar) := by
    refine ⟨(MeasurableEquiv.piCongrRight _).measurable, ?_⟩
    unfold configHaar4 piHaar
    have hmap := Measure.pi_map_pi
      (μ := fun _ : Link4 l.val l.val => su2Haar)
      (f := fun _ : Link4 l.val l.val => (su2ToOpenAIMeas : SU2 → openaiSU2.image))
      (hμ := fun _ => by rw [hmap_haar]; infer_instance)
      (fun _ => su2ToOpenAIMeas.measurable.aemeasurable)
    have hcoe : (⇑(MeasurableEquiv.piCongrRight (fun _ : Link4 l.val l.val => su2ToOpenAIMeas)) :
        (Link4 l.val l.val → SU2) → (Link4 l.val l.val → openaiSU2.image)) =
        fun U e => su2ToOpenAIMeas (U e) := rfl
    rw [hcoe, hmap]
    simp_rw [hmap_haar]
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : YangMills.Site l × YangMills.Axis => openaiSU2.image)
        (linkEquiv l))
      (Measure.pi fun _ : Link4 l.val l.val => haar)
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => haar) :=
    measurePreserving_piCongrLeft (fun _ => haar) (linkEquiv l)
  exact h2.comp h1

/-! ## 3. Exact Plaquette, Wilson Energy, Partition Function, and `wilsonLaw` Equivalence -/

/-- **Exact Plaquette Holonomy Transport**: OpenAI's matrix plaquette at `siteEquiv l x` equals
the image of our quaternion plaquette `plaquetteHol4 U x μ ν` under `su2ToOpenAI`. -/
theorem openai_plaquette_eq_su2 (l : ℕ+) (U : Config4 l.val l.val)
    (x : Site4 l.val l.val) (μ ν : Fin 4) :
    YangMills.plaquette (configEquiv l U) (siteEquiv l x) μ ν =
      su2ToOpenAI (plaquetteHol4 U x μ ν) := by
  unfold YangMills.plaquette plaquetteHol4
  rw [← siteEquiv_step l x μ, ← siteEquiv_step l x ν,
    configEquiv_apply, configEquiv_apply, configEquiv_apply, configEquiv_apply,
    map_mul, map_mul, map_mul, map_inv, map_inv]
  group

private def directionsEquivPlaqPairs :
    YangMills.Directions ≃ {p : Fin 4 × Fin 4 // p ∈ plaqPairs4} where
  toFun d := ⟨d.1, by simp [plaqPairs4, d.2]⟩
  invFun p := ⟨p.1, by simpa [plaqPairs4] using p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma plaqPairs4_card : plaqPairs4.card = 6 := by decide

private lemma site4_card (l : ℕ+) : Fintype.card (Site4 l.val l.val) = l.val ^ 4 := by
  simp [Site4, pow_succ]; ring

/-- **Exact Wilson Energy / Action Identity**: OpenAI's nonnegative `wilsonEnergy` and our
`wilsonAction4` differ only by the exact plaquette-count constant `6 * l⁴`. -/
theorem openai_wilsonEnergy_eq_action (l : ℕ+) (β : ℝ) (U : Config4 l.val l.val) :
    β * YangMills.wilsonEnergy (configEquiv l U) =
      β * ((6 * l.val ^ 4 : ℕ) : ℝ) - wilsonAction4 β U := by
  unfold YangMills.wilsonEnergy wilsonAction4
  let ePlaq : (Site4 l.val l.val × {p : Fin 4 × Fin 4 // p ∈ plaqPairs4}) ≃
      (YangMills.Site l × YangMills.Directions) :=
    (siteEquiv l).prodCongr directionsEquivPlaqPairs.symm
  have hsum :
      (∑ p : YangMills.Site l × YangMills.Directions,
        (1 - ((YangMills.plaquette (configEquiv l U) p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
          ((openaiSU2.n + 1 : ℕ) : ℝ))) =
      ((6 * l.val ^ 4 : ℕ) : ℝ) -
        ∑ x : Site4 l.val l.val, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
    rw [← Fintype.sum_equiv ePlaq
      (fun q => 1 - SU2.normTrace (plaquetteHol4 U q.1 q.2.1.1 q.2.1.2))
      (fun p => 1 - ((YangMills.plaquette (configEquiv l U) p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
        ((openaiSU2.n + 1 : ℕ) : ℝ))
      (fun q => by
        rcases q with ⟨x, ⟨⟨μ, ν⟩, hp⟩⟩
        change 1 - SU2.normTrace (plaquetteHol4 U x μ ν) =
          1 - ((YangMills.plaquette (configEquiv l U) (siteEquiv l x) μ ν).val.val.trace).re /
            ((openaiSU2.n + 1 : ℕ) : ℝ)
        rw [openai_plaquette_eq_su2, su2ToOpenAI_trace])]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard :
        (Fintype.card (Site4 l.val l.val) : ℝ) *
          (Fintype.card {p : Fin 4 × Fin 4 // p ∈ plaqPairs4} : ℝ) =
          ((6 * l.val ^ 4 : ℕ) : ℝ) := by
      rw [Fintype.card_coe, plaqPairs4_card, site4_card l]
      push_cast
      ring
    rw [hcard]
    congr 1
  rw [hsum, mul_sub]

private lemma measurable_openai_wilsonEnergy (l : ℕ+) :
    Measurable (YangMills.wilsonEnergy (g := openaiSU2) (l := l)) := by
  have hcomp : YangMills.wilsonEnergy (g := openaiSU2) (l := l) =
      (fun U : Config4 l.val l.val => ((6 * l.val ^ 4 : ℕ) : ℝ) - wilsonAction4 1 U) ∘
        (configEquiv l).symm := by
    funext V
    have h := openai_wilsonEnergy_eq_action l 1 ((configEquiv l).symm V)
    simpa using h
  rw [hcomp]
  exact (measurable_const.sub (continuous_wilsonAction4 1).measurable).comp
    (configEquiv l).symm.measurable

/-- **Exact Partition Function Transport**: OpenAI's partition function integral equals
`exp(-β * 6 l⁴) * wilsonPartition4 l l β`. -/
theorem openai_partition_eq_wilsonPartition4 (l : ℕ+) (β : ℝ)
    (haar : Measure openaiSU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    (∫ (U : YangMills.Configuration openaiSU2 l), Real.exp (-β * YangMills.wilsonEnergy U)
      ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => haar)) =
      Real.exp (-β * ((6 * l.val ^ 4 : ℕ) : ℝ)) * wilsonPartition4 l.val l.val β := by
  have hmp := measurePreserving_configEquiv l haar
  rw [← hmp.integral_comp' (g := fun U => Real.exp (-β * YangMills.wilsonEnergy U))]
  have hpt : ∀ U : Config4 l.val l.val,
      Real.exp (-β * YangMills.wilsonEnergy (configEquiv l U)) =
        Real.exp (-β * ((6 * l.val ^ 4 : ℕ) : ℝ)) * wilsonWeight4 β U := fun U => by
    unfold wilsonWeight4
    rw [← Real.exp_add]
    congr 1
    have h := openai_wilsonEnergy_eq_action l β U
    linarith
  simp_rw [hpt, integral_const_mul]
  rfl

/-- **MASTER MEASURE-EQUIVALENCE THEOREM (`YangMills.wilsonLaw` = `wilsonExpect4`)**:
For EVERY cubic lattice size `l : ℕ+`, EVERY bare coupling `β : ℝ`, EVERY normalized Haar
probability measure `haar` on `openaiSU2.image`, and EVERY observable
`F : YangMills.Configuration openaiSU2 l → ℝ`, integration against OpenAI's unmodified
`YangMills.wilsonLaw openaiSU2 l β haar` equals our `YMMassGap.wilsonExpect4 l l β` identically! -/
theorem openai_wilsonLaw_expect_eq_wilsonExpect4 (l : ℕ+) (β : ℝ)
    (haar : Measure openaiSU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (F : YangMills.Configuration openaiSU2 l → ℝ) :
    (∫ U, F U ∂YangMills.wilsonLaw openaiSU2 l β haar) =
      wilsonExpect4 l.val l.val β (fun U => F (configEquiv l U)) := by
  unfold YangMills.wilsonLaw
  set prior : Measure (YangMills.Configuration openaiSU2 l) := Measure.pi fun _ => haar
  set density : YangMills.Configuration openaiSU2 l → ℝ :=
    fun U => Real.exp (-β * YangMills.wilsonEnergy U)
  set Z_o : ℝ := ∫ V, density V ∂prior
  have hdens_meas : Measurable density :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_openai_wilsonEnergy l))
  have hf_meas : Measurable (fun U => ENNReal.ofReal (density U / Z_o)) :=
    (hdens_meas.div_const Z_o).ennreal_ofReal
  have hf_lt_top : ∀ᵐ U ∂prior, ENNReal.ofReal (density U / Z_o) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt_top]
  have hZ_eq : Z_o = Real.exp (-β * ((6 * l.val ^ 4 : ℕ) : ℝ)) * wilsonPartition4 l.val l.val β :=
    openai_partition_eq_wilsonPartition4 l β haar
  have hC_pos : 0 < Real.exp (-β * ((6 * l.val ^ 4 : ℕ) : ℝ)) := Real.exp_pos _
  have hZ4_pos : 0 < wilsonPartition4 l.val l.val β := wilsonPartition4_pos l.val l.val β
  have hZ_pos : 0 < Z_o := by rw [hZ_eq]; exact mul_pos hC_pos hZ4_pos
  have htoReal : ∀ U, (ENNReal.ofReal (density U / Z_o)).toReal • F U =
      (density U / Z_o) * F U := fun U => by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le)]
  simp_rw [htoReal]
  have hmp := measurePreserving_configEquiv l haar
  rw [← hmp.integral_comp' (g := fun U => (density U / Z_o) * F U)]
  have hpt : ∀ U : Config4 l.val l.val,
      (density (configEquiv l U) / Z_o) * F (configEquiv l U) =
        (wilsonPartition4 l.val l.val β)⁻¹ * (F (configEquiv l U) * wilsonWeight4 β U) := fun U => by
    have hd : density (configEquiv l U) =
        Real.exp (-β * ((6 * l.val ^ 4 : ℕ) : ℝ)) * wilsonWeight4 β U := by
      dsimp only [density]; unfold wilsonWeight4
      rw [← Real.exp_add]; congr 1
      have h := openai_wilsonEnergy_eq_action l β U; linarith
    rw [hd, hZ_eq]
    field_simp [hC_pos.ne', hZ4_pos.ne']
  simp_rw [hpt, integral_const_mul]
  rfl

/-- **Complex Observable Transport (Matching OpenAI's `WilsonFamily.finiteMoment : ℂ`)**:
For every complex observable `F : YangMills.Configuration openaiSU2 l → ℂ` (integrable w.r.t.
`wilsonLaw`, e.g. any continuous/bounded Wilson insertion), its expectation under OpenAI's
`YangMills.wilsonLaw` equals the real & imaginary `wilsonExpect4` expectations identically! -/
theorem openai_wilsonLaw_complex_expect_eq (l : ℕ+) (β : ℝ)
    (haar : Measure openaiSU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (F : YangMills.Configuration openaiSU2 l → ℂ)
    (hF : Integrable F (YangMills.wilsonLaw openaiSU2 l β haar)) :
    (∫ U, F U ∂YangMills.wilsonLaw openaiSU2 l β haar) =
      (wilsonExpect4 l.val l.val β (fun U => (F (configEquiv l U)).re) : ℂ) +
        Complex.I * (wilsonExpect4 l.val l.val β (fun U => (F (configEquiv l U)).im) : ℂ) := by
  have hre : (∫ U, F U ∂YangMills.wilsonLaw openaiSU2 l β haar).re =
      wilsonExpect4 l.val l.val β (fun U => (F (configEquiv l U)).re) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hF]
    simpa using openai_wilsonLaw_expect_eq_wilsonExpect4 l β haar (fun U => (F U).re)
  have him : (∫ U, F U ∂YangMills.wilsonLaw openaiSU2 l β haar).im =
      wilsonExpect4 l.val l.val β (fun U => (F (configEquiv l U)).im) := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hF]
    simpa using openai_wilsonLaw_expect_eq_wilsonExpect4 l β haar (fun U => (F U).im)
  apply Complex.ext <;> simp [hre, him]

/-! ## 4. Direct Transport of Concrete 4D `SU(2)` Theorems onto OpenAI's Matrix Lattice -/

/-- Exact plaquette expectation equality between OpenAI's matrix `YangMills.wilsonLaw openaiSU2`
and our quaternion `wilsonExpect4`. -/
theorem openai_su2_plaquette_expect_eq (l : ℕ+) (β : ℝ)
    (haar : Measure openaiSU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (x : Site4 l.val l.val) (μ ν : Fin 4) :
    (∫ U, ((YangMills.plaquette U (siteEquiv l x) μ ν).val.val.trace).re /
        ((openaiSU2.n + 1 : ℕ) : ℝ) ∂YangMills.wilsonLaw openaiSU2 l β haar) =
      wilsonExpect4 l.val l.val β (fun U => SU2.normTrace (plaquetteHol4 U x μ ν)) := by
  rw [openai_wilsonLaw_expect_eq_wilsonExpect4]
  congr 1; funext U
  rw [openai_plaquette_eq_su2, su2ToOpenAI_trace]

/-- Ordered temporal Polyakov loop holonomy directly on OpenAI's `YangMills.Configuration openaiSU2 l`. -/
def openaiPolyakovHol (l : ℕ+) (U : YangMills.Configuration openaiSU2 l)
    (x₀ : Fin l.val × Fin l.val × Fin l.val) : openaiSU2.image :=
  (List.finRange l.val).foldl
    (fun acc t => acc * U (siteEquiv l (x₀.1, x₀.2.1, x₀.2.2, t), (3 : Fin 4))) 1

/-- Normalized trace `(1/2) Re Tr(P_x)` of the temporal Polyakov loop on OpenAI's matrix lattice. -/
def openaiPolyakovLoop (l : ℕ+) (U : YangMills.Configuration openaiSU2 l)
    (x₀ : Fin l.val × Fin l.val × Fin l.val) : ℝ :=
  ((openaiPolyakovHol l U x₀).val.val.trace).re / ((openaiSU2.n + 1 : ℕ) : ℝ)

private lemma foldl_mul_map_su2ToOpenAI {α : Type*} (f : α → SU2) (ts : List α) (a : SU2) :
    ts.foldl (fun acc t => acc * su2ToOpenAI (f t)) (su2ToOpenAI a) =
      su2ToOpenAI (ts.foldl (fun acc t => acc * f t) a) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons, ← map_mul]
    exact ih (a * f t)

private lemma openaiPolyakovHol_eq (l : ℕ+) (U : Config4 l.val l.val)
    (x₀ : Fin l.val × Fin l.val × Fin l.val) :
    openaiPolyakovHol l (configEquiv l U) x₀ = su2ToOpenAI (polyakovHol4 U x₀) := by
  unfold openaiPolyakovHol polyakovHol4
  have h1 : (1 : openaiSU2.image) = su2ToOpenAI (1 : SU2) := (map_one su2ToOpenAI).symm
  simp_rw [configEquiv_apply]
  rw [h1]
  exact foldl_mul_map_su2ToOpenAI (fun t => U ((x₀.1, x₀.2.1, x₀.2.2, t), 3)) (List.finRange l.val) 1

private lemma openaiPolyakovLoop_eq (l : ℕ+) (U : Config4 l.val l.val)
    (x₀ : Fin l.val × Fin l.val × Fin l.val) :
    openaiPolyakovLoop l (configEquiv l U) x₀ = polyakovLoop4 U x₀ := by
  unfold openaiPolyakovLoop polyakovLoop4
  rw [openaiPolyakovHol_eq, su2ToOpenAI_trace]

/-- **Direct Strong-Coupling Polyakov Confinement on OpenAI's Exact Matrix `YangMills.wilsonLaw`**:
For `0 < β < 2 / (9 * √3)`, every periodic box size `l ≥ 2`, every normalized Haar probability
measure `haar` on `openaiSU2.image`, and all spatial sites `x, y`:
the Polyakov-loop two-point function under OpenAI's unmodified `YangMills.wilsonLaw openaiSU2 l β haar`
decays exponentially with spatial distance! -/
theorem openai_su2_polyakov_confinement_chordal_w1 {l : ℕ+} (hl : 2 ≤ l.val)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / (9 * Real.sqrt 3))
    (haar : Measure openaiSU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (x y : Fin l.val × Fin l.val × Fin l.val) :
    |∫ U, openaiPolyakovLoop l U x * openaiPolyakovLoop l U y
        ∂YangMills.wilsonLaw openaiSU2 l β haar| ≤
      4 * (l.val : ℝ) *
        Real.exp (-(-Real.log ((9 * Real.sqrt 3 / 2) * β)) * (spatialDist3 x y : ℝ)) := by
  rw [openai_wilsonLaw_expect_eq_wilsonExpect4]
  have hfun : (fun U => openaiPolyakovLoop l (configEquiv l U) x *
      openaiPolyakovLoop l (configEquiv l U) y) =
      fun U => polyakovLoop4 U x * polyakovLoop4 U y := by
    funext U; rw [openaiPolyakovLoop_eq, openaiPolyakovLoop_eq]
  rw [hfun]
  exact wilson4D_polyakov_confinement_chordal_w1 l.val l.val hl hl hβ_pos hβ_lt x y

/-- **Pure-Lean `0 ≤ β ≤ 17/50 = 0.340` 4D `SU(2)` Mass Gap Paired with OpenAI Matrix Transport**:
Certifies simultaneously that:
1. `openaiSU2 : YangMills.GaugeGroup` is simple (`openaiSU2.IsSimple`),
2. For every cubic box `l : ℕ+`, every Haar probability measure `haar`, and every observable `F`,
   OpenAI's matrix `YangMills.wilsonLaw openaiSU2 l β haar` equals our `wilsonExpect4 l l β` identically,
3. For every `0 ≤ β ≤ 17/50 = 0.340` and `a_time > 0`, the gauge-invariant Lüscher transfer operator
   `wilsonPhysTransfer n n n β` has a uniform-in-volume mass gap `m > 0` across all `n ≥ n₀`
   (both vacuum-orthogonal `TransferGap` and all 7 non-trivial electric-flux `SelectedSectorGap`s) —
   100% pure Lean 4, zero external software, zero custom axioms! -/
theorem openai_su2_wilson_mass_gap_17_50 {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 17 / 50) (ha : 0 < a_time) :
    openaiSU2.IsSimple ∧
    (∀ (l : ℕ+) (haar : Measure openaiSU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
      (F : YangMills.Configuration openaiSU2 l → ℝ),
      (∫ U, F U ∂YangMills.wilsonLaw openaiSU2 l β haar) =
        wilsonExpect4 l.val l.val β (fun U => F (configEquiv l U))) ∧
    (∃ (n₀ : ℕ) (_ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (_ : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m) ∧
    (∃ (n₀ : ℕ) (_ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (_ : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m) :=
  ⟨openaiSU2_isSimple,
   fun l haar _ _ F => openai_wilsonLaw_expect_eq_wilsonExpect4 l β haar F,
   wilson_volume_gap_17_50 hβ0 hβ1 ha,
   wilson_fluxSector_gap_17_50 hβ0 hβ1 ha⟩

end YMMassGap.OpenAIWilsonSU2Adapter

#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openaiSU2_isSimple
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.map_su2Haar_eq_openai_haar
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.measurePreserving_configEquiv
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_plaquette_eq_su2
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_wilsonEnergy_eq_action
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_partition_eq_wilsonPartition4
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_wilsonLaw_expect_eq_wilsonExpect4
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_wilsonLaw_complex_expect_eq
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_su2_plaquette_expect_eq
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_su2_polyakov_confinement_chordal_w1
#print axioms YMMassGap.OpenAIWilsonSU2Adapter.openai_su2_wilson_mass_gap_17_50
