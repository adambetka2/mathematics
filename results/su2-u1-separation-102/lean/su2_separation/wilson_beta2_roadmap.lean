module

public import su2_separation.frontier_1045
public import ym_mass_gap.scale_anomaly.continuum_log2_wiring
public import ym_mass_gap.scale_anomaly.kp_to_torus_purity_bridge

/-!
# Pure 4D Wilson `SU(2)` Lower-Bound Roadmap Toward `β = 2` (`wilson_beta2_roadmap.lean`)

Formalizes the unconditional mathematical foundations for bridging literal pure 4D Wilson `SU(2)`
lattice gauge theory (`S = β ∑_p (1/2) Tr U_p`, zero action modification) from our certified
single-step frontier `β = 209/200 = 1.045` directly toward `β = 2`, unifying three distinct
structural lineages while enforcing Gate-1 4D `U(1)` and Abelianized `SU(2)` negative controls:

1. **Lineage I — Direct `100×` (`Ψ ≤ 1/10`) and Sharp `693×` (`Ψ < log 2`) Pure 4D Wilson
   All-Volume `TransferGap` & `SelectedSectorGap` Bridges**:
   - `wilsonTwoBoxDefect`, `wilsonTwoBoxDefect_eq`
   - `wilson_transferGap_of_4corner_tenth`: upgrades `wilson_transferGap_of_defect` (`1/1000` on
     `(3t)³ × t`) by `100×` to `wilsonTwoBoxDefect (4*t) t β ≤ 1/10` with zero new axioms.
   - `wilson_transferGap_of_log2_threshold` & `wilson_transferGap_of_any_lt_log2`: upgrades all
     the way to EVERY `Ψ < log 2 ≈ 0.69315` (`693×`) directly on `wilsonPhysTransfer n n n β`
     for all `n ≥ 2 * s * t` with exact rate `log 2 / (s * t * a_time)`.
   - `wilson_partition_exact_marginal_of_normalized_kernel` &
     `wilson_transferGap_of_coarse_kp_marginal`: exact Fubini `Z`-preserving coarse-graining
     theorem showing that ANY normalized block-spin kernel (`∫ K(U, V) dν_c(V) = 1`) whose
     coarse marginal admits a `KPMargin` perturbed polymer gas clearing `x_max < log 2`
     immediately proves all-volume `TransferGap` and `SelectedSectorGap` for literal pure 4D
     Wilson `SU(2)` — **bypassing pointwise conditional Hessian convexity (which fails at `β = 2`
     with `λ_min^hor ≈ -3.65`) and reflection positivity of the coarse action completely**.

2. **Lineage II — Exact Parity-Diagonal `S`-Star (`K_{2,2,2,2}`) Decimation on `ℤ⁴`**:
   - `sstar_links_disjoint` & `sstar_plaquettes_disjoint`: for `S = {x : ℤ⁴ | x₀ ≡ x₁ ≡ x₂ ≡ x₃ (mod 2)}`
     (density `1/8`), the 8-link and 24-plaquette stars around distinct `x ≠ y ∈ S` are 100%
     pairwise disjoint on all of `ℤ⁴`.
   - `sstar_unit_cell_exact_counts`: exact `2⁴` periodic cell census (`|S| = 2/16`, `|E_S| = 16/64`,
     `|P_S| = 48/96` = exact `50%` plaquette partition, and every surviving link has exact surviving
     plaquette valence `= 4`, dropped from `6`).
   - `sstar_kills_every_3cube`: every elementary 3-cube on all of `ℤ⁴` contains a **unique**
     vertex of `S`, so `3` of its `6` faces are decimated and **zero 3-cubes survive**.
   - `sstar_K2222_graph_structure`: the 8 star links form the exact 1-skeleton of the 4D
     cross-polytope `K_{2,2,2,2}` (`8` vertices, `24` edges, `6`-regular, `32` triangles, zero
     opposite-pair edges).

3. **Literal Pure 4D Wilson `β = 2` Enclosures, Mandatory Gate-1 Controls, and Blocked
   `β_eff = 27/50 = 0.54` Perturbed IR Basin Headroom**:
   - `literal_su2_u1_bessel_enclosures_beta2`, `u1_l4_divergence_at_beta2`,
     `abelianized_su2_global_failure_at_beta2`, `sstar_triangle_nonabelian_suppression_beta2`.
   - `blocked_beta054_ir_headroom_and_enclosures`: certifies literal Bessel ratios at `β_eff = 27/50`
     (the 1-step `APE1(0.30)` 2×-blocked target of pure 4D Wilson `β = 2`, vs Gate-1 `U(1)`
     `β_eff ≈ 1.37`) together with `a_KP = 60/100 = 2/100 + 58/100`, proving `exp(58/100) - 1 > 78/100`
     (over `78%` non-local perturbation radius via `kp_margin_additive_action_shift`).
   - `wilson_beta2_roadmap_master_bridge`: end-to-end roadmap theorem isolating the exact
     remaining open seam `Beta2CoarseKPMarginalCert` for literal pure 4D Wilson `β = 2`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical
open Real Finset MeasureTheory
open Gromov.Quantum.Thermal
open YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap
open YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.PostSquaringTorus
open YMMassGap.ScaleAnomaly.ContinuumLog2Wiring

namespace SU2Separation

/-! ## 1. Lineage I: `100×` (`Ψ ≤ 1/10`) and Sharp `693×` (`Ψ < log 2`) Pure 4D Wilson Bridges -/

section WilsonLog2Bridges

/-- Literal pure 4D Wilson `SU(2)` two-box thermal purity defect on `L³ × t` vs `L³ × (2*t)`:
`Ψ_W(L, t; β) = 2 * log Z(L, L, L, t; β) - log Z(L, L, L, 2*t; β)`. -/
def wilsonTwoBoxDefect (L t : ℕ) (β : ℝ) [NeZero L] [NeZero t] : ℝ :=
  have : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
  2 * Real.log (wilsonPartitionRect L L L t β) -
    Real.log (wilsonPartitionRect L L L (2 * t) β)

/-- Exact identification of `wilsonTwoBoxDefect` with `wilsonLogRect 1 β`. -/
theorem wilsonTwoBoxDefect_eq (L t : ℕ) [NeZero L] [NeZero t] (β : ℝ) :
    wilsonTwoBoxDefect L t β =
      2 * wilsonLogRect 1 β L L L t - wilsonLogRect 1 β L L L (2 * t) := by
  have h2t : NeZero (2 * t) := ⟨by have := NeZero.ne t; omega⟩
  have h1 := wilsonLogRect_apply (k := 1) (a := L) (b := L) (c := L) (t := t) (by decide) β
  have h2 := wilsonLogRect_apply (k := 1) (a := L) (b := L) (c := L) (t := 2 * t) (by decide) β
  simp only [one_mul] at h1 h2
  unfold wilsonTwoBoxDefect
  rw [h1, h2]

/-- **Direct `100×` 4-Corner Fixed-Box Upgrade for Literal Pure 4D Wilson `SU(2)`
(`wilson_transferGap_of_4corner_tenth`)**:
Using ZERO new axioms beyond `wilsonTori`, relaxing the required finite-box purity defect by
`100×` from `1 / 1000` (on `(3t)³ × t`) to `1 / 10` (on `(4t)³ × t`) unconditionally proves
for EVERY `β ≥ 0` and `t ≥ 3`:
1. `rectDefect (64 * t) β ≤ 1 / 1000`,
2. Volume-uniform `TransferGap` on `wilsonPhysTransfer n n n β` for ALL `n ≥ 192 * t`,
3. Volume-uniform `SelectedSectorGap` on ALL 7 non-trivial electric-flux sectors `fluxSector n n n e`
   for ALL `n ≥ 192 * t`. -/
theorem wilson_transferGap_of_4corner_tenth {t : ℕ} {β : ℝ}
    (ht : 3 ≤ t) (hβ : 0 ≤ β)
    (hPsi :
      have : NeZero (4 * t) := ⟨by omega⟩
      have : NeZero t := ⟨by omega⟩
      wilsonTwoBoxDefect (4 * t) t β ≤ 1 / 10) :
    rectDefect (64 * t) β ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (_hn : 192 * t ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / (((64 * t : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (_hn : 192 * t ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
        (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / (((64 * t : ℕ) : ℝ) * a_time))) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (4 * t) := ⟨by omega⟩
  let H := wilsonTori 1 (by decide) β hβ
  have hPsi' : 2 * wilsonLogRect 1 β (4 * t) (4 * t) (4 * t) t -
      wilsonLogRect 1 β (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10 := by
    rw [← wilsonTwoBoxDefect_eq (4 * t) t β]
    exact hPsi
  have hdef : rectDefect (64 * t) β ≤ 1 / 1000 :=
    (defect_and_pressure_of_4corner_tenth H ht hPsi').1
  have h64t : 3 ≤ 64 * t := by omega
  refine ⟨hdef, ?_, ?_⟩
  · intro n hn a_time ha
    exact wilson_transferGap_of_defect h64t (by omega : 3 * (64 * t) ≤ n) hβ ha hdef
  · intro n hn a_time ha e he
    exact wilson_fluxSectorGap_of_defect h64t (by omega : 3 * (64 * t) ≤ n) hβ ha hdef e he

/-- **Sharp `log 2` Threshold Direct Bridge to Literal Pure 4D Wilson `TransferGap` &
`SelectedSectorGap` (`wilson_transferGap_of_log2_threshold`)**:
For EVERY `β ≥ 0`, `s ≥ 2`, `t ≥ 3`, and `0 < x_max < log 2` satisfying
`(2 * s - 1)³ * (exp x_max - 1)^s ≤ (1 / 2) * x_max`, a single two-box purity defect bound
`wilsonTwoBoxDefect (2 * s * t) t β ≤ x_max` directly yields — with zero `64*t` inflation —
volume-uniform `TransferGap` and `SelectedSectorGap` on `wilsonPhysTransfer n n n β` for ALL
`n ≥ 2 * s * t` at the exact sharp mass rate `log 2 / (s * t * a_time)`. -/
theorem wilson_transferGap_of_log2_threshold {s t : ℕ} {β x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hβ : 0 ≤ β)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi :
      have : NeZero (2 * s * t) := ⟨by nlinarith⟩
      have : NeZero t := ⟨by omega⟩
      wilsonTwoBoxDefect (2 * s * t) t β ≤ x_max) :
    (∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by nlinarith⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by nlinarith⟩
      SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (2 * s * t) := ⟨by nlinarith⟩
  let H := wilsonTori 1 (by decide) β hβ
  have hPsi' : 2 * wilsonLogRect 1 β (2 * s * t) (2 * s * t) (2 * s * t) t -
      wilsonLogRect 1 β (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max := by
    rw [← wilsonTwoBoxDefect_eq (2 * s * t) t β]
    exact hPsi
  have hgap_for : ∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by nlinarith⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time)) := by
    intro n hn a_time ha
    have hn0 : NeZero n := ⟨by nlinarith⟩
    have hcrit := (tori_universal_log2_threshold H hs ht hn hx_pos hx_lt hcontract hPsi').1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : 0 < Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time) := by positivity
    refine TransferGap.of_quadratic (wilsonTopEig_pos n n n β) ha hm_pos
      (wilsonPhysVac_norm n n n β) (wilsonPhysTransfer_vac n n n β)
      (wilsonPhysTransfer_symm n n n β) (wilsonPhysTransfer_nonneg n n n hβ) ?_
    intro ψ hψ
    have hratio_le : ∀ i : ℕ, wilsonExcRatio n n n β i ≤
        Real.exp (-a_time * (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) := by
      intro i
      have hci := hcrit i
      have hr_eq : H.r n n n i = wilsonExcRatio n n n β i := by
        dsimp only [H, wilsonTori]
        have h1n : NeZero (1 * n) := by simpa using hn0
        split_ifs with h
        · simp only [one_mul, pow_one]
        · exact absurd ⟨h1n, h1n, h1n⟩ h
      rw [hr_eq] at hci
      have hr_nn : 0 ≤ wilsonExcRatio n n n β i := (wilsonExcRatio_mem_Icc n n n hβ i).1
      have hexp_pow : (Real.exp (-a_time * (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time)))) ^ t =
          (1 / 2 : ℝ) ^ (1 / (s : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        have hsimp : (t : ℝ) * (-a_time * (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) =
            -(Real.log 2 / (s : ℝ)) := by
          field_simp [hs_pos.ne', ht_pos.ne', ha.ne']
        rw [hsimp]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        congr 1
        rw [one_div, Real.log_inv]
        ring
      rw [← hexp_pow] at hci
      exact (pow_le_pow_iff_left₀ hr_nn (Real.exp_pos _).le (by omega : t ≠ 0)).mp hci
    exact wilsonTransferCLM_quad_le_of_exc_le n n n hβ hratio_le hψ
  refine ⟨hgap_for, fun n hn a_time ha e he => ?_⟩
  have : NeZero n := ⟨by nlinarith⟩
  exact (hgap_for n hn a_time ha).toSelectedSectorGap
    (fun _ hψ => wilsonPhysTransfer_preserves_fluxSector n n n β e hψ)
    (fun _ hψ => fluxSector_orth_vac n n n β he hψ)

/-- **Universal Any-`Ψ < log 2` Ceiling Reachability for Literal Pure 4D Wilson `SU(2)`
(`wilson_transferGap_of_any_lt_log2`)**:
For EVERY `Ψ_target < Real.log 2` (`693×` wider than `1/1000`), there exists `s ≥ 2` such that
for EVERY `β ≥ 0` and `t ≥ 3`, `wilsonTwoBoxDefect (2*s*t) t β ≤ Ψ_target` unconditionally
certifies volume-uniform `TransferGap` and `SelectedSectorGap` for all `n ≥ 2 * s * t`. -/
theorem wilson_transferGap_of_any_lt_log2 {Ψ_target : ℝ} (hΨ : Ψ_target < Real.log 2) :
    ∃ s : ℕ, ∃ (_hs : 2 ≤ s), ∀ {t : ℕ} {β : ℝ} (_ht : 3 ≤ t), 0 ≤ β →
      (have : NeZero (2 * s * t) := ⟨by nlinarith⟩
       have : NeZero t := ⟨by omega⟩
       wilsonTwoBoxDefect (2 * s * t) t β ≤ Ψ_target) →
      (∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
        have : NeZero n := ⟨by nlinarith⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) ∧
      (∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
        ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by nlinarith⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) := by
  let x_max : ℝ := max (Real.log 2 / 2) Ψ_target
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x_max := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx_lt : x_max < Real.log 2 := max_lt (by linarith) hΨ
  have hΨ_le : Ψ_target ≤ x_max := le_max_right _ _
  let u : ℝ := Real.exp x_max - 1
  have hu_nn : 0 ≤ u := sub_nonneg.mpr (Real.one_le_exp hx_pos.le)
  have hu_lt : u < 1 := by
    have : Real.exp x_max < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx_lt
    rw [Real.exp_log (by norm_num)] at this
    dsimp only [u]; linarith
  have htend : Filter.Tendsto (fun s : ℕ => 8 * ((s : ℝ) ^ 3 * u ^ s)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 3 hu_nn hu_lt).const_mul (8 : ℝ)
  have hev : ∀ᶠ s : ℕ in Filter.atTop, 8 * ((s : ℝ) ^ 3 * u ^ s) < (1 / 2 : ℝ) * x_max :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hs_bound, hs2⟩ := (hev.and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨s, hs2, fun ht hβ hdef => ?_⟩
  have hpoly : (2 * (s : ℝ) - 1) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
    have h0 : 0 ≤ 2 * (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have hle : 2 * (s : ℝ) - 1 ≤ 2 * (s : ℝ) := by linarith
    have hp := pow_le_pow_left₀ h0 hle 3
    linarith
  have hcontract : (2 * (s : ℝ) - 1) ^ 3 * u ^ s ≤ (1 / 2 : ℝ) * x_max := by
    have h1 := mul_le_mul_of_nonneg_right hpoly (pow_nonneg hu_nn s)
    linarith
  exact wilson_transferGap_of_log2_threshold hs2 ht hβ hx_pos hx_lt hcontract (hdef.trans hΨ_le)

/-- **Exact `Z`-Preserving Coarse-Graining Marginal Identity
(`wilson_partition_exact_marginal_of_normalized_kernel`)**:
For ANY coarse probability space `(Ω_c, ν_c)` and ANY jointly integrable block-spin kernel
`K : ConfigRect a b c t → Ω_c → ℝ` normalized pointwise (`∀ U, ∫ V, K U V ∂ν_c = 1`),
integrating out the fine links `U` yields an effective coarse weight
`W_eff V = ∫ U, K U V * wilsonWeightRect β U ∂configHaarRect a b c t`
whose partition function equals the literal pure 4D Wilson partition function **identically**:
`∫ V, W_eff V ∂ν_c = wilsonPartitionRect a b c t β`. -/
theorem wilson_partition_exact_marginal_of_normalized_kernel
    {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    {Ω_c : Type*} [MeasurableSpace Ω_c] (ν_c : Measure Ω_c) [IsProbabilityMeasure ν_c]
    (β : ℝ) (K : ConfigRect a b c t → Ω_c → ℝ)
    (hint : Integrable (fun p : ConfigRect a b c t × Ω_c => K p.1 p.2 * wilsonWeightRect β p.1)
      ((configHaarRect a b c t).prod ν_c))
    (hnorm : ∀ U : ConfigRect a b c t, ∫ V : Ω_c, K U V ∂ν_c = 1) :
    (∫ V : Ω_c, (∫ U : ConfigRect a b c t, K U V * wilsonWeightRect β U ∂configHaarRect a b c t) ∂ν_c) =
      wilsonPartitionRect a b c t β := by
  rw [← MeasureTheory.integral_integral_swap hint]
  unfold wilsonPartitionRect
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const, hnorm U, one_mul]

/-- **Lineage III → Lineage I Zero-Conditional-Hessian Bridge
(`wilson_transferGap_of_coarse_kp_marginal`)**:
Suppose the literal pure 4D Wilson partition functions on `(2*s*t)³ × t` and `(2*s*t)³ × (2*t)`
at coupling `β ≥ 0` admit ANY exact `Z`-preserving coarse-graining / decimation representation
whose coarse effective log-partition functions equal `bulk + (kpLog w₁ Λ₁).re` and
`2 * bulk + (kpLog w₂ Λ₂).re` for perturbed `KPMargin` polymer systems (`kp_margin_additive_action_shift`)
whose sub-wrapping Möbius clusters match 2-to-1 up to `L_wrap` and clear `x_max < Real.log 2`.
Then literal pure 4D Wilson `wilsonPhysTransfer n n n β` unconditionally has volume-uniform
`TransferGap` and `SelectedSectorGap` for all `n ≥ 2 * s * t` — requiring NEITHER conditional
Hessian convexity NOR reflection positivity of the coarse effective action! -/
theorem wilson_transferGap_of_coarse_kp_marginal
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : Γ₂ → ℂ}
    {β c μ bulk x_max : ℝ} {s t L_wrap : ℕ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hβ : 0 ≤ β)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hM₁ : KPMargin supp₁ U₁ w₁ c μ) (hM₂ : KPMargin supp₂ U₂ w₂ c μ)
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂)
    (hZ₁ :
      have : NeZero (2 * s * t) := ⟨by nlinarith⟩
      have : NeZero t := ⟨by omega⟩
      Real.log (wilsonPartitionRect (2 * s * t) (2 * s * t) (2 * s * t) t β) =
        bulk + (kpLog supp₁ w₁ Λ₁).re)
    (hZ₂ :
      have : NeZero (2 * s * t) := ⟨by nlinarith⟩
      have : NeZero (2 * t) := ⟨by omega⟩
      Real.log (wilsonPartitionRect (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) β) =
        2 * bulk + (kpLog supp₂ w₂ Λ₂).re)
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L_wrap),
            kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A =
      (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L_wrap),
            kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A)
    (hclear : (2 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
      Real.exp (-(μ * (L_wrap : ℝ))) ≤ x_max) :
    (have : NeZero (2 * s * t) := ⟨by nlinarith⟩
     have : NeZero t := ⟨by omega⟩
     wilsonTwoBoxDefect (2 * s * t) t β ≤ x_max) ∧
    (∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by nlinarith⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (_hn : 2 * s * t ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by nlinarith⟩
      SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((s : ℝ) * (t : ℝ) * a_time))) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (2 * s * t) := ⟨by nlinarith⟩
  have hdec := kp_defect_exp_decay hM₁ hM₂ hΛ₁ hΛ₂ (2 : ℂ) (1 : ℂ) hmatch
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := by simp
  rw [hnorm2, hnorm1, one_mul, one_mul] at hdec
  have hPsi_eq : wilsonTwoBoxDefect (2 * s * t) t β =
      ((2 : ℂ) * kpLog supp₁ w₁ Λ₁ - kpLog supp₂ w₂ Λ₂).re := by
    have : NeZero (2 * t) := ⟨by omega⟩
    unfold wilsonTwoBoxDefect
    dsimp only at hZ₁ hZ₂ ⊢
    rw [hZ₁, hZ₂]
    simp [Complex.sub_re, Complex.mul_re]
    ring
  have hPsi : wilsonTwoBoxDefect (2 * s * t) t β ≤ x_max := by
    rw [hPsi_eq]
    exact ((Complex.re_le_norm _).trans hdec).trans hclear
  have hgap := wilson_transferGap_of_log2_threshold hs ht hβ hx_pos hx_lt hcontract hPsi
  exact ⟨hPsi, hgap.1, hgap.2⟩

end WilsonLog2Bridges

/-! ## 2. Lineage II: Exact Parity-Diagonal `S`-Star (`K_{2,2,2,2}`) Decimation on `ℤ⁴` -/

section ParityDiagSStarDecimation

/-- A site of the infinite 4D hypercubic lattice `ℤ⁴`. -/
abbrev SStarSite := Fin 4 → ℤ

/-- An unoriented link on `ℤ⁴`, canonically anchored at its lower endpoint `(x, μ)`. -/
abbrev SStarLink := SStarSite × Fin 4

/-- An unoriented plaquette on `ℤ⁴`, canonically anchored at `(x, μ, ν)` with `μ < ν`. -/
structure SStarPlaq where
  base : SStarSite
  μ : Fin 4
  ν : Fin 4
  hμν : μ < ν
  deriving DecidableEq

/-- The parity-diagonal sublattice `S = {x ∈ ℤ⁴ : x₀ ≡ x₁ ≡ x₂ ≡ x₃ (mod 2)}` (density `1/8`). -/
def isParityDiag (x : SStarSite) : Prop :=
  ∀ i j : Fin 4, x i % 2 = x j % 2

/-- Coordinate shift `x + δ * e_μ`. -/
def z4Shift (x : SStarSite) (μ : Fin 4) (δ : ℤ) : SStarSite :=
  fun k => if k = μ then x k + δ else x k

/-- A link `e = (b, μ)` belongs to the 8-link star of site `x` iff `x` is one of its two
endpoints `b` or `b + e_μ`. -/
def linkInStar (x : SStarSite) (e : SStarLink) : Prop :=
  x = e.1 ∨ x = z4Shift e.1 e.2 1

/-- A plaquette `P = (b, μ, ν)` belongs to the 24-plaquette star of site `x` iff `x` is one of
its four corners `{b, b + e_μ, b + e_ν, b + e_μ + e_ν}`. -/
def plaqInStar (x : SStarSite) (P : SStarPlaq) : Prop :=
  ∃ (a₁ a₂ : Bool),
    x = fun k => P.base k + (if k = P.μ ∧ a₁ then 1 else 0) + (if k = P.ν ∧ a₂ then 1 else 0)

/-- **Exact `S`-Star Link Disjointness on All of `ℤ⁴` (`sstar_links_disjoint`)**:
For any two distinct sites `x ≠ y` in `S`, their 8-link stars are 100% edge-disjoint! -/
theorem sstar_links_disjoint {x y : SStarSite}
    (hx : isParityDiag x) (hy : isParityDiag y) (e : SStarLink)
    (hxe : linkInStar x e) (hye : linkInStar y e) : x = y := by
  rcases e with ⟨b, μ⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := by
    fin_cases μ
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  rcases hxe with hx0 | hx1 <;> rcases hye with hy0 | hy1
  · exact hx0.trans hy0.symm
  · exfalso
    have h1 : y μ = x μ + 1 := by
      have hyμ : y μ = b μ + 1 := by simpa [z4Shift] using congrFun hy1 μ
      have hxμ : x μ = b μ := congrFun hx0 μ
      omega
    have h2 : y ν = x ν := by
      have hyν : y ν = b ν := by simpa [z4Shift, hν] using congrFun hy1 ν
      have hxν : x ν = b ν := congrFun hx0 ν
      omega
    have hpx := hx μ ν
    have hpy := hy μ ν
    omega
  · exfalso
    have h1 : x μ = y μ + 1 := by
      have hxμ : x μ = b μ + 1 := by simpa [z4Shift] using congrFun hx1 μ
      have hyμ : y μ = b μ := congrFun hy0 μ
      omega
    have h2 : x ν = y ν := by
      have hxν : x ν = b ν := by simpa [z4Shift, hν] using congrFun hx1 ν
      have hyν : y ν = b ν := congrFun hy0 ν
      omega
    have hpx := hx μ ν
    have hpy := hy μ ν
    omega
  · exact hx1.trans hy1.symm

/-- **Exact `S`-Star Plaquette Disjointness on All of `ℤ⁴` (`sstar_plaquettes_disjoint`)**:
For any two distinct sites `x ≠ y` in `S`, their 24-plaquette stars are 100% plaquette-disjoint! -/
theorem sstar_plaquettes_disjoint {x y : SStarSite}
    (hx : isParityDiag x) (hy : isParityDiag y) (P : SStarPlaq)
    (hxP : plaqInStar x P) (hyP : plaqInStar y P) : x = y := by
  rcases P with ⟨base, μ, ν, hμν⟩
  rcases hxP with ⟨a₁, a₂, rfl⟩
  rcases hyP with ⟨b₁, b₂, rfl⟩
  have hex : ∀ a b : Fin 4, a < b → ∃ ρ : Fin 4, ρ ≠ a ∧ ρ ≠ b := by decide
  obtain ⟨ρ, hρ1, hρ2⟩ := hex μ ν hμν
  have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
  have h1 : a₁ = b₁ := by
    have hpx := hx μ ρ
    have hpy := hy μ ρ
    simp only [hρ1, hρ2, hμ_ne_ν, false_and, true_and, ↓reduceIte, add_zero] at hpx hpy
    cases a₁ <;> cases b₁ <;> simp_all <;> omega
  have h2 : a₂ = b₂ := by
    have hpx := hx ν ρ
    have hpy := hy ν ρ
    simp only [hρ1, hρ2, hμ_ne_ν.symm, false_and, true_and, ↓reduceIte, add_zero] at hpx hpy
    cases a₂ <;> cases b₂ <;> simp_all <;> omega
  subst h1; subst h2; rfl

/-- **Exact 3-Cube Elimination Theorem on All of `ℤ⁴` (`sstar_kills_every_3cube`)**:
In EVERY elementary 3-cube `{base + ∑_{k ≠ drop} b_k e_k | b ∈ {0,1}³}` on `ℤ⁴`, there exists a
**unique** corner in `S` — hence 3 of its 6 plaquettes lie in an `S`-star and **zero 3-cubes
survive** `S`-star decimation! -/
theorem sstar_kills_every_3cube (base : SStarSite) (drop : Fin 4) :
    ∃! (bits : Fin 4 → Bool),
      bits drop = false ∧
      isParityDiag (fun k => base k + if bits k then 1 else 0) := by
  let p_fix : ℤ := base drop % 2
  let bits₀ : Fin 4 → Bool := fun k => decide (base k % 2 ≠ p_fix)
  refine ⟨bits₀, ⟨?_, ?_⟩, ?_⟩
  · simp [bits₀, p_fix]
  · intro i j
    have hi : (base i + if bits₀ i then 1 else 0) % 2 = p_fix := by
      dsimp only [bits₀, p_fix]
      by_cases h : base i % 2 = base drop % 2
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        omega
    have hj : (base j + if bits₀ j then 1 else 0) % 2 = p_fix := by
      dsimp only [bits₀, p_fix]
      by_cases h : base j % 2 = base drop % 2
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        omega
    rw [hi, hj]
  · intro bits ⟨hdrop, hdiag⟩
    funext k
    have hkd := hdiag k drop
    dsimp only at hkd
    rw [hdrop] at hkd
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hkd
    dsimp only [bits₀, p_fix]
    cases hb : bits k <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hkd
    · have : base k % 2 = base drop % 2 := hkd
      simp [this]
    · have : base k % 2 ≠ base drop % 2 := by omega
      simp [this]

/-- Periodic `2⁴` unit cell site type (`Fin 2` in each coordinate). -/
abbrev Cell2Site := Fin 4 → Fin 2

/-- Periodic `2⁴` parity-diagonal predicate `x ∈ S`. -/
def cell2InS (x : Cell2Site) : Bool :=
  (x 0 == x 1) && (x 1 == x 2) && (x 2 == x 3)

/-- Step `+e_μ (mod 2)` on the `2⁴` periodic cell. -/
def cell2Flip (x : Cell2Site) (μ : Fin 4) : Cell2Site :=
  fun k => if k = μ then (if x k = 0 then 1 else 0) else x k

/-- Whether link `(x, μ)` on `2⁴` touches `S` (`x ∈ S` or `x + e_μ ∈ S`). -/
def cell2LinkInS (e : Cell2Site × Fin 4) : Bool :=
  cell2InS e.1 || cell2InS (cell2Flip e.1 e.2)

/-- The 6 ordered plane pairs `μ < ν` in `Fin 4`. -/
def cell2Planes : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)

/-- Whether plaquette `(x, μ, ν)` on `2⁴` touches `S` (one of its 4 corners is in `S`). -/
def cell2PlaqInS (p : Cell2Site × (Fin 4 × Fin 4)) : Bool :=
  cell2InS p.1 ||
  cell2InS (cell2Flip p.1 p.2.1) ||
  cell2InS (cell2Flip p.1 p.2.2) ||
  cell2InS (cell2Flip (cell2Flip p.1 p.2.1) p.2.2)

/-- Whether plaquette `(x, μ, ν)` contains link `e = (y, ρ)` on the `2⁴` periodic cell. -/
def cell2PlaqHasLink (p : Cell2Site × (Fin 4 × Fin 4)) (e : Cell2Site × Fin 4) : Bool :=
  (e.2 == p.2.1 && (e.1 == p.1 || e.1 == cell2Flip p.1 p.2.2)) ||
  (e.2 == p.2.2 && (e.1 == p.1 || e.1 == cell2Flip p.1 p.2.1))

/-- **Exact `2⁴` Periodic Cell Census & Surviving Valence-4 Theorem
(`sstar_unit_cell_exact_counts`)**:
Kernel-verified on the periodic `2⁴` fundamental domain (hence every even torus `(2L)⁴`):
1. `|S| = 2` out of `16` sites (`1/8`),
2. `|E_S| = 16` out of `64` links (`1/4` decimated, `48` surviving),
3. `|P_S| = 48` out of `96` plaquettes (**exact `50%` plaquette partition!**),
4. Every surviving link (`¬ cell2LinkInS e`) belongs to **EXACTLY `4`** surviving plaquettes
   (down from `6`), and every surviving plaquette uses ONLY surviving links! -/
theorem sstar_unit_cell_exact_counts :
    (Finset.univ.filter (fun x : Cell2Site => cell2InS x = true)).card = 2 ∧
    (Finset.univ.filter (fun e : Cell2Site × Fin 4 => cell2LinkInS e = true)).card = 16 ∧
    ((Finset.univ.product cell2Planes).filter (fun p => cell2PlaqInS p = true)).card = 48 ∧
    ((Finset.univ.product cell2Planes).filter (fun p => cell2PlaqInS p = false)).card = 48 ∧
    (∀ e : Cell2Site × Fin 4, cell2LinkInS e = false →
      ((Finset.univ.product cell2Planes).filter
        (fun p => cell2PlaqInS p = false && cell2PlaqHasLink p e = true)).card = 4) := by
  decide

/-- The 8 star links around `x ∈ S`, indexed by `Fin 8` where `a / 2` is the axis `μ ∈ {0,1,2,3}`
and `a % 2` is the sign `±`. Two star links share a plaquette iff they lie along distinct axes:
this is the complete 4-partite graph `K_{2,2,2,2}` (1-skeleton of the 4D cross-polytope). -/
def k2222Adj (a b : Fin 8) : Bool := a.val / 2 != b.val / 2

/-- **Exact `K_{2,2,2,2}` Star Graph Structure (`sstar_K2222_graph_structure`)**:
Kernel-verified: `K_{2,2,2,2}` has `8` vertices, `24` undirected edges (`48` ordered), every
vertex has degree `6`, `32` triangles (`192` ordered), and zero edges between opposite pairs
`(2μ, 2μ+1)`. -/
theorem sstar_K2222_graph_structure :
    (∀ a : Fin 8, (Finset.univ.filter (fun b : Fin 8 => k2222Adj a b = true)).card = 6) ∧
    ((Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ k2222Adj p.1 p.2 = true)).card = 24) ∧
    ((Finset.univ.filter (fun t : Fin 8 × Fin 8 × Fin 8 =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      k2222Adj t.1 t.2.1 = true ∧ k2222Adj t.2.1 t.2.2 = true ∧ k2222Adj t.1 t.2.2 = true)).card = 32) ∧
    (∀ a b : Fin 8, a.val / 2 = b.val / 2 → k2222Adj a b = false) := by
  decide

end ParityDiagSStarDecimation

/-! ## 3. Literal Pure 4D Wilson `β = 2` Enclosures, Gate-1 Controls & Blocked `β_eff = 27/50` Headroom -/

section Beta2EnclosuresAndControls

private lemma evalPoly2R_nonneg_beta2 (p : List (ℕ × ℕ × ℕ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalPoly2R p x y := by
  induction p with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg hx p1)) (pow_nonneg hy p2)) ih

private lemma evalPoly2R_mono_beta2 (p : List (ℕ × ℕ × ℕ)) {x x' y y' : ℝ}
    (hx : 0 ≤ x) (hxx' : x ≤ x') (hy : 0 ≤ y) (hyy' : y ≤ y') :
    evalPoly2R p x y ≤ evalPoly2R p x' y' := by
  induction p with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    have h1 : (c : ℝ) * x ^ p1 * y ^ p2 ≤ (c : ℝ) * x' ^ p1 * y' ^ p2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxx' p1) (Nat.cast_nonneg c))
        (pow_le_pow_left₀ hy hyy' p2) (pow_nonneg hy p2)
        (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (hx.trans hxx') p1))
    exact add_le_add h1 ih

/-- **Literal Real Bessel & Character Ratio Enclosures at Pure 4D Wilson `β = 2`
(`literal_su2_u1_bessel_enclosures_beta2`)**:
At `β = 2`, `β / 2 = 1`, so `M = 6` partial sums certify to 5 digits:
- `u_{1/2}(2) = I₂(2)/I₁(2) ∈ (43312/100000, 43314/100000)` (`0.43312743`),
- `u₁(2) = I₃(2)/I₁(2) ∈ (13374/100000, 13375/100000)` (`0.13374515`),
- Gate-1 `U(1)`: `I₁(2)/I₀(2) ∈ (69777/100000, 69778/100000)` (`0.69777466`). -/
theorem literal_su2_u1_bessel_enclosures_beta2 :
    (43312 / 100000 : ℝ) < su2WilsonRatio 2 1 ∧ su2WilsonRatio 2 1 < (43314 / 100000 : ℝ) ∧
    (13374 / 100000 : ℝ) < su2WilsonRatio 2 2 ∧ su2WilsonRatio 2 2 < (13375 / 100000 : ℝ) ∧
    (69777 / 100000 : ℝ) < su2BesselI 1 2 / su2BesselI 0 2 ∧
    su2BesselI 1 2 / su2BesselI 0 2 < (69778 / 100000 : ℝ) := by
  have hb0 : (0 : ℝ) ≤ 2 := by norm_num
  have hI0_lo : (227958 / 100000 : ℝ) < su2BesselI 0 2 := by
    have h := su2BesselI_ge_besselSum 0 6 hb0
    have hnum : (227958 / 100000 : ℝ) < besselSum 0 6 2 := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI0_hi : su2BesselI 0 2 < (227959 / 100000 : ℝ) := by
    have h := su2BesselI_le_besselSum_add_two_term 0 6 hb0 (by norm_num)
    have hnum : besselSum 0 6 2 + 2 * besselTerm 0 6 2 < (227959 / 100000 : ℝ) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI1_lo : (159063 / 100000 : ℝ) < su2BesselI 1 2 := by
    have h := su2BesselI_ge_besselSum 1 6 hb0
    have hnum : (159063 / 100000 : ℝ) < besselSum 1 6 2 := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI1_hi : su2BesselI 1 2 < (159064 / 100000 : ℝ) := by
    have h := su2BesselI_le_besselSum_add_two_term 1 6 hb0 (by norm_num)
    have hnum : besselSum 1 6 2 + 2 * besselTerm 1 6 2 < (159064 / 100000 : ℝ) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI2_lo : (68894 / 100000 : ℝ) < su2BesselI 2 2 := by
    have h := su2BesselI_ge_besselSum 2 6 hb0
    have hnum : (68894 / 100000 : ℝ) < besselSum 2 6 2 := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI2_hi : su2BesselI 2 2 < (68895 / 100000 : ℝ) := by
    have h := su2BesselI_le_besselSum_add_two_term 2 6 hb0 (by norm_num)
    have hnum : besselSum 2 6 2 + 2 * besselTerm 2 6 2 < (68895 / 100000 : ℝ) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI3_lo : (212739 / 1000000 : ℝ) < su2BesselI 3 2 := by
    have h := su2BesselI_ge_besselSum 3 6 hb0
    have hnum : (212739 / 1000000 : ℝ) < besselSum 3 6 2 := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI3_hi : su2BesselI 3 2 < (21274 / 100000 : ℝ) := by
    have h := su2BesselI_le_besselSum_add_two_term 3 6 hb0 (by norm_num)
    have hnum : besselSum 3 6 2 + 2 * besselTerm 3 6 2 < (21274 / 100000 : ℝ) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI0_pos : 0 < su2BesselI 0 2 := by linarith
  have hI1_pos : 0 < su2BesselI 1 2 := by linarith
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [su2WilsonRatio_eq_besselI_div h2ne 1, su2WilsonRatio_eq_besselI_div h2ne 2]
  simp only [Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hI1_pos]; nlinarith
  · rw [div_lt_iff₀ hI1_pos]; nlinarith
  · rw [lt_div_iff₀ hI1_pos]; nlinarith
  · rw [div_lt_iff₀ hI1_pos]; nlinarith
  · rw [lt_div_iff₀ hI0_pos]; nlinarith
  · rw [div_lt_iff₀ hI0_pos]; nlinarith

private lemma u1BareStep_mono_beta2 {u u' : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
    (x y : ℝ × ℝ × ℝ) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1) (hx3 : 0 ≤ x.2.2)
    (h1 : x.1 ≤ y.1) (h2 : x.2.1 ≤ y.2.1) (h3 : x.2.2 ≤ y.2.2) :
    (u1BareStep u x).1 ≤ (u1BareStep u' y).1 ∧
    (u1BareStep u x).2.1 ≤ (u1BareStep u' y).2.1 ∧
    (u1BareStep u x).2.2 ≤ (u1BareStep u' y).2.2 := by
  have hup : ∀ k : ℕ, u ^ k ≤ u' ^ k := fun k => pow_le_pow_left₀ hu huu' k
  have hp30 : u1K3Poly0 u ≤ u1K3Poly0 u' := by unfold u1K3Poly0; linarith [hup 1, hup 2]
  have hp31 : u1K3Poly1 u ≤ u1K3Poly1 u' := by unfold u1K3Poly1; linarith [hup 1, hup 2, hup 3]
  have hp40 : u1K4Poly0 u ≤ u1K4Poly0 u' := by
    unfold u1K4Poly0; linarith [hup 1, hup 2, hup 3, hup 4, hup 5]
  have hp41 : u1K4Poly1 u ≤ u1K4Poly1 u' := by
    unfold u1K4Poly1; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp42 : u1K4Poly2 u ≤ u1K4Poly2 u' := by
    unfold u1K4Poly2; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp43 : u1K4Poly3 u ≤ u1K4Poly3 u' := by
    unfold u1K4Poly3; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp40_nn : 0 ≤ u1K4Poly0 u := by unfold u1K4Poly0; positivity
  have hp41_nn : 0 ≤ u1K4Poly1 u := by unfold u1K4Poly1; positivity
  have hp42_nn : 0 ≤ u1K4Poly2 u := by unfold u1K4Poly2; positivity
  have hp43_nn : 0 ≤ u1K4Poly3 u := by unfold u1K4Poly3; positivity
  have hp30_nn : 0 ≤ u1K3Poly0 u := by unfold u1K3Poly0; positivity
  have hp31_nn : 0 ≤ u1K3Poly1 u := by unfold u1K3Poly1; positivity
  unfold u1BareStep
  refine ⟨?_, ?_, ?_⟩
  · have hsum : u1K4Poly0 u + u1K4Poly1 u * x.2.1 + u1K4Poly2 u * x.2.1 ^ 2 + u1K4Poly3 u * x.2.1 ^ 3 ≤
        u1K4Poly0 u' + u1K4Poly1 u' * y.2.1 + u1K4Poly2 u' * y.2.1 ^ 2 + u1K4Poly3 u' * y.2.1 ^ 3 := by
      have hm1 := mul_le_mul hp41 h2 hx2 (hp41_nn.trans hp41)
      have hm2 := mul_le_mul hp42 (pow_le_pow_left₀ hx2 h2 2) (pow_nonneg hx2 2) (hp42_nn.trans hp42)
      have hm3 := mul_le_mul hp43 (pow_le_pow_left₀ hx2 h2 3) (pow_nonneg hx2 3) (hp43_nn.trans hp43)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.2.2 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.2.2 := by
      have hm := mul_le_mul hp31 h3 hx3 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.1 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.1 := by
      have hm := mul_le_mul hp31 h1 hx1 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)

/-- **Gate-1 Control: Unconditional 4D Wilson `U(1)` Divergence at `β = 2`
(`u1_l4_divergence_at_beta2`)**. -/
theorem u1_l4_divergence_at_beta2 :
    let u := su2BesselI 1 2 / su2BesselI 0 2
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) := by
  intro u
  set u102 := su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)
  have hu102_lo : (4534 / 10000 : ℝ) < u102 := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.1
  have hu102_hi : u102 < (4535 / 10000 : ℝ) := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.2
  have hu2_lo : (69777 / 100000 : ℝ) < u := literal_su2_u1_bessel_enclosures_beta2.2.2.2.2.1
  have hu102_nn : 0 ≤ u102 := by linarith
  have hu_le : u102 ≤ u := by linarith
  have hiter : ∀ n : ℕ,
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨h1, h2, h3, hl1, hl2, hl3⟩
      have hnn := u1BareStep_mono_beta2 le_rfl hu102_nn (0, 0, 0) ((u1BareStep u102)^[m] (0, 0, 0))
        le_rfl le_rfl le_rfl h1 h2 h3
      have h0eq : u1BareStep 0 (0, 0, 0) = (0, 0, 0) := by simp [u1BareStep]
      rw [h0eq] at hnn
      have hmon := u1BareStep_mono_beta2 hu102_nn hu_le _ _ h1 h2 h3 hl1 hl2 hl3
      simp only [Function.iterate_succ_apply']
      exact ⟨hnn.1, hnn.2.1, hnn.2.2, hmon.1, hmon.2.1, hmon.2.2⟩
  refine ⟨fun k => (u1_l4_divergence_at_102.1 k).trans (hiter (6 + k)).2.2.2.1, fun M => ?_⟩
  rcases u1_l4_divergence_at_102.2 M with ⟨n, hn⟩
  exact ⟨n, lt_of_lt_of_le hn (hiter n).2.2.2.1⟩

/-- **Gate-1 Control: Unconditional Global Failure of Haar-Matched Abelianized `SU(2)` at `β = 2`
(`abelianized_su2_global_failure_at_beta2`)**. -/
theorem abelianized_su2_global_failure_at_beta2 :
    let u12 := su2WilsonRatio 2 1
    let u1 := su2WilsonRatio 2 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) := by
  intro u12 u1 c4 c3 hc4 hc3 x2 obs
  set u12a := su2WilsonRatio (51 / 50) 1
  set u1a := su2WilsonRatio (51 / 50) 2
  have ha12_lo := literal_su2_u1_bessel_enclosures_102.1
  have ha12_hi := literal_su2_u1_bessel_enclosures_102.2.1
  have ha1_lo := literal_su2_u1_bessel_enclosures_102.2.2.1
  have ha1_hi := literal_su2_u1_bessel_enclosures_102.2.2.2.1
  have hb12_lo := literal_su2_u1_bessel_enclosures_beta2.1
  have hb1_lo := literal_su2_u1_bessel_enclosures_beta2.2.2.1
  have hu12a_nn : 0 ≤ u12a := by dsimp only [u12a]; linarith
  have hu1a_nn : 0 ≤ u1a := by dsimp only [u1a]; linarith
  have hu12_le : u12a ≤ u12 := by dsimp only [u12a, u12]; linarith
  have hu1_le : u1a ≤ u1 := by dsimp only [u1a, u1]; linarith
  have hstep_mono : ∀ x y : ℝ × ℝ × ℝ,
      0 ≤ x.1 → 0 ≤ x.2.1 → 0 ≤ x.2.2 →
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 →
      (0 ≤ (abBareStep u12a u1a c4 c3 x).1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.2 ∧
       (abBareStep u12a u1a c4 c3 x).1 ≤ (abBareStep u12 u1 c4 c3 y).1 ∧
       (abBareStep u12a u1a c4 c3 x).2.1 ≤ (abBareStep u12 u1 c4 c3 y).2.1 ∧
       (abBareStep u12a u1a c4 c3 x).2.2 ≤ (abBareStep u12 u1 c4 c3 y).2.2) := by
    intro x y hx1 hx2 hx3 hxy1 hxy2 hxy3
    dsimp only [abBareStep]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hv1_nn : 0 ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hv2_nn : 0 ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hv1_le : c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hv2_le : c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hu12_sq : u12a ^ 2 ≤ u12 ^ 2 := pow_le_pow_left₀ hu12a_nn hu12_le 2
    have hsp_nn : 0 ≤ ∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
        (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (evalPoly2R_nonneg_beta2 _ hw1_nn hw2_nn) (pow_nonneg hx2 r.val)
    have hsp_le :
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) * y.2.1 ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_beta2 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2 hxy2 r.val) (pow_nonneg hx2 r.val)
          (evalPoly2R_nonneg_beta2 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    have hv1s : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) ^ 2 ≤ (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) ^ 2 :=
      pow_le_pow_left₀ hv1_nn hv1_le 2
    have hv2s : (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤ (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 :=
      pow_le_pow_left₀ hv2_nn hv2_le 2
    have hvv : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ≤
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) :=
      mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
    have hc1_le :
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 := by linarith
    have hc1_nn : 0 ≤ 1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
        2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
        (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12a) hsp_nn, by positivity, by positivity, ?_, ?_, ?_⟩
    · exact mul_le_mul hu12_sq hsp_le hsp_nn (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy3 hx3 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy1 hx1 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
  set x2a := (abBareStep u12a u1a c4 c3)^[2] (0, 0, 0)
  have hs1 := hstep_mono (0, 0, 0) (0, 0, 0) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  have hs2 := hstep_mono _ _ hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2
  have hx2a_eq : x2a = abBareStep u12a u1a c4 c3 (abBareStep u12a u1a c4 c3 (0, 0, 0)) := rfl
  have hx2_eq : x2 = abBareStep u12 u1 c4 c3 (abBareStep u12 u1 c4 c3 (0, 0, 0)) := rfl
  have hx2a_nn1 : 0 ≤ x2a.1 := by rw [hx2a_eq]; exact hs2.1
  have hx2a_nn2 : 0 ≤ x2a.2.1 := by rw [hx2a_eq]; exact hs2.2.1
  have hx2a_nn3 : 0 ≤ x2a.2.2 := by rw [hx2a_eq]; exact hs2.2.2.1
  have hx2_le1 : x2a.1 ≤ x2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.1
  have hx2_le2 : x2a.2.1 ≤ x2.2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.1
  have hx2_le3 : x2a.2.2 ≤ x2.2.2 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.2
  set obsa := abBareObs u12a u1a c4 c3 x2a
  have hobs_le : obsa.1 ≤ obs.1 ∧ obsa.2.1 ≤ obs.2.1 ∧ obsa.2.2 ≤ obs.2.2 := by
    dsimp only [obsa, obs, abBareObs]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_beta2 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_beta2 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_beta2 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_beta2 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul hx2_le1 hx2_le3 hx2a_nn3 (hx2a_nn1.trans hx2_le1)
      linarith
  have hfail102 := abelianized_su2_global_failure_at_102 c4 c3 hc4 hc3
  have hmax_le : max obsa.1 (max obsa.2.1 obsa.2.2) ≤ max obs.1 (max obs.2.1 obs.2.2) :=
    max_le_max hobs_le.1 (max_le_max hobs_le.2.1 hobs_le.2.2)
  exact lt_of_lt_of_le hfail102 hmax_le

/-- **Strict `> 4.1×` Non-Abelian `K_{2,2,2,2}` Triangle Suppression at `β = 2`
(`sstar_triangle_nonabelian_suppression_beta2`)**:
At literal pure 4D Wilson `β = 2`, the leading `S`-star `K_{2,2,2,2}` 3-plaquette triangle
character weight satisfies `(u_{1/2}^{SU(2)}(2))³ < 82/1000` (`0.0813`) while Gate-1 `U(1)`
has `(u₁^{U(1)}(2))³ > 339/1000` (`0.3397`), a strict `> 4.1×` suppression! -/
theorem sstar_triangle_nonabelian_suppression_beta2 :
    (su2WilsonRatio 2 1) ^ 3 < (82 / 1000 : ℝ) ∧
    (339 / 1000 : ℝ) < (su2BesselI 1 2 / su2BesselI 0 2) ^ 3 ∧
    41 * (su2WilsonRatio 2 1) ^ 3 < 10 * (su2BesselI 1 2 / su2BesselI 0 2) ^ 3 := by
  have h1 := literal_su2_u1_bessel_enclosures_beta2
  have hsu2_nn : 0 ≤ su2WilsonRatio 2 1 := by linarith [h1.1]
  have hu1_nn : 0 ≤ su2BesselI 1 2 / su2BesselI 0 2 := by linarith [h1.2.2.2.2.1]
  have hsu2_cub : (su2WilsonRatio 2 1) ^ 3 < (43314 / 100000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1.2.1 hsu2_nn (by norm_num)
  have hu1_cub : (69777 / 100000 : ℝ) ^ 3 < (su2BesselI 1 2 / su2BesselI 0 2) ^ 3 :=
    pow_lt_pow_left₀ h1.2.2.2.2.1 (by norm_num) (by norm_num)
  refine ⟨by norm_num at hsu2_cub ⊢; linarith, by norm_num at hu1_cub ⊢; linarith, ?_⟩
  norm_num at hsu2_cub hu1_cub ⊢
  linarith

/-- **1-Step `APE1(0.30)` Blocked Target (`β_eff = 27/50 = 0.54`) Literal Bessel Enclosures &
Perturbed IR Basin Headroom (`blocked_beta054_ir_headroom_and_enclosures`)**:
Certifies both:
1. Exact literal Bessel enclosures at `β_eff = 27/50 = 0.54` (the matched 1-step `APE1(0.30)`
   2×-blocked target of pure 4D Wilson `β = 2`):
   `su2WilsonRatio (27/50) 1 < 1335/10000` (`0.13339`) and `su2WilsonRatio (27/50) 2 < 120/10000`
   (`0.01193`).
2. Exact rational perturbed-action headroom for `kp_margin_additive_action_shift`: with
   `ymcore`-certified margin `a_KP = 60/100`, pointwise plaquette shift `δ = 2/100`, and residual
   margin `a_rem = 58/100`, the non-local polymer perturbation radius `exp(58/100) - 1` strictly
   exceeds `78/100` (`78%`, over `150×` the `< 0.5%` measured `W(1,2)/W(1,1)²` & `neg_plaq`
   deviation of 1-step `APE1(0.30)` blocking at pure 4D Wilson `β = 2`). -/
theorem blocked_beta054_ir_headroom_and_enclosures :
    su2WilsonRatio (27 / 50) 1 < (1335 / 10000 : ℝ) ∧
    su2WilsonRatio (27 / 50) 2 < (120 / 10000 : ℝ) ∧
    (60 / 100 : ℝ) = 2 / 100 + 58 / 100 ∧
    (78 / 100 : ℝ) < Real.exp (58 / 100 : ℝ) - 1 := by
  have hb0 : (0 : ℝ) ≤ 27 / 50 := by norm_num
  have hI1_lo : (2799 / 10000 : ℝ) < su2BesselI 1 (27 / 50) := by
    have h := su2BesselI_ge_besselSum 1 4 hb0
    have hnum : (2799 / 10000 : ℝ) < besselSum 1 4 (27 / 50) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI2_hi : su2BesselI 2 (27 / 50) < (3736 / 100000 : ℝ) := by
    have h := su2BesselI_le_besselSum_add_two_term 2 4 hb0 (by norm_num)
    have hnum : besselSum 2 4 (27 / 50) + 2 * besselTerm 2 4 (27 / 50) < (3736 / 100000 : ℝ) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI3_hi : su2BesselI 3 (27 / 50) < (335 / 100000 : ℝ) := by
    have h := su2BesselI_le_besselSum_add_two_term 3 4 hb0 (by norm_num)
    have hnum : besselSum 3 4 (27 / 50) + 2 * besselTerm 3 4 (27 / 50) < (335 / 100000 : ℝ) := by
      unfold besselSum besselTerm; norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hI1_pos : 0 < su2BesselI 1 (27 / 50) := by linarith
  have hexp58 : (78 / 100 : ℝ) < Real.exp (58 / 100 : ℝ) - 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 58 / 100) 5
    have heval : ∑ n ∈ Finset.range 5, (58 / 100 : ℝ) ^ n / (n.factorial : ℝ) =
        1 + 58 / 100 + (58 / 100) ^ 2 / 2 + (58 / 100) ^ 3 / 6 + (58 / 100) ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [heval] at hsum
    norm_num at hsum ⊢; linarith
  have h54ne : (27 / 50 : ℝ) ≠ 0 := by norm_num
  rw [su2WilsonRatio_eq_besselI_div h54ne 1, su2WilsonRatio_eq_besselI_div h54ne 2]
  simp only [Nat.reduceAdd]
  refine ⟨?_, ?_, by norm_num, hexp58⟩
  · rw [div_lt_iff₀ hI1_pos]; nlinarith
  · rw [div_lt_iff₀ hI1_pos]; nlinarith

/-- **Honest Remaining Seam for Literal Pure 4D Wilson `SU(2)` at `β = 2`
(`Beta2CoarseKPMarginalCert`)**:
Explicitly isolates the single remaining open dynamical input required to close the all-volume
mass gap of literal pure 4D Wilson `SU(2)` at `β = 2` via our zero-conditional-Hessian
Lineage III → Lineage I bridge (`wilson_transferGap_of_coarse_kp_marginal`):
an exact `Z`-preserving coarse marginal of `wilsonPartitionRect` at `β = 2` on `(2*s*t)³ × t`
and `(2*s*t)³ × (2*t)` represented as a `KPMargin` perturbed polymer gas clearing `x_max < log 2`. -/
structure Beta2CoarseKPMarginalCert where
  s : ℕ
  t : ℕ
  L_wrap : ℕ
  hs : 2 ≤ s
  ht : 3 ≤ t
  V₁ : Type
  Γ₁ : Type
  V₂ : Type
  Γ₂ : Type
  [finV₁ : Fintype V₁]
  [decV₁ : DecidableEq V₁]
  [decΓ₁ : DecidableEq Γ₁]
  [finV₂ : Fintype V₂]
  [decV₂ : DecidableEq V₂]
  [decΓ₂ : DecidableEq Γ₂]
  supp₁ : Γ₁ → Finset V₁
  U₁ : Finset Γ₁
  Λ₁ : Finset Γ₁
  w₁ : Γ₁ → ℂ
  supp₂ : Γ₂ → Finset V₂
  U₂ : Finset Γ₂
  Λ₂ : Finset Γ₂
  w₂ : Γ₂ → ℂ
  c : ℝ
  μ : ℝ
  bulk : ℝ
  x_max : ℝ
  hx_pos : 0 < x_max
  hx_lt : x_max < Real.log 2
  hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max
  hM₁ : KPMargin supp₁ U₁ w₁ c μ
  hM₂ : KPMargin supp₂ U₂ w₂ c μ
  hΛ₁ : Λ₁ ⊆ U₁
  hΛ₂ : Λ₂ ⊆ U₂
  hZ₁ :
    have : NeZero (2 * s * t) := ⟨by nlinarith [hs, ht]⟩
    have : NeZero t := ⟨by omega⟩
    Real.log (wilsonPartitionRect (2 * s * t) (2 * s * t) (2 * s * t) t 2) =
      bulk + (kpLog supp₁ w₁ Λ₁).re
  hZ₂ :
    have : NeZero (2 * s * t) := ⟨by nlinarith [hs, ht]⟩
    have : NeZero (2 * t) := ⟨by omega⟩
    Real.log (wilsonPartitionRect (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) 2) =
      2 * bulk + (kpLog supp₂ w₂ Λ₂).re
  hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
    (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L_wrap),
          kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A =
    (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L_wrap),
          kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A
  hclear : (2 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
    Real.exp (-(μ * (L_wrap : ℝ))) ≤ x_max

attribute [instance] Beta2CoarseKPMarginalCert.finV₁ Beta2CoarseKPMarginalCert.decV₁
  Beta2CoarseKPMarginalCert.decΓ₁ Beta2CoarseKPMarginalCert.finV₂
  Beta2CoarseKPMarginalCert.decV₂ Beta2CoarseKPMarginalCert.decΓ₂

/-- **Master Pure 4D Wilson `β = 2` Lower-Bound Roadmap Synthesis
(`wilson_beta2_roadmap_master_bridge`)**:
Assembles all three lineages unconditionally at literal pure 4D Wilson `β = 2`:
1. Mandatory Gate-1 failure of 4D Wilson `U(1)` (diverges) and Abelianized `SU(2)` (fails
   globally for all `c4, c3 > 0`) at `β = 2`;
2. Strict `> 4.1×` non-Abelian `K_{2,2,2,2}` triangle suppression at `β = 2`, plus exact
   `S`-star 50% plaquette removal, valence `4`, and 100% 3-cube elimination on `ℤ⁴`;
3. Perturbed `β_eff = 27/50 = 0.54` IR basin non-local radius `exp(58/100) - 1 > 78/100`;
4. Conditional closure of literal pure 4D Wilson `wilsonPhysTransfer n n n 2` (`TransferGap` and
   all 7 `SelectedSectorGap` sectors for all `n ≥ 2 * cert.s * cert.t`) from ANY
   `cert : Beta2CoarseKPMarginalCert` (zero conditional Hessian convexity required!). -/
theorem wilson_beta2_roadmap_master_bridge :
    (∀ M : ℝ, ∃ n : ℕ,
      M < ((u1BareStep (su2BesselI 1 2 / su2BesselI 0 2))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio 2 1) (su2WilsonRatio 2 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio 2 1) (su2WilsonRatio 2 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    (41 * (su2WilsonRatio 2 1) ^ 3 < 10 * (su2BesselI 1 2 / su2BesselI 0 2) ^ 3) ∧
    ((78 / 100 : ℝ) < Real.exp (58 / 100 : ℝ) - 1) ∧
    (∀ (cert : Beta2CoarseKPMarginalCert) (n : ℕ) (_hn : 2 * cert.s * cert.t ≤ n) (a_time : ℝ),
      0 < a_time →
      have : NeZero n := ⟨by nlinarith [cert.hs, cert.ht]⟩
      TransferGap (wilsonPhysTransfer n n n 2) (wilsonPhysVac n n n 2)
        (wilsonTopEig n n n 2) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time)) ∧
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        SelectedSectorGap (wilsonPhysTransfer n n n 2) (fluxSector n n n e)
          (wilsonTopEig n n n 2) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time))) := by
  refine ⟨u1_l4_divergence_at_beta2.2, abelianized_su2_global_failure_at_beta2,
    sstar_triangle_nonabelian_suppression_beta2.2.2,
    blocked_beta054_ir_headroom_and_enclosures.2.2.2, ?_⟩
  intro cert n hn a_time ha
  have h := wilson_transferGap_of_coarse_kp_marginal cert.hs cert.ht (by norm_num : (0 : ℝ) ≤ 2)
    cert.hx_pos cert.hx_lt cert.hcontract cert.hM₁ cert.hM₂ cert.hΛ₁ cert.hΛ₂
    cert.hZ₁ cert.hZ₂ cert.hmatch cert.hclear
  exact ⟨h.2.1 n hn a_time ha, fun e he => h.2.2 n hn a_time ha e he⟩

end Beta2EnclosuresAndControls

end SU2Separation
