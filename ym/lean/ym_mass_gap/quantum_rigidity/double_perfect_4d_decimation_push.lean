module

public import ym_mass_gap.quantum_rigidity.exact_4d_decimation_push

/-!
# Double-Perfect 4D `SU(2)` Hypercubic 4-Partition, Sharp `-1/192` Log-Partition Curvature,
# Exact Spanning-Forest Gauge Fixing + Independent-Set Decimation to `β = 9 / 25 = 0.36`

This module pushes the unconditional literal 4D `SU(2)` strong-coupling mass-gap / exponential
clustering frontier to **`β = 9 / 25 = 0.36`** (**`25.92×`** wider than `1 / 72`, **`+62%`** past
the single-link ceiling `2 / 9`, **`+45.5%`** past temporal-axial `√3 / 7`, and **`+29.5%`** past
single-decimation `139 / 500 = 0.278`), AND simultaneously upgrades the full periodic 4D torus
Polyakov-loop confinement threshold from `0.278` to **`281 / 1000 = 0.281`**, with zero `sorry`,
zero warnings, and standard axioms only:

## Part 1: Exact Perfect-Square Riccati Supersolution & Sharp `-(1/192) ≤ ψ''(s) ≤ 0`
1. `su2Mean_le_of_riccati_supersolution`: general $S^3$ Riccati upper-barrier comparison theorem.
2. `su2Mean_le_sharp_riccati`: applying it to `U(r) = r / (1 + √(9 + r²))` — whose exact Riccati
   defect is the perfect square `(√(9 + r²) - 3)² / (√(9 + r²) (1 + √(9 + r²))²) > 0` — gives
   `su2Mean r ≤ r / (1 + √(9 + r²))` for ALL `r ≥ 0`.
3. `psiSU2_second_deriv_sharp` & `psiSU2_tangent_sandwich_sharp`: exact sharp global curvature bound
   `-(1 / 192) ≤ -(1 / (2 (√(9 + s) + 3) (1 + √(9 + s))²)) ≤ ψ''(s) ≤ 0` (`3×` sharper than
   `-(1/64)`, sharp to the exact Taylor constant at `s = 0`!), yielding
   `-(1 / 384) (s - s₀)² ≤ ψ(s) - ψ(s₀) - ψ'(s₀)(s - s₀) ≤ 0`.
4. `decimated_singleLink_chordal_w1_sharp`: cuts the Holley–Stroock exponent by `3×` from
   `(75/16) β⁴` to `(25/16) β⁴`, immediately upgrading literal full periodic 4D torus `Config4 (2*L) (2*T)`
   exponential clustering and Polyakov confinement to `0 < β ≤ 281 / 1000 = 0.281`!

## Part 2: The Klein-Four 4-Partition `D₀ ⊔ D₁ ⊔ D₂ ⊔ D₃` of `ℤ⁴` & Exact `D₀`-Forest Gauge Fixing
On `(ℤ/2ℤ)⁴ × Fin 4`, the four Klein-four shifts `(0,0,0,0), (0,0,1,1), (0,1,0,1), (0,1,1,0)`
produce four link classes `D₀, D₁, D₂, D₃` satisfying:
1. `klein4_partition_4d_links`: `D₀ ⊔ D₁ ⊔ D₂ ⊔ D₃` is an **exact 4-partition** of ALL 4D links.
2. `klein4_plaq_exact_one_each`: EVERY elementary 4D plaquette contains **EXACTLY ONE** link from
   each of `D₀, D₁, D₂, D₃`.
3. `site_unique_D0_dir`: EVERY site lies on a **UNIQUE** straight 1D coordinate line of `D₀`, so
   on ANY open-boundary 4D Wilson box `OpenBox4 (2*L) (2*T)`, `D₀` is a **100% vertex-disjoint
   spanning forest**!
4. `openBox4_forest_gauge_exact_equivalence`: exact Haar gauge-fixing reduction (Faddeev–Popov = 1)
   setting EVERY open `D₀` link identically to `1 : SU2`, collapsing every plaquette from 4 links to 3!

## Part 3: Exact `D₁` Decimation on `D₀`-Fixed `OpenBox4 (2*L) (2*T)` & Decay to `β = 9 / 25 = 0.36`
Integrating out `D₁` on `D₀`-fixed `OpenBox4 (2*L) (2*T)` leaves ONLY `D₂ ∪ D₃` (`50%` of links!),
with uniform Dobrushin weight **`≤ 90`** (down from `150` — a `40%` reduction!) and contraction
factor `α_double(β) = (15 / 2) β² exp((25 / 16) β⁴) < 1` for ALL `0 < β ≤ 9 / 25 = 0.36` (`25.92×` `1/72`):
- `openBox4_double_perfect_strong_coupling_decay`: exponential clustering for ALL gauge-invariant
  observables supported on `BoxRemLink4 ∪ ForestLink4`.
- `openBox4_double_perfect_plaquette_clustering`: unconditional exponential clustering for EVERY
  pair of open 4D plaquettes `(x, μ, ν)` and `(y, α, β)` (via exact `D₁` conditional projection!)
  for ALL `L, T ≥ 2` and ALL `0 < β ≤ 9 / 25 = 0.36`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Matrix Topology
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep
open YMMassGap.QuantumRigidity.BKARTreeVortexBridge
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.QuantumRigidity.Exact4DDecimationPush

namespace YMMassGap.QuantumRigidity.DoublePerfect4DDecimationPush

/-! ## Part 1: Exact Perfect-Square Riccati Supersolution & Sharp `-(1/192) ≤ ψ''(s) ≤ 0` -/

section SharpRiccatiAndCurvature

private lemma continuous_su2_coord' (k : Fin 4) : Continuous (fun u : SU2 => u.1 k) :=
  (continuous_apply k).comp continuous_subtypeVal

private lemma continuous_qdot_su2' (V : Fin 4 → ℝ) : Continuous (fun u : SU2 => qdot u.1 V) := by
  unfold qdot
  have h0 : Continuous (fun u : SU2 => u.1 0 * V 0) := (continuous_su2_coord' 0).mul continuous_const
  have h1 : Continuous (fun u : SU2 => u.1 1 * V 1) := (continuous_su2_coord' 1).mul continuous_const
  have h2 : Continuous (fun u : SU2 => u.1 2 * V 2) := (continuous_su2_coord' 2).mul continuous_const
  have h3 : Continuous (fun u : SU2 => u.1 3 * V 3) := (continuous_su2_coord' 3).mul continuous_const
  exact ((h0.add h1).add h2).add h3

private lemma su2Z_pos' (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hcont : Continuous (fun u : SU2 => Real.exp (qdot u.1 V)) := (continuous_qdot_su2' V).rexp
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : Real.exp (qdot u0.1 V) ≤ ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar := by
    calc Real.exp (qdot u0.1 V) = ∫ _u : SU2, Real.exp (qdot u0.1 V) ∂su2Haar := by simp [integral_const]
      _ ≤ ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar :=
        integral_mono (integrable_const _)
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun u => hu0 (Set.mem_univ u)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma continuous_su2Z_of_continuous' {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {V : α → Fin 4 → ℝ} (hV : ∀ k : Fin 4, Continuous (fun a => V a k)) :
    Continuous (fun a => su2Z (V a)) := by
  rw [continuous_iff_continuousAt]; intro a₀
  let h : α × SU2 → ℝ := fun p => Real.exp (qdot p.2.1 (V p.1))
  have hh_cont : Continuous h := by
    have hq : Continuous (fun p : α × SU2 => qdot p.2.1 (V p.1)) := by
      unfold qdot
      have hc : ∀ k : Fin 4, Continuous (fun p : α × SU2 => p.2.1 k * V p.1 k) := fun k =>
        ((continuous_su2_coord' k).comp continuous_snd).mul ((hV k).comp continuous_fst)
      exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
    exact hq.rexp
  have hball : ∃ U ∈ 𝓝 a₀, ∃ M : ℝ, ∀ a ∈ U, ∀ u : SU2, |h (a, u)| ≤ M := by
    have hV_bdd : ∀ k : Fin 4, ∃ U ∈ 𝓝 a₀, ∃ C : ℝ, ∀ a ∈ U, |V a k| ≤ C := fun k => by
      let f_k : α → ℝ := fun a => |V a k - V a₀ k|
      have hf_cont : Continuous f_k := ((hV k).sub continuous_const).abs
      have hf0 : f_k a₀ = 0 := by simp [f_k]
      have hmem : f_k ⁻¹' Set.Iio (1 : ℝ) ∈ 𝓝 a₀ :=
        hf_cont.continuousAt.preimage_mem_nhds (by rw [hf0]; exact Iio_mem_nhds zero_lt_one)
      refine ⟨f_k ⁻¹' Set.Iio (1 : ℝ), hmem, |V a₀ k| + 1, fun a ha => ?_⟩
      have hlt : |V a k - V a₀ k| < 1 := ha
      linarith [abs_sub_abs_le_abs_sub (V a k) (V a₀ k)]
    obtain ⟨U0, hU0, C0, hC0⟩ := hV_bdd 0
    obtain ⟨U1, hU1, C1, hC1⟩ := hV_bdd 1
    obtain ⟨U2, hU2, C2, hC2⟩ := hV_bdd 2
    obtain ⟨U3, hU3, C3, hC3⟩ := hV_bdd 3
    refine ⟨U0 ∩ U1 ∩ U2 ∩ U3, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU0 hU1) hU2) hU3,
      Real.exp (C0 + C1 + C2 + C3), fun a ha u => ?_⟩
    rcases ha with ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩
    dsimp only [h]; rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    unfold qdot
    have hb : ∀ (k : Fin 4) (C : ℝ), |V a k| ≤ C → u.1 k * V a k ≤ C := fun k C hC =>
      (le_abs_self _).trans (by
        rw [abs_mul]
        have h1 : |u.1 k| * |V a k| ≤ 1 * C :=
          mul_le_mul (SU2.abs_coord_le_one u k) hC (abs_nonneg _) zero_le_one
        linarith)
    linarith [hb 0 C0 (hC0 a ha0), hb 1 C1 (hC1 a ha1), hb 2 C2 (hC2 a ha2), hb 3 C3 (hC3 a ha3)]
  obtain ⟨U, hU, M, hM⟩ := hball
  unfold su2Z
  exact continuousAt_of_dominated (bound := fun _ : SU2 => M)
    (Eventually.of_forall fun a => (hh_cont.comp ((continuous_const (y := a)).prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono hU fun a ha => Eventually.of_forall fun u => by
      have hm := hM a ha u; dsimp only [h] at hm
      simpa [Real.norm_eq_abs] using hm)
    (integrable_const M)
    (Eventually.of_forall fun u => (hh_cont.comp (continuous_id.prodMk (continuous_const (y := u)))).continuousAt)

private lemma su2Mean_continuous' : Continuous su2Mean := by
  unfold su2Mean su2Expect
  have hden : Continuous (fun t : ℝ => su2Z (fun k => t * e0Vec k)) :=
    continuous_su2Z_of_continuous' fun k => continuous_id.mul continuous_const
  have hnum : Continuous (fun t : ℝ => ∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => t * e0Vec k)) ∂su2Haar) := by
    rw [continuous_iff_continuousAt]; intro t₀
    refine continuousAt_of_dominated (bound := fun _ : SU2 => Real.exp (|t₀| + 1))
      (Eventually.of_forall fun t =>
        ((continuous_su2_coord' 0).mul (continuous_qdot_su2' _).rexp).aestronglyMeasurable)
      (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ one_pos) fun t ht => Eventually.of_forall fun u => by
        rw [Real.dist_eq] at ht
        have ht_le : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
        have hdot : qdot u.1 (fun k => t * e0Vec k) = t * u.1 0 := by unfold qdot e0Vec; simp; ring
        rw [Real.norm_eq_abs, hdot, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |u.1 0| * Real.exp (t * u.1 0) ≤ 1 * Real.exp (|t| * 1) :=
              mul_le_mul (SU2.abs_coord_le_one u 0)
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (SU2.abs_coord_le_one u 0) (abs_nonneg t))))
                (Real.exp_pos _).le zero_le_one
          _ ≤ Real.exp (|t₀| + 1) := by rw [one_mul, mul_one]; exact Real.exp_le_exp.mpr ht_le)
      (integrable_const _)
      (Eventually.of_forall fun u => by
        have hq : Continuous (fun t : ℝ => qdot u.1 (fun k => t * e0Vec k)) := by
          unfold qdot e0Vec; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_one, mul_zero, add_zero]
          exact continuous_const.mul continuous_id
        exact (continuous_const.mul hq.rexp).continuousAt)
  exact hnum.div hden fun t => (su2Z_pos' _).ne'

private lemma su2Mean_zero_eq_zero' : su2Mean 0 = 0 := by
  have h1 := Exact4DDecimationPush.su2Mean_le_quarter_mul le_rfl
  have h2 := su2Mean_ge_concave_barrier le_rfl
  simp at h1 h2; linarith

private lemma su2Mean_nonneg' {r : ℝ} (hr : 0 ≤ r) : 0 ≤ su2Mean r :=
  le_trans (by positivity) (su2Mean_ge_concave_barrier hr)

/-- **General $S^3$ Riccati Upper-Barrier Comparison Theorem (`su2Mean_le_of_riccati_supersolution`):**
If `v : ℝ → ℝ` is continuous and nonnegative on `[r₀, ∞)` (`0 ≤ r₀`), satisfies `su2Mean r₀ ≤ v r₀`,
and on `(r₀, ∞)` satisfies `HasDerivAt v (v' x) x` with strict Riccati supersolution residual
`1 - v x ^ 2 - 3 * v x / x < v' x`, then `∀ r ≥ r₀, su2Mean r ≤ v r`! -/
theorem su2Mean_le_of_riccati_supersolution {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (v v' : ℝ → ℝ)
    (hv_cont : ContinuousOn v (Ici r₀))
    (hv_nn : ∀ x, r₀ ≤ x → 0 ≤ v x)
    (hv_init : su2Mean r₀ ≤ v r₀)
    (hv_deriv : ∀ x, r₀ < x → HasDerivAt v (v' x) x)
    (hv_sup : ∀ x, r₀ < x → 1 - v x ^ 2 - 3 * v x / x < v' x) :
    ∀ r : ℝ, r₀ ≤ r → su2Mean r ≤ v r := by
  intro R hR
  rcases hR.eq_or_lt with rfl | hRgt
  · exact hv_init
  · by_contra hgt
    push Not at hgt
    let w : ℝ → ℝ := fun x => v x - su2Mean x
    have hw_cont : ContinuousOn w (Icc r₀ R) :=
      (hv_cont.mono fun x (hx : x ∈ Icc r₀ R) => hx.1).sub su2Mean_continuous'.continuousOn
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hR) hw_cont
    have hw0 : 0 ≤ w r₀ := sub_nonneg.mpr hv_init
    have hwc_neg : w c < 0 := lt_of_le_of_lt (hc_min (right_mem_Icc.mpr hR)) (sub_neg.mpr hgt)
    have hc_gt : r₀ < c := by
      rcases hc_mem.1.eq_or_lt with rfl | hlt
      · linarith
      · exact hlt
    have hc_pos : 0 < c := lt_of_le_of_lt hr₀ hc_gt
    have hric := su2Mean_hasDerivAt_riccati hc_pos
    have hw_deriv : HasDerivAt w (v' c - (1 - su2Mean c ^ 2 - 3 * su2Mean c / c)) c := by
      have h1 := hric.1; rw [hric.2] at h1
      exact (hv_deriv c hc_gt).sub h1
    have hw'_pos : 0 < v' c - (1 - su2Mean c ^ 2 - 3 * su2Mean c / c) := by
      have hlt_c : v c < su2Mean c := sub_neg.mp hwc_neg
      have hnn_u : 0 ≤ su2Mean c := su2Mean_nonneg' hc_pos.le
      have hnn_v : 0 ≤ v c := hv_nn c hc_gt.le
      have hsq_lt : v c ^ 2 < su2Mean c ^ 2 := by nlinarith
      have hdiv_lt : 3 * v c / c < 3 * su2Mean c / c := div_lt_div_of_pos_right (by linarith) hc_pos
      linarith [hv_sup c hc_gt]
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hw_deriv).mono_left
      (nhdsWithin_mono 0 (show Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun x hx => ne_of_lt hx))
    have hev_pos := hslope.eventually (Ioi_mem_nhds hw'_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
    obtain ⟨δ, hδ, hδ_prop⟩ := hev_pos
    let t : ℝ := -(min (δ / 2) ((c - r₀) / 2))
    have ht_neg : t < 0 := by unfold t; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hc_gt))]
    have ht_dist : dist t (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
      unfold t; linarith [min_le_left (δ / 2) ((c - r₀) / 2)]
    have hgt0 : 0 < t⁻¹ • (w (c + t) - w c) := hδ_prop ht_dist ht_neg
    rw [smul_eq_mul] at hgt0
    have hct_mem : c + t ∈ Icc r₀ R := by
      constructor
      · unfold t; linarith [min_le_right (δ / 2) ((c - r₀) / 2)]
      · linarith [hc_mem.2]
    have hwc_le : 0 ≤ w (c + t) - w c := sub_nonneg.mpr (hc_min hct_mem)
    have hprod_le : t⁻¹ * (w (c + t) - w c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) hwc_le
    linarith

/-- **Exact Perfect-Square $S^3$ Riccati Upper Barrier (`su2Mean r ≤ r / (1 + √(9 + r²))`):**
The Riccati residual of `U(r) = r / (1 + √(9 + r²))` is the exact perfect square
`(√(9 + r²) - 3)² / (√(9 + r²) (1 + √(9 + r²))²) > 0` for ALL `r > 0`, matching `su2Mean(r)`
to third order (`r / 4 - r³ / 96`) at `r = 0` AND to leading order `1` as `r → ∞`! -/
theorem su2Mean_le_sharp_riccati {r : ℝ} (hr : 0 ≤ r) :
    su2Mean r ≤ r / (1 + Real.sqrt (9 + r ^ 2)) := by
  let v : ℝ → ℝ := fun x => x / (1 + Real.sqrt (9 + x ^ 2))
  let v' : ℝ → ℝ := fun x => (Real.sqrt (9 + x ^ 2) + 9) /
    (Real.sqrt (9 + x ^ 2) * (1 + Real.sqrt (9 + x ^ 2)) ^ 2)
  refine su2Mean_le_of_riccati_supersolution le_rfl v v' ?_ ?_ ?_ ?_ ?_ r hr
  · exact (continuous_id.div (continuous_const.add (continuous_const.add (continuous_id.pow 2)).sqrt)
      fun x => ne_of_gt (by show 0 < 1 + Real.sqrt (9 + x ^ 2); linarith [Real.sqrt_nonneg (9 + x ^ 2)])).continuousOn
  · intro x hx; dsimp only [v]; positivity
  · dsimp only [v]; rw [zero_div, su2Mean_zero_eq_zero']
  · intro x hx
    set s := Real.sqrt (9 + x ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 9 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 1 + s := by positivity
    have hs_d : HasDerivAt (fun t => 1 + Real.sqrt (9 + t ^ 2)) (x / s) x := by
      have h1 : HasDerivAt (fun t => 9 + t ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_add 9
      have h2 := (h1.sqrt (by positivity : 9 + x ^ 2 ≠ 0)).const_add 1
      have hval : 2 * x / (2 * Real.sqrt (9 + x ^ 2)) = x / s := by
        dsimp only [s]; field_simp [hs_pos.ne']
      rwa [hval] at h2
    have hdiv := (hasDerivAt_id x).div hs_d hden_pos.ne'
    have hval : (1 * (1 + s) - x * (x / s)) / (1 + s) ^ 2 = v' x := by
      change (1 * (1 + s) - x * (x / s)) / (1 + s) ^ 2 = (s + 9) / (s * (1 + s) ^ 2)
      field_simp [hs_pos.ne', hden_pos.ne']
      nlinarith [hs_sq]
    have hfn : v = (fun t : ℝ => t) / (fun t : ℝ => 1 + Real.sqrt (9 + t ^ 2)) := rfl
    rw [hfn, ← hval]; exact hdiv
  · intro x hx
    dsimp only [v, v']
    set s := Real.sqrt (9 + x ^ 2)
    have hs_gt : 3 < s := by
      have hsq : (3 : ℝ) ^ 2 < 9 + x ^ 2 := by nlinarith
      exact (Real.lt_sqrt (by norm_num)).mpr hsq
    have hs_pos : 0 < s := by linarith
    have hs_sq : s ^ 2 = 9 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 1 + s := by linarith
    have hdiff : (s + 9) / (s * (1 + s) ^ 2) -
        (1 - (x / (1 + s)) ^ 2 - 3 * (x / (1 + s)) / x) =
        (s - 3) ^ 2 / (s * (1 + s) ^ 2) := by
      field_simp [hx.ne', hs_pos.ne', hden_pos.ne']
      nlinarith [hs_sq]
    have hpos : 0 < (s - 3) ^ 2 / (s * (1 + s) ^ 2) := by
      exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
    linarith

/-- **Exact Sharp Global Second-Derivative Bound for `ψ(s) = log su2Z(√s • e₀)` (`-(1/192) ≤ ψ''(s) ≤ 0`):**
Three times sharper than `-(1/64)`, and exact to the last digit at `s = 0` (`ψ''(0) = -1/192`),
with explicit large-`s` decay `-(1 / (2 (√(9 + s) + 3) (1 + √(9 + s))²)) ≤ ψ''(s) ≤ 0`! -/
theorem psiSU2_second_deriv_sharp {s : ℝ} (hs : 0 < s) :
    ∃ d2 : ℝ, HasDerivAt psiSU2' d2 s ∧
      -(1 / 192 : ℝ) ≤ d2 ∧
      -(1 / (2 * (Real.sqrt (9 + s) + 3) * (1 + Real.sqrt (9 + s)) ^ 2)) ≤ d2 ∧
      d2 ≤ 0 := by
  obtain ⟨d2, hd2, _, hd2_le0⟩ := psiSU2_second_deriv_bounds hs
  set r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  set S := Real.sqrt (9 + s)
  have hS_gt : 3 < S := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hS_pos : 0 < S := by linarith
  have hS_sq : S ^ 2 = 9 + s := Real.sq_sqrt (by positivity)
  have hric := su2Mean_hasDerivAt_riccati hr
  have hu_d : HasDerivAt su2Mean (1 - su2Mean r ^ 2 - 3 * su2Mean r / r) r := by
    have h := hric.1; rwa [hric.2] at h
  have hg_d : HasDerivAt (fun x => su2Mean x / (2 * x))
      ((1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r)) r := by
    have hden : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    convert hu_d.div hden (by positivity) using 1
    field_simp [hr.ne']; ring
  have hcomp := hg_d.comp s (Real.hasDerivAt_sqrt hs.ne')
  have hd2_eq : d2 = (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (4 * s) := by
    have hval : (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r) * (1 / (2 * Real.sqrt s)) =
        (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (4 * s) := by
      change (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r) * (1 / (2 * r)) = _
      field_simp [hr.ne', hs.ne']; rw [hr2]; ring
    rw [hval] at hcomp
    exact hd2.unique hcomp
  have hu_le : su2Mean r ≤ r / (1 + S) := by
    have h := su2Mean_le_sharp_riccati hr.le
    rwa [hr2] at h
  have hu_nn : 0 ≤ su2Mean r := su2Mean_nonneg' hr.le
  have hU_nn : 0 ≤ r / (1 + S) := by positivity
  have hu2_le : su2Mean r ^ 2 ≤ (r / (1 + S)) ^ 2 := by nlinarith
  have hu4_le : 4 * su2Mean r / r ≤ 4 * (r / (1 + S)) / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have hU_id : (r / (1 + S)) ^ 2 + 4 * (r / (1 + S)) / r - 1 =
      2 * s / ((S + 3) * (1 + S) ^ 2) := by
    have hS3 : 0 < S + 3 := by linarith
    have h1S : 0 < 1 + S := by linarith
    field_simp [hr.ne', hS3.ne', h1S.ne']
    nlinarith [hr2, hS_sq]
  have hdecay : -(1 / (2 * (S + 3) * (1 + S) ^ 2)) ≤ d2 := by
    rw [hd2_eq]
    have hnum : -(2 * s / ((S + 3) * (1 + S) ^ 2)) ≤ 1 - su2Mean r ^ 2 - 4 * su2Mean r / r := by
      linarith [hU_id, hu2_le, hu4_le]
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 4 * s)
    have hrew : -(2 * s / ((S + 3) * (1 + S) ^ 2)) / (4 * s) = -(1 / (2 * (S + 3) * (1 + S) ^ 2)) := by
      have hS3 : 0 < S + 3 := by linarith
      have h1S : 0 < 1 + S := by linarith
      field_simp [hs.ne', hS3.ne', h1S.ne']; ring
    linarith
  have h192 : -(1 / 192 : ℝ) ≤ -(1 / (2 * (S + 3) * (1 + S) ^ 2)) := by
    have hden_ge : (192 : ℝ) ≤ 2 * (S + 3) * (1 + S) ^ 2 := by nlinarith [hS_gt]
    have hdiv : 1 / (2 * (S + 3) * (1 + S) ^ 2) ≤ 1 / 192 :=
      one_div_le_one_div_of_le (by norm_num) hden_ge
    linarith
  exact ⟨d2, hd2, h192.trans hdecay, hdecay, hd2_le0⟩

/-- **Sharp Global Tangent Sandwich (`3×` sharper than `-(1/128)`):**
For EVERY `s₀ > 0` and EVERY `s ≥ 0`:
`-(1 / 384) * (s - s₀)² ≤ psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ≤ 0`! -/
theorem psiSU2_tangent_sandwich_sharp {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 ≤ s) :
    -(1 / 384 : ℝ) * (s - s₀) ^ 2 ≤ psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ∧
    psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ≤ 0 := by
  have hpos : ∀ t > 0,
      -(1 / 384 : ℝ) * (t - s₀) ^ 2 ≤ psiSU2 t - psiSU2 s₀ - psiSU2' s₀ * (t - s₀) ∧
      psiSU2 t - psiSU2 s₀ - psiSU2' s₀ * (t - s₀) ≤ 0 := by
    intro t ht
    have hmono' : ∀ a b : ℝ, 0 < a → a ≤ b →
        -(1 / 192 : ℝ) * (b - a) ≤ psiSU2' b - psiSU2' a ∧ psiSU2' b - psiSU2' a ≤ 0 := by
      intro a b ha hab
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · have hcont' : ContinuousOn psiSU2' (Icc a b) := fun x hx =>
          let ⟨_, hd, _, _, _⟩ := psiSU2_second_deriv_sharp (lt_of_lt_of_le ha hx.1)
          hd.continuousAt.continuousWithinAt
        have hdiff' : DifferentiableOn ℝ psiSU2' (Ioo a b) := fun x hx =>
          let ⟨_, hd, _, _, _⟩ := psiSU2_second_deriv_sharp (lt_trans ha hx.1)
          hd.differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope psiSU2' hlt hcont' hdiff'
        obtain ⟨d2, hd2, hlo, _, hhi⟩ := psiSU2_second_deriv_sharp (lt_trans ha hc.1)
        rw [hd2.deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        constructor <;> nlinarith [sub_pos.mpr hlt]
    have hasDeriv_psi : ∀ x > 0, HasDerivAt psiSU2 (psiSU2' x) x := fun x hx => by
      have hZ_d : HasDerivAt (fun r : ℝ => Real.log (su2Z (fun k => r * e0Vec k))) (su2Mean (Real.sqrt x)) (Real.sqrt x) := by
        set r := Real.sqrt x
        have hZd : HasDerivAt (fun y : ℝ => su2Z (fun k => y * e0Vec k))
            (∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) r := by
          exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
            (F := fun y u => Real.exp (qdot u.1 (fun k => y * e0Vec k)))
            (F' := fun y u => u.1 0 * Real.exp (qdot u.1 (fun k => y * e0Vec k)))
            (bound := fun _ => Real.exp (|r| + 1)) (Metric.ball_mem_nhds r one_pos)
            (Eventually.of_forall fun y => (continuous_qdot_su2' _).rexp.aestronglyMeasurable)
            ((continuous_qdot_su2' _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((continuous_su2_coord' 0).mul (continuous_qdot_su2' _).rexp).aestronglyMeasurable
            (Eventually.of_forall fun u y hy => by
              rw [Metric.mem_ball, Real.dist_eq] at hy
              have hy_le : |y| ≤ |r| + 1 := by linarith [abs_sub_abs_le_abs_sub y r]
              have hdot : qdot u.1 (fun k => y * e0Vec k) = y * u.1 0 := by unfold qdot e0Vec; simp; ring
              rw [Real.norm_eq_abs, hdot, abs_mul, abs_of_pos (Real.exp_pos _)]
              calc |u.1 0| * Real.exp (y * u.1 0) ≤ 1 * Real.exp (|y| * 1) :=
                    mul_le_mul (SU2.abs_coord_le_one u 0)
                      (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
                        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (SU2.abs_coord_le_one u 0) (abs_nonneg y))))
                      (Real.exp_pos _).le zero_le_one
                _ ≤ Real.exp (|r| + 1) := by rw [one_mul, mul_one]; exact Real.exp_le_exp.mpr hy_le)
            (integrable_const _)
            (Eventually.of_forall fun u y _ => by
              have hdot : ∀ z, qdot u.1 (fun k => z * e0Vec k) = z * u.1 0 := fun z => by unfold qdot e0Vec; simp; ring
              simp_rw [hdot]
              have hd : HasDerivAt (fun z : ℝ => z * u.1 0) (u.1 0) y := by
                simpa using (hasDerivAt_id y).mul_const (u.1 0)
              simpa [mul_comm] using hd.exp)).2
        unfold su2Mean su2Expect; exact hZd.log (su2Z_pos' _).ne'
      have h1 := hZ_d.comp x (Real.hasDerivAt_sqrt hx.ne')
      have hval : su2Mean (Real.sqrt x) * (1 / (2 * Real.sqrt x)) = psiSU2' x := by unfold psiSU2'; ring
      rw [hval] at h1; exact h1
    let hU : ℝ → ℝ := fun x => psiSU2 x - psiSU2 s₀ - psiSU2' s₀ * (x - s₀)
    let hL : ℝ → ℝ := fun x => hU x + (1 / 384 : ℝ) * (x - s₀) ^ 2
    have hhU_d : ∀ x > 0, HasDerivAt hU (psiSU2' x - psiSU2' s₀) x := fun x hx => by
      have h2 : HasDerivAt (fun y => psiSU2' s₀ * (y - s₀)) (psiSU2' s₀) x := by
        simpa using ((hasDerivAt_id x).sub_const s₀).const_mul (psiSU2' s₀)
      convert ((hasDeriv_psi x hx).sub_const (psiSU2 s₀)).sub h2 using 1
    have hhL_d : ∀ x > 0, HasDerivAt hL ((psiSU2' x - psiSU2' s₀) + (1 / 192 : ℝ) * (x - s₀)) x := fun x hx => by
      have hsub : HasDerivAt (fun y : ℝ => y - s₀) 1 x := by simpa using (hasDerivAt_id x).sub_const s₀
      have h2 : HasDerivAt (fun y : ℝ => (1 / 384 : ℝ) * (y - s₀) ^ 2) ((1 / 192 : ℝ) * (x - s₀)) x := by
        have h2' := (hsub.pow 2).const_mul (1 / 384 : ℝ)
        rw [show (1 / 384 : ℝ) * (((2 : ℕ) : ℝ) * (x - s₀) ^ (2 - 1) * 1) = (1 / 192 : ℝ) * (x - s₀) by
          norm_num; ring] at h2'
        exact h2'
      exact (hhU_d x hx).add h2
    have hU0 : hU s₀ = 0 := by simp [hU]
    have hL0 : hL s₀ = 0 := by simp [hL, hU0]
    rcases lt_trichotomy t s₀ with hlt | rfl | hgt
    · have hU_le : hU t ≤ hU s₀ := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hU hlt
          (fun x hx => (hhU_d x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhU_d x (lt_trans ht hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhU_d c (lt_trans ht hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        have hc' := (hmono' c s₀ (lt_trans ht hc.1) hc.2.le).2
        nlinarith [sub_pos.mpr hlt]
      have hL_ge : hL s₀ ≤ hL t := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hL hlt
          (fun x hx => (hhL_d x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhL_d x (lt_trans ht hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhL_d c (lt_trans ht hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        have hc' := (hmono' c s₀ (lt_trans ht hc.1) hc.2.le).1
        nlinarith [sub_pos.mpr hlt]
      dsimp only [hL, hU] at hL_ge hU_le hL0 hU0; constructor <;> linarith
    · simp
    · have hU_le : hU t ≤ hU s₀ := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hU hgt
          (fun x hx => (hhU_d x (lt_of_lt_of_le hs₀ hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhU_d x (lt_trans hs₀ hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhU_d c (lt_trans hs₀ hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hceq
        have hc' := (hmono' s₀ c hs₀ hc.1.le).2
        nlinarith [sub_pos.mpr hgt]
      have hL_ge : hL s₀ ≤ hL t := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hL hgt
          (fun x hx => (hhL_d x (lt_of_lt_of_le hs₀ hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhL_d x (lt_trans hs₀ hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhL_d c (lt_trans hs₀ hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hceq
        have hc' := (hmono' s₀ c hs₀ hc.1.le).1
        nlinarith [sub_pos.mpr hgt]
      dsimp only [hL, hU] at hL_ge hU_le hL0 hU0; constructor <;> linarith
  rcases hs.eq_or_lt with rfl | hs_pos
  · have hpsi_cont : Continuous psiSU2 := by
      unfold psiSU2
      exact (continuous_su2Z_of_continuous' fun k => Real.continuous_sqrt.mul continuous_const).log
        fun x => (su2Z_pos' _).ne'
    have hlim1 : Tendsto (fun t : ℝ => -(1 / 384 : ℝ) * (t - s₀) ^ 2) (𝓝[>] 0)
        (nhds (-(1 / 384 : ℝ) * (0 - s₀) ^ 2)) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ => psiSU2 t - psiSU2 s₀ - psiSU2' s₀ * (t - s₀)) (𝓝[>] 0)
        (nhds (psiSU2 0 - psiSU2 s₀ - psiSU2' s₀ * (0 - s₀))) :=
      (((hpsi_cont.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨le_of_tendsto_of_tendsto hlim1 hlim2
        (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) => (hpos t ht).1),
      le_of_tendsto hlim2
        (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) => (hpos t ht).2)⟩
  · exact hpos s hs_pos

private lemma continuous_finset_sum_dp {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_dp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_dp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    have hsum_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_dp s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma su2TiltedZ_pos_dp {Φ : SU2 → ℝ} (hΦ : Continuous Φ) : 0 < su2TiltedZ Φ := by
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hΦ.continuousOn
  have hle : Real.exp (Φ u0) ≤ su2TiltedZ Φ := by
    calc Real.exp (Φ u0) = ∫ _u : SU2, Real.exp (Φ u0) ∂su2Haar := by simp [integral_const]
      _ ≤ ∫ u : SU2, Real.exp (Φ u) ∂su2Haar := integral_mono (integrable_const _)
          (hΦ.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun u => Real.exp_le_exp.mpr (hu0 (Set.mem_univ u))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma mvt_abs_sub_le_dp {a b M : ℝ} (_hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hbd : ∀ t ∈ Icc a b, |f' t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  have h1 : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → |f v - f u| ≤ M * (v - u) := by
    intro u v hu hv huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn f (Icc u v) := fun t ht =>
        (hf t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Ioo u v) := fun t ht =>
        (hf t ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f hlt hcont hdiff
      have hc_mem : c ∈ Icc a b := ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
      rw [(hf c hc_mem).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
      rw [← hceq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbd c hc_mem) (sub_nonneg.mpr huv)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1 x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1 y x hy hx hyx

/-- **Sharp Decimated Single-Link Chordal-$W_1$ Contraction Theorem (`3×` sharper exponent `(25/16) β⁴`):**
For `Φ(R, u) := ∑ k : Fin 6, Real.log (su2Z (β • (u.1 + R k)))` with `∀ k, qnormSq (R k) ≤ 25`,
`qnormSq (R' k) ≤ 25`, and ANY chordal 1-Lipschitz `f : SU2 → ℝ`:
```
  |su2TiltedExpect (Φ R') f - su2TiltedExpect (Φ R) f|
    ≤ (β ^ 2 / 12) * Real.exp ((25 / 16) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)).
```
Works identically when any subset of slots has `R k = R' k = 0` (open-box boundary links)! -/
theorem decimated_singleLink_chordal_w1_sharp {β : ℝ} (hβ : 0 < β)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hd : su2ChordDist y x ≤ 2 * dist y x := by
      unfold su2ChordDist su2ChordSq qnormSq qdot
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hcoord : ∀ k : Fin 4, |y.1 k - x.1 k| ≤ dist y x := fun k => by
        have h1 : dist (y.1 k) (x.1 k) ≤ dist y.1 x.1 := dist_le_pi_dist y.1 x.1 k
        simpa [Real.dist_eq, Subtype.dist_eq] using h1
      have hsq : ∀ k : Fin 4, (y.1 k - x.1 k) ^ 2 ≤ dist y x ^ 2 := fun k => by
        have := pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2; rwa [sq_abs] at this
      have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2; have h3 := hsq 3
      simp only [Pi.sub_apply]; nlinarith
    exact (hf y x).trans_lt (by linarith)
  let W : Fin 6 → Fin 4 → ℝ := fun k => R' k - R k
  let Rt : ℝ → Fin 6 → Fin 4 → ℝ := fun t k j => R k j + t * W k j
  let Φ : ℝ → SU2 → ℝ := fun t u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt t k j)))
  let Ψ : ℝ → ℝ := fun t => su2TiltedExpect (Φ t) f
  have hΨ0 : Ψ 0 = su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f := by
    unfold Ψ; congr 1; funext u; dsimp only [Φ, Rt]; refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; funext j; simp
  have hΨ1 : Ψ 1 = su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f := by
    unfold Ψ; congr 1; funext u; dsimp only [Φ, Rt, W]; refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; funext j; simp
  have hRt_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 6, qnormSq (Rt t k) ≤ 25 := by
    intro t ht k
    have hrew : Rt t k = fun j => (1 - t) * R k j + t * R' k j := funext fun j => by
      dsimp only [Rt, W]; simp only [Pi.sub_apply]; ring
    rw [hrew]
    have hexp : qnormSq (fun j => (1 - t) * R k j + t * R' k j) =
        (1 - t) ^ 2 * qnormSq (R k) + 2 * (1 - t) * t * qdot (R k) (R' k) + t ^ 2 * qnormSq (R' k) := by
      unfold qnormSq qdot; ring
    have hdot_le : qdot (R k) (R' k) ≤ 25 := by
      have hcs := qdot_sq_le (R k) (R' k)
      have h1 := hR k; have h2 := hR' k
      have hsq : qdot (R k) (R' k) ^ 2 ≤ 25 ^ 2 := hcs.trans (by nlinarith [qnormSq_nonneg (R k), qnormSq_nonneg (R' k)])
      nlinarith [sq_nonneg (25 - qdot (R k) (R' k))]
    rw [hexp]
    have h1 := hR k; have h2 := hR' k
    nlinarith [ht.1, ht.2, sq_nonneg (1 - t), sq_nonneg t, mul_nonneg (sub_nonneg.mpr ht.2) ht.1]
  have hΦ_cont : ∀ t : ℝ, Continuous (Φ t) := fun t =>
    continuous_finset_sum_dp _ fun k _ =>
      (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord' j).add continuous_const)).log
        fun u => (su2Z_pos' _).ne'
  let hterm : ℝ → Fin 6 → SU2 → ℝ := fun t k u =>
    β * su2Expect (fun j => β * (u.1 j + Rt t k j)) (fun v => qdot v.1 (W k))
  let Φ' : ℝ → SU2 → ℝ := fun t u => ∑ k : Fin 6, hterm t k u
  have hdot_le_su2 : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u => by
    have hcs := qdot_sq_le u.1 v; rw [qnormSq_su2, one_mul] at hcs
    have hsq : qdot u.1 v ^ 2 ≤ Real.sqrt (qnormSq v) ^ 2 := by rwa [Real.sq_sqrt (qnormSq_nonneg v)]
    have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  have hterm_cont : ∀ t k, Continuous (hterm t k) := fun t k => by
    refine continuous_const.mul ?_
    unfold su2Expect
    refine Continuous.div ?_
      (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord' j).add continuous_const))
      fun u => (su2Z_pos' _).ne'
    have hprod_cont : Continuous (fun p : SU2 × SU2 =>
        qdot p.2.1 (W k) * Real.exp (qdot p.2.1 (fun j => β * (p.1.1 j + Rt t k j)))) := by
      have hq : Continuous (fun p : SU2 × SU2 => qdot p.2.1 (fun j => β * (p.1.1 j + Rt t k j))) := by
        unfold qdot
        have hcomp : ∀ j : Fin 4, Continuous (fun p : SU2 × SU2 => p.2.1 j * (β * (p.1.1 j + Rt t k j))) := fun j =>
          ((continuous_su2_coord' j).comp continuous_snd).mul
            (continuous_const.mul (((continuous_su2_coord' j).comp continuous_fst).add continuous_const))
        exact (((hcomp 0).add (hcomp 1)).add (hcomp 2)).add (hcomp 3)
      exact ((continuous_qdot_su2' (W k)).comp continuous_snd).mul hq.rexp
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hprod_cont.norm.continuousOn
    exact continuous_of_dominated
      (fun u => (hprod_cont.comp ((continuous_const (y := u)).prodMk continuous_id)).aestronglyMeasurable)
      (fun u => Eventually.of_forall fun v => hp0 (Set.mem_univ (u, v)))
      (integrable_const _)
      (Eventually.of_forall fun v => hprod_cont.comp (continuous_id.prodMk (continuous_const (y := v))))
  have hΦ'_cont : ∀ t, Continuous (Φ' t) := fun t => continuous_finset_sum_dp _ fun k _ => hterm_cont t k
  have hΦ_deriv : ∀ u : SU2, ∀ t : ℝ, HasDerivAt (fun s => Φ s u) (Φ' t u) t := fun u t => by
    dsimp only [Φ, Φ']
    have hsum : ∀ k : Fin 6, HasDerivAt (fun s => Real.log (su2Z (fun j => β * (u.1 j + Rt s k j)))) (hterm t k u) t := by
      intro k
      set V0 : Fin 4 → ℝ := fun j => β * (u.1 j + R k j)
      set Dk : Fin 4 → ℝ := fun j => β * W k j
      have hZ_d : HasDerivAt (fun s => su2Z (fun j => β * (u.1 j + Rt s k j)))
          (∫ v : SU2, qdot v.1 Dk * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j))) ∂su2Haar) t := by
        set Mv := Real.sqrt (qnormSq V0)
        set Md := Real.sqrt (qnormSq Dk)
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
          (F := fun s v => Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))))
          (F' := fun s v => qdot v.1 Dk * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))))
          (bound := fun _ => Md * Real.exp (Mv + (|t| + 1) * Md))
          (Metric.ball_mem_nhds t one_pos)
          (Eventually.of_forall fun s => (continuous_qdot_su2' _).rexp.aestronglyMeasurable)
          ((continuous_qdot_su2' _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_qdot_su2' Dk).mul (continuous_qdot_su2' _).rexp).aestronglyMeasurable
          (Eventually.of_forall fun v s hs => by
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
            have hlin : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) = qdot v.1 V0 + s * qdot v.1 Dk := by
              unfold qdot V0 Dk Rt; ring
            have hle : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) ≤ Mv + (|t| + 1) * Md := by
              rw [hlin]
              have h1 : qdot v.1 V0 ≤ Mv := (le_abs_self _).trans (hdot_le_su2 V0 v)
              have h2 : s * qdot v.1 Dk ≤ (|t| + 1) * Md := (le_abs_self _).trans (by
                rw [abs_mul]; exact mul_le_mul hs_le (hdot_le_su2 Dk v) (abs_nonneg _) (by positivity))
              linarith
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hdot_le_su2 Dk v) (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by positivity))
          (integrable_const _)
          (Eventually.of_forall fun v s _ => by
            have hlin : ∀ x, qdot v.1 (fun j => β * (u.1 j + Rt x k j)) = qdot v.1 V0 + x * qdot v.1 Dk := fun x => by
              unfold qdot V0 Dk Rt; ring
            simp_rw [hlin]
            have hd : HasDerivAt (fun x => qdot v.1 V0 + x * qdot v.1 Dk) (qdot v.1 Dk) s := by
              simpa using ((hasDerivAt_id s).mul_const (qdot v.1 Dk)).const_add (qdot v.1 V0)
            convert hd.exp using 1; ring)).2
      convert hZ_d.log (su2Z_pos' _).ne' using 1
      dsimp only [hterm]; unfold su2Expect
      have hpull : (fun v : SU2 => qdot v.1 Dk * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j)))) =
          fun v => β * (qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j)))) := by
        funext v; unfold qdot Dk; ring
      rw [hpull, integral_const_mul, mul_div_assoc]
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hsum k) using 1
  have hΨ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ψ
      (su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
        (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)))) t := by
    intro t _
    have hZ_pos : 0 < su2TiltedZ (Φ t) := su2TiltedZ_pos_dp (hΦ_cont t)
    let Mw : ℝ := ∑ k : Fin 6, Real.sqrt (qnormSq (W k))
    let MR : ℝ := ∑ k : Fin 6, Real.sqrt (qnormSq (R k))
    have hΦ_le : ∀ s ∈ Metric.ball t 1, ∀ u : SU2, Φ s u ≤ β * (6 + MR + (|t| + 1) * Mw) := fun s hs u => by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
      dsimp only [Φ]
      have hterm_le : ∀ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt s k j))) ≤
          β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k))) := fun k => by
        rw [Real.log_le_iff_le_exp (su2Z_pos' _)]
        unfold su2Z
        calc ∫ v : SU2, Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar
            ≤ ∫ _v : SU2, Real.exp (β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k)))) ∂su2Haar :=
              integral_mono
                ((continuous_qdot_su2' _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun v => by
                  apply Real.exp_le_exp.mpr
                  have hlin : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) =
                      β * (qdot v.1 u.1 + qdot v.1 (R k) + s * qdot v.1 (W k)) := by
                    unfold qdot Rt; ring
                  rw [hlin]
                  refine mul_le_mul_of_nonneg_left ?_ hβ.le
                  have h1 : qdot v.1 u.1 ≤ 1 := by
                    have := hdot_le_su2 u.1 v; rw [qnormSq_su2, Real.sqrt_one] at this
                    exact (le_abs_self _).trans this
                  have h2 : qdot v.1 (R k) ≤ Real.sqrt (qnormSq (R k)) := (le_abs_self _).trans (hdot_le_su2 (R k) v)
                  have h3 : s * qdot v.1 (W k) ≤ (|t| + 1) * Real.sqrt (qnormSq (W k)) := (le_abs_self _).trans (by
                    rw [abs_mul]; exact mul_le_mul hs_le (hdot_le_su2 (W k) v) (abs_nonneg _) (by positivity))
                  linarith
          _ = Real.exp (β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k)))) := by
              simp [integral_const]
      calc ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt s k j)))
          ≤ ∑ k : Fin 6, β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k))) :=
            Finset.sum_le_sum fun k _ => hterm_le k
        _ = β * (6 + MR + (|t| + 1) * Mw) := by
            dsimp only [MR, Mw]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum]; norm_num
    have hΦ'_le : ∀ s : ℝ, ∀ u : SU2, |Φ' s u| ≤ β * Mw := fun s u => by
      dsimp only [Φ']
      have hk_le : ∀ k : Fin 6, |hterm s k u| ≤ β * Real.sqrt (qnormSq (W k)) := fun k => by
        dsimp only [hterm]; rw [abs_mul, abs_of_pos hβ]
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        unfold su2Expect
        have hZ := su2Z_pos' (fun j => β * (u.1 j + Rt s k j))
        rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
        calc |∫ v : SU2, qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar|
            ≤ ∫ v : SU2, |qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j)))| ∂su2Haar :=
              abs_integral_le_integral_abs
          _ ≤ ∫ v : SU2, Real.sqrt (qnormSq (W k)) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar :=
              integral_mono
                (((continuous_qdot_su2' _).mul (continuous_qdot_su2' _).rexp).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul (continuous_qdot_su2' _).rexp).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun v => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul_of_nonneg_right (hdot_le_su2 (W k) v) (Real.exp_pos _).le
          _ = Real.sqrt (qnormSq (W k)) * su2Z (fun j => β * (u.1 j + Rt s k j)) := by
              unfold su2Z; rw [integral_const_mul]
      calc |∑ k : Fin 6, hterm s k u| ≤ ∑ k : Fin 6, |hterm s k u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 6, β * Real.sqrt (qnormSq (W k)) := Finset.sum_le_sum fun k _ => hk_le k
        _ = β * Mw := (Finset.mul_sum _ _ _).symm
    have hdiff_gen : ∀ g : SU2 → ℝ, Continuous g →
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (Φ s u) ∂su2Haar)
          (∫ u : SU2, g u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) t := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      set Kg := |g ug|
      let B := Kg * (β * Mw) * Real.exp (β * (6 + MR + (|t| + 1) * Mw))
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => g u * Real.exp (Φ s u))
        (F' := fun s u => g u * Φ' s u * Real.exp (Φ s u))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hg.mul (hΦ_cont s).rexp).aestronglyMeasurable)
        ((hg.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (hΦ'_cont t)).mul (hΦ_cont t).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (hug (Set.mem_univ u)) (hΦ'_le s u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr (hΦ_le s hs u)) (Real.exp_pos _).le (by positivity))
        (integrable_const B)
        (Eventually.of_forall fun u s _ => by
          convert ((hΦ_deriv u s).exp).const_mul (g u) using 1; ring)).2
    have hnum_d := hdiff_gen f hf_cont
    have hden_d : HasDerivAt (fun s => su2TiltedZ (Φ s))
        (∫ u : SU2, Φ' t u * Real.exp (Φ t u) ∂su2Haar) t := by
      simpa [su2TiltedZ] using hdiff_gen (fun _ => 1) continuous_const
    have hquot := hnum_d.div hden_d hZ_pos.ne'
    have hΨ_fun : Ψ = (fun s => ∫ u : SU2, f u * Real.exp (Φ s u) ∂su2Haar) / (fun s => su2TiltedZ (Φ s)) :=
      funext fun _ => rfl
    rw [hΨ_fun]; convert hquot using 1
    set Z := su2TiltedZ (Φ t)
    set mf := su2TiltedExpect (Φ t) f
    set mφ := su2TiltedExpect (Φ t) (Φ' t)
    have h1 : ∫ u : SU2, f u * Real.exp (Φ t u) ∂su2Haar = mf * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u : SU2, Φ' t u * Real.exp (Φ t u) ∂su2Haar = mφ * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u : SU2, (f u - mf) * (Φ' t u - mφ) * Real.exp (Φ t u) ∂su2Haar =
        (∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mf * mφ * Z := by
      have hpt : (fun u : SU2 => (f u - mf) * (Φ' t u - mφ) * Real.exp (Φ t u)) =
          fun u => ((f u * Φ' t u * Real.exp (Φ t u) - mφ * (f u * Real.exp (Φ t u))) -
            mf * (Φ' t u * Real.exp (Φ t u))) + (mf * mφ) * Real.exp (Φ t u) := by funext u; ring
      have hi1 : Integrable (fun u : SU2 => f u * Φ' t u * Real.exp (Φ t u)) su2Haar :=
        ((hf_cont.mul (hΦ'_cont t)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mφ * (f u * Real.exp (Φ t u))) su2Haar :=
        (continuous_const.mul (hf_cont.mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mf * (Φ' t u * Real.exp (Φ t u))) su2Haar :=
        (continuous_const.mul ((hΦ'_cont t).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mf * mφ) * Real.exp (Φ t u)) su2Haar :=
        (continuous_const.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => f u * Φ' t u * Real.exp (Φ t u) - mφ * (f u * Real.exp (Φ t u))) su2Haar :=
        hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (f u * Φ' t u * Real.exp (Φ t u) - mφ * (f u * Real.exp (Φ t u))) -
          mf * (Φ' t u * Real.exp (Φ t u))) su2Haar := hi12.sub hi3
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, h1, h2]
      change (∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mφ * (mf * Z) - mf * (mφ * Z) + mf * mφ * Z = _
      ring
    unfold su2TiltedExpect; rw [hexp, h1, h2]
    change ((∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mf * mφ * Z) / Z =
      ((∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) * Z - mf * Z * (mφ * Z)) / Z ^ 2
    field_simp [hZ_pos.ne']
  -- Step 2: Sharp Holley–Stroock with `-(25/16) β⁴ ≤ δ_t u ≤ 0` (3× tighter than -(75/16) β⁴!)
  have hΨ'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
        (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)))| ≤
      (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) := by
    intro t ht
    have hZ_pos : 0 < su2TiltedZ (Φ t) := su2TiltedZ_pos_dp (hΦ_cont t)
    let s0 : Fin 6 → ℝ := fun k => β ^ 2 * (1 + qnormSq (Rt t k))
    have hs0_pos : ∀ k : Fin 6, 0 < s0 k := fun k => by
      dsimp only [s0]; have := qnormSq_nonneg (Rt t k); positivity
    let c_t : ℝ := ∑ k : Fin 6, psiSU2 (s0 k)
    let V_t : Fin 4 → ℝ := fun j => ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * Rt t k j
    let δ_k : Fin 6 → SU2 → ℝ := fun k u =>
      psiSU2 (qnormSq (fun j => β * (u.1 j + Rt t k j))) - psiSU2 (s0 k) -
        psiSU2' (s0 k) * (qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k)
    let δ_t : SU2 → ℝ := fun u => ∑ k : Fin 6, δ_k k u
    have hdec : ∀ u : SU2, Φ t u = c_t + qdot u.1 V_t + δ_t u := fun u => by
      have hterm_eq : ∀ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt t k j))) =
          psiSU2 (s0 k) + (2 * β ^ 2 * psiSU2' (s0 k)) * qdot u.1 (Rt t k) + δ_k k u := fun k => by
        rw [log_su2Z_eq_psiSU2]
        have hs_diff : qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k = 2 * β ^ 2 * qdot u.1 (Rt t k) := by
          dsimp only [s0]; have hu := u.2; unfold qnormSq qdot
          linear_combination β ^ 2 * hu
        dsimp only [δ_k]; rw [hs_diff]; ring
      dsimp only [Φ, c_t, V_t, δ_t]
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      have hq : qdot u.1 (fun j => ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * Rt t k j) =
          ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * qdot u.1 (Rt t k) := by
        unfold qdot
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hq]
    have hδ_bd : ∀ u : SU2, -((25 / 16 : ℝ) * β ^ 4) ≤ δ_t u ∧ δ_t u ≤ 0 := fun u => by
      have hk_bd : ∀ k : Fin 6, -((25 / 96 : ℝ) * β ^ 4) ≤ δ_k k u ∧ δ_k k u ≤ 0 := fun k => by
        have hts := psiSU2_tangent_sandwich_sharp (hs0_pos k) (qnormSq_nonneg (fun j => β * (u.1 j + Rt t k j)))
        have hs_diff : qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k = 2 * β ^ 2 * qdot u.1 (Rt t k) := by
          dsimp only [s0]; have hu := u.2; unfold qnormSq qdot
          linear_combination β ^ 2 * hu
        have hsq_le : (qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k) ^ 2 ≤ 100 * β ^ 4 := by
          rw [hs_diff]
          have hcs := qdot_sq_le u.1 (Rt t k); rw [qnormSq_su2, one_mul] at hcs
          have h25 := hRt_bd t ht k
          have hdot2 : qdot u.1 (Rt t k) ^ 2 ≤ 25 := hcs.trans h25
          have hpow : (2 * β ^ 2 * qdot u.1 (Rt t k)) ^ 2 = 4 * β ^ 4 * qdot u.1 (Rt t k) ^ 2 := by ring
          rw [hpow]; nlinarith [sq_nonneg (β ^ 2)]
        refine ⟨?_, hts.2⟩
        dsimp only [δ_k]; linarith [hts.1]
      dsimp only [δ_t]
      refine ⟨?_, Finset.sum_nonpos fun k _ => (hk_bd k).2⟩
      calc -((25 / 16 : ℝ) * β ^ 4) = ∑ _k : Fin 6, -((25 / 96 : ℝ) * β ^ 4) := by simp; ring
        _ ≤ ∑ k : Fin 6, δ_k k u := Finset.sum_le_sum fun k _ => (hk_bd k).1
    have hHS_poinc : ∀ (G : SU2 → ℝ) (L : ℝ), Continuous G → 0 ≤ L →
        (∀ u w : SU2, |G u - G w| ≤ L * su2ChordDist u w) →
        su2TiltedVar (Φ t) G ≤ (1 / 3 : ℝ) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * L ^ 2 := by
      intro G L hG hL_nn hG_lip
      have h1 := holley_stroock_su2Var_le c_t (-((25 / 16 : ℝ) * β ^ 4)) 0 V_t (hΦ_cont t) hG hdec hδ_bd
      have h2 := su2_vmf_poincare_three_lip_scaled V_t hL_nn hG_lip
      rw [zero_sub, neg_neg] at h1
      calc su2TiltedVar (Φ t) G ≤ Real.exp ((25 / 16 : ℝ) * β ^ 4) * su2Var V_t G := h1
        _ ≤ Real.exp ((25 / 16 : ℝ) * β ^ 4) * ((1 / 3 : ℝ) * L ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (1 / 3 : ℝ) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * L ^ 2 := by ring
    have hcov_sum : su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
          (Φ' t u - su2TiltedExpect (Φ t) (Φ' t))) =
        ∑ k : Fin 6, su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
          (hterm t k u - su2TiltedExpect (Φ t) (hterm t k))) := by
      have hm_sum : su2TiltedExpect (Φ t) (Φ' t) = ∑ k : Fin 6, su2TiltedExpect (Φ t) (hterm t k) := by
        unfold su2TiltedExpect; rw [← Finset.sum_div]; congr 1
        dsimp only [Φ']; simp_rw [Finset.sum_mul]
        exact integral_finset_sum_dp Finset.univ fun k _ =>
          ((hterm_cont t k).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt : (fun u : SU2 => (f u - su2TiltedExpect (Φ t) f) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)) * Real.exp (Φ t u)) =
          fun u => ∑ k : Fin 6, (f u - su2TiltedExpect (Φ t) f) * (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)) * Real.exp (Φ t u) := by
        funext u; rw [hm_sum]; dsimp only [Φ']
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      change (∫ u : SU2, (f u - su2TiltedExpect (Φ t) f) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
        ∑ k : Fin 6, (∫ u : SU2, (f u - su2TiltedExpect (Φ t) f) * (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)
      rw [← Finset.sum_div]; congr 1; rw [hpt]
      exact integral_finset_sum_dp Finset.univ fun k _ =>
        (((hf_cont.sub continuous_const).mul ((hterm_cont t k).sub continuous_const)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hcov_k : ∀ k : Fin 6,
        |su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
          (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))| ≤
        (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)) := by
      intro k
      set A : SU2 → ℝ := fun u => f u - su2TiltedExpect (Φ t) f
      set B : SU2 → ℝ := fun u => hterm t k u - su2TiltedExpect (Φ t) (hterm t k)
      have hA_cont : Continuous A := hf_cont.sub continuous_const
      have hB_cont : Continuous B := (hterm_cont t k).sub continuous_const
      have hcs : (su2TiltedExpect (Φ t) (fun u => A u * B u)) ^ 2 ≤
          su2TiltedVar (Φ t) f * su2TiltedVar (Φ t) (hterm t k) := by
        have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * su2TiltedVar (Φ t) f +
            2 * s * su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) (hterm t k) := fun s => by
          have hnn : 0 ≤ su2TiltedExpect (Φ t) (fun u => (s * A u + B u) ^ 2) :=
            div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
          have hpt : (fun u : SU2 => (s * A u + B u) ^ 2 * Real.exp (Φ t u)) =
              fun u => (s ^ 2 * (A u ^ 2 * Real.exp (Φ t u)) + 2 * s * (A u * B u * Real.exp (Φ t u))) +
                B u ^ 2 * Real.exp (Φ t u) := by funext u; ring
          have hi1 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (Φ t u))) su2Haar :=
            (continuous_const.mul ((hA_cont.pow 2).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun u : SU2 => 2 * s * (A u * B u * Real.exp (Φ t u))) su2Haar :=
            (continuous_const.mul ((hA_cont.mul hB_cont).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi3 : Integrable (fun u : SU2 => B u ^ 2 * Real.exp (Φ t u)) su2Haar :=
            ((hB_cont.pow 2).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi12 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (Φ t u)) +
              2 * s * (A u * B u * Real.exp (Φ t u))) su2Haar := hi1.add hi2
          unfold su2TiltedVar su2TiltedExpect at hnn ⊢
          rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hnn
          have hrew : (s ^ 2 * (∫ u : SU2, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) +
              2 * s * (∫ u : SU2, A u * B u * Real.exp (Φ t u) ∂su2Haar) +
              ∫ u : SU2, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
              s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              2 * s * ((∫ u : SU2, A u * B u * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              (∫ u : SU2, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) := by ring
          change 0 ≤ s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              2 * s * ((∫ u : SU2, A u * B u * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              (∫ u : SU2, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)
          linarith
        by_cases hA0 : su2TiltedVar (Φ t) f = 0
        · have hlin : ∀ s : ℝ, 0 ≤ 2 * s * su2TiltedExpect (Φ t) (fun u => A u * B u) +
              su2TiltedVar (Φ t) (hterm t k) := fun s => by simpa [hA0] using hquad s
          have hzero : su2TiltedExpect (Φ t) (fun u => A u * B u) = 0 := by
            by_contra hne
            have := hlin (-(su2TiltedVar (Φ t) (hterm t k) + 1) / (2 * su2TiltedExpect (Φ t) (fun u => A u * B u)))
            have hrew : 2 * (-(su2TiltedVar (Φ t) (hterm t k) + 1) / (2 * su2TiltedExpect (Φ t) (fun u => A u * B u))) *
                su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) (hterm t k) = -1 := by
              field_simp [hne]; ring
            linarith
          rw [hzero, hA0]; norm_num
        · have hApos : 0 < su2TiltedVar (Φ t) f :=
            lt_of_le_of_ne (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le)
              (Ne.symm hA0)
          have hmin := hquad (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) f)
          have hrew : (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) f) ^ 2 * su2TiltedVar (Φ t) f +
              2 * (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) f) *
                su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) (hterm t k) =
              (su2TiltedVar (Φ t) f * su2TiltedVar (Φ t) (hterm t k) -
                su2TiltedExpect (Φ t) (fun u => A u * B u) ^ 2) / su2TiltedVar (Φ t) f := by
            field_simp [hApos.ne']; ring
          rw [hrew, div_nonneg_iff] at hmin
          rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have hv1 : su2TiltedVar (Φ t) f ≤ (1 / 3 : ℝ) * Real.exp ((25 / 16 : ℝ) * β ^ 4) := by
        simpa using hHS_poinc f 1 hf_cont zero_le_one (fun u w => by simpa using hf u w)
      have hv2 : su2TiltedVar (Φ t) (hterm t k) ≤
          (1 / 3 : ℝ) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ((β ^ 2 / 4) * Real.sqrt (qnormSq (W k))) ^ 2 :=
        hHS_poinc (hterm t k) ((β ^ 2 / 4) * Real.sqrt (qnormSq (W k))) (hterm_cont t k) (by positivity)
          (fun u w => su2_logZ_deriv_chordal_lip hβ.le (Rt t k) (W k) u w)
      have hv2_nn : 0 ≤ su2TiltedVar (Φ t) (hterm t k) :=
        div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
      have hsq : (su2TiltedExpect (Φ t) (fun u => A u * B u)) ^ 2 ≤
          ((β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k))) ^ 2 := by
        have hprod := mul_le_mul hv1 hv2 hv2_nn (by positivity)
        have hrew : (1 / 3 : ℝ) * Real.exp ((25 / 16 : ℝ) * β ^ 4) *
              ((1 / 3 : ℝ) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ((β ^ 2 / 4) * Real.sqrt (qnormSq (W k))) ^ 2) =
            ((β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k))) ^ 2 := by ring
        linarith
      have hrhs_nn : 0 ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)) := by positivity
      nlinarith [sq_abs (su2TiltedExpect (Φ t) (fun u => A u * B u)),
        sq_nonneg (|su2TiltedExpect (Φ t) (fun u => A u * B u)| -
          (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)))]
    rw [hcov_sum]
    calc |∑ k : Fin 6, su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))|
        ≤ ∑ k : Fin 6, |su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 6, (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)) :=
          Finset.sum_le_sum fun k _ => hcov_k k
      _ = (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) :=
          (Finset.mul_sum _ _ _).symm
  have hmvt := mvt_abs_sub_le_dp zero_le_one hΨ_deriv hΨ'_bd
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [hΨ1, hΨ0, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Scaled version of `decimated_singleLink_chordal_w1_sharp`. -/
lemma decimated_singleLink_chordal_w1_sharp_scaled {β : ℝ} (hβ : 0 < β)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * c * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by
  let Φ' : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))
  let Φ : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))
  have hΦ_cont : ∀ S : Fin 6 → Fin 4 → ℝ, Continuous (fun u : SU2 => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) :=
    fun S => continuous_finset_sum_dp _ fun k _ =>
      (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord' j).add continuous_const)).log
        fun u => (su2Z_pos' _).ne'
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ S : Fin 6 → Fin 4 → ℝ,
        su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) (fun _ => f 1) = f 1 := fun S => by
      unfold su2TiltedExpect; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ (su2TiltedZ_pos_dp (hΦ_cont S)).ne'
    rw [hE R', hE R, sub_self, abs_zero, mul_zero, zero_mul]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : IsChordalLip1 g := fun u w => by
      dsimp only [g]; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := decimated_singleLink_chordal_w1_sharp hβ R R' hR hR' hg
    have hsc : ∀ S : Fin 6 → Fin 4 → ℝ,
        su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) f =
        c * su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) g := fun S => by
      unfold su2TiltedExpect g
      rw [show (fun u : SU2 => f u * Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j))))) =
        fun u => c * (f u / c * Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j))))) by
        funext u; field_simp [hc_pos.ne'], integral_const_mul, mul_div_assoc]
    rw [hsc R', hsc R, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |su2TiltedExpect Φ' g - su2TiltedExpect Φ g|
        ≤ c * ((β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k))) :=
          mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * c * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by ring

end SharpRiccatiAndCurvature

/-! ## Part 2: Klein-Four 4-Partition `D₀ ⊔ D₁ ⊔ D₂ ⊔ D₃` & Exact `D₀`-Forest Gauge Fixing on `OpenBox4` -/

section KleinFourAndOpenBoxForest

/-- Bitwise XOR on `(ℤ/2ℤ)⁴`. -/
def xorShift4 (a b : Shift4) : Shift4 :=
  (⟨(a.1.val + b.1.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(a.2.1.val + b.2.1.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(a.2.2.1.val + b.2.2.1.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(a.2.2.2.val + b.2.2.2.val) % 2, Nat.mod_lt _ (by omega)⟩)

/-- The Klein four-group inside `(ℤ/2ℤ)⁴`: `(0,0,0,0), (0,0,1,1), (0,1,0,1), (0,1,1,0)`. -/
def k4Shift (i : Fin 4) : Shift4 :=
  match i with
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 1, 1)
  | 2 => (0, 1, 0, 1)
  | 3 => (0, 1, 1, 0)

/-- **Exact Klein-Four 4-Partition of ALL 4D Hypercubic Links:**
Every link parity `(b, μ) ∈ (ℤ/2ℤ)⁴ × Fin 4` belongs to **EXACTLY ONE** of the four
perfect-plaquette-hitting classes `D₀, D₁, D₂, D₃`! -/
theorem klein4_partition_4d_links :
    ∀ (b : Shift4) (μ : Fin 4),
      (if isDecBits4 (xorShift4 b (k4Shift 0)) μ then (1 : ℕ) else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift 1)) μ then 1 else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift 2)) μ then 1 else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift 3)) μ then 1 else 0) = 1 := by
  decide

/-- **Exact 1-1-1-1 Plaquette Hitting Across `D₀, D₁, D₂, D₃`:**
Every elementary 4D plaquette `(b, μ, ν)` (`μ ≠ ν`) has **EXACTLY ONE** link in each class `D_i`! -/
theorem klein4_plaq_exact_one_each :
    ∀ (i : Fin 4) (b : Shift4) (μ ν : Fin 4), μ ≠ ν →
      (if isDecBits4 (xorShift4 b (k4Shift i)) μ then (1 : ℕ) else 0) +
      (if isDecBits4 (xorShift4 (flipBit4 b μ) (k4Shift i)) ν then 1 else 0) +
      (if isDecBits4 (xorShift4 (flipBit4 b ν) (k4Shift i)) μ then 1 else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift i)) ν then 1 else 0) = 1 := by
  decide

/-- Unique `D₀` straight-line direction through a site parity `b ∈ (ℤ/2ℤ)⁴`. -/
def lineDir0 (b : Shift4) : Fin 4 :=
  if isDecBits4 b 0 then 0
  else if isDecBits4 b 1 then 1
  else if isDecBits4 b 2 then 2
  else 3

/-- **Exact Vertex-Disjoint Straight-Line 1-Factorization of `ℤ⁴` by `D₀`:**
1. Every site parity `b` touches `D₀` in the **UNIQUE** direction `lineDir0 b`.
2. Stepping along `lineDir0 b` preserves `lineDir0` (infinite vertex-disjoint 1D coordinate lines!). -/
theorem site_unique_D0_dir :
    ∀ (b : Shift4) (μ : Fin 4),
      (isDecBits4 b μ = true ↔ μ = lineDir0 b) ∧
      lineDir0 (flipBit4 b (lineDir0 b)) = lineDir0 b := by
  decide

/-- Disjointness of `D₀` and `D₁` at the parity-bit level. -/
lemma isDecBits4_D0_D1_disjoint :
    ∀ (b : Shift4) (μ : Fin 4),
      isDecBits4 b μ = true → isDecBits4 (xorShift4 b (k4Shift 1)) μ = false := by
  decide

/-- Coordinate value `boxCoord4 x μ : ℕ` on `Site4 L T`. -/
def boxCoord4 {L T : ℕ} (x : Site4 L T) (μ : Fin 4) : ℕ :=
  match μ with
  | 0 => x.1.val
  | 1 => x.2.1.val
  | 2 => x.2.2.1.val
  | 3 => x.2.2.2.val

/-- Dimension length `boxDim4 L T μ : ℕ` along coordinate `μ`. -/
def boxDim4 (L T : ℕ) (μ : Fin 4) : ℕ :=
  match μ with
  | 0 => L
  | 1 => L
  | 2 => L
  | 3 => T

/-- Predicate selecting non-wrapping (open-box) links `(x, μ)` on `Site4 L T`: `x_μ + 1 < dim_μ`. -/
def isOpenLink4 {L T : ℕ} (e : Link4 L T) : Bool :=
  decide (boxCoord4 e.1 e.2 + 1 < boxDim4 L T e.2)

/-- Predicate selecting non-wrapping (open-box) plaquettes `(x, μ, ν)` on `Site4 L T`. -/
def isOpenPlaq4 {L T : ℕ} (x : Site4 L T) (μ ν : Fin 4) : Bool :=
  decide (boxCoord4 x μ + 1 < boxDim4 L T μ ∧ boxCoord4 x ν + 1 < boxDim4 L T ν)

/-- **Literal 4D Open-Boundary `SU(2)` Wilson Action** on `[0, L)³ × [0, T)` (summing over ALL
non-wrapping elementary plaquettes `μ < ν`, zero wraparound!). -/
def openBoxAction4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (U : Config4 L T) : ℝ :=
  β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    if isOpenPlaq4 x p.1 p.2 then SU2.normTrace (plaquetteHol4 U x p.1 p.2) else 0

/-- Literal 4D open-boundary Wilson partition function, expectation, and covariance. -/
def openBoxPartition4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) : ℝ :=
  gibbsPartition (openBoxAction4 (L := L) (T := T) β)

def openBoxExpect4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (F : Config4 L T → ℝ) : ℝ :=
  gibbsExpect (openBoxAction4 (L := L) (T := T) β) F

def openBoxCov4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (F G : Config4 L T → ℝ) : ℝ :=
  gibbsCov (openBoxAction4 (L := L) (T := T) β) F G

/-- Open-box `L^∞` site distance `max_μ |x_μ - y_μ|` on `[0, L)³ × [0, T)`. -/
def boxNatDist (a b : ℕ) : ℕ := (a - b) + (b - a)

def boxSiteDist4 {L T : ℕ} (x y : Site4 L T) : ℕ :=
  max (boxNatDist x.1.val y.1.val)
    (max (boxNatDist x.2.1.val y.2.1.val)
      (max (boxNatDist x.2.2.1.val y.2.2.1.val) (boxNatDist x.2.2.2.val y.2.2.2.val)))

lemma boxSiteDist4_self {L T : ℕ} (x : Site4 L T) : boxSiteDist4 x x = 0 := by
  simp [boxSiteDist4, boxNatDist]

lemma boxSiteDist4_comm {L T : ℕ} (x y : Site4 L T) : boxSiteDist4 x y = boxSiteDist4 y x := by
  have hnd : ∀ a b : ℕ, boxNatDist a b = boxNatDist b a := fun a b => by unfold boxNatDist; omega
  simp only [boxSiteDist4, hnd]

lemma boxSiteDist4_triangle {L T : ℕ} (x y z : Site4 L T) :
    boxSiteDist4 x z ≤ boxSiteDist4 x y + boxSiteDist4 y z := by
  have hnd : ∀ a b c : ℕ, boxNatDist a c ≤ boxNatDist a b + boxNatDist b c := fun a b c => by
    unfold boxNatDist; omega
  simp only [boxSiteDist4, max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hnd x.1.val y.1.val z.1.val).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (hnd x.2.1.val y.2.1.val z.2.1.val).trans
      (add_le_add ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hnd x.2.2.1.val y.2.2.1.val z.2.2.1.val).trans
      (add_le_add (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
  · exact (hnd x.2.2.2.val y.2.2.2.val z.2.2.2.val).trans
      (add_le_add (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))

/-- Exact `D₀`-forest link predicate on `Link4 (2 * L) (2 * T)`: open links in `D₀`. -/
def isForestLink4 {L T : ℕ} (e : Link4 (2 * L) (2 * T)) : Bool :=
  isDecimatedLink4 (k4Shift 0) e && isOpenLink4 e

/-- Exact `D₁`-decimated link predicate on `Link4 (2 * L) (2 * T)`. -/
abbrev isBoxDecLink4 {L T : ℕ} (e : Link4 (2 * L) (2 * T)) : Bool :=
  isDecimatedLink4 (k4Shift 1) e

lemma siteParity4_k4Shift_eq_xor {L T : ℕ} (i : Fin 4) (x : Site4 (2 * L) (2 * T)) :
    siteParity4 (k4Shift i) x = xorShift4 (siteParity4 (k4Shift 0) x) (k4Shift i) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases i <;>
    simp only [siteParity4, xorShift4, k4Shift, Fin.val_zero, Fin.val_one, add_zero] <;>
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
    dsimp only <;> omega

lemma isForestLink4_disjoint_isBoxDecLink4 {L T : ℕ} (e : Link4 (2 * L) (2 * T)) :
    isForestLink4 e = true → isBoxDecLink4 e = false := by
  intro hf
  have hd0 : isDecimatedLink4 (k4Shift 0) e = true := (Bool.and_eq_true _ _ |>.mp hf).1
  unfold isBoxDecLink4 isDecimatedLink4 at hd0 ⊢
  rw [siteParity4_k4Shift_eq_xor 1 e.1]
  exact isDecBits4_D0_D1_disjoint (siteParity4 (k4Shift 0) e.1) e.2 hd0

/-- Replace coordinate `μ` of `x : Site4 (2 * L) (2 * T)` with `k` (assuming `k < boxDim4 (2*L) (2*T) μ`). -/
def setBoxCoord4 {L T : ℕ} (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (k : ℕ)
    (hk : k < boxDim4 (2 * L) (2 * T) μ) : Site4 (2 * L) (2 * T) :=
  match μ, hk with
  | 0, hk => (⟨k, hk⟩, x.2.1, x.2.2.1, x.2.2.2)
  | 1, hk => (x.1, ⟨k, hk⟩, x.2.2.1, x.2.2.2)
  | 2, hk => (x.1, x.2.1, ⟨k, hk⟩, x.2.2.2)
  | 3, hk => (x.1, x.2.1, x.2.2.1, ⟨k, hk⟩)

lemma boxCoord4_lt_dim {L T : ℕ} (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    boxCoord4 x μ < boxDim4 (2 * L) (2 * T) μ := by
  fin_cases μ
  · exact x.1.isLt
  · exact x.2.1.isLt
  · exact x.2.2.1.isLt
  · exact x.2.2.2.isLt

lemma boxCoord4_setBoxCoord4 {L T : ℕ} (x : Site4 (2 * L) (2 * T)) (μ : Fin 4)
    (k : ℕ) (hk : k < boxDim4 (2 * L) (2 * T) μ) :
    boxCoord4 (setBoxCoord4 x μ k hk) μ = k := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> rfl

private lemma setBoxCoord4_self {L T : ℕ} (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    setBoxCoord4 x μ (boxCoord4 x μ) (boxCoord4_lt_dim x μ) = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> rfl

private lemma setBoxCoord4_setBoxCoord4 {L T : ℕ} (x : Site4 (2 * L) (2 * T)) (μ : Fin 4)
    (k₁ k₂ : ℕ) (hk₁ : k₁ < boxDim4 (2 * L) (2 * T) μ) (hk₂ : k₂ < boxDim4 (2 * L) (2 * T) μ) :
    setBoxCoord4 (setBoxCoord4 x μ k₁ hk₁) μ k₂ hk₂ = setBoxCoord4 x μ k₂ hk₂ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> rfl

private lemma stepSite4_eq_setBoxCoord4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (hopen : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ) :
    stepSite4 x μ = setBoxCoord4 x μ (boxCoord4 x μ + 1) hopen := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;>
    simp only [stepSite4, setBoxCoord4, finSuccMod, boxCoord4, boxDim4] at hopen ⊢ <;>
    simp only [Nat.mod_eq_of_lt hopen]

private lemma isDecimatedLink4_k4Shift0_setBoxCoord4 {L T : ℕ}
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4)
    (k : ℕ) (hk : k < boxDim4 (2 * L) (2 * T) μ)
    (hD0 : isDecimatedLink4 (k4Shift 0) (x, μ) = true) :
    isDecimatedLink4 (k4Shift 0) (setBoxCoord4 x μ k hk, μ) = true := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;>
    simpa [isDecimatedLink4, isDecBits4, siteParity4, setBoxCoord4, k4Shift] using hD0

private lemma lineDir0_setBoxCoord4 {L T : ℕ} (x : Site4 (2 * L) (2 * T))
    (k : ℕ) (hk : k < boxDim4 (2 * L) (2 * T) (lineDir0 (siteParity4 (k4Shift 0) x))) :
    lineDir0 (siteParity4 (k4Shift 0) (setBoxCoord4 x (lineDir0 (siteParity4 (k4Shift 0) x)) k hk)) =
      lineDir0 (siteParity4 (k4Shift 0) x) := by
  set d := lineDir0 (siteParity4 (k4Shift 0) x)
  have hD0 : isDecimatedLink4 (k4Shift 0) (x, d) = true :=
    (site_unique_D0_dir (siteParity4 (k4Shift 0) x) d).1.mpr rfl
  have hD0' := isDecimatedLink4_k4Shift0_setBoxCoord4 x d k hk hD0
  exact ((site_unique_D0_dir _ d).1.mp hD0').symm

/-- Parallel transport along a straight `D₀` coordinate line from coordinate `0` up to `m`. -/
def forestLineProd {L T : ℕ} (U : Config4 (2 * L) (2 * T))
    (x : Site4 (2 * L) (2 * T)) (d : Fin 4) :
    ∀ (m : ℕ), m < boxDim4 (2 * L) (2 * T) d → SU2
  | 0, _ => 1
  | m + 1, hm =>
      forestLineProd U x d m (Nat.lt_of_succ_lt hm) *
        U (setBoxCoord4 x d m (Nat.lt_of_succ_lt hm), d)

/-- **Exact `D₀` Spanning-Forest Gauge Transformation `forestGauge4D U : Site4 (2*L) (2*T) → SU2`:**
Transports along the UNIQUE `D₀` line through `x` (direction `d = lineDir0 (siteParity4 0 x)`) from
the box face `x_d = 0` to `x`. Depends ONLY on `isForestLink4` links! -/
def forestGauge4D {L T : ℕ} (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) : SU2 :=
  let d := lineDir0 (siteParity4 (k4Shift 0) x)
  forestLineProd U x d (boxCoord4 x d) (boxCoord4_lt_dim x d)

private lemma forestLineProd_congr_site {L T : ℕ} (U : Config4 (2 * L) (2 * T))
    (x : Site4 (2 * L) (2 * T)) (d : Fin 4) (k : ℕ) (hk : k < boxDim4 (2 * L) (2 * T) d) :
    ∀ (m : ℕ) (hm : m < boxDim4 (2 * L) (2 * T) d),
      forestLineProd U (setBoxCoord4 x d k hk) d m hm = forestLineProd U x d m hm
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [forestLineProd]
      rw [forestLineProd_congr_site U x d k hk m (Nat.lt_of_succ_lt hm),
        setBoxCoord4_setBoxCoord4]

private lemma forestLineProd_congr_forest {L T : ℕ} {U V : Config4 (2 * L) (2 * T)}
    (hUV : ∀ e : Link4 (2 * L) (2 * T), isForestLink4 e = true → U e = V e)
    (x : Site4 (2 * L) (2 * T)) (d : Fin 4) (hD0 : isDecimatedLink4 (k4Shift 0) (x, d) = true) :
    ∀ (m : ℕ) (hm : m < boxDim4 (2 * L) (2 * T) d),
      forestLineProd U x d m hm = forestLineProd V x d m hm
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [forestLineProd]
      rw [forestLineProd_congr_forest hUV x d hD0 m (Nat.lt_of_succ_lt hm)]
      congr 1
      apply hUV
      unfold isForestLink4 isOpenLink4
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨isDecimatedLink4_k4Shift0_setBoxCoord4 x d m (Nat.lt_of_succ_lt hm) hD0, ?_⟩
      have hcoord : boxCoord4 (setBoxCoord4 x d m (Nat.lt_of_succ_lt hm)) d = m := by
        rcases x with ⟨x0, x1, x2, x3⟩; fin_cases d <;> rfl
      rw [hcoord]; exact hm

/-- `forestGauge4D U` depends ONLY on the `D₀` forest links (`isForestLink4 e = true`). -/
lemma forestGauge4D_congr_forest {L T : ℕ} {U V : Config4 (2 * L) (2 * T)}
    (hUV : ∀ e : Link4 (2 * L) (2 * T), isForestLink4 e = true → U e = V e)
    (x : Site4 (2 * L) (2 * T)) :
    forestGauge4D U x = forestGauge4D V x := by
  unfold forestGauge4D
  have hD0 : isDecimatedLink4 (k4Shift 0) (x, lineDir0 (siteParity4 (k4Shift 0) x)) = true :=
    (site_unique_D0_dir (siteParity4 (k4Shift 0) x) _).1.mpr rfl
  exact forestLineProd_congr_forest hUV x _ hD0 _ _

/-- **Exact `D₀`-Forest Trivialization (`forestGauge4D_fixes_forest`):**
For EVERY open `D₀` link `e` (`isForestLink4 e = true`),
`gaugeTransform4 (forestGauge4D U) U e = 1`! -/
theorem forestGauge4D_fixes_forest {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T))
    (hf : isForestLink4 e = true) :
    gaugeTransform4 (forestGauge4D U) U e = 1 := by
  rcases e with ⟨x, μ⟩
  have hf' := Bool.and_eq_true _ _ |>.mp hf
  have hD0 : isDecimatedLink4 (k4Shift 0) (x, μ) = true := hf'.1
  have hopen : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ := decide_eq_true_eq.mp hf'.2
  have hμ : μ = lineDir0 (siteParity4 (k4Shift 0) x) := (site_unique_D0_dir _ μ).1.mp hD0
  subst hμ
  set d := lineDir0 (siteParity4 (k4Shift 0) x)
  have hstep : stepSite4 x d = setBoxCoord4 x d (boxCoord4 x d + 1) hopen :=
    stepSite4_eq_setBoxCoord4 x d hopen
  have hdir_step : lineDir0 (siteParity4 (k4Shift 0) (stepSite4 x d)) = d := by
    rw [hstep]; exact lineDir0_setBoxCoord4 x (boxCoord4 x d + 1) hopen
  have hcoord_step : boxCoord4 (stepSite4 x d) d = boxCoord4 x d + 1 := by
    rw [hstep]; exact boxCoord4_setBoxCoord4 x d (boxCoord4 x d + 1) hopen
  have hg_step : forestGauge4D U (stepSite4 x d) = forestGauge4D U x * U (x, d) := by
    unfold forestGauge4D
    have hfn : ∀ (d' : Fin 4) (m' : ℕ) (hm' : m' < boxDim4 (2 * L) (2 * T) d'),
        d' = d → m' = boxCoord4 x d + 1 →
        forestLineProd U (stepSite4 x d) d' m' hm' =
          forestLineProd U (stepSite4 x d) d (boxCoord4 x d + 1) hopen := by
      intro d' m' hm' hd' hm'eq; subst hd'; subst hm'eq; rfl
    have hcoord_d' : boxCoord4 (stepSite4 x d) (lineDir0 (siteParity4 (k4Shift 0) (stepSite4 x d))) =
        boxCoord4 x d + 1 := by
      rw [hdir_step]; exact hcoord_step
    have heq := hfn (lineDir0 (siteParity4 (k4Shift 0) (stepSite4 x d)))
      (boxCoord4 (stepSite4 x d) (lineDir0 (siteParity4 (k4Shift 0) (stepSite4 x d))))
      (boxCoord4_lt_dim (stepSite4 x d) (lineDir0 (siteParity4 (k4Shift 0) (stepSite4 x d))))
      hdir_step hcoord_d'
    rw [heq, hstep]
    dsimp only [forestLineProd]
    rw [forestLineProd_congr_site U x d (boxCoord4 x d + 1) hopen (boxCoord4 x d) (Nat.lt_of_succ_lt hopen),
      setBoxCoord4_setBoxCoord4, setBoxCoord4_self]
  change forestGauge4D U x * U (x, d) * (forestGauge4D U (stepSite4 x d))⁻¹ = 1
  rw [hg_step, mul_inv_cancel]

/-- Gauge invariance of `openBoxAction4` under EVERY `g : Site4 L T → SU2`! -/
theorem openBoxAction4_gaugeTransform4 {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (g : Site4 L T → SU2) (U : Config4 L T) :
    openBoxAction4 β (gaugeTransform4 g U) = openBoxAction4 β U := by
  unfold openBoxAction4
  congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · have hpl : plaquetteHol4 (gaugeTransform4 g U) x p.1 p.2 = g x * plaquetteHol4 U x p.1 p.2 * (g x)⁻¹ := by
      unfold plaquetteHol4 gaugeTransform4
      rw [stepSite4_comm x p.1 p.2]
      group
    rw [hpl, SU2.normTrace_conj]
  · rfl

/-- Subtype of `D₀` forest links and non-forest links on `Link4 (2 * L) (2 * T)`. -/
abbrev ForestLink4 (L T : ℕ) := {e : Link4 (2 * L) (2 * T) // isForestLink4 e = true}
abbrev NonForestLink4 (L T : ℕ) := {e : Link4 (2 * L) (2 * T) // ¬ (isForestLink4 e = true)}

instance instDecidableEqForestLink4 {L T : ℕ} : DecidableEq (ForestLink4 L T) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instDecidableEqNonForestLink4 {L T : ℕ} : DecidableEq (NonForestLink4 L T) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def splitForestEquiv4 {L T : ℕ} :
    Config4 (2 * L) (2 * T) ≃ᵐ (ForestLink4 L T → SU2) × (NonForestLink4 L T → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4 (2 * L) (2 * T) => SU2)
    (fun e => isForestLink4 e = true)

def mergeForest4 {L T : ℕ} (uF : ForestLink4 L T → SU2) (uNF : NonForestLink4 L T → SU2) :
    Config4 (2 * L) (2 * T) :=
  splitForestEquiv4.symm (uF, uNF)

lemma mergeForest4_apply_forest {L T : ℕ} (uF : ForestLink4 L T → SU2) (uNF : NonForestLink4 L T → SU2)
    (e : ForestLink4 L T) : mergeForest4 uF uNF e.1 = uF e := by
  simp [mergeForest4, splitForestEquiv4, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]

lemma mergeForest4_apply_nonForest {L T : ℕ} (uF : ForestLink4 L T → SU2) (uNF : NonForestLink4 L T → SU2)
    (e : NonForestLink4 L T) : mergeForest4 uF uNF e.1 = uNF e := by
  simp [mergeForest4, splitForestEquiv4, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]

private lemma forestGauge4D_measurable {L T : ℕ} (x : Site4 (2 * L) (2 * T)) :
    Continuous (fun U : Config4 (2 * L) (2 * T) => forestGauge4D U x) := by
  unfold forestGauge4D
  have hline : ∀ (d : Fin 4) (m : ℕ) (hm : m < boxDim4 (2 * L) (2 * T) d),
      Continuous (fun U : Config4 (2 * L) (2 * T) => forestLineProd U x d m hm) := by
    intro d m; induction m with
    | zero => intro _; exact continuous_const
    | succ m ih =>
      intro hm
      exact (ih (Nat.lt_of_succ_lt hm)).mul (continuous_apply _)
  exact hline _ _ _

/-- **Exact `D₀` Spanning-Forest Gauge-Fixing Equivalence (Faddeev–Popov = 1):**
For EVERY continuous gauge-invariant `F : Config4 (2*L) (2*T) → ℝ`,
`∫ U, F U ∂configHaar4 = ∫ uNF, F (mergeForest4 (fun _ => 1) uNF) ∂piHaar (NonForestLink4 L T)`! -/
theorem openBox4_forest_gauge_exact_equivalence {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    {F : Config4 (2 * L) (2 * T) → ℝ} (hF_cont : Continuous F)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) = F U) :
    ∫ U : Config4 (2 * L) (2 * T), F U ∂(piHaar (Link4 (2 * L) (2 * T))) =
      ∫ uNF : NonForestLink4 L T → SU2, F (mergeForest4 (fun _ => 1) uNF) ∂(piHaar (NonForestLink4 L T)) := by
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Link4 (2 * L) (2 * T) => su2Haar) (fun e : Link4 (2 * L) (2 * T) => isForestLink4 e = true)
  have hmerge_cont : Continuous (fun p : (ForestLink4 L T → SU2) × (NonForestLink4 L T → SU2) =>
      mergeForest4 p.1 p.2) :=
    continuous_pi fun l => by
      by_cases h : isForestLink4 l = true
      · have heq : (fun p : (ForestLink4 L T → SU2) × (NonForestLink4 L T → SU2) => mergeForest4 p.1 p.2 l) =
            fun p => p.1 ⟨l, h⟩ := funext fun p => mergeForest4_apply_forest p.1 p.2 ⟨l, h⟩
        rw [heq]; exact (continuous_apply _).comp continuous_fst
      · have heq : (fun p : (ForestLink4 L T → SU2) × (NonForestLink4 L T → SU2) => mergeForest4 p.1 p.2 l) =
            fun p => p.2 ⟨l, h⟩ := funext fun p => mergeForest4_apply_nonForest p.1 p.2 ⟨l, h⟩
        rw [heq]; exact (continuous_apply _).comp continuous_snd
  have h1 : ∫ U : Config4 (2 * L) (2 * T), F U ∂(piHaar (Link4 (2 * L) (2 * T))) =
      ∫ p : (ForestLink4 L T → SU2) × (NonForestLink4 L T → SU2), F (mergeForest4 p.1 p.2)
        ∂((piHaar (ForestLink4 L T)).prod (piHaar (NonForestLink4 L T))) := by
    have hsymm := hmp.symm
    change ∫ U, F U ∂(piHaar _) = ∫ p, F (splitForestEquiv4.symm p) ∂((piHaar _).prod (piHaar _))
    exact (hsymm.integral_comp' F).symm
  rw [h1]
  have hint_prod : Integrable (fun p : (ForestLink4 L T → SU2) × (NonForestLink4 L T → SU2) =>
      F (mergeForest4 p.1 p.2)) ((piHaar (ForestLink4 L T)).prod (piHaar (NonForestLink4 L T))) :=
    (hF_cont.comp hmerge_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod (fun p => F (mergeForest4 p.1 p.2)) hint_prod]
  -- For EVERY fixed uF, transform uNF by the fixed gauge g(uF) = forestGauge4D (mergeForest4 uF (fun _ => 1))!
  have hinner : ∀ uF : ForestLink4 L T → SU2,
      ∫ uNF : NonForestLink4 L T → SU2, F (mergeForest4 uF uNF) ∂(piHaar (NonForestLink4 L T)) =
      ∫ uNF : NonForestLink4 L T → SU2, F (mergeForest4 (fun _ => 1) uNF) ∂(piHaar (NonForestLink4 L T)) := by
    intro uF
    let g : Site4 (2 * L) (2 * T) → SU2 := forestGauge4D (mergeForest4 uF (fun _ => 1))
    have hEq : ∀ uNF : NonForestLink4 L T → SU2,
        F (mergeForest4 uF uNF) =
        F (mergeForest4 (fun _ => 1) (fun e : NonForestLink4 L T => g e.1.1 * uNF e * (g (stepSite4 e.1.1 e.1.2))⁻¹)) := by
      intro uNF
      rw [← hF_gi g (mergeForest4 uF uNF)]
      congr 1; funext e
      by_cases hf : isForestLink4 e = true
      · rw [mergeForest4_apply_forest _ _ ⟨e, hf⟩]
        have hg_eq : g = forestGauge4D (mergeForest4 uF uNF) := funext fun x =>
          forestGauge4D_congr_forest (fun l hl => by
            rw [mergeForest4_apply_forest _ _ ⟨l, hl⟩, mergeForest4_apply_forest _ _ ⟨l, hl⟩]) x
        rw [hg_eq]; exact forestGauge4D_fixes_forest (mergeForest4 uF uNF) e hf
      · rw [mergeForest4_apply_nonForest _ _ ⟨e, hf⟩]
        change g e.1 * mergeForest4 uF uNF e * (g (stepSite4 e.1 e.2))⁻¹ = _
        rw [mergeForest4_apply_nonForest _ _ ⟨e, hf⟩]
    simp_rw [hEq]
    -- Product-Haar invariance under coordinatewise `u ↦ g(x) * u * g(x+μ)⁻¹`!
    let Teq : (NonForestLink4 L T → SU2) ≃ᵐ (NonForestLink4 L T → SU2) :=
      MeasurableEquiv.piCongrRight fun e : NonForestLink4 L T =>
        (MeasurableEquiv.mulLeft (g e.1.1)).trans (MeasurableEquiv.mulRight (g (stepSite4 e.1.1 e.1.2))⁻¹)
    have hTeq_fn : (⇑Teq : (NonForestLink4 L T → SU2) → (NonForestLink4 L T → SU2)) =
        fun uNF e => g e.1.1 * uNF e * (g (stepSite4 e.1.1 e.1.2))⁻¹ := by
      funext uNF e; rfl
    have hT_mp : MeasurePreserving Teq (piHaar (NonForestLink4 L T)) (piHaar (NonForestLink4 L T)) := by
      rw [hTeq_fn]; unfold piHaar
      refine MeasureTheory.measurePreserving_pi (fun _ : NonForestLink4 L T => su2Haar)
        (fun _ : NonForestLink4 L T => su2Haar)
        (f := fun e u => g e.1.1 * u * (g (stepSite4 e.1.1 e.1.2))⁻¹) (fun e => ?_)
      have hL : MeasurePreserving (fun u : SU2 => g e.1.1 * u) su2Haar su2Haar :=
        MeasureTheory.measurePreserving_mul_left su2Haar (g e.1.1)
      have hR : MeasurePreserving (fun u : SU2 => u * (g (stepSite4 e.1.1 e.1.2))⁻¹) su2Haar su2Haar :=
        MeasureTheory.measurePreserving_mul_right su2Haar (g (stepSite4 e.1.1 e.1.2))⁻¹
      exact hR.comp hL
    have hcomp := hT_mp.integral_comp' (fun uNF => F (mergeForest4 (fun _ => 1) uNF))
    rw [hTeq_fn] at hcomp; exact hcomp
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

end KleinFourAndOpenBoxForest

/-! ## Part 3: Full Periodic 4D Torus Polyakov Confinement Upgrade to `β = 281 / 1000 = 0.281` -/

section Periodic4DSharpUpgrade

/-- Sharp periodic 4D decimated contraction factor `(25/2) β² exp((25/16) β⁴)` (`3×` sharper exponent). -/
def alphaDecSharp (β : ℝ) : ℝ := (25 / 2 : ℝ) * β ^ 2 * Real.exp ((25 / 16 : ℝ) * β ^ 4)

private lemma exp_le_inv_one_sub_dp {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  rw [le_div_iff₀ hpos]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

/-- Unconditional periodic 4D contraction for ALL `0 < β ≤ 281 / 1000 = 0.281` (`20.23×` `1/72`). -/
theorem alphaDecSharp_lt_one_of_le_281_div_1000 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 281 / 1000) :
    alphaDecSharp β < 1 := by
  unfold alphaDecSharp
  have hb2 : β ^ 2 ≤ (281 / 1000 : ℝ) ^ 2 := by nlinarith
  have hb4 : β ^ 4 ≤ (281 / 1000 : ℝ) ^ 4 := by
    have : (β ^ 2) ^ 2 ≤ ((281 / 1000 : ℝ) ^ 2) ^ 2 := by nlinarith [sq_nonneg β]
    linarith
  have hx_le : (25 / 16 : ℝ) * β ^ 4 ≤ (25 / 16 : ℝ) * (281 / 1000 : ℝ) ^ 4 := by linarith
  have hx_lt1 : (25 / 16 : ℝ) * (281 / 1000 : ℝ) ^ 4 < 1 := by norm_num
  have hexp : Real.exp ((25 / 16 : ℝ) * β ^ 4) ≤ 1 / (1 - (25 / 16 : ℝ) * (281 / 1000 : ℝ) ^ 4) :=
    (Real.exp_le_exp.mpr hx_le).trans (exp_le_inv_one_sub_dp hx_lt1)
  calc (25 / 2 : ℝ) * β ^ 2 * Real.exp ((25 / 16 : ℝ) * β ^ 4)
      ≤ (25 / 2 : ℝ) * (281 / 1000 : ℝ) ^ 2 * (1 / (1 - (25 / 16 : ℝ) * (281 / 1000 : ℝ) ^ 4)) :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    _ < 1 := by norm_num

/-- Sharp periodic 4D decimated Dobrushin matrix on `RemLink4 s L T`. -/
def wilson4DDecimatedMatrixSharp {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    (f g : RemLink4 s L T) : ℝ :=
  ((β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4)) * (decWeight4 hL hT s f g : ℝ)

private lemma continuous_singleLinkCond_gen {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  unfold singleLinkCond singleLinkZ
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) :=
    continuous_pi fun x => by
      by_cases hx : x = e
      · subst hx; simpa using continuous_snd
      · simp only [Function.update_of_ne hx]; exact (continuous_apply x).comp continuous_fst
  have hden : Continuous (fun U : E → SU2 => ∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    have hcomp : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) :=
      (hS.comp hupd).rexp
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcomp.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hcomp.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hcomp.comp (continuous_id.prodMk (continuous_const (y := u))))
  have hnum : Continuous (fun U : E → SU2 => ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    have hcomp : Continuous (fun p : (E → SU2) × SU2 => F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
      (hF.comp hupd).mul (hS.comp hupd).rexp
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcomp.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hcomp.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hcomp.comp (continuous_id.prodMk (continuous_const (y := u))))
  have hden_ne : ∀ U : E → SU2, (∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar) ≠ 0 := fun U => by
    have hS_u : Continuous (fun u : SU2 => S (Function.update U e u)) :=
      hS.comp (hupd.comp ((continuous_const (y := U)).prodMk continuous_id))
    exact (su2TiltedZ_pos_dp hS_u).ne'
  exact (hden.inv₀ hden_ne).mul hnum

private lemma isChordalRemLip_singleLinkCond_sharp {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) {β : ℝ} (hβ : 0 < β)
    {F : (RemLink4 s L T → SU2) → ℝ} (hF_cont : Continuous F)
    {v : RemLink4 s L T → ℝ} (hF_lip : IsChordalRemLip s F v) (f : RemLink4 s L T) :
    IsChordalRemLip s (singleLinkCond (decimatedAction4 s β) f F)
      (dobrushinUpdate (wilson4DDecimatedMatrixSharp (by omega) (by omega) s β) f v) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  refine ⟨fun g => ?_, fun U V g hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DDecimatedMatrixSharp
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 g) (mul_nonneg (by positivity) (hF_lip.1 f))
  · unfold dobrushinUpdate
    by_cases hgf : g = f
    · simp only [hgf, ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U f u = Function.update V f u := fun u => by
        funext x; by_cases hx : x = f
        · subst hx; simp
        · simp [Function.update, hx, hUV x (hgf ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [hgf, ↓reduceIte]
      rw [singleLinkCond_decimatedAction4_eq hL hT s β f F U,
          singleLinkCond_decimatedAction4_eq hL hT s β f F V]
      set RU : Fin 6 → Fin 4 → ℝ := decSlotRtilde hL1 hT1 s f U
      set RV : Fin 6 → Fin 4 → ℝ := decSlotRtilde hL1 hT1 s f V
      set ΦU : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RU k j)))
      set fU : SU2 → ℝ := fun u => F (Function.update U f u)
      set fV : SU2 → ℝ := fun u => F (Function.update V f u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hΦU_cont : Continuous ΦU := continuous_finset_sum_dp _ fun k _ =>
        (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord' j).add continuous_const)).log
          fun u => (su2Z_pos' _).ne'
      have hZpos : 0 < su2TiltedZ ΦU := su2TiltedZ_pos_dp hΦU_cont
      have hterm1 : |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| ≤ v g * su2ChordDist (U g) (V g) := by
        unfold su2TiltedExpect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (ΦU u)) su2Haar :=
          (hfU_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (ΦU u)) su2Haar :=
          (hfV_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos, ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (ΦU u) - fV u * Real.exp (ΦU u)) =
            fun u => (fU u - fV u) * Real.exp (ΦU u) by funext u; ring]
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (ΦU u) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (ΦU u)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v g * su2ChordDist (U g) (V g)) * Real.exp (ΦU u) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul hΦU_cont.rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update U f u) (Function.update V f u) g fun x hx => by
                    by_cases hxf : x = f
                    · subst hxf; simp
                    · simp [Function.update, hxf, hUV x hx]
                  simpa [Function.update, hgf] using this
          _ = v g * su2ChordDist (U g) (V g) * su2TiltedZ ΦU := by unfold su2TiltedZ; rw [integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v f * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V f u) (Function.update V f w) f fun x hx => by simp [Function.update, hx]
        simpa [fV] using this
      have hterm2 := decimated_singleLink_chordal_w1_sharp_scaled hβ RV RU
        (qnormSq_decSlotRtilde_le_25 hL1 hT1 s f V)
        (qnormSq_decSlotRtilde_le_25 hL1 hT1 s f U)
        (hF_lip.1 f) hfV_lip
      have hsum_diff : ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) ≤
          (decWeight4 hL1 hT1 s f g : ℝ) * su2ChordDist (U g) (V g) := by
        have hpt : ∀ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) ≤
            (decWeightSlot hL1 hT1 s f k g : ℝ) * su2ChordDist (U g) (V g) := fun k => by
          have h1 := decSlotRtilde_diff_le_decWeightSlot hL1 hT1 s f g hgf V U (fun l hl => (hUV l hl).symm) k
          exact h1
        have hsum_w : (decWeight4 hL1 hT1 s f g : ℝ) = ∑ k : Fin 6, (decWeightSlot hL1 hT1 s f k g : ℝ) := by
          unfold decWeight4; simp [hgf]
        rw [hsum_w, Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => hpt k
      have hterm2' : |su2TiltedExpect ΦU fV -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| ≤
          wilson4DDecimatedMatrixSharp hL1 hT1 s β f g * v f * su2ChordDist (U g) (V g) := by
        refine hterm2.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hsum_diff
          (mul_nonneg (by positivity : 0 ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4)) (hF_lip.1 f))
        calc (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * v f *
              ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k))
            ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * v f *
              ((decWeight4 hL1 hT1 s f g : ℝ) * su2ChordDist (U g) (V g)) := hmul
          _ = wilson4DDecimatedMatrixSharp hL1 hT1 s β f g * v f * su2ChordDist (U g) (V g) := by
              unfold wilson4DDecimatedMatrixSharp; ring
      have htri : |su2TiltedExpect ΦU fU -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| ≤
          |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| +
          |su2TiltedExpect ΦU fV -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| := by
        have h := abs_add_le (su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV)
          (su2TiltedExpect ΦU fV -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV)
        simpa [sub_add_sub_cancel] using h
      calc |su2TiltedExpect ΦU fU -
              su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV|
          ≤ v g * su2ChordDist (U g) (V g) +
              wilson4DDecimatedMatrixSharp hL1 hT1 s β f g * v f * su2ChordDist (U g) (V g) := by linarith
        _ = (v g + wilson4DDecimatedMatrixSharp hL1 hT1 s β f g * v f) * su2ChordDist (U g) (V g) := by ring

/-- **Upgraded Unconditional Full Periodic 4D Torus Exponential Clustering (`0 < β ≤ 281 / 1000 = 0.281`):**
Uses `-(1/192) ≤ ψ'' ≤ 0` (`alphaDecSharp β < 1`) on literal `Config4 (2 * L) (2 * T)`! -/
theorem wilson4D_decimated_strong_coupling_decay_sharp (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (s : Shift4)
    {β : ℝ} (hβ_pos : 0 < β) (hα_lt : alphaDecSharp β < 1)
    (A B : Finset (RemLink4 s L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : (RemLink4 s L T → SU2) → ℝ} {v : RemLink4 s L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hF_lip : IsChordalRemLip s F v)
    (hv_supp : ∀ e : RemLink4 s L T, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V : RemLink4 s L T → SU2, (∀ e ∈ B, U e = V e) → G U = G V)
    (hoscG : ∀ U V : RemLink4 s L T → SU2, |G U - G V| ≤ oscG) :
    |wilsonCov4 (2 * L) (2 * T) β (fun U => F (fun e => U e.1)) (fun U => G (fun e => U e.1))| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-((-Real.log (alphaDecSharp β)) / 2) *
          (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) : ℝ)) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  rw [wilsonCov4_exact_decimation hL1 hT1 s β hF_cont hG_cont]
  set S : (RemLink4 s L T → SU2) → ℝ := decimatedAction4 s β
  have hS_cont : Continuous S := continuous_finset_sum_dp _ fun e _ =>
    (continuous_su2Z_of_continuous' fun k => continuous_const.mul (continuous_decStapleSum4_coord s e k)).log
      fun uR => (su2Z_pos' _).ne'
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : RemLink4 s L T → RemLink4 s L T → ℝ := wilson4DDecimatedMatrixSharp hL1 hT1 s β
  let α : ℝ := alphaDecSharp β
  have hα_pos : 0 < α := by unfold α alphaDecSharp; positivity
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DDecimatedMatrixSharp; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DDecimatedMatrixSharp decWeight4; simp
  have hC_sum : ∀ e, ∑ e' : RemLink4 s L T, C e e' ≤ α := fun e => by
    unfold C wilson4DDecimatedMatrixSharp
    rw [← Finset.mul_sum]
    have h150 := sum_decWeight4_le_150 hL1 hT1 s e
    have hmul := mul_le_mul_of_nonneg_left h150 (by positivity : 0 ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4))
    have heq : (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * 150 = α := by unfold α alphaDecSharp; ring
    linarith
  let A' : Finset (Link4 (2 * L) (2 * T)) := A.image Subtype.val
  let B' : Finset (Link4 (2 * L) (2 * T)) := B.image Subtype.val
  have hA' : A'.Nonempty := hA.image Subtype.val
  have hB' : B'.Nonempty := hB.image Subtype.val
  let d : RemLink4 s L T → ℝ := fun e => (linkSetDist4 A' hA' e.1 : ℝ) / 2
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : decWeight4 hL1 hT1 s e e' ≠ 0 := by
      intro h0; apply hne; unfold C wilson4DDecimatedMatrixSharp; simp [h0]
    have h2 : siteDist4 e.1.1 e'.1.1 ≤ 2 := siteDist4_le_two_of_decWeight4_ne_zero hL1 hT1 s e e' hm_ne
    have hnat : linkSetDist4 A' hA' e'.1 ≤ linkSetDist4 A' hA' e.1 + 2 := by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hA' (fun a => linkDist4 a e.1)
      have hle : linkSetDist4 A' hA' e'.1 ≤ linkDist4 a e'.1 := Finset.inf'_le (fun a => linkDist4 a e'.1) ha
      have htri : linkDist4 a e'.1 ≤ linkDist4 a e.1 + siteDist4 e.1.1 e'.1.1 := siteDist4_triangle a.1 e.1.1 e'.1.1
      change linkSetDist4 A' hA' e'.1 ≤ _
      have heq' : linkSetDist4 A' hA' e.1 = linkDist4 a e.1 := heq
      omega
    have hreal : (linkSetDist4 A' hA' e'.1 : ℝ) ≤ (linkSetDist4 A' hA' e.1 : ℝ) + 2 := by exact_mod_cast hnat
    dsimp only [d]; linarith
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (RemLink4 s L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : (RemLink4 s L T → SU2) → ℝ) (vn : RemLink4 s L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalRemLip s Fn vn ∧
      (∑ e : RemLink4 s L T, Real.exp (lam * d e) * vn e ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧ gibbsCov S F G = gibbsCov S Fn G := by
    intro n; induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_gen hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalRemLip_singleLinkCond_sharp hL hT s hβ_pos hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar <;> simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have hC_rest : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                have h1 : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                    ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar :=
                  Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
                rw [h1, Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                exact Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            linarith [mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)]
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG_cont.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  let D : ℝ := (linkFinsetDist4 A' B' hA' hB' : ℝ) / 2
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]
    have hnat : linkFinsetDist4 A' B' hA' hB' ≤ linkSetDist4 A' hA' e.1 :=
      Finset.inf'_le (fun b => linkSetDist4 A' hA' b) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have hreal : (linkFinsetDist4 A' B' hA' hB' : ℝ) ≤ (linkSetDist4 A' hA' e.1 : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : RemLink4 s L T → SU2 := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : RemLink4 s L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have habs_le : ∀ U : RemLink4 s L T → SU2, |Fn U - Fn U0| ≤ 2 * ∑ e : RemLink4 s L T, vn e := fun U => by
      have hlip : IsLinkLip Fn (fun e => 2 * vn e) := ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e),
        fun U' V' e hUV => (hFn_lip.2 U' V' e hUV).trans (by
          have h2 : su2ChordDist (U' e) (V' e) ≤ 2 := by
            unfold su2ChordDist su2ChordSq; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
            have hcs := qdot_sq_le (U' e).1 (V' e).1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
            have hge : -1 ≤ qdot (U' e).1 (V' e).1 := by nlinarith
            have hexp : qnormSq ((U' e).1 - (V' e).1) = qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
              unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
            rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
          nlinarith [hFn_lip.1 e])⟩
      calc |Fn U - Fn U0| ≤ ∑ e : RemLink4 s L T, 2 * vn e := hlip.abs_sub_le U U0
        _ = 2 * ∑ e : RemLink4 s L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : RemLink4 s L T, vn e := habs_le U
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e)) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop (nhds (2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]
        rw [linkSetDist4_eq_zero_of_mem hA' (Finset.mem_image.mpr ⟨e, he, rfl⟩), Nat.cast_zero, zero_div, mul_zero,
          Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  have hexp_eq : -lam * D = -((-Real.log (alphaDecSharp β)) / 2) * (linkFinsetDist4 A' B' hA' hB' : ℝ) := by
    dsimp only [lam, α, D]; ring
  rw [hexp_eq] at hle
  calc |gibbsCov S F G|
      ≤ 2 * ((∑ e ∈ A, v e) * Real.exp (-((-Real.log (alphaDecSharp β)) / 2) * (linkFinsetDist4 A' B' hA' hB' : ℝ))) * oscG := hle
    _ = 2 * (∑ e ∈ A, v e) * oscG * Real.exp (-((-Real.log (alphaDecSharp β)) / 2) * (linkFinsetDist4 A' B' hA' hB' : ℝ)) := by ring

/-- **UPGRADED UNCONDITIONAL FULL PERIODIC 4D POLYAKOV CONFINEMENT TO `β = 281 / 1000 = 0.281` (`20.23×` `1/72`):** -/
theorem wilson4D_decimated_polyakov_confinement_281_div_1000 (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 281 / 1000)
    (x y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) :
    |wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDecSharp β)) / 2) * (spatialDist3 x y : ℝ)) := by
  have hα_lt := alphaDecSharp_lt_one_of_le_281_div_1000 hβ_pos hβ_le
  obtain ⟨s, hs⟩ := exists_shift_avoiding_polyakov (L := L) (T := T) x y
  have hcov_eq : wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4; rw [wilson4D_polyakov_zero (2 * L) (2 * T) β x, zero_mul, sub_zero]
  rw [hcov_eq]
  let lx : Fin (2 * T) → RemLink4 s L T := fun t => ⟨((x.1, x.2.1, x.2.2, t), 3), by simp [(hs t).1]⟩
  let ly : Fin (2 * T) → RemLink4 s L T := fun t => ⟨((y.1, y.2.1, y.2.2, t), 3), by simp [(hs t).2]⟩
  let Px : (RemLink4 s L T → SU2) → ℝ := fun uR =>
    SU2.normTrace ((List.finRange (2 * T)).foldl (fun acc t => acc * uR (lx t)) 1)
  let Py : (RemLink4 s L T → SU2) → ℝ := fun uR =>
    SU2.normTrace ((List.finRange (2 * T)).foldl (fun acc t => acc * uR (ly t)) 1)
  change |wilsonCov4 (2 * L) (2 * T) β (fun U => Px (fun e => U e.1)) (fun U => Py (fun e => U e.1))| ≤ _
  let A : Finset (RemLink4 s L T) := Finset.univ.image lx
  let B : Finset (RemLink4 s L T) := Finset.univ.image ly
  have hA : A.Nonempty := ⟨lx 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨ly 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hfold_cont : ∀ (l : List (Fin (2 * T))) (g : Fin (2 * T) → (RemLink4 s L T → SU2) → SU2)
      (init : (RemLink4 s L T → SU2) → SU2), Continuous init → (∀ a, Continuous (g a)) →
      Continuous (fun U => l.foldl (fun acc a => acc * g a U) (init U)) := by
    intro l; induction l with
    | nil => intro _ init hinit _; exact hinit
    | cons a tl ih => intro g init hinit hg; exact ih g (fun U => init U * g a U) (hinit.mul (hg a)) hg
  have hPx_cont : Continuous Px :=
    SU2.continuous_normTrace.comp (hfold_cont _ (fun t uR => uR (lx t)) (fun _ => 1) continuous_const fun _ => continuous_apply _)
  have hPy_cont : Continuous Py :=
    SU2.continuous_normTrace.comp (hfold_cont _ (fun t uR => uR (ly t)) (fun _ => 1) continuous_const fun _ => continuous_apply _)
  have hqmul_norm : ∀ p q : Fin 4 → ℝ, qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := fun p q => by
    unfold qnormSq qdot SU2.qmul; ring
  have hchord_mul_right : ∀ p q a : SU2, su2ChordDist (p * a) (q * a) = su2ChordDist p q := fun p q a => by
    unfold su2ChordDist su2ChordSq
    have hrew : (p * a).1 - (q * a).1 = SU2.qmul (p.1 - q.1) a.1 := by
      funext k; simp only [Pi.sub_apply]
      change SU2.qmul p.1 a.1 k - SU2.qmul q.1 a.1 k = SU2.qmul (p.1 - q.1) a.1 k
      fin_cases k <;> (simp [SU2.qmul, Pi.sub_apply]; ring)
    rw [hrew, hqmul_norm, qnormSq_su2, mul_one]
  have hchord_mul_left : ∀ a p q : SU2, su2ChordDist (a * p) (a * q) = su2ChordDist p q := fun a p q => by
    unfold su2ChordDist su2ChordSq
    have hrew : (a * p).1 - (a * q).1 = SU2.qmul a.1 (p.1 - q.1) := by
      funext k; simp only [Pi.sub_apply]
      change SU2.qmul a.1 p.1 k - SU2.qmul a.1 q.1 k = SU2.qmul a.1 (p.1 - q.1) k
      fin_cases k <;> (simp [SU2.qmul, Pi.sub_apply]; ring)
    rw [hrew, hqmul_norm, qnormSq_su2, one_mul]
  have hchord_tri : ∀ a b c : SU2, su2ChordDist a c ≤ su2ChordDist a b + su2ChordDist b c := fun a b c => by
    unfold su2ChordDist su2ChordSq
    have hrew : a.1 - c.1 = (a.1 - b.1) + (b.1 - c.1) := by funext k; simp
    rw [hrew]
    set p := a.1 - b.1; set q := b.1 - c.1
    have ha := qnormSq_nonneg p; have hb := qnormSq_nonneg q
    have hcs := qdot_sq_le p q
    have hdot : qdot p q ≤ Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q) := by
      have hsq : qdot p q ^ 2 ≤ (Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
      exact (le_abs_self _).trans habs
    have hexp : qnormSq (p + q) = qnormSq p + qnormSq q + 2 * qdot p q := by
      unfold qnormSq qdot; simp only [Pi.add_apply]; ring
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  have hfold_chord : ∀ (l : List (Fin (2 * T))) (hl : l.Nodup) (t₀ : Fin (2 * T))
      (a b : SU2) (g₁ g₂ : Fin (2 * T) → SU2), (∀ t, t ≠ t₀ → g₁ t = g₂ t) →
      su2ChordDist (l.foldl (fun acc t => acc * g₁ t) a) (l.foldl (fun acc t => acc * g₂ t) b) ≤
        (if t₀ ∈ l then su2ChordDist (g₁ t₀) (g₂ t₀) else 0) + su2ChordDist a b := by
    intro l; induction l with
    | nil => intro _ _ a b _ _ _; simp
    | cons hd tl ih =>
      intro hl t₀ a b g₁ g₂ hneq
      rw [List.nodup_cons] at hl; simp only [List.foldl_cons, List.mem_cons]
      by_cases hhd : hd = t₀
      · subst hhd
        have htl_eq : ∀ t ∈ tl, g₁ t = g₂ t := fun t ht => hneq t (fun h => hl.1 (h ▸ ht))
        have hfold_eq : ∀ (l' : List (Fin (2 * T))), (∀ t ∈ l', g₁ t = g₂ t) → ∀ (p q : SU2),
            su2ChordDist (l'.foldl (fun acc t => acc * g₁ t) p) (l'.foldl (fun acc t => acc * g₂ t) q) =
            su2ChordDist p q := by
          intro l'; induction l' with
          | nil => intro _ p q; rfl
          | cons t' tl' iht =>
            intro htl' p q; simp only [List.foldl_cons]
            rw [htl' t' (by simp), iht (fun t ht => htl' t (by simp [ht])), hchord_mul_right]
        rw [hfold_eq tl htl_eq]; simp only [true_or, ↓reduceIte]
        calc su2ChordDist (a * g₁ hd) (b * g₂ hd)
            ≤ su2ChordDist (a * g₁ hd) (a * g₂ hd) + su2ChordDist (a * g₂ hd) (b * g₂ hd) := hchord_tri _ _ _
          _ = su2ChordDist (g₁ hd) (g₂ hd) + su2ChordDist a b := by rw [hchord_mul_left, hchord_mul_right]
      · simp only [Ne.symm hhd, false_or, hneq hd hhd]
        simpa [hchord_mul_right] using ih hl.2 t₀ (a * g₂ hd) (b * g₂ hd) g₁ g₂ hneq
  let v : RemLink4 s L T → ℝ := fun e => if e ∈ A then 1 else 0
  have hF_lip : IsChordalRemLip s Px v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only [v]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, one_mul]
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp he
      have htr_le : ∀ p q : SU2, |SU2.normTrace p - SU2.normTrace q| ≤ su2ChordDist p q := fun p q => by
        unfold SU2.normTrace su2ChordDist su2ChordSq
        rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
        unfold qnormSq qdot; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (p.1 1 - q.1 1), sq_nonneg (p.1 2 - q.1 2), sq_nonneg (p.1 3 - q.1 3)]
      refine (htr_le _ _).trans ?_
      have h1 := hfold_chord (List.finRange (2 * T)) (List.nodup_finRange (2 * T)) t₀ 1 1
        (fun t => U (lx t)) (fun t => V (lx t))
        fun t ht => hUV (lx t) (fun h => ht (by
          have hv := congrArg Subtype.val h
          injection hv with hs1; injection hs1 with _ hs2; injection hs2 with _ hs3; exact (Prod.mk.inj hs3).2))
      have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      simpa [List.mem_finRange t₀, h0] using h1
    · simp only [he, ↓reduceIte, zero_mul]
      have hfold_congr : ∀ (l : List (Fin (2 * T))) (init : SU2),
          l.foldl (fun acc t => acc * U (lx t)) init = l.foldl (fun acc t => acc * V (lx t)) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons t tl ih =>
          intro init; simp only [List.foldl_cons]
          rw [hUV (lx t) (fun h => he (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))]
          exact ih _
      simp [Px, hfold_congr]
  have hPy_dep : ∀ U V : RemLink4 s L T → SU2, (∀ e ∈ B, U e = V e) → Py U = Py V := fun U V h => by
    have hfold_congr : ∀ (l : List (Fin (2 * T))) (init : SU2),
        l.foldl (fun acc t => acc * U (ly t)) init = l.foldl (fun acc t => acc * V (ly t)) init := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons t tl ih =>
        intro init; simp only [List.foldl_cons]
        rw [h (ly t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)]; exact ih _
    simp [Py, hfold_congr]
  have hoscG : ∀ U V : RemLink4 s L T → SU2, |Py U - Py V| ≤ 2 := fun U V => by
    dsimp only [Py]
    let gU : SU2 := (List.finRange (2 * T)).foldl (fun acc t => acc * U (ly t)) 1
    let gV : SU2 := (List.finRange (2 * T)).foldl (fun acc t => acc * V (ly t)) 1
    linarith [abs_sub (SU2.normTrace gU) (SU2.normTrace gV),
      SU2.abs_normTrace_le_one gU, SU2.abs_normTrace_le_one gV]
  have hdec := wilson4D_decimated_strong_coupling_decay_sharp L T hL hT s hβ_pos hα_lt A B hA hB
    hPx_cont hF_lip (fun e he => by dsimp only [v]; simp [he]) hPy_cont hPy_dep hoscG
  have hsumA : ∑ e ∈ A, v e ≤ 2 * (T : ℝ) := by
    have h1 : ∑ e ∈ A, v e = ∑ _e ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun e he => by simp [v, he]
    calc ∑ e ∈ A, v e = (A.card : ℝ) := by rw [h1]; simp
      _ ≤ ((2 * T : ℕ) : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (by simp))
      _ = 2 * (T : ℝ) := by push_cast; ring
  have hdist : spatialDist3 x y ≤
      linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) := by
    unfold linkFinsetDist4
    refine Finset.le_inf' (hB.image Subtype.val) _ fun b hb => ?_
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp heb
    unfold linkSetDist4
    refine Finset.le_inf' (hA.image Subtype.val) _ fun a ha => ?_
    obtain ⟨ea, hea, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hea
    simp only [lx, ly, linkDist4, siteDist4, spatialDist3, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hα_pos : 0 < alphaDecSharp β := by unfold alphaDecSharp; positivity
  have hlam : 0 < (-Real.log (alphaDecSharp β)) / 2 := by
    have := neg_pos.mpr (Real.log_neg hα_pos hα_lt); linarith
  calc |wilsonCov4 (2 * L) (2 * T) β (fun U => Px (fun e => U e.1)) (fun U => Py (fun e => U e.1))|
      ≤ 2 * (∑ e ∈ A, v e) * 2 *
          Real.exp (-((-Real.log (alphaDecSharp β)) / 2) *
            (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) : ℝ)) := hdec
    _ ≤ 8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDecSharp β)) / 2) * (spatialDist3 x y : ℝ)) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have hdist_r : (spatialDist3 x y : ℝ) ≤
            (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) : ℝ) := by
          exact_mod_cast hdist
        nlinarith

end Periodic4DSharpUpgrade

/-! ## Part 4: Exact `D₁` Decimation on `D₀`-Fixed `OpenBox4 (2*L) (2*T)` & Decay to `β = 9 / 25 = 0.36` -/

section DoublePerfectOpenBox4D

/-- `D₁`-decimated links inside `NonForestLink4 L T`. -/
abbrev BoxDecLink4 (L T : ℕ) := {e : NonForestLink4 L T // isBoxDecLink4 e.1 = true}

/-- Remaining links (`D₂ ∪ D₃` plus non-action wrapping links) inside `NonForestLink4 L T`. -/
abbrev BoxRemLink4 (L T : ℕ) := {e : NonForestLink4 L T // ¬ (isBoxDecLink4 e.1 = true)}

instance instDecidableEqBoxDecLink4 {L T : ℕ} : DecidableEq (BoxDecLink4 L T) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instDecidableEqBoxRemLink4 {L T : ℕ} : DecidableEq (BoxRemLink4 L T) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Lift any `BoxRemLink4 L T` into `RemLink4 (k4Shift 1) L T` (zero data loss!). -/
def boxRemToRem1 {L T : ℕ} (f : BoxRemLink4 L T) : RemLink4 (k4Shift 1) L T :=
  ⟨f.1.1, f.2⟩

/-- Lift any `D₁` link `e : DecLink4 (k4Shift 1) L T` into `BoxDecLink4 L T` (since `D₀ ∩ D₁ = ∅`). -/
def dec1ToBoxDec {L T : ℕ} (e : DecLink4 (k4Shift 1) L T) : BoxDecLink4 L T :=
  ⟨⟨e.1, fun hf => by
      have h0 := isForestLink4_disjoint_isBoxDecLink4 e.1 hf
      unfold isBoxDecLink4 at h0
      rw [e.2] at h0; exact Bool.noConfusion h0⟩, e.2⟩

/-- Measurable split of `NonForestLink4 L T → SU2` into `D₁` decimated and remaining links. -/
def splitBoxDecEquiv4 {L T : ℕ} :
    (NonForestLink4 L T → SU2) ≃ᵐ (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NonForestLink4 L T => SU2)
    (fun e => isBoxDecLink4 e.1 = true)

/-- Merge `D₀ = 1`, `D₁ = uD`, and `BoxRemLink4 = uR` into `Config4 (2 * L) (2 * T)`. -/
def mergeBox4 {L T : ℕ} (uD : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2) :
    Config4 (2 * L) (2 * T) :=
  mergeForest4 (fun _ => 1) (splitBoxDecEquiv4.symm (uD, uR))

lemma mergeBox4_apply_forest {L T : ℕ} (uD : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2)
    {e : Link4 (2 * L) (2 * T)} (hf : isForestLink4 e = true) :
    mergeBox4 uD uR e = 1 :=
  mergeForest4_apply_forest (fun _ => 1) _ ⟨e, hf⟩

lemma mergeBox4_apply_dec {L T : ℕ} (uD : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2)
    (e : BoxDecLink4 L T) :
    mergeBox4 uD uR e.1.1 = uD e := by
  unfold mergeBox4
  rw [mergeForest4_apply_nonForest (fun _ => 1) _ e.1]
  simp [splitBoxDecEquiv4, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]

lemma mergeBox4_apply_rem {L T : ℕ} (uD : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2)
    (e : BoxRemLink4 L T) :
    mergeBox4 uD uR e.1.1 = uR e := by
  unfold mergeBox4
  rw [mergeForest4_apply_nonForest (fun _ => 1) _ e.1]
  simp [splitBoxDecEquiv4, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]

lemma mergeBox4_apply_not_dec {L T : ℕ} (uD uD' : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2)
    {e : Link4 (2 * L) (2 * T)} (hnd : isBoxDecLink4 e = false) :
    mergeBox4 uD uR e = mergeBox4 uD' uR e := by
  by_cases hf : isForestLink4 e = true
  · rw [mergeBox4_apply_forest uD uR hf, mergeBox4_apply_forest uD' uR hf]
  · have hnd' : ¬ (isBoxDecLink4 e = true) := by simp [hnd]
    rw [mergeBox4_apply_rem uD uR ⟨⟨e, hf⟩, hnd'⟩, mergeBox4_apply_rem uD' uR ⟨⟨e, hf⟩, hnd'⟩]

/-- Open-box staple sum around a link `e` (summing ONLY over non-wrapping incident plaquettes). -/
def boxOpenStapleSum4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T)) (k : Fin 4) : ℝ :=
  if isOpenLink4 e then
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
      ((if boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν then (fwdStaple4 U e.1 e.2 ν).1 k else 0) +
       (if 0 < boxCoord4 e.1 ν then (bwdStaple4 U e.1 e.2 ν).1 k else 0))
  else 0

/-- Open-box staple sum around a `D₁`-decimated link `e` as a function ONLY of `uR : BoxRemLink4 L T → SU2`. -/
def boxDecStapleSum4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (uR : BoxRemLink4 L T → SU2) (e : BoxDecLink4 L T) : Fin 4 → ℝ :=
  boxOpenStapleSum4 (mergeBox4 (fun _ => 1) uR) e.1.1

lemma boxOpenStapleSum4_mergeBox4_eq {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)]
    (uD : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2) (e : BoxDecLink4 L T) :
    boxOpenStapleSum4 (mergeBox4 uD uR) e.1.1 = boxDecStapleSum4 uR e := by
  funext k; unfold boxDecStapleSum4 boxOpenStapleSum4
  split_ifs with hopen
  · refine Finset.sum_congr rfl fun ν hν => ?_
    have hne : e.1.1.2 ≠ ν := (Finset.mem_filter.mp hν).2.symm
    rcases not_isDecimatedLink4_of_dec_staple hL hT (k4Shift 1) hne e.2 with ⟨h1, h2, h3, h4, h5, h6⟩
    have hm : ∀ l : Link4 (2 * L) (2 * T), isDecimatedLink4 (k4Shift 1) l = false →
        mergeBox4 uD uR l = mergeBox4 (fun _ => 1) uR l := fun l hl =>
      mergeBox4_apply_not_dec uD (fun _ => 1) uR hl
    unfold fwdStaple4 bwdStaple4
    simp only [hm _ h1, hm _ h2, hm _ h3, hm _ h4, hm _ h5, hm _ h6]
  · rfl

private lemma boxCoord4_stepSite4_ne {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    boxCoord4 (stepSite4 x ν) μ = boxCoord4 x μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at hμν <;> rfl

private lemma boxCoord4_stepSite4_pos_iff {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (ν : Fin 4) :
    (0 < boxCoord4 (stepSite4 x ν) ν) ↔ (boxCoord4 x ν + 1 < boxDim4 (2 * L) (2 * T) ν) := by
  have hfin : ∀ {n : ℕ} [NeZero n] (a : Fin n), (0 < (finSuccMod a).val) ↔ (a.val + 1 < n) := by
    intro n _ a
    simp only [finSuccMod]
    have ha := a.isLt
    by_cases h : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]; omega
    · have heq : a.val + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases ν
  · exact hfin x0
  · exact hfin x1
  · exact hfin x2
  · exact hfin x3

private lemma continuous_mergeBox4 {L T : ℕ} :
    Continuous (fun p : (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2) => mergeBox4 p.1 p.2) :=
  continuous_pi fun l => by
    by_cases hf : isForestLink4 l = true
    · have heq : (fun p : (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2) => mergeBox4 p.1 p.2 l) = fun _ => 1 :=
        funext fun p => mergeBox4_apply_forest p.1 p.2 hf
      rw [heq]; exact continuous_const
    · by_cases hd : isBoxDecLink4 l = true
      · have heq : (fun p : (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2) => mergeBox4 p.1 p.2 l) =
            fun p => p.1 ⟨⟨l, hf⟩, hd⟩ := funext fun p => mergeBox4_apply_dec p.1 p.2 ⟨⟨l, hf⟩, hd⟩
        rw [heq]; exact (continuous_apply _).comp continuous_fst
      · have heq : (fun p : (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2) => mergeBox4 p.1 p.2 l) =
            fun p => p.2 ⟨⟨l, hf⟩, hd⟩ := funext fun p => mergeBox4_apply_rem p.1 p.2 ⟨⟨l, hf⟩, hd⟩
        rw [heq]; exact (continuous_apply _).comp continuous_snd

private lemma continuous_boxDecStapleSum4_coord {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (e : BoxDecLink4 L T) (k : Fin 4) :
    Continuous (fun uR : BoxRemLink4 L T → SU2 => boxDecStapleSum4 uR e k) := by
  unfold boxDecStapleSum4 boxOpenStapleSum4
  have hm : Continuous (fun uR : BoxRemLink4 L T → SU2 => mergeBox4 (fun _ => 1) uR) :=
    continuous_mergeBox4.comp ((continuous_const (y := (fun _ : BoxDecLink4 L T => (1 : SU2)))).prodMk continuous_id)
  split_ifs
  · refine continuous_finset_sum_dp _ fun ν _ => Continuous.add ?_ ?_
    · split_ifs
      · have h1 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (e.1.1.1, ν)) :=
          continuous_apply (e.1.1.1, ν)
        have h2 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (stepSite4 e.1.1.1 ν, e.1.1.2)) :=
          continuous_apply (stepSite4 e.1.1.1 ν, e.1.1.2)
        have h3 : Continuous (fun U : Config4 (2 * L) (2 * T) => (U (stepSite4 e.1.1.1 e.1.1.2, ν))⁻¹) :=
          ContinuousInv.continuous_inv.comp (continuous_apply (stepSite4 e.1.1.1 e.1.1.2, ν))
        have hfwd : Continuous (fun U : Config4 (2 * L) (2 * T) => (fwdStaple4 U e.1.1.1 e.1.1.2 ν).1 k) :=
          (continuous_su2_coord' k).comp ((h1.mul h2).mul h3)
        exact hfwd.comp hm
      · exact continuous_const
    · split_ifs
      · have h1 : Continuous (fun U : Config4 (2 * L) (2 * T) => (U (backSite4 e.1.1.1 ν, ν))⁻¹) :=
          ContinuousInv.continuous_inv.comp (continuous_apply (backSite4 e.1.1.1 ν, ν))
        have h2 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (backSite4 e.1.1.1 ν, e.1.1.2)) :=
          continuous_apply (backSite4 e.1.1.1 ν, e.1.1.2)
        have h3 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (stepSite4 (backSite4 e.1.1.1 ν) e.1.1.2, ν)) :=
          continuous_apply (stepSite4 (backSite4 e.1.1.1 ν) e.1.1.2, ν)
        have hbwd : Continuous (fun U : Config4 (2 * L) (2 * T) => (bwdStaple4 U e.1.1.1 e.1.1.2 ν).1 k) :=
          (continuous_su2_coord' k).comp ((h1.mul h2).mul h3)
        exact hbwd.comp hm
      · exact continuous_const
  · exact continuous_const

/-- **Exact `D₁`-Independent-Set Factorization of the `D₀`-Fixed Open-Box 4D Wilson Action:** -/
theorem openBoxAction4_eq_sum_decimated {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ)
    (uD : BoxDecLink4 L T → SU2) (uR : BoxRemLink4 L T → SU2) :
    openBoxAction4 β (mergeBox4 uD uR) =
      ∑ e : BoxDecLink4 L T, qdot (uD e).1 (fun k => β * boxDecStapleSum4 uR e k) := by
  set U : Config4 (2 * L) (2 * T) := mergeBox4 uD uR
  have hsum1 : ∑ e : BoxDecLink4 L T, qdot (U e.1.1).1 (boxOpenStapleSum4 U e.1.1) = openBoxAction4 1 U := by
    have hlink : ∀ e : Link4 (2 * L) (2 * T),
        qdot (U e).1 (boxOpenStapleSum4 U e) =
          if isOpenLink4 e then
            ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              ((if boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν then SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) else 0) +
               (if 0 < boxCoord4 e.1 ν then SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν) else 0))
          else 0 := fun e => by
      unfold boxOpenStapleSum4
      split_ifs with hopen
      · have hqsum : ∀ (S : Finset (Fin 4)) (f : Fin 4 → Fin 4 → ℝ),
            qdot (U e).1 (fun k => ∑ ν ∈ S, f ν k) = ∑ ν ∈ S, qdot (U e).1 (f ν) := fun S f => by
          unfold qdot; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [hqsum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hqadd : ∀ a b : Fin 4 → ℝ, qdot (U e).1 (fun k => a k + b k) = qdot (U e).1 a + qdot (U e).1 b := fun a b => by
          unfold qdot; ring
        rw [hqadd]
        congr 1
        · split_ifs
          · exact qdot_fwdStaple4 U e.1 e.2 ν
          · unfold qdot; simp
        · split_ifs
          · exact qdot_bwdStaple4 U e.1 e.2 ν
          · unfold qdot; simp
      · unfold qdot; simp
    have hsub : ∑ e : BoxDecLink4 L T, qdot (U e.1.1).1 (boxOpenStapleSum4 U e.1.1) =
        ∑ e : Link4 (2 * L) (2 * T), if isBoxDecLink4 e = true then qdot (U e).1 (boxOpenStapleSum4 U e) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (e : BoxDecLink4 L T) _ => e.1.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun a _ b _ h => Subtype.ext (Subtype.ext h))
        (fun e he => ⟨dec1ToBoxDec ⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    simp_rw [hlink]
    have hind_eq : ∀ e : Link4 (2 * L) (2 * T),
        (if isBoxDecLink4 e = true then
          if isOpenLink4 e then
            ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              ((if boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν then SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) else 0) +
               (if 0 < boxCoord4 e.1 ν then SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν) else 0))
          else 0 else 0) =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if isOpenPlaq4 e.1 e.2 ν then (if isBoxDecLink4 e then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) else 0) +
           (if isOpenLink4 e ∧ 0 < boxCoord4 e.1 ν then
              (if isBoxDecLink4 e then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν) else 0)) := by
      intro e
      by_cases hd : isBoxDecLink4 e = true <;> by_cases ho : isOpenLink4 e = true
      · simp only [hd, ho, ↓reduceIte, one_mul, true_and]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hop : (isOpenPlaq4 e.1 e.2 ν = true) ↔ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) := by
          unfold isOpenPlaq4; unfold isOpenLink4 at ho
          simp only [decide_eq_true_eq] at ho ⊢; exact ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩
        congr 1
        by_cases h1 : boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν
        · have h2 : isOpenPlaq4 e.1 e.2 ν = true := hop.mpr h1
          simp [h1, h2]
        · have h2 : isOpenPlaq4 e.1 e.2 ν = false := Bool.eq_false_iff.mpr (fun hp => h1 (hop.mp hp))
          simp [h1, h2]
      · simp only [hd, ho, Bool.false_eq_true, ↓reduceIte, false_and]
        symm; refine Finset.sum_eq_zero fun ν _ => ?_
        have hnot : isOpenPlaq4 e.1 e.2 ν = false := by
          unfold isOpenPlaq4; unfold isOpenLink4 at ho
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ho ⊢; exact fun h => ho h.1
        simp [hnot]
      · simp [hd]
      · simp [hd]
    simp_rw [hind_eq]
    rw [Fintype.sum_prod_type]
    have hswap :
        (∑ x : Site4 (2 * L) (2 * T), ∑ μ : Fin 4,
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
            ((if isOpenPlaq4 x μ ν then (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) else 0) +
             (if isOpenLink4 (x, μ) ∧ 0 < boxCoord4 x ν then
                (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν) else 0))) =
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 (2 * L) (2 * T),
            ((if isOpenPlaq4 x μ ν then (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) else 0) +
             (if isOpenLink4 (x, μ) ∧ 0 < boxCoord4 x ν then
                (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν) else 0)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hshift : ∀ (μ ν : Fin 4), ν ≠ μ →
        (∑ x : Site4 (2 * L) (2 * T),
          ((if isOpenPlaq4 x μ ν then (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) else 0) +
           (if isOpenLink4 (x, μ) ∧ 0 < boxCoord4 x ν then
              (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν) else 0))) =
        ∑ x : Site4 (2 * L) (2 * T),
          if isOpenPlaq4 x μ ν then
            ((if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) +
             (if isBoxDecLink4 (stepSite4 x ν, μ) then (1 : ℝ) else 0)) * SU2.normTrace (plaquetteHol4 U x μ ν)
          else 0 := fun μ ν hνμ => by
      rw [Finset.sum_add_distrib]
      have hre : (∑ x : Site4 (2 * L) (2 * T),
            if isOpenLink4 (x, μ) ∧ 0 < boxCoord4 x ν then
              (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν)
            else 0) =
          ∑ x : Site4 (2 * L) (2 * T),
            if isOpenPlaq4 x μ ν then
              (if isBoxDecLink4 (stepSite4 x ν, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν)
            else 0 := by
        let eν : Site4 (2 * L) (2 * T) ≃ Site4 (2 * L) (2 * T) :=
          ⟨fun x => stepSite4 x ν, fun x => backSite4 x ν,
            fun x => backSite4_stepSite4 x ν, fun x => stepSite4_backSite4 x ν⟩
        rw [← Equiv.sum_comp eν]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hback : backSite4 (eν x) ν = x := backSite4_stepSite4 x ν
        have heν_eq : eν x = stepSite4 x ν := rfl
        rw [hback, heν_eq]
        have hcond : (isOpenLink4 (stepSite4 x ν, μ) = true ∧ 0 < boxCoord4 (stepSite4 x ν) ν) ↔
            isOpenPlaq4 x μ ν = true := by
          unfold isOpenLink4 isOpenPlaq4
          rw [boxCoord4_stepSite4_ne x hνμ.symm, boxCoord4_stepSite4_pos_iff x ν]
          simp only [decide_eq_true_eq]
        by_cases h : isOpenPlaq4 x μ ν = true
        · have h' := hcond.mpr h; simp [h, h']
        · have h' : ¬ (isOpenLink4 (stepSite4 x ν, μ) = true ∧ 0 < boxCoord4 (stepSite4 x ν) ν) := fun hc => h (hcond.mp hc)
          simp [h, h']
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have hshift_all :
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 (2 * L) (2 * T),
            ((if isOpenPlaq4 x μ ν then (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) else 0) +
             (if isOpenLink4 (x, μ) ∧ 0 < boxCoord4 x ν then
                (if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν) else 0))) =
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 (2 * L) (2 * T),
            if isOpenPlaq4 x μ ν then
              ((if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) +
               (if isBoxDecLink4 (stepSite4 x ν, μ) then (1 : ℝ) else 0)) * SU2.normTrace (plaquetteHol4 U x μ ν)
            else 0 :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν => hshift μ ν (Finset.mem_filter.mp hν).2
    rw [hshift_all]
    have hnorm_symm : ∀ (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4),
        SU2.normTrace (plaquetteHol4 U x ν μ) = SU2.normTrace (plaquetteHol4 U x μ ν) := fun x μ ν => by
      rw [← SU2.normTrace_inv]; congr 1; unfold plaquetteHol4; group
    have hop_symm : ∀ (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4),
        isOpenPlaq4 x ν μ = isOpenPlaq4 x μ ν := fun x μ ν => by
      unfold isOpenPlaq4; rw [decide_eq_decide]; exact and_comm
    have hpair :
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 (2 * L) (2 * T),
            if isOpenPlaq4 x μ ν then
              ((if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) +
               (if isBoxDecLink4 (stepSite4 x ν, μ) then (1 : ℝ) else 0)) * SU2.normTrace (plaquetteHol4 U x μ ν)
            else 0) =
        ∑ x : Site4 (2 * L) (2 * T), ∑ p ∈ plaqPairs4,
          if isOpenPlaq4 x p.1 p.2 then
            (((if isBoxDecLink4 (x, p.1) then (1 : ℝ) else 0) +
              (if isBoxDecLink4 (stepSite4 x p.1, p.2) then (1 : ℝ) else 0) +
              (if isBoxDecLink4 (stepSite4 x p.2, p.1) then (1 : ℝ) else 0) +
              (if isBoxDecLink4 (x, p.2) then (1 : ℝ) else 0)) * SU2.normTrace (plaquetteHol4 U x p.1 p.2))
          else 0 := by
      trans (∑ x : Site4 (2 * L) (2 * T), ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          if isOpenPlaq4 x μ ν then
            ((if isBoxDecLink4 (x, μ) then (1 : ℝ) else 0) +
             (if isBoxDecLink4 (stepSite4 x ν, μ) then (1 : ℝ) else 0)) * SU2.normTrace (plaquetteHol4 U x μ ν)
          else 0)
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      refine Finset.sum_congr rfl fun x _ => ?_
      have hP : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      have hf0 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 0) = {1, 2, 3} := by decide
      have hf1 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 1) = {0, 2, 3} := by decide
      have hf2 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 2) = {0, 1, 3} := by decide
      have hf3 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 3) = {0, 1, 2} := by decide
      have hsumP : ∀ g : Fin 4 × Fin 4 → ℝ, ∑ p ∈ plaqPairs4, g p =
          g (0, 1) + g (0, 2) + g (0, 3) + g (1, 2) + g (1, 3) + g (2, 3) := fun g => by
        rw [hP]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true]; ring
      have hsum3 : ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c → ∀ g : Fin 4 → ℝ,
          ∑ ν ∈ ({a, b, c} : Finset (Fin 4)), g ν = g a + g b + g c := fun a b c hab hac hbc g => by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]; ring
      have hcombine : ∀ (b : Bool) (a1 a2 b1 b2 t : ℝ),
          (if b = true then (a1 + a2) * t else 0) + (if b = true then (b1 + b2) * t else 0) =
          if b = true then (a1 + b2 + a2 + b1) * t else 0 := fun b a1 a2 b1 b2 t => by
        cases b
        · simp
        · simp; ring
      rw [Fin.sum_univ_four, hf0, hf1, hf2, hf3,
        hsum3 1 2 3 (by decide) (by decide) (by decide),
        hsum3 0 2 3 (by decide) (by decide) (by decide),
        hsum3 0 1 3 (by decide) (by decide) (by decide),
        hsum3 0 1 2 (by decide) (by decide) (by decide),
        hsumP]
      rw [hnorm_symm x 0 1, hnorm_symm x 0 2, hnorm_symm x 0 3,
          hnorm_symm x 1 2, hnorm_symm x 1 3, hnorm_symm x 2 3,
          hop_symm x 0 1, hop_symm x 0 2, hop_symm x 0 3,
          hop_symm x 1 2, hop_symm x 1 3, hop_symm x 2 3]
      linarith [
        hcombine (isOpenPlaq4 x 0 1) (if isBoxDecLink4 (x, 0) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 1, 0) then 1 else 0)
          (if isBoxDecLink4 (x, 1) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 0, 1) then 1 else 0) (SU2.normTrace (plaquetteHol4 U x 0 1)),
        hcombine (isOpenPlaq4 x 0 2) (if isBoxDecLink4 (x, 0) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 2, 0) then 1 else 0)
          (if isBoxDecLink4 (x, 2) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 0, 2) then 1 else 0) (SU2.normTrace (plaquetteHol4 U x 0 2)),
        hcombine (isOpenPlaq4 x 0 3) (if isBoxDecLink4 (x, 0) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 3, 0) then 1 else 0)
          (if isBoxDecLink4 (x, 3) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 0, 3) then 1 else 0) (SU2.normTrace (plaquetteHol4 U x 0 3)),
        hcombine (isOpenPlaq4 x 1 2) (if isBoxDecLink4 (x, 1) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 2, 1) then 1 else 0)
          (if isBoxDecLink4 (x, 2) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 1, 2) then 1 else 0) (SU2.normTrace (plaquetteHol4 U x 1 2)),
        hcombine (isOpenPlaq4 x 1 3) (if isBoxDecLink4 (x, 1) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 3, 1) then 1 else 0)
          (if isBoxDecLink4 (x, 3) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 1, 3) then 1 else 0) (SU2.normTrace (plaquetteHol4 U x 1 3)),
        hcombine (isOpenPlaq4 x 2 3) (if isBoxDecLink4 (x, 2) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 3, 2) then 1 else 0)
          (if isBoxDecLink4 (x, 3) then 1 else 0) (if isBoxDecLink4 (stepSite4 x 2, 3) then 1 else 0) (SU2.normTrace (plaquetteHol4 U x 2 3))]
    rw [hpair]; unfold openBoxAction4; rw [one_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
    have hlt : p.1 ≠ p.2 := by
      have hP : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hP] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := isDecimatedLink4_plaq_unique hL hT (k4Shift 1) x hlt
    have h1R : (if isBoxDecLink4 (x, p.1) then (1 : ℝ) else 0) +
        (if isBoxDecLink4 (stepSite4 x p.1, p.2) then 1 else 0) +
        (if isBoxDecLink4 (stepSite4 x p.2, p.1) then 1 else 0) +
        (if isBoxDecLink4 (x, p.2) then 1 else 0) = 1 := by
      exact_mod_cast h1
    by_cases hop : isOpenPlaq4 x p.1 p.2 = true
    · simp only [hop, ↓reduceIte, h1R, one_mul]
    · simp [hop]
  have hact_scale : openBoxAction4 β U = β * openBoxAction4 1 U := by unfold openBoxAction4; ring
  rw [hact_scale, ← hsum1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hst := boxOpenStapleSum4_mergeBox4_eq hL hT uD uR e
  have hu : U e.1.1 = uD e := mergeBox4_apply_dec uD uR e
  rw [hu, hst]; unfold qdot; ring

/-- Exact double-reduced effective action on `BoxRemLink4 L T → SU2` after `D₀ = 1` gauge-fixing
AND exact `D₁` integration! -/
def boxDecimatedAction4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (β : ℝ) (uR : BoxRemLink4 L T → SU2) : ℝ :=
  ∑ e : BoxDecLink4 L T, Real.log (su2Z (fun k => β * boxDecStapleSum4 uR e k))

/-- **Exact Double-Perfect Partition / Expectation / Covariance Reduction on Literal `OpenBox4 (2*L) (2*T)`:** -/
theorem integral_openBoxWeight4_double_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ)
    {F : Config4 (2 * L) (2 * T) → ℝ} {FR : (BoxRemLink4 L T → SU2) → ℝ}
    (hF_cont : Continuous F)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), F (gaugeTransform4 g U) = F U)
    (hF_eq : ∀ uD uR, F (mergeBox4 uD uR) = FR uR) :
    ∫ U : Config4 (2 * L) (2 * T), F U * Real.exp (openBoxAction4 β U) ∂(piHaar (Link4 (2 * L) (2 * T))) =
      ∫ uR : BoxRemLink4 L T → SU2, FR uR * Real.exp (boxDecimatedAction4 β uR) ∂(piHaar (BoxRemLink4 L T)) := by
  have hact_cont : Continuous (openBoxAction4 (L := 2 * L) (T := 2 * T) β) := by
    unfold openBoxAction4
    refine continuous_const.mul (continuous_finset_sum_dp _ fun x _ => continuous_finset_sum_dp _ fun p _ => ?_)
    split_ifs
    · refine SU2.continuous_normTrace.comp ?_
      unfold plaquetteHol4
      have h1 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (x, p.1)) := continuous_apply (x, p.1)
      have h2 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (stepSite4 x p.1, p.2)) :=
        continuous_apply (stepSite4 x p.1, p.2)
      have h3 : Continuous (fun U : Config4 (2 * L) (2 * T) => (U (stepSite4 x p.2, p.1))⁻¹) :=
        ContinuousInv.continuous_inv.comp (continuous_apply (stepSite4 x p.2, p.1))
      have h4 : Continuous (fun U : Config4 (2 * L) (2 * T) => (U (x, p.2))⁻¹) :=
        ContinuousInv.continuous_inv.comp (continuous_apply (x, p.2))
      exact ((h1.mul h2).mul h3).mul h4
    · exact continuous_const
  have hFG_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) * Real.exp (openBoxAction4 β (gaugeTransform4 g U)) =
        F U * Real.exp (openBoxAction4 β U) := fun g U => by
    rw [hF_gi g U, openBoxAction4_gaugeTransform4 β g U]
  have hforest := openBox4_forest_gauge_exact_equivalence (F := fun U => F U * Real.exp (openBoxAction4 β U))
    (hF_cont.mul hact_cont.rexp) hFG_gi
  rw [hforest]
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : NonForestLink4 L T => su2Haar) (fun e : NonForestLink4 L T => isBoxDecLink4 e.1 = true)
  have hsplit : ∫ uNF : NonForestLink4 L T → SU2,
        F (mergeForest4 (fun _ => 1) uNF) * Real.exp (openBoxAction4 β (mergeForest4 (fun _ => 1) uNF))
        ∂(piHaar (NonForestLink4 L T)) =
      ∫ p : (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2),
        F (mergeBox4 p.1 p.2) * Real.exp (openBoxAction4 β (mergeBox4 p.1 p.2))
        ∂((piHaar (BoxDecLink4 L T)).prod (piHaar (BoxRemLink4 L T))) :=
    (hmp.symm.integral_comp' (fun uNF =>
      F (mergeForest4 (fun _ => 1) uNF) * Real.exp (openBoxAction4 β (mergeForest4 (fun _ => 1) uNF)))).symm
  rw [hsplit]
  have hint_prod : Integrable (fun p : (BoxDecLink4 L T → SU2) × (BoxRemLink4 L T → SU2) =>
      F (mergeBox4 p.1 p.2) * Real.exp (openBoxAction4 β (mergeBox4 p.1 p.2)))
      ((piHaar (BoxDecLink4 L T)).prod (piHaar (BoxRemLink4 L T))) :=
    (((hF_cont.comp continuous_mergeBox4).mul (hact_cont.comp continuous_mergeBox4).rexp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun uR => ?_)
  have hinner : ∀ uD : BoxDecLink4 L T → SU2,
      F (mergeBox4 uD uR) * Real.exp (openBoxAction4 β (mergeBox4 uD uR)) =
      FR uR * ∏ e : BoxDecLink4 L T, Real.exp (qdot (uD e).1 (fun k => β * boxDecStapleSum4 uR e k)) := fun uD => by
    rw [hF_eq uD uR, openBoxAction4_eq_sum_decimated hL hT β uD uR, Real.exp_sum]
  simp_rw [hinner, integral_const_mul]
  congr 1
  have hprod : ∫ uD : BoxDecLink4 L T → SU2,
        (∏ e : BoxDecLink4 L T, Real.exp (qdot (uD e).1 (fun k => β * boxDecStapleSum4 uR e k)))
        ∂(piHaar (BoxDecLink4 L T)) =
      ∏ e : BoxDecLink4 L T, su2Z (fun k => β * boxDecStapleSum4 uR e k) := by
    unfold piHaar su2Z
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (fun (e : BoxDecLink4 L T) (u : SU2) => Real.exp (qdot u.1 (fun k => β * boxDecStapleSum4 uR e k)))
  rw [hprod]
  unfold boxDecimatedAction4
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ => (Real.exp_log (su2Z_pos' _)).symm

theorem openBoxPartition4_double_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ) :
    openBoxPartition4 (2 * L) (2 * T) β = gibbsPartition (boxDecimatedAction4 (L := L) (T := T) β) := by
  have h := integral_openBoxWeight4_double_decimation hL hT β (F := fun _ => (1 : ℝ)) (FR := fun _ => 1)
    continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
  simpa [openBoxPartition4, gibbsPartition, gibbsWeight] using h

theorem openBoxExpect4_double_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ)
    {F : Config4 (2 * L) (2 * T) → ℝ} {FR : (BoxRemLink4 L T → SU2) → ℝ}
    (hF_cont : Continuous F)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), F (gaugeTransform4 g U) = F U)
    (hF_eq : ∀ uD uR, F (mergeBox4 uD uR) = FR uR) :
    openBoxExpect4 (2 * L) (2 * T) β F = gibbsExpect (boxDecimatedAction4 β) FR := by
  have hZ : gibbsPartition (openBoxAction4 (L := 2 * L) (T := 2 * T) β) =
      gibbsPartition (boxDecimatedAction4 (L := L) (T := T) β) :=
    openBoxPartition4_double_decimation hL hT β
  unfold openBoxExpect4 gibbsExpect gibbsWeight
  rw [hZ]
  have h := integral_openBoxWeight4_double_decimation hL hT β hF_cont hF_gi hF_eq
  exact congrArg (fun x : ℝ => (gibbsPartition (boxDecimatedAction4 (L := L) (T := T) β))⁻¹ * x) h

theorem openBoxCov4_double_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ)
    {F G : Config4 (2 * L) (2 * T) → ℝ} {FR GR : (BoxRemLink4 L T → SU2) → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), F (gaugeTransform4 g U) = F U)
    (hG_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), G (gaugeTransform4 g U) = G U)
    (hF_eq : ∀ uD uR, F (mergeBox4 uD uR) = FR uR)
    (hG_eq : ∀ uD uR, G (mergeBox4 uD uR) = GR uR) :
    openBoxCov4 (2 * L) (2 * T) β F G = gibbsCov (boxDecimatedAction4 β) FR GR := by
  have hFG := openBoxExpect4_double_decimation hL hT β (F := fun U => F U * G U) (FR := fun uR => FR uR * GR uR)
    (hF_cont.mul hG_cont)
    (fun g U => by rw [hF_gi g U, hG_gi g U])
    (fun uD uR => by rw [hF_eq uD uR, hG_eq uD uR])
  have hF := openBoxExpect4_double_decimation hL hT β hF_cont hF_gi hF_eq
  have hG := openBoxExpect4_double_decimation hL hT β hG_cont hG_gi hG_eq
  unfold openBoxExpect4 at hFG hF hG
  unfold openBoxCov4 gibbsCov
  rw [hFG, hF, hG]

/-- **Double-Perfect 4D Contraction Constant (`90 / 12 = 15 / 2`):**
`α_double(β) = (15 / 2) β² exp((25 / 16) β⁴) < 1` for ALL `0 < β ≤ 9 / 25 = 0.36` (`25.92×` `1/72`!). -/
def alphaDouble4D (β : ℝ) : ℝ := (15 / 2 : ℝ) * β ^ 2 * Real.exp ((25 / 16 : ℝ) * β ^ 4)

/-- **Unconditional Breaking of `β = 9 / 25 = 0.36` (`25.92×` wider than `1/72`!):** -/
theorem alphaDouble4D_lt_one_of_le_nine_div_25 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 9 / 25) :
    alphaDouble4D β < 1 := by
  unfold alphaDouble4D
  have hb2 : β ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := by nlinarith
  have hb4 : β ^ 4 ≤ (9 / 25 : ℝ) ^ 4 := by
    have : (β ^ 2) ^ 2 ≤ ((9 / 25 : ℝ) ^ 2) ^ 2 := by nlinarith [sq_nonneg β]
    linarith
  have hx_le : (25 / 16 : ℝ) * β ^ 4 ≤ (25 / 16 : ℝ) * (9 / 25 : ℝ) ^ 4 := by linarith
  have hx_lt1 : (25 / 16 : ℝ) * (9 / 25 : ℝ) ^ 4 < 1 := by norm_num
  have hexp : Real.exp ((25 / 16 : ℝ) * β ^ 4) ≤ 1 / (1 - (25 / 16 : ℝ) * (9 / 25 : ℝ) ^ 4) :=
    (Real.exp_le_exp.mpr hx_le).trans (exp_le_inv_one_sub_dp hx_lt1)
  calc (15 / 2 : ℝ) * β ^ 2 * Real.exp ((25 / 16 : ℝ) * β ^ 4)
      ≤ (15 / 2 : ℝ) * (9 / 25 : ℝ) ^ 2 * (1 / (1 - (25 / 16 : ℝ) * (9 / 25 : ℝ) ^ 4)) :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    _ < 1 := by norm_num

/-! ### Exact 6-Slot Open-Box Decomposition & Uniform `≤ 90` Dobrushin Matrix on `BoxRemLink4` -/

/-- Whether plaquette slot `k : Fin 6` around `f : BoxRemLink4 L T` is an OPEN (non-wrapping) plaquette. -/
def boxSlotOpen {L T : ℕ} (f : BoxRemLink4 L T) (k : Fin 6) : Bool :=
  let x := f.1.1.1
  let μ := f.1.1.2
  let ν := otherDir4 μ (slotDir k)
  isOpenLink4 f.1.1 &&
    (if slotFwd k then decide (boxCoord4 x ν + 1 < boxDim4 (2 * L) (2 * T) ν)
     else decide (0 < boxCoord4 x ν))

/-- Open-box 5-staple field `boxSlotR5`: zero if slot `k` is closed (outside the open box),
otherwise the sum of the OTHER open staples of `e = decSlotInfo (k4Shift 1) f k`. -/
def boxSlotR5 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) (uR : BoxRemLink4 L T → SU2) (k : Fin 6) : Fin 4 → ℝ :=
  if boxSlotOpen f k then
    let info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    let e := info.decLink.1
    let U0 := mergeBox4 (fun _ => 1) uR
    fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
      ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
        then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
       (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
        then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j))
  else fun _ => 0

/-- Rotated open-box 5-staple field `boxSlotRtilde f uR k : Fin 4 → ℝ` (zero if slot `k` is closed). -/
def boxSlotRtilde {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) (uR : BoxRemLink4 L T → SU2) (k : Fin 6) : Fin 4 → ℝ :=
  if boxSlotOpen f k then
    let info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    let U0 := mergeBox4 (fun _ => 1) uR
    let a := info.aFun U0
    let b := info.bFun U0
    let R5 := boxSlotR5 hL hT f uR k
    if info.invU then SU2.qmul (SU2.qmul b.1 (SU2.qconj R5)) a.1
    else SU2.qmul (SU2.qmul a⁻¹.1 R5) b⁻¹.1
  else fun _ => 0

private lemma qnormSq_qmul_dp (p q : Fin 4 → ℝ) : qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := by
  unfold qnormSq qdot SU2.qmul; ring

private lemma qnormSq_qconj_dp (p : Fin 4 → ℝ) : qnormSq (SU2.qconj p) = qnormSq p := by
  unfold qnormSq qdot SU2.qconj; ring

private lemma qmul_add_right_dp (p q r : Fin 4 → ℝ) : SU2.qmul p (q + r) = SU2.qmul p q + SU2.qmul p r := by
  funext k; fin_cases k <;> (simp [SU2.qmul, Pi.add_apply]; ring)

private lemma qmul_add_left_dp (p q r : Fin 4 → ℝ) : SU2.qmul (p + q) r = SU2.qmul p r + SU2.qmul q r := by
  funext k; fin_cases k <;> (simp [SU2.qmul, Pi.add_apply]; ring)

private lemma qmul_sub_right_dp (p q r : Fin 4 → ℝ) : SU2.qmul p (q - r) = SU2.qmul p q - SU2.qmul p r := by
  funext k; fin_cases k <;> (simp [SU2.qmul, Pi.sub_apply]; ring)

private lemma qmul_sub_left_dp (p q r : Fin 4 → ℝ) : SU2.qmul (p - q) r = SU2.qmul p r - SU2.qmul q r := by
  funext k; fin_cases k <;> (simp [SU2.qmul, Pi.sub_apply]; ring)

private lemma qconj_add_dp (p q : Fin 4 → ℝ) : SU2.qconj (p + q) = SU2.qconj p + SU2.qconj q := by
  funext k; fin_cases k <;> simp [SU2.qconj, Pi.add_apply, add_comm]

private lemma qconj_sub_dp (p q : Fin 4 → ℝ) : SU2.qconj (p - q) = SU2.qconj p - SU2.qconj q := by
  funext k; fin_cases k <;> simp [SU2.qconj, Pi.sub_apply, sub_eq_add_neg, add_comm]

private lemma qnorm_tri_dp (p q : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (p + q)) ≤ Real.sqrt (qnormSq p) + Real.sqrt (qnormSq q) := by
  have ha := qnormSq_nonneg p; have hb := qnormSq_nonneg q
  have hcs := qdot_sq_le p q
  have hdot : qdot p q ≤ Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q) := by
    have hsq : qdot p q ^ 2 ≤ (Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
    exact (le_abs_self _).trans habs
  have hexp : qnormSq (p + q) = qnormSq p + qnormSq q + 2 * qdot p q := by
    unfold qnormSq qdot; simp only [Pi.add_apply]; ring
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith

private lemma qnorm_sub_tri_dp (p q r : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (p - r)) ≤ Real.sqrt (qnormSq (p - q)) + Real.sqrt (qnormSq (q - r)) := by
  have hrew : p - r = (p - q) + (q - r) := by funext k; simp
  rw [hrew]; exact qnorm_tri_dp _ _

private lemma qnormSq_su2_sub_inv_dp (a b : SU2) : qnormSq (a⁻¹.1 - b⁻¹.1) = qnormSq (a.1 - b.1) := by
  have h : a⁻¹.1 - b⁻¹.1 = SU2.qconj (a.1 - b.1) := by
    change SU2.qconj a.1 - SU2.qconj b.1 = _; exact (qconj_sub_dp a.1 b.1).symm
  rw [h, qnormSq_qconj_dp]

private lemma su2ChordDist_mul3_le_dp (a b c a' b' c' : SU2) :
    Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b * c).1)) ≤
      su2ChordDist a' a + su2ChordDist b' b + su2ChordDist c' c := by
  have h1 : Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b' * c').1)) = su2ChordDist a' a := by
    unfold su2ChordDist su2ChordSq
    have hrew : (a' * b' * c').1 - (a * b' * c').1 = SU2.qmul (a'.1 - a.1) (b' * c').1 := by
      rw [mul_assoc a', mul_assoc a]
      change SU2.qmul a'.1 (b' * c').1 - SU2.qmul a.1 (b' * c').1 = _
      exact (qmul_sub_left_dp a'.1 a.1 (b' * c').1).symm
    rw [hrew, qnormSq_qmul_dp, qnormSq_su2, mul_one]
  have h2 : Real.sqrt (qnormSq ((a * b' * c').1 - (a * b * c').1)) = su2ChordDist b' b := by
    unfold su2ChordDist su2ChordSq
    have hrew : (a * b' * c').1 - (a * b * c').1 = SU2.qmul (SU2.qmul a.1 (b'.1 - b.1)) c'.1 := by
      change SU2.qmul (SU2.qmul a.1 b'.1) c'.1 - SU2.qmul (SU2.qmul a.1 b.1) c'.1 = _
      rw [← qmul_sub_left_dp, ← qmul_sub_right_dp]
    rw [hrew, qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  have h3 : Real.sqrt (qnormSq ((a * b * c').1 - (a * b * c).1)) = su2ChordDist c' c := by
    unfold su2ChordDist su2ChordSq
    have hrew : (a * b * c').1 - (a * b * c).1 = SU2.qmul (a * b).1 (c'.1 - c.1) := by
      change SU2.qmul (a * b).1 c'.1 - SU2.qmul (a * b).1 c.1 = _
      exact (qmul_sub_right_dp (a * b).1 c'.1 c.1).symm
    rw [hrew, qnormSq_qmul_dp, qnormSq_su2, one_mul]
  calc Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b * c).1))
      ≤ Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b' * c').1)) +
        Real.sqrt (qnormSq ((a * b' * c').1 - (a * b * c).1)) := qnorm_sub_tri_dp _ _ _
    _ ≤ Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b' * c').1)) +
        (Real.sqrt (qnormSq ((a * b' * c').1 - (a * b * c').1)) +
         Real.sqrt (qnormSq ((a * b * c').1 - (a * b * c).1))) :=
        add_le_add le_rfl (qnorm_sub_tri_dp _ _ _)
    _ = su2ChordDist a' a + su2ChordDist b' b + su2ChordDist c' c := by rw [h1, h2, h3]; ring

private lemma qnorm_sandwich_diff_le_dp (a b a' b' : SU2) (R R' : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1)) ≤
      su2ChordDist a' a * Real.sqrt (qnormSq R') + Real.sqrt (qnormSq (R' - R)) +
      Real.sqrt (qnormSq R) * su2ChordDist b' b := by
  have h1 : Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R') b'.1)) =
      su2ChordDist a' a * Real.sqrt (qnormSq R') := by
    rw [← qmul_sub_left_dp, ← qmul_sub_left_dp, qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_su2, mul_one,
      Real.sqrt_mul (qnormSq_nonneg _)]; rfl
  have h2 : Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b'.1)) =
      Real.sqrt (qnormSq (R' - R)) := by
    rw [← qmul_sub_left_dp, ← qmul_sub_right_dp, qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  have h3 : Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R) b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1)) =
      Real.sqrt (qnormSq R) * su2ChordDist b' b := by
    rw [← qmul_sub_right_dp, qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_su2, one_mul,
      Real.sqrt_mul (qnormSq_nonneg _)]; rfl
  calc Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1))
      ≤ Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R') b'.1)) +
        Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1)) :=
        qnorm_sub_tri_dp _ _ _
    _ ≤ Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R') b'.1)) +
        (Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b'.1)) +
         Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R) b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1))) :=
        add_le_add le_rfl (qnorm_sub_tri_dp _ _ _)
    _ = su2ChordDist a' a * Real.sqrt (qnormSq R') + Real.sqrt (qnormSq (R' - R)) +
        Real.sqrt (qnormSq R) * su2ChordDist b' b := by rw [h1, h2, h3]; ring

private lemma decSlotInfo_stapleDir_ne_dp {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (f : RemLink4 s L T) (k : Fin 6) :
    (decSlotInfo hL hT s f k).stapleDir ≠ (decSlotInfo hL hT s f k).decLink.1.2 := by
  dsimp only [decSlotInfo]
  split_ifs <;> first | exact otherDir4_ne _ _ | exact (otherDir4_ne _ _).symm

/-- `qnormSq (boxSlotR5) ≤ 25` uniformly on interior AND boundary links! -/
lemma qnormSq_boxSlotR5_le_25 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) (uR : BoxRemLink4 L T → SU2) (k : Fin 6) :
    qnormSq (boxSlotR5 hL hT f uR k) ≤ 25 := by
  unfold boxSlotR5
  by_cases hopen : boxSlotOpen f k = true
  · simp only [hopen, ↓reduceIte]
    set info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    set e := info.decLink.1
    set U0 := mergeBox4 (fun _ => 1) uR
    have hdir_ne : info.stapleDir ≠ e.2 := decSlotInfo_stapleDir_ne_dp hL hT (k4Shift 1) (boxRemToRem1 f) k
    let S : Finset (Fin 4 × Bool) :=
      (Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2)).erase (info.stapleDir, info.isFwdOfDec)
    have hmem : (info.stapleDir, info.isFwdOfDec) ∈ Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
    have hcard : S.card = 5 := by
      rw [Finset.card_erase_of_mem hmem]
      have h6 : (Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2)).card = 6 := by
        generalize e.2 = μ; fin_cases μ <;> decide
      omega
    let vec : Fin 4 × Bool → Fin 4 → ℝ := fun p j =>
      if p.2 then (if boxCoord4 e.1 p.1 + 1 < boxDim4 (2 * L) (2 * T) p.1 then (fwdStaple4 U0 e.1 e.2 p.1).1 j else 0)
      else (if 0 < boxCoord4 e.1 p.1 then (bwdStaple4 U0 e.1 e.2 p.1).1 j else 0)
    have hvec_norm : ∀ p, Real.sqrt (qnormSq (vec p)) ≤ 1 := fun p => by
      dsimp only [vec]; cases p.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split_ifs
        · simp [qnormSq_su2]
        · simp [qnormSq, qdot]
      · split_ifs
        · simp [qnormSq_su2]
        · simp [qnormSq, qdot]
    have hsum_eq : (fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
          then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
         (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
          then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j))) = fun j => ∑ p ∈ S, vec p j := by
      funext j
      have hfilt : (Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2)) =
          (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)) ×ˢ (Finset.univ : Finset Bool) := by
        ext ⟨ν, b⟩; simp
      have htot : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2), vec p j =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), (vec (ν, true) j + vec (ν, false) j) := by
        rw [hfilt, Finset.sum_product]
        refine Finset.sum_congr rfl fun ν _ => by simp
      have htot2 : (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
              then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
             (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
              then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j))) +
          vec (info.stapleDir, info.isFwdOfDec) j =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), (vec (ν, true) j + vec (ν, false) j) := by
        have hdir_mem : info.stapleDir ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
        rw [← Finset.add_sum_erase _ _ hdir_mem, ← Finset.add_sum_erase _ _ hdir_mem]
        have hrest : ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
              ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
                then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
               (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
                then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)) =
            ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
              (vec (ν, true) j + vec (ν, false) j) :=
          Finset.sum_congr rfl fun ν hν => by
            have hne := (Finset.mem_erase.mp hν).1
            dsimp only [vec]; simp only [hne, false_and, false_or, ↓reduceIte, Bool.false_eq_true]
            split_ifs <;> rfl
        rw [hrest]; cases info.isFwdOfDec
        · dsimp only [vec]
          by_cases h1 : boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir <;>
            by_cases h2 : 0 < boxCoord4 e.1 info.stapleDir <;>
            simp [h1, h2] <;> ring
        · dsimp only [vec]
          by_cases h1 : boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir <;>
            by_cases h2 : 0 < boxCoord4 e.1 info.stapleDir <;>
            simp [h1, h2] <;> ring
      have hsumS : (∑ p ∈ S, vec p j) + vec (info.stapleDir, info.isFwdOfDec) j =
          ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2), vec p j := by
        dsimp only [S]; rw [add_comm]; exact Finset.add_sum_erase _ (fun p => vec p j) hmem
      linarith
    have hnorm_sum : ∀ (T : Finset (Fin 4 × Bool)),
        Real.sqrt (qnormSq (fun j => ∑ p ∈ T, vec p j)) ≤ (T.card : ℝ) := by
      intro T; induction T using Finset.cons_induction with
      | empty => simp [qnormSq, qdot]
      | cons a s' ha ih =>
        have hrew : (fun j => ∑ p ∈ Finset.cons a s' ha, vec p j) = vec a + (fun j => ∑ p ∈ s', vec p j) := by
          funext j; rw [Finset.sum_cons]; rfl
        rw [hrew, Finset.card_cons, Nat.cast_add, Nat.cast_one]
        calc Real.sqrt (qnormSq (vec a + fun j => ∑ p ∈ s', vec p j))
            ≤ Real.sqrt (qnormSq (vec a)) + Real.sqrt (qnormSq (fun j => ∑ p ∈ s', vec p j)) := qnorm_tri_dp _ _
          _ ≤ 1 + (s'.card : ℝ) := add_le_add (hvec_norm a) ih
          _ = (s'.card : ℝ) + 1 := add_comm _ _
    have h5 : Real.sqrt (qnormSq (fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
          then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
         (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
          then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)))) ≤ 5 := by
      rw [hsum_eq]; simpa [hcard] using hnorm_sum S
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    rw [Real.sq_sqrt (qnormSq_nonneg _)] at hsq
    have h25 : (5 : ℝ) ^ 2 = 25 := by norm_num
    linarith
  · simp [hopen, qnormSq, qdot]

lemma qnormSq_boxSlotRtilde_le_25 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) (uR : BoxRemLink4 L T → SU2) (k : Fin 6) :
    qnormSq (boxSlotRtilde hL hT f uR k) ≤ 25 := by
  unfold boxSlotRtilde
  by_cases hopen : boxSlotOpen f k = true
  · simp only [hopen, ↓reduceIte]
    have heq : qnormSq (if (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).invU then
        SU2.qmul (SU2.qmul ((decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).bFun (mergeBox4 (fun _ => 1) uR)).1
          (SU2.qconj (boxSlotR5 hL hT f uR k)))
          ((decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).aFun (mergeBox4 (fun _ => 1) uR)).1
      else SU2.qmul (SU2.qmul ((decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).aFun (mergeBox4 (fun _ => 1) uR))⁻¹.1
          (boxSlotR5 hL hT f uR k))
          ((decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).bFun (mergeBox4 (fun _ => 1) uR))⁻¹.1) =
        qnormSq (boxSlotR5 hL hT f uR k) := by
      split_ifs
      · rw [qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_qconj_dp, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
      · rw [qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
    rw [heq]; exact qnormSq_boxSlotR5_le_25 hL hT f uR k
  · simp [hopen, qnormSq, qdot]

private lemma boxCoord4_backSite4_ne {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    boxCoord4 (backSite4 x ν) μ = boxCoord4 x μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at hμν <;> rfl

private lemma boxCoord4_backSite4_succ_lt_iff {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (ν : Fin 4) :
    (boxCoord4 (backSite4 x ν) ν + 1 < boxDim4 (2 * L) (2 * T) ν) ↔ (0 < boxCoord4 x ν) := by
  have h := boxCoord4_stepSite4_pos_iff (backSite4 x ν) ν
  rw [stepSite4_backSite4 x ν] at h; exact h.symm

private lemma decSlotInfo_box_fwd_cases_dp {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (f : BoxRemLink4 L T) (k : Fin 6)
    (hsf : slotFwd k = true)
    (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4)
    (hx : f.1.1.1 = x) (hμ : f.1.1.2 = μ) (hν : otherDir4 μ (slotDir k) = ν) :
    let info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    (info.decLink.1 = (stepSite4 x ν, μ) ∧ info.stapleDir = ν ∧ info.isFwdOfDec = false ∧ info.invU = false ∧
      info.other1 = (x, ν) ∧ info.other2 = (stepSite4 x μ, ν) ∧
      info.aFun = (fun U => (U (x, ν))⁻¹) ∧ info.bFun = (fun U => U (stepSite4 x μ, ν))) ∨
    (info.decLink.1 = (x, ν) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true ∧ info.invU = false ∧
      info.other1 = (stepSite4 x μ, ν) ∧ info.other2 = (stepSite4 x ν, μ) ∧
      info.aFun = (fun _ => 1) ∧ info.bFun = (fun U => U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹)) ∨
    (info.decLink.1 = (stepSite4 x μ, ν) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false ∧ info.invU = true ∧
      info.other1 = (x, ν) ∧ info.other2 = (stepSite4 x ν, μ) ∧
      info.aFun = (fun _ => 1) ∧ info.bFun = (fun U => U (x, ν) * U (stepSite4 x ν, μ))) := by
  subst hx; subst hμ; subst hν
  dsimp only [decSlotInfo, boxRemToRem1]
  simp only [hsf, ↓reduceIte]
  split_ifs
  · left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · right; right; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma decSlotInfo_box_bwd_cases_dp {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (f : BoxRemLink4 L T) (k : Fin 6)
    (hsf : slotFwd k = false)
    (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4)
    (hx : f.1.1.1 = x) (hμ : f.1.1.2 = μ) (hν : otherDir4 μ (slotDir k) = ν) :
    let info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    let bx := backSite4 x ν
    (info.decLink.1 = (bx, μ) ∧ info.stapleDir = ν ∧ info.isFwdOfDec = true ∧ info.invU = false ∧
      info.other1 = (bx, ν) ∧ info.other2 = (stepSite4 bx μ, ν) ∧
      info.aFun = (fun U => U (bx, ν)) ∧ info.bFun = (fun U => (U (stepSite4 bx μ, ν))⁻¹)) ∨
    (info.decLink.1 = (bx, ν) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true ∧ info.invU = true ∧
      info.other1 = (bx, μ) ∧ info.other2 = (stepSite4 bx μ, ν) ∧
      info.aFun = (fun U => U (bx, μ) * U (stepSite4 bx μ, ν)) ∧ info.bFun = (fun _ => 1)) ∨
    (info.decLink.1 = (stepSite4 bx μ, ν) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false ∧ info.invU = false ∧
      info.other1 = (bx, μ) ∧ info.other2 = (bx, ν) ∧
      info.aFun = (fun U => (U (bx, μ))⁻¹ * U (bx, ν)) ∧ info.bFun = (fun _ => 1)) := by
  subst hx; subst hμ; subst hν
  dsimp only [decSlotInfo, boxRemToRem1]
  simp only [hsf, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · right; right; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact equivalence: slot `k` around `f` is open iff `e_k = info.decLink` is open AND its
`(info.stapleDir, info.isFwdOfDec)` staple is open! -/
lemma boxSlotOpen_iff_dec_staple_open {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (f : BoxRemLink4 L T) (k : Fin 6) :
    boxSlotOpen f k = true ↔
      (isOpenLink4 (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).decLink.1 = true ∧
        if (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).isFwdOfDec then
          boxCoord4 (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).decLink.1.1
            (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).stapleDir + 1 <
            boxDim4 (2 * L) (2 * T) (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).stapleDir
        else
          0 < boxCoord4 (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).decLink.1.1
            (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).stapleDir) := by
  unfold boxSlotOpen isOpenLink4; dsimp only
  set x := f.1.1.1
  set μ := f.1.1.2
  set ν := otherDir4 μ (slotDir k)
  have hμν : μ ≠ ν := (otherDir4_ne μ (slotDir k)).symm
  cases hsf : slotFwd k
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rcases decSlotInfo_box_bwd_cases_dp hL hT f k hsf x μ ν rfl rfl rfl with
      ⟨hdec, hsd, hfw, _, _, _, _, _⟩ | ⟨hdec, hsd, hfw, _, _, _, _, _⟩ | ⟨hdec, hsd, hfw, _, _, _, _, _⟩
    · rw [hdec, hsd, hfw]; simp only [↓reduceIte]
      rw [boxCoord4_backSite4_ne x hμν, boxCoord4_backSite4_succ_lt_iff x ν]
    · rw [hdec, hsd, hfw]; simp only [↓reduceIte]
      rw [boxCoord4_backSite4_ne x hμν, boxCoord4_backSite4_succ_lt_iff x ν]; exact and_comm
    · rw [hdec, hsd, hfw]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [boxCoord4_stepSite4_ne (backSite4 x ν) hμν.symm,
        boxCoord4_stepSite4_pos_iff (backSite4 x ν) μ, boxCoord4_backSite4_ne x hμν,
        boxCoord4_backSite4_succ_lt_iff x ν]; exact and_comm
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rcases decSlotInfo_box_fwd_cases_dp hL hT f k hsf x μ ν rfl rfl rfl with
      ⟨hdec, hsd, hfw, _, _, _, _, _⟩ | ⟨hdec, hsd, hfw, _, _, _, _, _⟩ | ⟨hdec, hsd, hfw, _, _, _, _, _⟩
    · rw [hdec, hsd, hfw]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [boxCoord4_stepSite4_ne x hμν, boxCoord4_stepSite4_pos_iff x ν]
    · rw [hdec, hsd, hfw]; simp only [↓reduceIte]; exact and_comm
    · rw [hdec, hsd, hfw]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [boxCoord4_stepSite4_ne x hμν.symm, boxCoord4_stepSite4_pos_iff x μ]; exact and_comm

private lemma finPredMod_ne_self_dp {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) : finPredMod a ≠ a := by
  intro h; apply finSuccMod_ne_self hn (finPredMod a); rw [finSuccMod_finPredMod, h]

private lemma finSuccMod_ne_finPredMod_dp {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) :
    finSuccMod a ≠ finPredMod a := by
  intro h; have hv := congrArg Fin.val h; simp only [finSuccMod, finPredMod] at hv
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp only [h0, zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
  · by_cases hlast : a.val + 1 = n
    · rw [hlast, Nat.mod_self] at hv
      have h1 : a.val + n - 1 = (a.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < n)] at hv
      have h1 : a.val + n - 1 = (a.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)] at hv; omega

private lemma stepSite4_ne_stepSite4_dp {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (h : μ ≠ ν) :
    stepSite4 x μ ≠ stepSite4 x ν ∧ stepSite4 x μ ≠ backSite4 x ν ∧ backSite4 x μ ≠ backSite4 x ν := by
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  have hsL : ∀ a : Fin (2 * L), a ≠ finSuccMod a := fun a => (finSuccMod_ne_self h2L a).symm
  have hsT : ∀ a : Fin (2 * T), a ≠ finSuccMod a := fun a => (finSuccMod_ne_self h2T a).symm
  have hpL : ∀ a : Fin (2 * L), a ≠ finPredMod a := fun a => (finPredMod_ne_self_dp h2L a).symm
  have hpT : ∀ a : Fin (2 * T), a ≠ finPredMod a := fun a => (finPredMod_ne_self_dp h2T a).symm
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at h <;>
    simp [stepSite4, backSite4, finSuccMod_ne_self h2L, finSuccMod_ne_self h2T,
      finPredMod_ne_self_dp h2L, finPredMod_ne_self_dp h2T, hsL, hsT, hpL, hpT]

private lemma stepSite4_ne_backSite4_same_dp {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    stepSite4 x μ ≠ backSite4 x μ := by
  have h3L : 3 ≤ 2 * L := by omega
  have h3T : 3 ≤ 2 * T := by omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSite4, backSite4, finSuccMod_ne_finPredMod_dp h3L, finSuccMod_ne_finPredMod_dp h3T]

private lemma backSite4_ne_self_dp {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    backSite4 x μ ≠ x := by
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [backSite4, finPredMod_ne_self_dp h2L, finPredMod_ne_self_dp h2T]

private lemma stepSite4_ne_self_dp {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    stepSite4 x μ ≠ x := by
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSite4, finSuccMod_ne_self h2L, finSuccMod_ne_self h2T]

private lemma stepSite4_backSite4_comm_dp {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν) :
    stepSite4 (backSite4 x μ) ν = backSite4 (stepSite4 x ν) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at h <;> rfl

/-- If `e : BoxDecLink4 L T` is NOT among the 6 touching decimated links of `f`, then updating `f`
leaves `boxDecStapleSum4 _ e` completely unchanged! -/
private lemma boxDecStapleSum4_update_eq_of_not_touching {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) (uR : BoxRemLink4 L T → SU2) (u : SU2) (e : BoxDecLink4 L T)
    (hnot : ∀ k : Fin 6, dec1ToBoxDec (decTouching4 hL hT (k4Shift 1) (boxRemToRem1 f) k) ≠ e) :
    boxDecStapleSum4 (Function.update uR f u) e = boxDecStapleSum4 uR e := by
  -- Helper: if any link of a forward/backward staple of e equals f.1.1, then e = decTouching4 f k for some k!
  have hno_hit : ∀ ν : Fin 4, ν ≠ e.1.1.2 →
      (e.1.1.1, ν) ≠ f.1.1 ∧ (stepSite4 e.1.1.1 ν, e.1.1.2) ≠ f.1.1 ∧
      (stepSite4 e.1.1.1 e.1.1.2, ν) ≠ f.1.1 ∧ (backSite4 e.1.1.1 ν, ν) ≠ f.1.1 ∧
      (backSite4 e.1.1.1 ν, e.1.1.2) ≠ f.1.1 ∧ (stepSite4 (backSite4 e.1.1.1 ν) e.1.1.2, ν) ≠ f.1.1 := by
    intro ν hν
    have hcontra_fwd : ∀ (d : Fin 4), d ≠ f.1.1.2 →
        (e.1.1 = (stepSite4 f.1.1.1 d, f.1.1.2) ∨ e.1.1 = (f.1.1.1, d) ∨ e.1.1 = (stepSite4 f.1.1.1 f.1.1.2, d)) → False := by
      intro d hd hor
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.1.2 d hd
      let k : Fin 6 := ⟨2 * i.val, by omega⟩
      have hk_dir : slotDir k = i := Fin.ext (by simp [slotDir, k])
      have hk_fwd : slotFwd k = true := by simp [slotFwd, k]
      apply hnot k
      apply Subtype.ext; apply Subtype.ext
      change (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).decLink.1 = e.1.1
      have huniq := isDecimatedLink4_plaq_unique hL hT (k4Shift 1) f.1.1.1 hd.symm
      have hf_false : isDecimatedLink4 (k4Shift 1) f.1.1 = false := Bool.eq_false_iff.mpr f.2
      have he_true : isDecimatedLink4 (k4Shift 1) e.1.1 = true := e.2
      unfold decSlotInfo boxRemToRem1
      simp only [hk_fwd, hk_dir, hi, ↓reduceIte]
      rcases hor with heq | heq | heq
      · have h0 : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 d, f.1.1.2) = true := heq ▸ he_true
        simp [h0, heq]
      · have h1 : isDecimatedLink4 (k4Shift 1) (f.1.1.1, d) = true := heq ▸ he_true
        have h0 : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 d, f.1.1.2) = false := by
          cases hc : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 d, f.1.1.2)
          · rfl
          · simp [hf_false, h1, hc] at huniq
        simp [h0, h1, heq]
      · have h2 : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 f.1.1.2, d) = true := heq ▸ he_true
        have h0 : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 d, f.1.1.2) = false := by
          cases hc : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 d, f.1.1.2)
          · rfl
          · simp [hf_false, h2, hc] at huniq; split_ifs at huniq <;> omega
        have h1 : isDecimatedLink4 (k4Shift 1) (f.1.1.1, d) = false := by
          cases hc : isDecimatedLink4 (k4Shift 1) (f.1.1.1, d)
          · rfl
          · simp [hf_false, h2, hc] at huniq
        simp [h0, h1, heq]
    have hcontra_bwd : ∀ (d : Fin 4), d ≠ f.1.1.2 →
        (e.1.1 = (backSite4 f.1.1.1 d, f.1.1.2) ∨ e.1.1 = (backSite4 f.1.1.1 d, d) ∨
         e.1.1 = (stepSite4 (backSite4 f.1.1.1 d) f.1.1.2, d)) → False := by
      intro d hd hor
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.1.2 d hd
      let k : Fin 6 := ⟨2 * i.val + 1, by omega⟩
      have hk_dir : slotDir k = i := Fin.ext (by simp [slotDir, k]; omega)
      have hk_fwd : slotFwd k = false := by simp [slotFwd, k]
      apply hnot k
      apply Subtype.ext; apply Subtype.ext
      change (decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k).decLink.1 = e.1.1
      have huniq := isDecimatedLink4_plaq_unique hL hT (k4Shift 1) (backSite4 f.1.1.1 d) hd.symm
      have hf_false : isDecimatedLink4 (k4Shift 1) (stepSite4 (backSite4 f.1.1.1 d) d, f.1.1.2) = false := by
        rw [stepSite4_backSite4 f.1.1.1 d]; exact Bool.eq_false_iff.mpr f.2
      have he_true : isDecimatedLink4 (k4Shift 1) e.1.1 = true := e.2
      unfold decSlotInfo boxRemToRem1
      simp only [hk_fwd, hk_dir, hi, Bool.false_eq_true, ↓reduceIte]
      rcases hor with heq | heq | heq
      · have h0 : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, f.1.1.2) = true := heq ▸ he_true
        simp [h0, heq]
      · have h1 : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, d) = true := heq ▸ he_true
        have h0 : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, f.1.1.2) = false := by
          cases hc : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, f.1.1.2)
          · rfl
          · simp [hf_false, h1, hc] at huniq
        simp [h0, h1, heq]
      · have h2 : isDecimatedLink4 (k4Shift 1) (stepSite4 (backSite4 f.1.1.1 d) f.1.1.2, d) = true := heq ▸ he_true
        have h0 : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, f.1.1.2) = false := by
          cases hc : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, f.1.1.2)
          · rfl
          · simp [hf_false, h2, hc] at huniq; split_ifs at huniq <;> omega
        have h1 : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, d) = false := by
          cases hc : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 d, d)
          · rfl
          · simp [hf_false, h2, hc] at huniq
        simp [h0, h1, heq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; apply hcontra_fwd e.1.1.2 (by rw [← (Prod.mk.inj heq).2]; exact hν.symm)
      right; left; exact Prod.ext (Prod.mk.inj heq).1 rfl
    · intro heq; apply hcontra_bwd ν (by rw [← (Prod.mk.inj heq).2]; exact hν)
      left; apply Prod.ext
      · rw [← (Prod.mk.inj heq).1, backSite4_stepSite4]
      · exact (Prod.mk.inj heq).2
    · intro heq; apply hcontra_bwd e.1.1.2 (by rw [← (Prod.mk.inj heq).2]; exact hν.symm)
      right; left; apply Prod.ext
      · rw [← (Prod.mk.inj heq).1, backSite4_stepSite4]
      · rfl
    · intro heq; apply hcontra_fwd e.1.1.2 (by rw [← (Prod.mk.inj heq).2]; exact hν.symm)
      right; right; apply Prod.ext
      · rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2, stepSite4_backSite4]
      · rfl
    · intro heq; apply hcontra_fwd ν (by rw [← (Prod.mk.inj heq).2]; exact hν)
      left; apply Prod.ext
      · rw [← (Prod.mk.inj heq).1, stepSite4_backSite4]
      · exact (Prod.mk.inj heq).2
    · intro heq; apply hcontra_bwd e.1.1.2 (by rw [← (Prod.mk.inj heq).2]; exact hν.symm)
      right; right; apply Prod.ext
      · have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
        rw [← h1, ← h2, backSite4_stepSite4, stepSite4_backSite4]
      · rfl
  have hnot_eq : ∀ l : Link4 (2 * L) (2 * T), l ≠ f.1.1 →
      mergeBox4 (fun _ => 1) (Function.update uR f u) l = mergeBox4 (fun _ => 1) uR l := fun l hl => by
    by_cases hf : isForestLink4 l = true
    · rw [mergeBox4_apply_forest _ _ hf, mergeBox4_apply_forest _ _ hf]
    · by_cases hd : isBoxDecLink4 l = true
      · rw [mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩]
      · rw [mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩]
        exact Function.update_of_ne (fun (h : (⟨⟨l, hf⟩, hd⟩ : BoxRemLink4 L T) = f) =>
          hl (congrArg (fun z : BoxRemLink4 L T => z.1.1) h)) u uR
  funext j; unfold boxDecStapleSum4 boxOpenStapleSum4
  split_ifs with ho
  · refine Finset.sum_congr rfl fun ν hν => ?_
    rcases hno_hit ν (Finset.mem_filter.mp hν).2 with ⟨h1, h2, h3, h4, h5, h6⟩
    unfold fwdStaple4 bwdStaple4
    simp only [hnot_eq _ h1, hnot_eq _ h2, hnot_eq _ h3, hnot_eq _ h4, hnot_eq _ h5, hnot_eq _ h6]
  · rfl

/-- Exact open-box `log su2Z` reduction for every slot `k : Fin 6` (handles BOTH open AND closed boundary slots!). -/
private lemma log_su2Z_boxTouching_eq {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ)
    (f : BoxRemLink4 L T) (uR : BoxRemLink4 L T → SU2) (k : Fin 6) :
    ∃ C_k : ℝ, ∀ u : SU2,
      Real.log (su2Z (fun j => β * boxDecStapleSum4 (Function.update uR f u)
        (dec1ToBoxDec (decTouching4 (by omega) (by omega) (k4Shift 1) (boxRemToRem1 f) k)) j)) =
      C_k + Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde (by omega) (by omega) f uR k j))) := by
  classical
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  set info := decSlotInfo hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k
  set e := info.decLink.1
  set U0 := mergeBox4 (fun _ => 1) uR
  have hdir_ne : info.stapleDir ≠ e.2 := decSlotInfo_stapleDir_ne_dp hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k
  -- Step 1: In ALL 5 OTHER staples of `e` (excluding `(info.stapleDir, info.isFwdOfDec)`), `f.1.1` NEVER appears!
  have hother_ne : ∀ (u : SU2) (ν : Fin 4), ν ≠ e.2 →
      ((¬ (ν = info.stapleDir ∧ info.isFwdOfDec = true)) →
        fwdStaple4 (mergeBox4 (fun _ => 1) (Function.update uR f u)) e.1 e.2 ν = fwdStaple4 U0 e.1 e.2 ν) ∧
      ((¬ (ν = info.stapleDir ∧ info.isFwdOfDec = false)) →
        bwdStaple4 (mergeBox4 (fun _ => 1) (Function.update uR f u)) e.1 e.2 ν = bwdStaple4 U0 e.1 e.2 ν) := by
    intro u ν hν
    have hUu_ne : ∀ l : Link4 (2 * L) (2 * T), l ≠ f.1.1 →
        mergeBox4 (fun _ => 1) (Function.update uR f u) l = U0 l := fun l hl => by
      dsimp only [U0]
      by_cases hf : isForestLink4 l = true
      · rw [mergeBox4_apply_forest _ _ hf, mergeBox4_apply_forest _ _ hf]
      · by_cases hd : isBoxDecLink4 l = true
        · rw [mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩]
        · rw [mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩]
          exact Function.update_of_ne (fun (h : (⟨⟨l, hf⟩, hd⟩ : BoxRemLink4 L T) = f) =>
          hl (congrArg (fun z : BoxRemLink4 L T => z.1.1) h)) u uR
    -- Exact uniqueness of the touching plaquette between `e` and `f` on `L, T ≥ 2`!
    have hne_fwd : ¬ (ν = info.stapleDir ∧ info.isFwdOfDec = true) →
        (e.1, ν) ≠ f.1.1 ∧ (stepSite4 e.1 ν, e.2) ≠ f.1.1 ∧ (stepSite4 e.1 e.2, ν) ≠ f.1.1 := by
      intro hnot
      -- If f.1.1 were in the forward ν-plaquette of e, then both e and f lie in the plaquette (e.1, e.2, ν);
      -- since L, T ≥ 2, two distinct plaquettes share at most 1 link, so (e.1, e.2, ν) must equal the hit plaquette!
      have hsub : ∀ (x : Site4 (2 * L) (2 * T)) (μ d : Fin 4), μ ≠ d →
          (e = (stepSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = false →
            (e.1, ν) ≠ (x, μ) ∧ (stepSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 e.1 e.2, ν) ≠ (x, μ)) ∧
          (e = (x, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true →
            (e.1, ν) ≠ (x, μ) ∧ (stepSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 e.1 e.2, ν) ≠ (x, μ)) ∧
          (e = (stepSite4 x μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false →
            (e.1, ν) ≠ (x, μ) ∧ (stepSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 e.1 e.2, ν) ≠ (x, μ)) ∧
          (e = (backSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = true →
            (e.1, ν) ≠ (x, μ) ∧ (stepSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 e.1 e.2, ν) ≠ (x, μ)) ∧
          (e = (backSite4 x d, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true →
            (e.1, ν) ≠ (x, μ) ∧ (stepSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 e.1 e.2, ν) ≠ (x, μ)) ∧
          (e = (stepSite4 (backSite4 x d) μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false →
            (e.1, ν) ≠ (x, μ) ∧ (stepSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 e.1 e.2, ν) ≠ (x, μ)) := by
        intro x μ d hμd
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢
          refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1; dsimp only at hs
          by_cases hνd : ν = d
          · subst hνd; have := stepSite4_ne_backSite4_same_dp hL hT x ν
            apply this; rw [← backSite4_stepSite4 (stepSite4 x ν) ν, hs]
          · exact (stepSite4_ne_stepSite4_dp hL hT x (Ne.symm hνd)).2.1 (by rw [← backSite4_stepSite4 (stepSite4 x d) ν, hs])
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => hnot ⟨by rw [(Prod.mk.inj h).2, hsd], hfw⟩,
            fun h => hμd (Prod.mk.inj h).2.symm,
            fun h => stepSite4_ne_self_dp hL hT x d (Prod.mk.inj h).1⟩
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => stepSite4_ne_self_dp hL hT x μ (Prod.mk.inj h).1,
            fun h => hμd (Prod.mk.inj h).2.symm,
            fun h => ?_⟩
          have hs := (Prod.mk.inj h).1
          exact (stepSite4_ne_stepSite4_dp hL hT x hμd).2.1 (by rw [← backSite4_stepSite4 (stepSite4 x μ) d, hs])
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1
          by_cases hνd : ν = d
          · exact hnot ⟨hνd.trans hsd.symm, hfw⟩
          · exact (stepSite4_ne_stepSite4_dp hL hT x (Ne.symm hνd)).2.2 (by rw [← backSite4_stepSite4 (backSite4 x d) ν, hs])
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => backSite4_ne_self_dp hL hT x d (Prod.mk.inj h).1,
            fun h => hμd (Prod.mk.inj h).2.symm,
            fun h => hnot ⟨by rw [(Prod.mk.inj h).2, hsd], hfw⟩⟩
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => (stepSite4_ne_stepSite4_dp hL hT x hμd).2.2 (by
              have hs := (Prod.mk.inj h).1
              have hback := congrArg (fun z => backSite4 z μ) hs
              rw [backSite4_stepSite4] at hback; exact hback.symm),
            fun h => hμd (Prod.mk.inj h).2.symm,
            fun h => stepSite4_ne_self_dp hL hT x μ (by
              have hs := (Prod.mk.inj h).1
              rw [stepSite4_comm (backSite4 x d) μ d, stepSite4_backSite4] at hs; exact hs)⟩
      rcases f with ⟨⟨⟨x, μ⟩, hf1⟩, hf2⟩
      set d := otherDir4 μ (slotDir k)
      have hμd : μ ≠ d := (otherDir4_ne μ (slotDir k)).symm
      have hall := hsub x μ d hμd
      have hinfo_cases : (e = (stepSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = false) ∨
          (e = (x, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true) ∨
          (e = (stepSite4 x μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false) ∨
          (e = (backSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = true) ∨
          (e = (backSite4 x d, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true) ∨
          (e = (stepSite4 (backSite4 x d) μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false) := by
        dsimp only [e, info, decSlotInfo, boxRemToRem1, d]
        by_cases hsf : slotFwd k = true <;> simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        · split_ifs
          · left; exact ⟨rfl, rfl, rfl⟩
          · right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; left; exact ⟨rfl, rfl, rfl⟩
        · split_ifs
          · right; right; right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩
      rcases hinfo_cases with h | h | h | h | h | h
      · exact hall.1 h
      · exact hall.2.1 h
      · exact hall.2.2.1 h
      · exact hall.2.2.2.1 h
      · exact hall.2.2.2.2.1 h
      · exact hall.2.2.2.2.2 h
    have hne_bwd : ¬ (ν = info.stapleDir ∧ info.isFwdOfDec = false) →
        (backSite4 e.1 ν, ν) ≠ f.1.1 ∧ (backSite4 e.1 ν, e.2) ≠ f.1.1 ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ f.1.1 := by
      intro hnot
      have hsub : ∀ (x : Site4 (2 * L) (2 * T)) (μ d : Fin 4), μ ≠ d →
          (e = (stepSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = false →
            (backSite4 e.1 ν, ν) ≠ (x, μ) ∧ (backSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ (x, μ)) ∧
          (e = (x, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true →
            (backSite4 e.1 ν, ν) ≠ (x, μ) ∧ (backSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ (x, μ)) ∧
          (e = (stepSite4 x μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false →
            (backSite4 e.1 ν, ν) ≠ (x, μ) ∧ (backSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ (x, μ)) ∧
          (e = (backSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = true →
            (backSite4 e.1 ν, ν) ≠ (x, μ) ∧ (backSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ (x, μ)) ∧
          (e = (backSite4 x d, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true →
            (backSite4 e.1 ν, ν) ≠ (x, μ) ∧ (backSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ (x, μ)) ∧
          (e = (stepSite4 (backSite4 x d) μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false →
            (backSite4 e.1 ν, ν) ≠ (x, μ) ∧ (backSite4 e.1 ν, e.2) ≠ (x, μ) ∧ (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ (x, μ)) := by
        intro x μ d hμd
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1
          by_cases hνd : ν = d
          · exact hnot ⟨hνd.trans hsd.symm, hfw⟩
          · exact (stepSite4_ne_stepSite4_dp hL hT x (Ne.symm hνd)).1 (by rw [← stepSite4_backSite4 (stepSite4 x d) ν, hs])
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => backSite4_ne_self_dp hL hT x ν (Prod.mk.inj h).1,
            fun h => hμd (Prod.mk.inj h).2.symm,
            fun h => ?_⟩
          have hs := (Prod.mk.inj h).1
          have hνμ := (Prod.mk.inj h).2; subst hνμ
          exact (stepSite4_ne_stepSite4_dp hL hT x hμd.symm).1 (by
            have hst := congrArg (fun z => stepSite4 z ν) hs
            rw [stepSite4_comm (backSite4 x ν) d ν, stepSite4_backSite4] at hst; exact hst)
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => hnot ⟨by rw [(Prod.mk.inj h).2, hsd], hfw⟩,
            fun h => hμd (Prod.mk.inj h).2.symm,
            fun h => ?_⟩
          have hνμ := (Prod.mk.inj h).2; subst hνμ
          have hs := (Prod.mk.inj h).1; rw [backSite4_stepSite4] at hs
          exact stepSite4_ne_self_dp hL hT x d hs
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1
          by_cases hνd : ν = d
          · subst hνd; exact stepSite4_ne_backSite4_same_dp hL hT x ν (by
              have := congrArg (fun z => stepSite4 z ν) hs; rw [stepSite4_backSite4] at this; exact this.symm)
          · exact (stepSite4_ne_stepSite4_dp hL hT x hνd).2.1 (by
              have := congrArg (fun z => stepSite4 z ν) hs; rw [stepSite4_backSite4] at this; exact this.symm)
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => ?_, fun h => hμd (Prod.mk.inj h).2.symm, fun h => ?_⟩
          · have hνμ := (Prod.mk.inj h).2; subst hνμ
            have hs := (Prod.mk.inj h).1
            exact (stepSite4_ne_stepSite4_dp hL hT x hμd).2.1 (by
              have := congrArg (fun z => stepSite4 z ν) hs; rw [stepSite4_backSite4] at this; exact this.symm)
          · have hνμ := (Prod.mk.inj h).2; subst hνμ
            have hs := (Prod.mk.inj h).1
            rw [stepSite4_backSite4_comm_dp (backSite4 x d) hμd, stepSite4_backSite4] at hs
            exact backSite4_ne_self_dp hL hT x ν hs
        · rintro ⟨he, hsd, hfw⟩; rw [he] at hν ⊢; dsimp only at hν ⊢
          refine ⟨fun h => ?_, fun h => hμd (Prod.mk.inj h).2.symm, fun h => hnot ⟨by rw [(Prod.mk.inj h).2, hsd], hfw⟩⟩
          have hνμ := (Prod.mk.inj h).2; subst hνμ
          have hs := (Prod.mk.inj h).1; rw [backSite4_stepSite4] at hs
          exact backSite4_ne_self_dp hL hT x d hs
      rcases f with ⟨⟨⟨x, μ⟩, hf1⟩, hf2⟩
      set d := otherDir4 μ (slotDir k)
      have hμd : μ ≠ d := (otherDir4_ne μ (slotDir k)).symm
      have hall := hsub x μ d hμd
      have hinfo_cases : (e = (stepSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = false) ∨
          (e = (x, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true) ∨
          (e = (stepSite4 x μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false) ∨
          (e = (backSite4 x d, μ) ∧ info.stapleDir = d ∧ info.isFwdOfDec = true) ∨
          (e = (backSite4 x d, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = true) ∨
          (e = (stepSite4 (backSite4 x d) μ, d) ∧ info.stapleDir = μ ∧ info.isFwdOfDec = false) := by
        dsimp only [e, info, decSlotInfo, boxRemToRem1, d]
        by_cases hsf : slotFwd k = true <;> simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        · split_ifs
          · left; exact ⟨rfl, rfl, rfl⟩
          · right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; left; exact ⟨rfl, rfl, rfl⟩
        · split_ifs
          · right; right; right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩
      rcases hinfo_cases with h | h | h | h | h | h
      · exact hall.1 h
      · exact hall.2.1 h
      · exact hall.2.2.1 h
      · exact hall.2.2.2.1 h
      · exact hall.2.2.2.2.1 h
      · exact hall.2.2.2.2.2 h
    refine ⟨fun hnot => ?_, fun hnot => ?_⟩
    · rcases hne_fwd hnot with ⟨h1, h2, h3⟩; unfold fwdStaple4; rw [hUu_ne _ h1, hUu_ne _ h2, hUu_ne _ h3]
    · rcases hne_bwd hnot with ⟨h1, h2, h3⟩; unfold bwdStaple4; rw [hUu_ne _ h1, hUu_ne _ h2, hUu_ne _ h3]
  -- Case split on whether slot k is open!
  by_cases hopen : boxSlotOpen f k = true
  · -- OPEN SLOT: C_k = 0!
    refine ⟨0, fun u => ?_⟩; rw [zero_add]
    have hiff := (boxSlotOpen_iff_dec_staple_open hL1 hT1 f k).mp hopen
    have he_open : isOpenLink4 e = true := hiff.1
    rw [log_su2Z_eq_psiSU2, log_su2Z_eq_psiSU2]; congr 1
    have hscale : ∀ v : Fin 4 → ℝ, qnormSq (fun j => β * v j) = β ^ 2 * qnormSq v := fun v => by
      unfold qnormSq qdot; ring
    rw [hscale, hscale]; congr 1
    set Uu := mergeBox4 (fun _ => 1) (Function.update uR f u)
    have hUu_f : Uu f.1.1 = u := by
      dsimp only [Uu]; rw [mergeBox4_apply_rem _ _ f]; simp
    have hUu_ne : ∀ l : Link4 (2 * L) (2 * T), l ≠ f.1.1 → Uu l = U0 l := fun l hl => by
      dsimp only [Uu, U0]
      by_cases hf : isForestLink4 l = true
      · rw [mergeBox4_apply_forest _ _ hf, mergeBox4_apply_forest _ _ hf]
      · by_cases hd : isBoxDecLink4 l = true
        · rw [mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩]
        · rw [mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩]
          exact Function.update_of_ne (fun (h : (⟨⟨l, hf⟩, hd⟩ : BoxRemLink4 L T) = f) =>
          hl (congrArg (fun z : BoxRemLink4 L T => z.1.1) h)) u uR
    -- Show the hit staple equals `a * u^{±1} * b`!
    have hhit : (if info.isFwdOfDec then fwdStaple4 Uu e.1 e.2 info.stapleDir else bwdStaple4 Uu e.1 e.2 info.stapleDir) =
        info.aFun U0 * (if info.invU then u⁻¹ else u) * info.bFun U0 := by
      set x := f.1.1.1; set μ := f.1.1.2; set ν := otherDir4 μ (slotDir k)
      have hμν : μ ≠ ν := (otherDir4_ne μ (slotDir k)).symm
      have hf_eq : (x, μ) = f.1.1 := rfl
      have hUu_xm : Uu (x, μ) = u := by rw [hf_eq]; exact hUu_f
      cases hsf : slotFwd k
      · rcases decSlotInfo_box_bwd_cases_dp hL1 hT1 f k hsf x μ ν rfl rfl rfl with
          ⟨hdec, hsd, hfw, hinv, _, _, ha, hb⟩ | ⟨hdec, hsd, hfw, hinv, _, _, ha, hb⟩ | ⟨hdec, hsd, hfw, hinv, _, _, ha, hb⟩
        · change (if info.isFwdOfDec then fwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir
            else bwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir) = _
          rw [hdec, hsd, hfw, hinv, ha, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold fwdStaple4; rw [stepSite4_backSite4, hUu_xm,
            hUu_ne (backSite4 x ν, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm),
            hUu_ne (stepSite4 (backSite4 x ν) μ, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm)]
        · change (if info.isFwdOfDec then fwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir
            else bwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir) = _
          rw [hdec, hsd, hfw, hinv, ha, hb]; simp only [↓reduceIte, mul_one]
          unfold fwdStaple4; rw [stepSite4_backSite4, hUu_xm,
            hUu_ne (backSite4 x ν, μ) (fun h => backSite4_ne_self_dp hL hT x ν (Prod.mk.inj (h.trans hf_eq.symm)).1),
            hUu_ne (stepSite4 (backSite4 x ν) μ, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm)]
        · change (if info.isFwdOfDec then fwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir
            else bwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir) = _
          rw [hdec, hsd, hfw, hinv, ha, hb]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          unfold bwdStaple4; rw [backSite4_stepSite4, stepSite4_backSite4, hUu_xm,
            hUu_ne (backSite4 x ν, μ) (fun h => backSite4_ne_self_dp hL hT x ν (Prod.mk.inj (h.trans hf_eq.symm)).1),
            hUu_ne (backSite4 x ν, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm)]
      · rcases decSlotInfo_box_fwd_cases_dp hL1 hT1 f k hsf x μ ν rfl rfl rfl with
          ⟨hdec, hsd, hfw, hinv, _, _, ha, hb⟩ | ⟨hdec, hsd, hfw, hinv, _, _, ha, hb⟩ | ⟨hdec, hsd, hfw, hinv, _, _, ha, hb⟩
        · change (if info.isFwdOfDec then fwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir
            else bwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir) = _
          rw [hdec, hsd, hfw, hinv, ha, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold bwdStaple4; rw [backSite4_stepSite4, hUu_xm,
            hUu_ne (x, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm),
            hUu_ne (stepSite4 x μ, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm)]
        · change (if info.isFwdOfDec then fwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir
            else bwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir) = _
          rw [hdec, hsd, hfw, hinv, ha, hb]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          unfold fwdStaple4; rw [hUu_xm,
            hUu_ne (stepSite4 x μ, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm),
            hUu_ne (stepSite4 x ν, μ) (fun h => stepSite4_ne_self_dp hL hT x ν (Prod.mk.inj (h.trans hf_eq.symm)).1)]; group
        · change (if info.isFwdOfDec then fwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir
            else bwdStaple4 Uu info.decLink.1.1 info.decLink.1.2 info.stapleDir) = _
          rw [hdec, hsd, hfw, hinv, ha, hb]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          unfold bwdStaple4; rw [backSite4_stepSite4, hUu_xm,
            hUu_ne (x, ν) (fun h => hμν (Prod.mk.inj (h.trans hf_eq.symm)).2.symm),
            hUu_ne (stepSite4 x ν, μ) (fun h => stepSite4_ne_self_dp hL hT x ν (Prod.mk.inj (h.trans hf_eq.symm)).1)]; group
    have hsum_split : boxDecStapleSum4 (Function.update uR f u) (dec1ToBoxDec (decTouching4 hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k)) =
        (info.aFun U0 * (if info.invU then u⁻¹ else u) * info.bFun U0).1 + boxSlotR5 hL1 hT1 f uR k := by
      funext j
      simp only [Pi.add_apply]
      unfold boxDecStapleSum4 boxSlotR5
      change boxOpenStapleSum4 Uu e j =
        (info.aFun U0 * (if info.invU then u⁻¹ else u) * info.bFun U0).1 j +
        (if boxSlotOpen f k then
          (fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
              then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
             (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
              then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j))) else fun _ => 0) j
      unfold boxOpenStapleSum4
      simp only [he_open, hopen, ↓reduceIte]
      have hdir_mem : info.stapleDir ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
      rw [← Finset.add_sum_erase _ _ hdir_mem, ← Finset.add_sum_erase _ _ hdir_mem]
      have hrest : ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
            ((if boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν then (fwdStaple4 Uu e.1 e.2 ν).1 j else 0) +
             (if 0 < boxCoord4 e.1 ν then (bwdStaple4 Uu e.1 e.2 ν).1 j else 0)) =
          ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
            ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
              then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
             (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
              then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)) := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hne := (Finset.mem_erase.mp hν).1
        have hν_e := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hν)).2
        have h1 := (hother_ne u ν hν_e).1 (by simp [hne])
        have h2 := (hother_ne u ν hν_e).2 (by simp [hne])
        dsimp only [Uu]
        simp only [hne, false_and, false_or, h1, h2]
        congr 1 <;> (split_ifs <;> rfl)
      rw [hrest]
      have hhit_j := congrArg (fun z : SU2 => z.1 j) hhit
      have hhit_open : if info.isFwdOfDec then
            boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir
          else 0 < boxCoord4 e.1 info.stapleDir := hiff.2
      cases hfd : info.isFwdOfDec
      · simp only [hfd, Bool.false_eq_true, ↓reduceIte, and_false, true_and, false_or, true_or] at hhit_j hhit_open ⊢
        have h1 := (hother_ne u info.stapleDir hdir_ne).1 (by simp [hfd])
        change (if boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir then (fwdStaple4 Uu e.1 e.2 info.stapleDir).1 j else 0) +
          (if 0 < boxCoord4 e.1 info.stapleDir then (bwdStaple4 Uu e.1 e.2 info.stapleDir).1 j else 0) + _ = _
        rw [h1, hhit_j]; simp only [hhit_open, ↓reduceIte]
        by_cases hf1 : boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir
        · simp [hf1]; ring
        · simp [hf1]
      · simp only [hfd, ↓reduceIte, true_and, true_or] at hhit_j hhit_open ⊢
        have h2 := (hother_ne u info.stapleDir hdir_ne).2 (by simp [hfd])
        change (if boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir then (fwdStaple4 Uu e.1 e.2 info.stapleDir).1 j else 0) +
          (if 0 < boxCoord4 e.1 info.stapleDir then (bwdStaple4 Uu e.1 e.2 info.stapleDir).1 j else 0) + _ = _
        rw [h2, hhit_j]; simp only [hhit_open, ↓reduceIte]
        by_cases hb1 : 0 < boxCoord4 e.1 info.stapleDir
        · simp [hb1]; ring
        · simp [hb1]
    rw [hsum_split]
    set a := info.aFun U0; set b := info.bFun U0; set R5 := boxSlotR5 hL1 hT1 f uR k
    change qnormSq ((a * (if info.invU then u⁻¹ else u) * b).1 + R5) =
      qnormSq (fun j => u.1 j + boxSlotRtilde hL1 hT1 f uR k j)
    unfold boxSlotRtilde; simp only [hopen, ↓reduceIte]
    cases hi : info.invU <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · change qnormSq ((a * u * b).1 + R5) = qnormSq (u.1 + SU2.qmul (SU2.qmul a⁻¹.1 R5) b⁻¹.1)
      have hrew : u.1 + SU2.qmul (SU2.qmul a⁻¹.1 R5) b⁻¹.1 =
          SU2.qmul (SU2.qmul a⁻¹.1 ((a * u * b).1 + R5)) b⁻¹.1 := by
        rw [qmul_add_right_dp, qmul_add_left_dp]; congr 1
        have hgrp : a⁻¹ * (a * u * b) * b⁻¹ = u := by group
        exact (congrArg Subtype.val hgrp).symm
      rw [hrew, qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
    · change qnormSq ((a * u⁻¹ * b).1 + R5) = qnormSq (u.1 + SU2.qmul (SU2.qmul b.1 (SU2.qconj R5)) a.1)
      have hrew : u.1 + SU2.qmul (SU2.qmul b.1 (SU2.qconj R5)) a.1 =
          SU2.qmul (SU2.qmul b.1 (SU2.qconj ((a * u⁻¹ * b).1 + R5))) a.1 := by
        rw [qconj_add_dp, qmul_add_right_dp, qmul_add_left_dp]; congr 1
        have hgrp : b * (a * u⁻¹ * b)⁻¹ * a = u := by group
        exact (congrArg Subtype.val hgrp).symm
      rw [hrew, qnormSq_qmul_dp, qnormSq_qmul_dp, qnormSq_qconj_dp, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  · -- CLOSED (BOUNDARY) SLOT: both sides are independent of `u`!
    refine ⟨Real.log (su2Z (fun j => β * boxDecStapleSum4 uR
        (dec1ToBoxDec (decTouching4 hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k)) j)) - psiSU2 (β ^ 2), fun u => ?_⟩
    have hconst_r : Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde hL1 hT1 f uR k j))) = psiSU2 (β ^ 2) := by
      have hrt : boxSlotRtilde hL1 hT1 f uR k = fun _ => 0 := by unfold boxSlotRtilde; simp [hopen]
      rw [hrt, log_su2Z_eq_psiSU2]; congr 1
      have hsc : qnormSq (fun j => β * u.1 j) = β ^ 2 * qnormSq u.1 := by unfold qnormSq qdot; ring
      have heq : (fun j : Fin 4 => β * (u.1 j + 0)) = fun j => β * u.1 j := funext fun j => by ring
      rw [heq, hsc, qnormSq_su2, mul_one]
    have hconst_l : boxDecStapleSum4 (Function.update uR f u)
        (dec1ToBoxDec (decTouching4 hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k)) =
        boxDecStapleSum4 uR (dec1ToBoxDec (decTouching4 hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k)) := by
      funext j
      change boxOpenStapleSum4 (mergeBox4 (fun _ => 1) (Function.update uR f u)) e j = boxOpenStapleSum4 U0 e j
      unfold boxOpenStapleSum4
      by_cases heo : isOpenLink4 e = true
      · simp only [heo, ↓reduceIte]
        have hnot_hit : ¬ (if info.isFwdOfDec then boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir
            else 0 < boxCoord4 e.1 info.stapleDir) := fun hc =>
          hopen ((boxSlotOpen_iff_dec_staple_open hL1 hT1 f k).mpr ⟨heo, hc⟩)
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hν_e := (Finset.mem_filter.mp hν).2
        congr 1
        · by_cases h1 : ν = info.stapleDir ∧ info.isFwdOfDec = true
          · rcases h1 with ⟨rfl, hfd⟩
            rw [hfd] at hnot_hit; simp only [↓reduceIte] at hnot_hit; simp [hnot_hit]
          · rw [(hother_ne u ν hν_e).1 h1]
        · by_cases h2 : ν = info.stapleDir ∧ info.isFwdOfDec = false
          · rcases h2 with ⟨rfl, hfd⟩
            rw [hfd] at hnot_hit; simp only [Bool.false_eq_true, ↓reduceIte] at hnot_hit; simp [hnot_hit]
          · rw [(hother_ne u ν hν_e).2 h2]
      · simp [heo]
    rw [hconst_l, hconst_r]; ring

/-- **Exact Single-Link Conditional Formula for `boxDecimatedAction4 β` on `BoxRemLink4 L T`:**
Uniform across BOTH interior AND boundary links! -/
theorem singleLinkCond_boxDecimatedAction4_eq {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ)
    (f : BoxRemLink4 L T) (F : (BoxRemLink4 L T → SU2) → ℝ) (uR : BoxRemLink4 L T → SU2) :
    singleLinkCond (boxDecimatedAction4 β) f F uR =
      su2TiltedExpect
        (fun u : SU2 => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde (by omega) (by omega) f uR k j))))
        (fun u : SU2 => F (Function.update uR f u)) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  let touch : Fin 6 → BoxDecLink4 L T := fun k => dec1ToBoxDec (decTouching4 hL1 hT1 (k4Shift 1) (boxRemToRem1 f) k)
  have htouch_inj : Function.Injective touch := fun k₁ k₂ h => by
    apply decTouching4_injective hL hT (k4Shift 1) (boxRemToRem1 f)
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  let S_touch : Finset (BoxDecLink4 L T) := Finset.univ.image touch
  let S_rest : Finset (BoxDecLink4 L T) := Finset.univ \ S_touch
  choose Ck hCk using fun k : Fin 6 => log_su2Z_boxTouching_eq hL hT β f uR k
  let C_tot : ℝ := (∑ e ∈ S_rest, Real.log (su2Z (fun j => β * boxDecStapleSum4 uR e j))) + ∑ k : Fin 6, Ck k
  have hact_split : ∀ u : SU2, boxDecimatedAction4 β (Function.update uR f u) =
      C_tot + ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde hL1 hT1 f uR k j))) := fun u => by
    unfold boxDecimatedAction4
    have hunion : S_rest ∪ S_touch = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have hrest : ∑ e ∈ S_rest, Real.log (su2Z (fun j => β * boxDecStapleSum4 (Function.update uR f u) e j)) =
        ∑ e ∈ S_rest, Real.log (su2Z (fun j => β * boxDecStapleSum4 uR e j)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hnot : ∀ k : Fin 6, touch k ≠ e := fun k hk =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      rw [boxDecStapleSum4_update_eq_of_not_touching hL1 hT1 f uR u e hnot]
    have htouch : ∑ e ∈ S_touch, Real.log (su2Z (fun j => β * boxDecStapleSum4 (Function.update uR f u) e j)) =
        (∑ k : Fin 6, Ck k) + ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde hL1 hT1 f uR k j))) := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h => htouch_inj h), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hCk k u
    rw [hrest, htouch]; dsimp only [C_tot]; ring
  unfold singleLinkCond singleLinkZ su2TiltedExpect su2TiltedZ
  simp_rw [hact_split, Real.exp_add]
  have hnum : (∫ u : SU2, F (Function.update uR f u) *
      (Real.exp C_tot * Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde hL1 hT1 f uR k j))))) ∂su2Haar) =
      Real.exp C_tot * ∫ u : SU2, F (Function.update uR f u) *
        Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + boxSlotRtilde hL1 hT1 f uR k j)))) ∂su2Haar := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hnum, integral_const_mul]
  have hene : Real.exp C_tot ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_inv_mul, mul_inv, mul_comm (Real.exp C_tot)⁻¹, mul_assoc, ← mul_assoc (Real.exp C_tot)⁻¹,
    inv_mul_cancel₀ hene, one_mul]

/-- Explicit integer Dobrushin weight `boxDecWeightSlot f k g : ℕ` on `BoxRemLink4 L T` (`≤ 15` per slot!). -/
def boxDecWeightSlot {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) (k : Fin 6) (g : BoxRemLink4 L T) : ℕ :=
  if boxSlotOpen f k then
    let info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    let e := info.decLink.1
    (if g.1.1 = info.other1 then 5 else 0) + (if g.1.1 = info.other2 then 5 else 0) +
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
      ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0 else
          (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
          (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
       (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
          (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
          (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)))
  else 0

def boxDecWeight4 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f g : BoxRemLink4 L T) : ℕ :=
  if g = f then 0 else ∑ k : Fin 6, boxDecWeightSlot hL hT f k g

/-- Master open-plaquette forest-link theorem: every open plaquette contains EXACTLY ONE `ForestLink4`! -/
private lemma open_plaq_forest_sum_eq_one {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (hopen : isOpenPlaq4 x μ ν = true) :
    (if isForestLink4 (x, μ) then (1 : ℕ) else 0) +
    (if isForestLink4 (stepSite4 x μ, ν) then 1 else 0) +
    (if isForestLink4 (stepSite4 x ν, μ) then 1 else 0) +
    (if isForestLink4 (x, ν) then 1 else 0) = 1 := by
  have hop := decide_eq_true_eq.mp hopen
  have ho1 : isOpenLink4 (x, μ) = true := by unfold isOpenLink4; exact decide_eq_true hop.1
  have ho2 : isOpenLink4 (stepSite4 x μ, ν) = true := by
    unfold isOpenLink4; rw [boxCoord4_stepSite4_ne x hμν.symm]; exact decide_eq_true hop.2
  have ho3 : isOpenLink4 (stepSite4 x ν, μ) = true := by
    unfold isOpenLink4; rw [boxCoord4_stepSite4_ne x hμν]; exact decide_eq_true hop.1
  have ho4 : isOpenLink4 (x, ν) = true := by unfold isOpenLink4; exact decide_eq_true hop.2
  unfold isForestLink4
  simp only [ho1, ho2, ho3, ho4, Bool.and_true]
  exact isDecimatedLink4_plaq_unique hL hT (k4Shift 0) x hμν

/-- **EXACT `≤ 90` DOUBLE-PERFECT ROW-SUM BOUND (40% reduction from `150`!!):**
Every remaining link `f : BoxRemLink4 L T` obeys `∑ g, boxDecWeight4 f g ≤ 90`! -/
theorem sum_boxDecWeight4_le_90 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) :
    ∑ g : BoxRemLink4 L T, (boxDecWeight4 hL hT f g : ℝ) ≤ 90 := by
  have hind_le : ∀ l : Link4 (2 * L) (2 * T),
      (∑ g : BoxRemLink4 L T, if g.1.1 = l then (1 : ℕ) else 0) ≤ if isForestLink4 l then 0 else 1 := fun l => by
    by_cases hf : isForestLink4 l = true
    · simp only [hf, ↓reduceIte]
      have hzero : ∀ g : BoxRemLink4 L T, (if g.1.1 = l then (1 : ℕ) else 0) = 0 := fun g => by
        have hne : g.1.1 ≠ l := fun heq => g.1.2 (heq ▸ hf)
        simp [hne]
      simp [hzero]
    · simp only [hf]
      by_cases hd : isBoxDecLink4 l = true
      · have hzero : ∀ g : BoxRemLink4 L T, (if g.1.1 = l then (1 : ℕ) else 0) = 0 := fun g => by
          have hne : g.1.1 ≠ l := fun heq => g.2 (heq ▸ hd)
          simp [hne]
        simp [hzero]
      · let lR : BoxRemLink4 L T := ⟨⟨l, hf⟩, hd⟩
        have hsum : (∑ g : BoxRemLink4 L T, if g.1.1 = l then (1 : ℕ) else 0) =
            ∑ g : BoxRemLink4 L T, if g = lR then 1 else 0 :=
          Finset.sum_congr rfl fun g _ => by
            by_cases h : g = lR
            · subst h; simp [lR]
            · have hne : g.1.1 ≠ l := fun heq => h (Subtype.ext (Subtype.ext heq))
              simp [h, hne]
        rw [hsum]; simp
  have hind5_le : ∀ l : Link4 (2 * L) (2 * T),
      (∑ g : BoxRemLink4 L T, if g.1.1 = l then (5 : ℕ) else 0) ≤ if isForestLink4 l then 0 else 5 := fun l => by
    have h5 : (∑ g : BoxRemLink4 L T, if g.1.1 = l then (5 : ℕ) else 0) =
        5 * ∑ g : BoxRemLink4 L T, if g.1.1 = l then (1 : ℕ) else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
    rw [h5]; have := hind_le l; split_ifs at this ⊢ <;> omega
  have hslot : ∀ k : Fin 6, ∑ g : BoxRemLink4 L T, boxDecWeightSlot hL hT f k g ≤ 15 := fun k => by
    unfold boxDecWeightSlot
    by_cases hopen : boxSlotOpen f k = true
    · simp only [hopen, ↓reduceIte]
      set info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
      set e := info.decLink.1
      have hiff := (boxSlotOpen_iff_dec_staple_open hL hT f k).mp hopen
      have he_open : isOpenLink4 e = true := hiff.1
      have he_not_f : isForestLink4 e = false := by
        cases hc : isForestLink4 e
        · rfl
        · have hd := isForestLink4_disjoint_isBoxDecLink4 e hc
          unfold isBoxDecLink4 at hd; rw [info.decLink.2] at hd; exact Bool.noConfusion hd
      have hdir_ne : info.stapleDir ≠ e.2 := decSlotInfo_stapleDir_ne_dp hL hT (k4Shift 1) (boxRemToRem1 f) k
      -- Part A: `other1` and `other2`: one of them is in `ForestLink4`, so their combined sum is ≤ 5!
      have hother_sum : (∑ g : BoxRemLink4 L T, if g.1.1 = info.other1 then (5 : ℕ) else 0) +
          (∑ g : BoxRemLink4 L T, if g.1.1 = info.other2 then 5 else 0) ≤ 5 := by
        have hforest_or : isForestLink4 info.other1 = true ∨ isForestLink4 info.other2 = true := by
          set x := f.1.1.1; set μ := f.1.1.2; set ν := otherDir4 μ (slotDir k)
          have hμν : μ ≠ ν := (otherDir4_ne μ (slotDir k)).symm
          have hff : isForestLink4 (x, μ) = false := Bool.eq_false_iff.mpr f.1.2
          cases hsf : slotFwd k
          · unfold boxSlotOpen at hopen
            simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hopen
            have hop : isOpenPlaq4 (backSite4 x ν) μ ν = true := by
              have hb := Bool.and_eq_true _ _ |>.mp hopen
              unfold isOpenPlaq4; rw [decide_eq_true_eq, boxCoord4_backSite4_ne x hμν, boxCoord4_backSite4_succ_lt_iff x ν]
              unfold isOpenLink4 at hb
              exact ⟨decide_eq_true_eq.mp hb.1, decide_eq_true_eq.mp hb.2⟩
            have h1 := open_plaq_forest_sum_eq_one hL hT (backSite4 x ν) hμν hop
            rw [stepSite4_backSite4 x ν, hff] at h1
            rcases decSlotInfo_box_bwd_cases_dp hL hT f k hsf x μ ν rfl rfl rfl with
              ⟨hdec, _, _, _, ho1, ho2, _, _⟩ | ⟨hdec, _, _, _, ho1, ho2, _, _⟩ | ⟨hdec, _, _, _, ho1, ho2, _, _⟩
            · rw [show e = (backSite4 x ν, μ) from hdec] at he_not_f; rw [he_not_f] at h1; rw [ho1, ho2]
              cases hc1 : isForestLink4 (backSite4 x ν, ν) <;> cases hc2 : isForestLink4 (stepSite4 (backSite4 x ν) μ, ν) <;> simp [hc1, hc2] at h1 ⊢
            · rw [show e = (backSite4 x ν, ν) from hdec] at he_not_f; rw [he_not_f] at h1; rw [ho1, ho2]
              cases hc1 : isForestLink4 (backSite4 x ν, μ) <;> cases hc2 : isForestLink4 (stepSite4 (backSite4 x ν) μ, ν) <;> simp [hc1, hc2] at h1 ⊢
            · rw [show e = (stepSite4 (backSite4 x ν) μ, ν) from hdec] at he_not_f; rw [he_not_f] at h1; rw [ho1, ho2]
              cases hc1 : isForestLink4 (backSite4 x ν, μ) <;> cases hc2 : isForestLink4 (backSite4 x ν, ν) <;> simp [hc1, hc2] at h1 ⊢
          · unfold boxSlotOpen at hopen
            simp only [hsf, ↓reduceIte] at hopen
            have hop : isOpenPlaq4 x μ ν = true := by
              have hb := Bool.and_eq_true _ _ |>.mp hopen
              unfold isOpenPlaq4; unfold isOpenLink4 at hb
              exact decide_eq_true ⟨decide_eq_true_eq.mp hb.1, decide_eq_true_eq.mp hb.2⟩
            have h1 := open_plaq_forest_sum_eq_one hL hT x hμν hop
            rw [hff] at h1
            rcases decSlotInfo_box_fwd_cases_dp hL hT f k hsf x μ ν rfl rfl rfl with
              ⟨hdec, _, _, _, ho1, ho2, _, _⟩ | ⟨hdec, _, _, _, ho1, ho2, _, _⟩ | ⟨hdec, _, _, _, ho1, ho2, _, _⟩
            · rw [show e = (stepSite4 x ν, μ) from hdec] at he_not_f; rw [he_not_f] at h1; rw [ho1, ho2]
              cases hc1 : isForestLink4 (x, ν) <;> cases hc2 : isForestLink4 (stepSite4 x μ, ν) <;> simp [hc1, hc2] at h1 ⊢
            · rw [show e = (x, ν) from hdec] at he_not_f; rw [he_not_f] at h1; rw [ho1, ho2]
              cases hc1 : isForestLink4 (stepSite4 x μ, ν) <;> cases hc2 : isForestLink4 (stepSite4 x ν, μ) <;> simp [hc1, hc2] at h1 ⊢
            · rw [show e = (stepSite4 x μ, ν) from hdec] at he_not_f; rw [he_not_f] at h1; rw [ho1, ho2]
              cases hc1 : isForestLink4 (x, ν) <;> cases hc2 : isForestLink4 (stepSite4 x ν, μ) <;> simp [hc1, hc2] at h1 ⊢
        have hA := hind5_le info.other1; have hB := hind5_le info.other2
        rcases hforest_or with hA0 | hB0
        · simp only [hA0, ↓reduceIte] at hA; split_ifs at hB <;> omega
        · simp only [hB0, ↓reduceIte] at hB; split_ifs at hA <;> omega
      -- Part B: Every open staple of `e` has sum ≤ 2 (because 1 of its 3 links is in `ForestLink4`!), and 1 of the 6 is excluded!
      have hfwd_le2 : ∀ ν : Fin 4, ν ≠ e.2 → boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν →
          ∑ g : BoxRemLink4 L T, ((if g.1.1 = (e.1, ν) then (1 : ℕ) else 0) +
            (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) ≤ 2 := by
        intro ν hν hνo
        have hop : isOpenPlaq4 e.1 e.2 ν = true := by
          unfold isOpenPlaq4; unfold isOpenLink4 at he_open
          exact decide_eq_true ⟨decide_eq_true_eq.mp he_open, hνo⟩
        have h1 := open_plaq_forest_sum_eq_one hL hT e.1 hν.symm hop
        rw [he_not_f] at h1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have ha := hind_le (e.1, ν); have hb := hind_le (stepSite4 e.1 ν, e.2); have hc := hind_le (stepSite4 e.1 e.2, ν)
        cases hf1 : isForestLink4 (e.1, ν) <;> cases hf2 : isForestLink4 (stepSite4 e.1 ν, e.2) <;>
          cases hf3 : isForestLink4 (stepSite4 e.1 e.2, ν) <;>
          simp only [hf1, hf2, hf3, Bool.false_eq_true, ↓reduceIte] at h1 ha hb hc <;> omega
      have hbwd_le2 : ∀ ν : Fin 4, ν ≠ e.2 → 0 < boxCoord4 e.1 ν →
          ∑ g : BoxRemLink4 L T, ((if g.1.1 = (backSite4 e.1 ν, ν) then (1 : ℕ) else 0) +
            (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) + (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)) ≤ 2 := by
        intro ν hν hνo
        have hop : isOpenPlaq4 (backSite4 e.1 ν) e.2 ν = true := by
          unfold isOpenPlaq4; rw [decide_eq_true_eq, boxCoord4_backSite4_ne e.1 hν.symm, boxCoord4_backSite4_succ_lt_iff e.1 ν]
          unfold isOpenLink4 at he_open
          exact ⟨decide_eq_true_eq.mp he_open, hνo⟩
        have h1 := open_plaq_forest_sum_eq_one hL hT (backSite4 e.1 ν) hν.symm hop
        rw [stepSite4_backSite4 e.1 ν, he_not_f] at h1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have ha := hind_le (backSite4 e.1 ν, ν); have hb := hind_le (backSite4 e.1 ν, e.2)
        have hc := hind_le (stepSite4 (backSite4 e.1 ν) e.2, ν)
        cases hf1 : isForestLink4 (backSite4 e.1 ν, ν) <;> cases hf2 : isForestLink4 (backSite4 e.1 ν, e.2) <;>
          cases hf3 : isForestLink4 (stepSite4 (backSite4 e.1 ν) e.2, ν) <;>
          simp only [hf1, hf2, hf3, Bool.false_eq_true, ↓reduceIte] at h1 ha hb hc <;> omega
      have hdir_mem : info.stapleDir ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
      have hst_sum : ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            ∑ g : BoxRemLink4 L T,
              ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0 else
                  (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
                  (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
               (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
                  (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
                  (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) ≤ 10 := by
        rw [← Finset.add_sum_erase _ _ hdir_mem]
        have hhit_le : (∑ g : BoxRemLink4 L T,
              ((if (info.stapleDir = info.stapleDir ∧ info.isFwdOfDec = true) ∨
                    ¬ (boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir) then 0 else
                  (if g.1.1 = (e.1, info.stapleDir) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 info.stapleDir, e.2) then 1 else 0) +
                  (if g.1.1 = (stepSite4 e.1 e.2, info.stapleDir) then 1 else 0)) +
               (if (info.stapleDir = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 info.stapleDir) then 0 else
                  (if g.1.1 = (backSite4 e.1 info.stapleDir, info.stapleDir) then 1 else 0) +
                  (if g.1.1 = (backSite4 e.1 info.stapleDir, e.2) then 1 else 0) +
                  (if g.1.1 = (stepSite4 (backSite4 e.1 info.stapleDir) e.2, info.stapleDir) then 1 else 0)))) ≤ 2 := by
          rw [Finset.sum_add_distrib]
          cases hfd : info.isFwdOfDec
          · simp only [true_and, and_false, false_or, true_or, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
            by_cases ho : boxCoord4 e.1 info.stapleDir + 1 < boxDim4 (2 * L) (2 * T) info.stapleDir
            · simp only [ho, not_true_eq_false, ↓reduceIte]; exact hfwd_le2 info.stapleDir hdir_ne ho
            · simp [ho]
          · simp only [true_and, true_or, ↓reduceIte, Bool.true_eq_false, false_or, Finset.sum_const_zero, zero_add]
            by_cases ho : 0 < boxCoord4 e.1 info.stapleDir
            · simp only [ho, not_true_eq_false, ↓reduceIte]; exact hbwd_le2 info.stapleDir hdir_ne ho
            · simp [ho]
        have hother_le : ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
              ∑ g : BoxRemLink4 L T,
                ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0 else
                    (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
                    (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
                 (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
                    (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
                    (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) ≤ 8 := by
          have hcard2 : ((Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir).card = 2 := by
            rw [Finset.card_erase_of_mem hdir_mem]
            have h3 : (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).card = 3 := by
              generalize e.2 = μ; fin_cases μ <;> decide
            omega
          calc _ ≤ ∑ _ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir, 4 := by
                refine Finset.sum_le_sum fun ν hν => ?_
                have hν_e := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hν)).2
                rw [Finset.sum_add_distrib]
                have h1 : (∑ g : BoxRemLink4 L T,
                    if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0 else
                      (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
                      (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) ≤ 2 := by
                  by_cases ho : boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν
                  · by_cases ha : ν = info.stapleDir ∧ info.isFwdOfDec = true
                    · simp [ha]
                    · simp only [ha, ho, not_true_eq_false, or_self, ↓reduceIte]; exact hfwd_le2 ν hν_e ho
                  · simp [ho]
                have h2 : (∑ g : BoxRemLink4 L T,
                    if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
                      (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
                      (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)) ≤ 2 := by
                  by_cases ho : 0 < boxCoord4 e.1 ν
                  · by_cases ha : ν = info.stapleDir ∧ info.isFwdOfDec = false
                    · simp [ha]
                    · simp only [ha, ho, not_true_eq_false, or_self, ↓reduceIte]; exact hbwd_le2 ν hν_e ho
                  · simp [ho]
                omega
            _ = 8 := by rw [Finset.sum_const, hcard2]; norm_num
        omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      omega
    · simp [hopen]
  have hnat : ∑ g : BoxRemLink4 L T, boxDecWeight4 hL hT f g ≤ 90 := by
    calc ∑ g : BoxRemLink4 L T, boxDecWeight4 hL hT f g
        ≤ ∑ g : BoxRemLink4 L T, ∑ k : Fin 6, boxDecWeightSlot hL hT f k g :=
          Finset.sum_le_sum fun g _ => by unfold boxDecWeight4; split_ifs <;> simp
      _ = ∑ k : Fin 6, ∑ g : BoxRemLink4 L T, boxDecWeightSlot hL hT f k g := Finset.sum_comm
      _ ≤ ∑ _k : Fin 6, 15 := Finset.sum_le_sum fun k _ => hslot k
      _ = 90 := by norm_num
  exact_mod_cast hnat

private lemma boxSiteDist4_stepSite4_of_open {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (ho : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ) :
    boxSiteDist4 x (stepSite4 x μ) ≤ 1 := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;>
    (simp only [boxCoord4, boxDim4] at ho;
     simp only [boxSiteDist4, stepSite4, finSuccMod, boxNatDist, Nat.mod_eq_of_lt ho]; omega)

private lemma boxSiteDist4_backSite4_of_open {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (ho : 0 < boxCoord4 x μ) :
    boxSiteDist4 x (backSite4 x μ) ≤ 1 := by
  have h := boxSiteDist4_stepSite4_of_open (backSite4 x μ) μ ((boxCoord4_backSite4_succ_lt_iff x μ).mpr ho)
  rw [stepSite4_backSite4, boxSiteDist4_comm] at h; exact h

private lemma boxSiteDist4_diag_of_open {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hoμ : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ) (hoν : 0 < boxCoord4 x ν) :
    boxSiteDist4 x (stepSite4 (backSite4 x ν) μ) ≤ 1 := by
  have hfin_pred : ∀ {n : ℕ} [NeZero n] (a : Fin n), 0 < a.val → (finPredMod a).val = a.val - 1 := by
    intro n _ a ha; simp only [finPredMod]; have hlt := a.isLt
    have h1 : a.val + n - 1 = (a.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at hμν <;>
    (simp only [boxCoord4, boxDim4] at hoμ hoν;
     simp only [boxSiteDist4, stepSite4, backSite4, finSuccMod, boxNatDist, Nat.mod_eq_of_lt hoμ, hfin_pred _ hoν];
     omega)

/-- Support radius of `boxDecWeight4` in true open-box `L^∞` distance: every nonzero entry has
`boxSiteDist4 f.1.1.1 g.1.1.1 ≤ 2`! -/
lemma boxSiteDist4_le_two_of_boxDecWeight4_ne_zero {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (f g : BoxRemLink4 L T)
    (hne : boxDecWeight4 hL hT f g ≠ 0) :
    boxSiteDist4 f.1.1.1 g.1.1.1 ≤ 2 := by
  unfold boxDecWeight4 at hne
  split_ifs at hne with hgf
  · exact absurd rfl hne
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  unfold boxDecWeightSlot at hk
  by_cases hopen : boxSlotOpen f k = true
  · simp only [hopen, ↓reduceIte] at hk
    set info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    set e := info.decLink.1
    have hiff := (boxSlotOpen_iff_dec_staple_open hL hT f k).mp hopen
    have he_open_lt : boxCoord4 e.1 e.2 + 1 < boxDim4 (2 * L) (2 * T) e.2 := decide_eq_true_eq.mp hiff.1
    -- Step 1: boxSiteDist4 f.1.1.1 e.1 ≤ 1 and boxSiteDist4 f.1.1.1 other1/other2 ≤ 1!
    have hf_bounds : boxSiteDist4 f.1.1.1 e.1 ≤ 1 ∧ boxSiteDist4 f.1.1.1 info.other1.1 ≤ 1 ∧
        boxSiteDist4 f.1.1.1 info.other2.1 ≤ 1 := by
      rcases f with ⟨⟨⟨x, μ⟩, hf1⟩, hf2⟩
      set ν := otherDir4 μ (slotDir k)
      have hμν : μ ≠ ν := (otherDir4_ne μ (slotDir k)).symm
      unfold boxSlotOpen at hopen; dsimp only [info, e, decSlotInfo, boxRemToRem1] at hopen ⊢
      by_cases hsf : slotFwd k = true <;> simp only [hsf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hopen ⊢
      · have hoμ : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ := decide_eq_true_eq.mp hopen.1
        have hoν : boxCoord4 x ν + 1 < boxDim4 (2 * L) (2 * T) ν := decide_eq_true_eq.mp hopen.2
        have hsμ := boxSiteDist4_stepSite4_of_open x μ hoμ
        have hsν := boxSiteDist4_stepSite4_of_open x ν hoν
        split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact hsμ | exact hsν | simp [boxSiteDist4_self]
      · have hoμ : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ := decide_eq_true_eq.mp hopen.1
        have hoν : 0 < boxCoord4 x ν := decide_eq_true_eq.mp hopen.2
        have hbν := boxSiteDist4_backSite4_of_open x ν hoν
        have hdg := boxSiteDist4_diag_of_open x hμν hoμ hoν
        split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact hbν | exact hdg
    by_cases h1 : g.1.1 = info.other1
    · rw [h1]; exact hf_bounds.2.1.trans (by omega)
    by_cases h2 : g.1.1 = info.other2
    · rw [h2]; exact hf_bounds.2.2.trans (by omega)
    change ((if g.1.1 = info.other1 then 5 else 0) + (if g.1.1 = info.other2 then 5 else 0)) + _ ≠ 0 at hk
    simp only [h1, h2, ↓reduceIte, zero_add] at hk
    obtain ⟨ν, hν_mem, hν_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hν : ν ≠ e.2 := (Finset.mem_filter.mp hν_mem).2
    have heg : boxSiteDist4 e.1 g.1.1.1 ≤ 1 := by
      have hfwd_or : (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν ∧
          (g.1.1 = (e.1, ν) ∨ g.1.1 = (stepSite4 e.1 ν, e.2) ∨ g.1.1 = (stepSite4 e.1 e.2, ν))) ∨
          (0 < boxCoord4 e.1 ν ∧
          (g.1.1 = (backSite4 e.1 ν, ν) ∨ g.1.1 = (backSite4 e.1 ν, e.2) ∨ g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν))) := by
        by_contra hnone; apply hν_ne; push Not at hnone
        have hA : (if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then (0 : ℕ) else
            (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) = 0 := by
          by_cases ho : boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν
          · rcases hnone.1 ho with ⟨ha, hb, hc⟩; simp [ha, hb, hc]
          · simp [ho]
        have hB : (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then (0 : ℕ) else
            (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)) = 0 := by
          by_cases ho : 0 < boxCoord4 e.1 ν
          · rcases hnone.2 ho with ⟨ha, hb, hc⟩; simp [ha, hb, hc]
          · simp [ho]
        omega
      rcases hfwd_or with ⟨ho, ha | hb | hc⟩ | ⟨ho, ha | hb | hc⟩
      · rw [ha]; simp [boxSiteDist4_self]
      · rw [hb]; exact boxSiteDist4_stepSite4_of_open e.1 ν ho
      · rw [hc]; exact boxSiteDist4_stepSite4_of_open e.1 e.2 he_open_lt
      · rw [ha]; exact boxSiteDist4_backSite4_of_open e.1 ν ho
      · rw [hb]; exact boxSiteDist4_backSite4_of_open e.1 ν ho
      · rw [hc]; exact boxSiteDist4_diag_of_open e.1 hν.symm he_open_lt ho
    exact (boxSiteDist4_triangle f.1.1.1 e.1 g.1.1.1).trans (by omega)
  · simp [hopen] at hk

/-- Exact chordal displacement bound of `boxSlotRtilde` when `uR` changes ONLY at `g ≠ f`! -/
lemma boxSlotRtilde_diff_le_boxDecWeightSlot {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)]
    (f g : BoxRemLink4 L T) (_hgf : g ≠ f) (uR uR' : BoxRemLink4 L T → SU2)
    (hUV : ∀ l : BoxRemLink4 L T, l ≠ g → uR l = uR' l) (k : Fin 6) :
    Real.sqrt (qnormSq (boxSlotRtilde hL hT f uR' k - boxSlotRtilde hL hT f uR k)) ≤
      (boxDecWeightSlot hL hT f k g : ℝ) * su2ChordDist (uR' g) (uR g) := by
  unfold boxSlotRtilde boxDecWeightSlot
  by_cases hopen : boxSlotOpen f k = true
  · simp only [hopen, ↓reduceIte]
    set info := decSlotInfo hL hT (k4Shift 1) (boxRemToRem1 f) k
    set e := info.decLink.1
    set U0 := mergeBox4 (fun _ => 1) uR
    set U0' := mergeBox4 (fun _ => 1) uR'
    have hlink_diff : ∀ l : Link4 (2 * L) (2 * T),
        su2ChordDist (U0' l) (U0 l) ≤ (if g.1.1 = l then (1 : ℝ) else 0) * su2ChordDist (uR' g) (uR g) := fun l => by
      by_cases hl : g.1.1 = l
      · subst hl; dsimp only [U0', U0]
        rw [mergeBox4_apply_rem _ _ g, mergeBox4_apply_rem _ _ g]; simp
      · have heq : U0' l = U0 l := by
          dsimp only [U0', U0]
          by_cases hf : isForestLink4 l = true
          · rw [mergeBox4_apply_forest _ _ hf, mergeBox4_apply_forest _ _ hf]
          · by_cases hd : isBoxDecLink4 l = true
            · rw [mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩]
            · rw [mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩]
              exact (hUV ⟨⟨l, hf⟩, hd⟩ (fun h => hl (congrArg (fun z => z.1.1) h).symm)).symm
        rw [heq]; unfold su2ChordDist su2ChordSq qnormSq qdot; simp [hl]
    have hinv_chord : ∀ p q : SU2, su2ChordDist p⁻¹ q⁻¹ = su2ChordDist p q := fun p q => by
      unfold su2ChordDist su2ChordSq; rw [qnormSq_su2_sub_inv_dp]
    have hmul2_chord : ∀ p q p' q' : SU2,
        su2ChordDist (p' * q') (p * q) ≤ su2ChordDist p' p + su2ChordDist q' q := fun p q p' q' => by
      have h := su2ChordDist_mul3_le_dp 1 p q 1 p' q'
      have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      rw [one_mul, one_mul, h0, zero_add] at h; exact h
    have hab_bd : su2ChordDist (info.aFun U0') (info.aFun U0) + su2ChordDist (info.bFun U0') (info.bFun U0) ≤
        ((if g.1.1 = info.other1 then (1 : ℝ) else 0) + (if g.1.1 = info.other2 then 1 else 0)) *
          su2ChordDist (uR' g) (uR g) := by
      have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      rw [add_mul]; dsimp only [info, decSlotInfo, boxRemToRem1]
      by_cases hsf : slotFwd k = true <;> simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      · by_cases h0' : isDecimatedLink4 (k4Shift 1) (stepSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), f.1.1.2) = true
        · simp only [h0', ↓reduceDIte]; rw [hinv_chord]
          linarith [hlink_diff (f.1.1.1, otherDir4 f.1.1.2 (slotDir k)),
            hlink_diff (stepSite4 f.1.1.1 f.1.1.2, otherDir4 f.1.1.2 (slotDir k))]
        · by_cases h1' : isDecimatedLink4 (k4Shift 1) (f.1.1.1, otherDir4 f.1.1.2 (slotDir k)) = true
          · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, zero_add]
            refine (hmul2_chord _ _ _ _).trans ?_; rw [hinv_chord]
            linarith [hlink_diff (stepSite4 f.1.1.1 f.1.1.2, otherDir4 f.1.1.2 (slotDir k)),
              hlink_diff (stepSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), f.1.1.2)]
          · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, zero_add]
            refine (hmul2_chord _ _ _ _).trans ?_
            linarith [hlink_diff (f.1.1.1, otherDir4 f.1.1.2 (slotDir k)),
              hlink_diff (stepSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), f.1.1.2)]
      · by_cases h0' : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), f.1.1.2) = true
        · simp only [h0', ↓reduceDIte]; rw [hinv_chord]
          linarith [hlink_diff (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), otherDir4 f.1.1.2 (slotDir k)),
            hlink_diff (stepSite4 (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k))) f.1.1.2, otherDir4 f.1.1.2 (slotDir k))]
        · by_cases h1' : isDecimatedLink4 (k4Shift 1) (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), otherDir4 f.1.1.2 (slotDir k)) = true
          · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, add_zero]
            refine (hmul2_chord _ _ _ _).trans ?_
            linarith [hlink_diff (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), f.1.1.2),
              hlink_diff (stepSite4 (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k))) f.1.1.2, otherDir4 f.1.1.2 (slotDir k))]
          · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, add_zero]
            refine (hmul2_chord _ _ _ _).trans ?_; rw [hinv_chord]
            linarith [hlink_diff (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), f.1.1.2),
              hlink_diff (backSite4 f.1.1.1 (otherDir4 f.1.1.2 (slotDir k)), otherDir4 f.1.1.2 (slotDir k))]
    set R5 := boxSlotR5 hL hT f uR k
    set R5' := boxSlotR5 hL hT f uR' k
    have hR5_diff : Real.sqrt (qnormSq (R5' - R5)) ≤
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then (0 : ℝ) else
              (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
           (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
              (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)))) * su2ChordDist (uR' g) (uR g) := by
      let term : Fin 4 → Fin 4 → ℝ := fun ν j =>
        ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0
          else (fwdStaple4 U0' e.1 e.2 ν).1 j - (fwdStaple4 U0 e.1 e.2 ν).1 j) +
         (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0
          else (bwdStaple4 U0' e.1 e.2 ν).1 j - (bwdStaple4 U0 e.1 e.2 ν).1 j))
      have hdiff_eq : R5' - R5 = fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), term ν j := by
        funext j; simp only [Pi.sub_apply, R5', R5, boxSlotR5, hopen, ↓reduceIte, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_; dsimp only [term]; split_ifs <;> ring
      have hsum_tri : ∀ (T : Finset (Fin 4)),
          Real.sqrt (qnormSq (fun j => ∑ ν ∈ T, term ν j)) ≤ ∑ ν ∈ T, Real.sqrt (qnormSq (term ν)) := by
        intro T; induction T using Finset.cons_induction with
        | empty => simp [qnormSq, qdot]
        | cons a s' ha ih =>
          have hrew : (fun j => ∑ ν ∈ Finset.cons a s' ha, term ν j) = term a + (fun j => ∑ ν ∈ s', term ν j) := by
            funext j; rw [Finset.sum_cons]; rfl
          rw [hrew, Finset.sum_cons]
          exact (qnorm_tri_dp _ _).trans (add_le_add le_rfl ih)
      have hterm_bd : ∀ ν : Fin 4, Real.sqrt (qnormSq (term ν)) ≤
          ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then (0 : ℝ) else
              (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
           (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
              (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) * su2ChordDist (uR' g) (uR g) := fun ν => by
        let v1 : Fin 4 → ℝ := fun j =>
          if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0
          else (fwdStaple4 U0' e.1 e.2 ν).1 j - (fwdStaple4 U0 e.1 e.2 ν).1 j
        let v2 : Fin 4 → ℝ := fun j =>
          if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0
          else (bwdStaple4 U0' e.1 e.2 ν).1 j - (bwdStaple4 U0 e.1 e.2 ν).1 j
        have htv : term ν = v1 + v2 := rfl
        rw [htv, add_mul]
        refine (qnorm_tri_dp v1 v2).trans (add_le_add ?_ ?_)
        · by_cases hc : (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν)
          · have hv1 : v1 = fun _ => 0 := funext fun j => by dsimp only [v1]; split_ifs; rfl
            rw [hv1]; simp only [qnormSq, qdot, mul_zero, add_zero, Real.sqrt_zero]; split_ifs; rw [zero_mul]
          · simp only [v1, hc, ↓reduceIte]
            have h1 := su2ChordDist_mul3_le_dp (U0 (e.1, ν)) (U0 (stepSite4 e.1 ν, e.2)) (U0 (stepSite4 e.1 e.2, ν))⁻¹
              (U0' (e.1, ν)) (U0' (stepSite4 e.1 ν, e.2)) (U0' (stepSite4 e.1 e.2, ν))⁻¹
            rw [hinv_chord] at h1; refine h1.trans ?_; rw [add_mul, add_mul]
            linarith [hlink_diff (e.1, ν), hlink_diff (stepSite4 e.1 ν, e.2), hlink_diff (stepSite4 e.1 e.2, ν)]
        · by_cases hc : (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν)
          · have hv2 : v2 = fun _ => 0 := funext fun j => by dsimp only [v2]; split_ifs; rfl
            rw [hv2]; simp only [qnormSq, qdot, mul_zero, add_zero, Real.sqrt_zero]; split_ifs; rw [zero_mul]
          · simp only [v2, hc, ↓reduceIte]
            have h1 := su2ChordDist_mul3_le_dp (U0 (backSite4 e.1 ν, ν))⁻¹ (U0 (backSite4 e.1 ν, e.2)) (U0 (stepSite4 (backSite4 e.1 ν) e.2, ν))
              (U0' (backSite4 e.1 ν, ν))⁻¹ (U0' (backSite4 e.1 ν, e.2)) (U0' (stepSite4 (backSite4 e.1 ν) e.2, ν))
            rw [hinv_chord] at h1; refine h1.trans ?_; rw [add_mul, add_mul]
            linarith [hlink_diff (backSite4 e.1 ν, ν), hlink_diff (backSite4 e.1 ν, e.2),
              hlink_diff (stepSite4 (backSite4 e.1 ν) e.2, ν)]
      rw [hdiff_eq]
      calc Real.sqrt (qnormSq (fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), term ν j))
          ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), Real.sqrt (qnormSq (term ν)) := hsum_tri _
        _ ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), _ := Finset.sum_le_sum fun ν _ => hterm_bd ν
        _ = _ := (Finset.sum_mul _ _ _).symm
    have h5 : Real.sqrt (qnormSq R5) ≤ 5 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [qnormSq_boxSlotR5_le_25 hL hT f uR k]⟩
    have h5' : Real.sqrt (qnormSq R5') ≤ 5 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [qnormSq_boxSlotR5_le_25 hL hT f uR' k]⟩
    have hsand : Real.sqrt (qnormSq ((if info.invU then SU2.qmul (SU2.qmul (info.bFun U0').1 (SU2.qconj R5')) (info.aFun U0').1
          else SU2.qmul (SU2.qmul (info.aFun U0')⁻¹.1 R5') (info.bFun U0')⁻¹.1) -
        (if info.invU then SU2.qmul (SU2.qmul (info.bFun U0).1 (SU2.qconj R5)) (info.aFun U0).1
          else SU2.qmul (SU2.qmul (info.aFun U0)⁻¹.1 R5) (info.bFun U0)⁻¹.1))) ≤
        5 * (su2ChordDist (info.aFun U0') (info.aFun U0) + su2ChordDist (info.bFun U0') (info.bFun U0)) +
        Real.sqrt (qnormSq (R5' - R5)) := by
      cases hi : info.invU <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have h1 := qnorm_sandwich_diff_le_dp (info.aFun U0)⁻¹ (info.bFun U0)⁻¹ (info.aFun U0')⁻¹ (info.bFun U0')⁻¹ R5 R5'
        rw [hinv_chord, hinv_chord] at h1
        have ha_nn : 0 ≤ su2ChordDist (info.aFun U0') (info.aFun U0) := Real.sqrt_nonneg _
        have hb_nn : 0 ≤ su2ChordDist (info.bFun U0') (info.bFun U0) := Real.sqrt_nonneg _
        nlinarith
      · have h1 := qnorm_sandwich_diff_le_dp (info.bFun U0) (info.aFun U0) (info.bFun U0') (info.aFun U0') (SU2.qconj R5) (SU2.qconj R5')
        rw [← qconj_sub_dp, qnormSq_qconj_dp, qnormSq_qconj_dp, qnormSq_qconj_dp] at h1
        have ha_nn : 0 ≤ su2ChordDist (info.aFun U0') (info.aFun U0) := Real.sqrt_nonneg _
        have hb_nn : 0 ≤ su2ChordDist (info.bFun U0') (info.bFun U0) := Real.sqrt_nonneg _
        nlinarith
    have hcast : (((if g.1.1 = info.other1 then 5 else 0) + (if g.1.1 = info.other2 then 5 else 0) +
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then 0 else
              (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
           (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
              (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) : ℕ) : ℝ) =
        5 * ((if g.1.1 = info.other1 then (1 : ℝ) else 0) + (if g.1.1 = info.other2 then 1 else 0)) +
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if (ν = info.stapleDir ∧ info.isFwdOfDec = true) ∨ ¬ (boxCoord4 e.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν) then (0 : ℝ) else
              (if g.1.1 = (e.1, ν) then 1 else 0) + (if g.1.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
           (if (ν = info.stapleDir ∧ info.isFwdOfDec = false) ∨ ¬ (0 < boxCoord4 e.1 ν) then 0 else
              (if g.1.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) := by
      push_cast; congr 1; split_ifs <;> norm_num
    rw [hcast, add_mul]; linarith [hsand, hab_bd, hR5_diff]
  · simp [hopen, qnormSq, qdot]

/-- Double-perfect 4D decimated Dobrushin matrix on `BoxRemLink4 L T` (row sum `≤ alphaDouble4D β`!). -/
def wilson4DBoxDecimatedMatrix {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (β : ℝ) (f g : BoxRemLink4 L T) : ℝ :=
  ((β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4)) * (boxDecWeight4 hL hT f g : ℝ)

/-- Chordal link-Lipschitz predicate on `BoxRemLink4 L T → SU2`. -/
def IsChordalBoxRemLip {L T : ℕ}
    (F : (BoxRemLink4 L T → SU2) → ℝ) (v : BoxRemLink4 L T → ℝ) : Prop :=
  (∀ e : BoxRemLink4 L T, 0 ≤ v e) ∧
  ∀ (U V : BoxRemLink4 L T → SU2) (e : BoxRemLink4 L T),
    (∀ l, l ≠ e → U l = V l) → |F U - F V| ≤ v e * su2ChordDist (U e) (V e)

private lemma isChordalBoxRemLip_singleLinkCond_double {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] {β : ℝ} (hβ : 0 < β)
    {F : (BoxRemLink4 L T → SU2) → ℝ} (hF_cont : Continuous F)
    {v : BoxRemLink4 L T → ℝ} (hF_lip : IsChordalBoxRemLip F v) (f : BoxRemLink4 L T) :
    IsChordalBoxRemLip (singleLinkCond (boxDecimatedAction4 β) f F)
      (dobrushinUpdate (wilson4DBoxDecimatedMatrix (by omega) (by omega) β) f v) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  refine ⟨fun g => ?_, fun U V g hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DBoxDecimatedMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 g) (mul_nonneg (by positivity) (hF_lip.1 f))
  · unfold dobrushinUpdate
    by_cases hgf : g = f
    · simp only [hgf, ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U f u = Function.update V f u := fun u => by
        funext x; by_cases hx : x = f
        · subst hx; simp
        · simp [Function.update, hx, hUV x (hgf ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [hgf, ↓reduceIte]
      rw [singleLinkCond_boxDecimatedAction4_eq hL hT β f F U,
          singleLinkCond_boxDecimatedAction4_eq hL hT β f F V]
      set RU : Fin 6 → Fin 4 → ℝ := boxSlotRtilde hL1 hT1 f U
      set RV : Fin 6 → Fin 4 → ℝ := boxSlotRtilde hL1 hT1 f V
      set ΦU : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RU k j)))
      set fU : SU2 → ℝ := fun u => F (Function.update U f u)
      set fV : SU2 → ℝ := fun u => F (Function.update V f u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hΦU_cont : Continuous ΦU := continuous_finset_sum_dp _ fun k _ =>
        (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord' j).add continuous_const)).log
          fun u => (su2Z_pos' _).ne'
      have hZpos : 0 < su2TiltedZ ΦU := su2TiltedZ_pos_dp hΦU_cont
      have hterm1 : |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| ≤ v g * su2ChordDist (U g) (V g) := by
        unfold su2TiltedExpect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (ΦU u)) su2Haar :=
          (hfU_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (ΦU u)) su2Haar :=
          (hfV_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos, ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (ΦU u) - fV u * Real.exp (ΦU u)) =
            fun u => (fU u - fV u) * Real.exp (ΦU u) by funext u; ring]
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (ΦU u) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (ΦU u)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v g * su2ChordDist (U g) (V g)) * Real.exp (ΦU u) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul hΦU_cont.rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update U f u) (Function.update V f u) g fun x hx => by
                    by_cases hxf : x = f
                    · subst hxf; simp
                    · simp [Function.update, hxf, hUV x hx]
                  simpa [Function.update, hgf] using this
          _ = v g * su2ChordDist (U g) (V g) * su2TiltedZ ΦU := by unfold su2TiltedZ; rw [integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v f * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V f u) (Function.update V f w) f fun x hx => by simp [Function.update, hx]
        simpa [fV] using this
      have hterm2 := decimated_singleLink_chordal_w1_sharp_scaled hβ RV RU
        (qnormSq_boxSlotRtilde_le_25 hL1 hT1 f V)
        (qnormSq_boxSlotRtilde_le_25 hL1 hT1 f U)
        (hF_lip.1 f) hfV_lip
      have hsum_diff : ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) ≤
          (boxDecWeight4 hL1 hT1 f g : ℝ) * su2ChordDist (U g) (V g) := by
        have hpt : ∀ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) ≤
            (boxDecWeightSlot hL1 hT1 f k g : ℝ) * su2ChordDist (U g) (V g) := fun k =>
          boxSlotRtilde_diff_le_boxDecWeightSlot hL1 hT1 f g hgf V U (fun l hl => (hUV l hl).symm) k
        have hsum_w : (boxDecWeight4 hL1 hT1 f g : ℝ) = ∑ k : Fin 6, (boxDecWeightSlot hL1 hT1 f k g : ℝ) := by
          unfold boxDecWeight4; simp [hgf]
        rw [hsum_w, Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => hpt k
      have hterm2' : |su2TiltedExpect ΦU fV -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| ≤
          wilson4DBoxDecimatedMatrix hL1 hT1 β f g * v f * su2ChordDist (U g) (V g) := by
        refine hterm2.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hsum_diff
          (mul_nonneg (by positivity : 0 ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4)) (hF_lip.1 f))
        calc (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * v f *
              ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k))
            ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * v f *
              ((boxDecWeight4 hL1 hT1 f g : ℝ) * su2ChordDist (U g) (V g)) := hmul
          _ = wilson4DBoxDecimatedMatrix hL1 hT1 β f g * v f * su2ChordDist (U g) (V g) := by
              unfold wilson4DBoxDecimatedMatrix; ring
      have htri : |su2TiltedExpect ΦU fU -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| ≤
          |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| +
          |su2TiltedExpect ΦU fV -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| := by
        have h := abs_add_le (su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV)
          (su2TiltedExpect ΦU fV -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV)
        simpa [sub_add_sub_cancel] using h
      calc |su2TiltedExpect ΦU fU -
              su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV|
          ≤ v g * su2ChordDist (U g) (V g) +
              wilson4DBoxDecimatedMatrix hL1 hT1 β f g * v f * su2ChordDist (U g) (V g) := by linarith
        _ = (v g + wilson4DBoxDecimatedMatrix hL1 hT1 β f g * v f) * su2ChordDist (U g) (V g) := by ring

/-- Open-box link distances on `BoxRemLink4 L T`. -/
def boxLinkSetDist4 {L T : ℕ} (A : Finset (BoxRemLink4 L T)) (hA : A.Nonempty) (e : BoxRemLink4 L T) : ℕ :=
  A.inf' hA (fun a => boxSiteDist4 a.1.1.1 e.1.1.1)

def boxLinkFinsetDist4 {L T : ℕ} (A B : Finset (BoxRemLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty) : ℕ :=
  B.inf' hB (fun b => boxLinkSetDist4 A hA b)

/-- **UNCONDITIONAL DOUBLE-PERFECT DECIMATED GIBBS CLUSTERING ALL THE WAY TO `β = 9 / 25 = 0.36`:**
For ALL `L, T ≥ 2` and ALL `0 < β` with `alphaDouble4D β < 1` (in particular ALL `0 < β ≤ 9 / 25 = 0.36`,
**`25.92×` wider than `1/72`**, **`+62%` past `2/9`**, **`+45.5%` past `√3/7`**, **`+29.5%` past `0.278`**!!),
ANY continuous observables `F, G` on `BoxRemLink4 L T → SU2` obey:
```
  |gibbsCov (boxDecimatedAction4 β) F G|
    ≤ 2 * (∑ e ∈ A, v e) * oscG * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * boxLinkFinsetDist4 A B).
``` -/
theorem boxDecimatedAction4_exponential_decay (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hα_lt : alphaDouble4D β < 1)
    (A B : Finset (BoxRemLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : (BoxRemLink4 L T → SU2) → ℝ} {v : BoxRemLink4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hF_lip : IsChordalBoxRemLip F v)
    (hv_supp : ∀ e : BoxRemLink4 L T, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V : BoxRemLink4 L T → SU2, (∀ e ∈ B, U e = V e) → G U = G V)
    (hoscG : ∀ U V : BoxRemLink4 L T → SU2, |G U - G V| ≤ oscG) :
    |gibbsCov (boxDecimatedAction4 β) F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ)) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  set S : (BoxRemLink4 L T → SU2) → ℝ := boxDecimatedAction4 β
  have hS_cont : Continuous S := continuous_finset_sum_dp _ fun e _ =>
    (continuous_su2Z_of_continuous' fun k => continuous_const.mul (continuous_boxDecStapleSum4_coord e k)).log
      fun uR => (su2Z_pos' _).ne'
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : BoxRemLink4 L T → BoxRemLink4 L T → ℝ := wilson4DBoxDecimatedMatrix hL1 hT1 β
  let α : ℝ := alphaDouble4D β
  have hα_pos : 0 < α := by unfold α alphaDouble4D; positivity
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DBoxDecimatedMatrix; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DBoxDecimatedMatrix boxDecWeight4; simp
  have hC_sum : ∀ e, ∑ e' : BoxRemLink4 L T, C e e' ≤ α := fun e => by
    unfold C wilson4DBoxDecimatedMatrix; rw [← Finset.mul_sum]
    have h90 := sum_boxDecWeight4_le_90 hL1 hT1 e
    have hmul := mul_le_mul_of_nonneg_left h90 (by positivity : 0 ≤ (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4))
    have heq : (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * 90 = α := by unfold α alphaDouble4D; ring
    linarith
  let d : BoxRemLink4 L T → ℝ := fun e => (boxLinkSetDist4 A hA e : ℝ) / 2
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : boxDecWeight4 hL1 hT1 e e' ≠ 0 := by
      intro h0; apply hne; unfold C wilson4DBoxDecimatedMatrix; simp [h0]
    have h2 : boxSiteDist4 e.1.1.1 e'.1.1.1 ≤ 2 := boxSiteDist4_le_two_of_boxDecWeight4_ne_zero hL1 hT1 e e' hm_ne
    have hnat : boxLinkSetDist4 A hA e' ≤ boxLinkSetDist4 A hA e + 2 := by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hA (fun a => boxSiteDist4 a.1.1.1 e.1.1.1)
      have hle : boxLinkSetDist4 A hA e' ≤ boxSiteDist4 a.1.1.1 e'.1.1.1 :=
        Finset.inf'_le (fun a : BoxRemLink4 L T => boxSiteDist4 a.1.1.1 e'.1.1.1) ha
      have htri := boxSiteDist4_triangle a.1.1.1 e.1.1.1 e'.1.1.1
      change boxLinkSetDist4 A hA e' ≤ _
      have heq' : boxLinkSetDist4 A hA e = boxSiteDist4 a.1.1.1 e.1.1.1 := heq
      omega
    have hreal : (boxLinkSetDist4 A hA e' : ℝ) ≤ (boxLinkSetDist4 A hA e : ℝ) + 2 := by exact_mod_cast hnat
    dsimp only [d]; linarith
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (BoxRemLink4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : (BoxRemLink4 L T → SU2) → ℝ) (vn : BoxRemLink4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalBoxRemLip Fn vn ∧
      (∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * vn e ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧ gibbsCov S F G = gibbsCov S Fn G := by
    intro n; induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_gen hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalBoxRemLip_singleLinkCond_double hL hT hβ_pos hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar <;> simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have hC_rest : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                have h1 : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                    ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar :=
                  Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
                rw [h1, Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                exact Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            linarith [mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)]
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG_cont.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  let D : ℝ := (boxLinkFinsetDist4 A B hA hB : ℝ) / 2
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]
    have hnat : boxLinkFinsetDist4 A B hA hB ≤ boxLinkSetDist4 A hA e :=
      Finset.inf'_le (fun b => boxLinkSetDist4 A hA b) he
    have hreal : (boxLinkFinsetDist4 A B hA hB : ℝ) ≤ (boxLinkSetDist4 A hA e : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : BoxRemLink4 L T → SU2 := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : BoxRemLink4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have habs_le : ∀ U : BoxRemLink4 L T → SU2, |Fn U - Fn U0| ≤ 2 * ∑ e : BoxRemLink4 L T, vn e := fun U => by
      have hlip : IsLinkLip Fn (fun e => 2 * vn e) := ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e),
        fun U' V' e hUV => (hFn_lip.2 U' V' e hUV).trans (by
          have h2 : su2ChordDist (U' e) (V' e) ≤ 2 := by
            unfold su2ChordDist su2ChordSq; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
            have hcs := qdot_sq_le (U' e).1 (V' e).1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
            have hge : -1 ≤ qdot (U' e).1 (V' e).1 := by nlinarith
            have hexp : qnormSq ((U' e).1 - (V' e).1) = qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
              unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
            rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
          nlinarith [hFn_lip.1 e])⟩
      calc |Fn U - Fn U0| ≤ ∑ e : BoxRemLink4 L T, 2 * vn e := hlip.abs_sub_le U U0
        _ = 2 * ∑ e : BoxRemLink4 L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : BoxRemLink4 L T, vn e := habs_le U
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e)) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop (nhds (2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]
        have h0 : boxLinkSetDist4 A hA e = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact (Finset.inf'_le (fun a => boxSiteDist4 a.1.1.1 e.1.1.1) he).trans (by simp [boxSiteDist4_self])
        rw [h0, Nat.cast_zero, zero_div, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  have hexp_eq : -lam * D = -((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ) := by
    dsimp only [lam, α, D]; ring
  rw [hexp_eq] at hle
  calc |gibbsCov S F G|
      ≤ 2 * ((∑ e ∈ A, v e) * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ))) * oscG := hle
    _ = 2 * (∑ e ∈ A, v e) * oscG * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ)) := by ring

/-- **UNCONDITIONAL LITERAL 4D DOUBLE-PERFECT STRONG-COUPLING EXPONENTIAL DECAY TO `β = 9 / 25 = 0.36`:**
For ALL `L, T ≥ 2`, ALL `0 < β ≤ 9 / 25 = 0.36` (`25.92×` wider than `1/72`!), and ALL continuous
gauge-invariant observables `F, G : Config4 (2*L) (2*T) → ℝ` whose `D₀`-fixed forms factor through `BoxRemLink4`:
```
  |openBoxCov4 (2 * L) (2 * T) β F G|
    ≤ 2 * (∑ e ∈ A, v e) * oscG * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * boxLinkFinsetDist4 A B).
``` -/
theorem openBox4_double_perfect_strong_coupling_decay (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 9 / 25)
    (A B : Finset (BoxRemLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 (2 * L) (2 * T) → ℝ} {FR GR : (BoxRemLink4 L T → SU2) → ℝ}
    {v : BoxRemLink4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), F (gaugeTransform4 g U) = F U)
    (hG_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), G (gaugeTransform4 g U) = G U)
    (hF_eq : ∀ uD uR, F (mergeBox4 uD uR) = FR uR)
    (hG_eq : ∀ uD uR, G (mergeBox4 uD uR) = GR uR)
    (hFR_cont : Continuous FR) (hFR_lip : IsChordalBoxRemLip FR v)
    (hv_supp : ∀ e : BoxRemLink4 L T, e ∉ A → v e = 0)
    (hGR_cont : Continuous GR)
    (hGR_dep : ∀ U V : BoxRemLink4 L T → SU2, (∀ e ∈ B, U e = V e) → GR U = GR V)
    (hoscG : ∀ U V : BoxRemLink4 L T → SU2, |GR U - GR V| ≤ oscG) :
    |openBoxCov4 (2 * L) (2 * T) β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ)) := by
  rw [openBoxCov4_double_decimation (by omega) (by omega) β hF_cont hG_cont hF_gi hG_gi hF_eq hG_eq]
  exact boxDecimatedAction4_exponential_decay L T hL hT hβ_pos
    (alphaDouble4D_lt_one_of_le_nine_div_25 hβ_pos hβ_le) A B hA hB
    hFR_cont hFR_lip hv_supp hGR_cont hGR_dep hoscG

/-! ### Concrete Gauge-Invariant `1 × 2` Wilson-Loop Exponential Clustering to `β = 9 / 25 = 0.36` -/

/-- Literal 6-link gauge-invariant `1 × 2` rectangular Wilson loop centered at link `(x, μ)` in
orthogonal direction `ν`: `SU2.normTrace (fwdStaple4 U x μ ν * (bwdStaple4 U x μ ν)⁻¹)`.
When `(x, μ) ∈ D₁`, ALL 6 boundary links avoid `D₁`! -/
def rectLoop4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : ℝ :=
  SU2.normTrace (fwdStaple4 U x μ ν * (bwdStaple4 U x μ ν)⁻¹)

private lemma stepSite4_comm_dp {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) :
    stepSite4 (stepSite4 x μ) ν = stepSite4 (stepSite4 x ν) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> rfl

/-- Exact 4D gauge invariance of `rectLoop4 U x μ ν`. -/
theorem rectLoop4_gaugeTransform4 {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    rectLoop4 (gaugeTransform4 g U) x μ ν = rectLoop4 U x μ ν := by
  have hfwd : fwdStaple4 (gaugeTransform4 g U) x μ ν =
      g x * fwdStaple4 U x μ ν * (g (stepSite4 x μ))⁻¹ := by
    unfold fwdStaple4 gaugeTransform4
    rw [stepSite4_comm_dp x ν μ]; group
  have hbwd : bwdStaple4 (gaugeTransform4 g U) x μ ν =
      g x * bwdStaple4 U x μ ν * (g (stepSite4 x μ))⁻¹ := by
    unfold bwdStaple4 gaugeTransform4
    have h1 : stepSite4 (backSite4 x ν) ν = x := stepSite4_backSite4 x ν
    have h2 : stepSite4 (stepSite4 (backSite4 x ν) μ) ν = stepSite4 x μ := by
      rw [stepSite4_comm_dp (backSite4 x ν) μ ν, stepSite4_backSite4 x ν]
    rw [h1, h2]; group
  unfold rectLoop4
  rw [hfwd, hbwd]
  have hconj : (g x * fwdStaple4 U x μ ν * (g (stepSite4 x μ))⁻¹) *
      (g x * bwdStaple4 U x μ ν * (g (stepSite4 x μ))⁻¹)⁻¹ =
      g x * (fwdStaple4 U x μ ν * (bwdStaple4 U x μ ν)⁻¹) * (g x)⁻¹ := by group
  rw [hconj, SU2.normTrace_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma continuous_rectLoop4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) :
    Continuous (fun U : Config4 L T => rectLoop4 U x μ ν) := by
  unfold rectLoop4 fwdStaple4 bwdStaple4 SU2.normTrace
  have h1 : Continuous (fun U : Config4 L T => U (x, ν)) := continuous_apply (x, ν)
  have h2 : Continuous (fun U : Config4 L T => U (stepSite4 x ν, μ)) := continuous_apply (stepSite4 x ν, μ)
  have h3 : Continuous (fun U : Config4 L T => (U (stepSite4 x μ, ν))⁻¹) :=
    ContinuousInv.continuous_inv.comp (continuous_apply (stepSite4 x μ, ν))
  have h4 : Continuous (fun U : Config4 L T => (U (backSite4 x ν, ν))⁻¹) :=
    ContinuousInv.continuous_inv.comp (continuous_apply (backSite4 x ν, ν))
  have h5 : Continuous (fun U : Config4 L T => U (backSite4 x ν, μ)) := continuous_apply (backSite4 x ν, μ)
  have h6 : Continuous (fun U : Config4 L T => U (stepSite4 (backSite4 x ν) μ, ν)) :=
    continuous_apply (stepSite4 (backSite4 x ν) μ, ν)
  exact (continuous_su2_coord' 0).comp (((h1.mul h2).mul h3).mul
    (ContinuousInv.continuous_inv.comp ((h4.mul h5).mul h6)))

/-- **UNCONDITIONAL LITERAL 4D `1 × 2` GAUGE-INVARIANT WILSON-LOOP EXPONENTIAL CLUSTERING TO `β = 9 / 25 = 0.36`:**
For ALL `L, T ≥ 2`, ALL `0 < β ≤ 9 / 25 = 0.36` (`25.92×` wider than `1/72`!), and EVERY pair of
interior (non-wrapping) `1 × 2` rectangular Wilson loops centered at `D₁` links `e₁, e₂`:
```
  |openBoxCov4 (2 * L) (2 * T) β
      (fun U => rectLoop4 U e₁.1.1.1 e₁.1.1.2 ν₁)
      (fun U => rectLoop4 U e₂.1.1.1 e₂.1.1.2 ν₂)|
    ≤ 24 * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * ((boxSiteDist4 e₁.1.1.1 e₂.1.1.1 : ℝ) - 4)).
``` -/
theorem openBox4_double_perfect_rect_wilson_clustering (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 9 / 25)
    (e₁ e₂ : BoxDecLink4 L T) (ν₁ ν₂ : Fin 4)
    (hν₁ : ν₁ ≠ e₁.1.1.2) (hν₂ : ν₂ ≠ e₂.1.1.2)
    (he₁_open : isOpenLink4 e₁.1.1 = true) (he₂_open : isOpenLink4 e₂.1.1 = true)
    (hν₁_fwd : boxCoord4 e₁.1.1.1 ν₁ + 1 < boxDim4 (2 * L) (2 * T) ν₁)
    (hν₁_bwd : 0 < boxCoord4 e₁.1.1.1 ν₁)
    (hν₂_fwd : boxCoord4 e₂.1.1.1 ν₂ + 1 < boxDim4 (2 * L) (2 * T) ν₂)
    (hν₂_bwd : 0 < boxCoord4 e₂.1.1.1 ν₂) :
    |openBoxCov4 (2 * L) (2 * T) β
        (fun U => rectLoop4 U e₁.1.1.1 e₁.1.1.2 ν₁)
        (fun U => rectLoop4 U e₂.1.1.1 e₂.1.1.2 ν₂)| ≤
      24 * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) *
        ((boxSiteDist4 e₁.1.1.1 e₂.1.1.1 : ℝ) - 4)) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  -- Helper packaging support, Lipschitz, oscillation & radius ≤ 2 for any open `1 × 2` Wilson loop centered at `e ∈ D₁`
  have hloop_data : ∀ (e : BoxDecLink4 L T) (ν : Fin 4), ν ≠ e.1.1.2 →
      isOpenLink4 e.1.1 = true →
      boxCoord4 e.1.1.1 ν + 1 < boxDim4 (2 * L) (2 * T) ν →
      0 < boxCoord4 e.1.1.1 ν →
      ∃ (A : Finset (BoxRemLink4 L T)) (_hA : A.Nonempty) (v : BoxRemLink4 L T → ℝ),
        (∀ uD uR, rectLoop4 (mergeBox4 uD uR) e.1.1.1 e.1.1.2 ν =
          rectLoop4 (mergeBox4 (fun _ => 1) uR) e.1.1.1 e.1.1.2 ν) ∧
        IsChordalBoxRemLip (fun uR => rectLoop4 (mergeBox4 (fun _ => 1) uR) e.1.1.1 e.1.1.2 ν) v ∧
        (∀ r, r ∉ A → v r = 0) ∧
        (∑ r ∈ A, v r ≤ 6) ∧
        (∀ uR uR', (∀ r ∈ A, uR r = uR' r) →
          rectLoop4 (mergeBox4 (fun _ => 1) uR) e.1.1.1 e.1.1.2 ν =
          rectLoop4 (mergeBox4 (fun _ => 1) uR') e.1.1.1 e.1.1.2 ν) ∧
        (∀ r ∈ A, boxSiteDist4 r.1.1.1 e.1.1.1 ≤ 2) := by
    intro e ν hν he_o hfwd_o hbwd_o
    let x := e.1.1.1; let μ := e.1.1.2
    let l1 : Link4 (2 * L) (2 * T) := (x, ν)
    let l2 : Link4 (2 * L) (2 * T) := (stepSite4 x ν, μ)
    let l3 : Link4 (2 * L) (2 * T) := (stepSite4 x μ, ν)
    let l4 : Link4 (2 * L) (2 * T) := (backSite4 x ν, ν)
    let l5 : Link4 (2 * L) (2 * T) := (backSite4 x ν, μ)
    let l6 : Link4 (2 * L) (2 * T) := (stepSite4 (backSite4 x ν) μ, ν)
    let L6 : Finset (Link4 (2 * L) (2 * T)) := {l1, l2, l3, l4, l5, l6}
    let A : Finset (BoxRemLink4 L T) := Finset.univ.filter (fun r : BoxRemLink4 L T => r.1.1 ∈ L6)
    have hnd := not_isDecimatedLink4_of_dec_staple hL1 hT1 (k4Shift 1) hν.symm e.2
    -- Nonemptiness of `A`: the open forward plaquette `(x, μ, ν)` has 1 link in `D₀`, 1 in `D₁` (`e`), so 2 in `BoxRemLink4`!
    have hA_ne : A.Nonempty := by
      have hop : isOpenPlaq4 x μ ν = true := by
        unfold isOpenPlaq4; unfold isOpenLink4 at he_o
        exact decide_eq_true ⟨decide_eq_true_eq.mp he_o, hfwd_o⟩
      have hfor : (if isForestLink4 (x, μ) then (1 : ℕ) else 0) +
          (if isForestLink4 (stepSite4 x μ, ν) then 1 else 0) +
          (if isForestLink4 (stepSite4 x ν, μ) then 1 else 0) +
          (if isForestLink4 (x, ν) then 1 else 0) = 1 :=
        open_plaq_forest_sum_eq_one hL1 hT1 x hν.symm hop
      have he_nf : isForestLink4 (x, μ) = false := Bool.eq_false_iff.mpr e.1.2
      rw [he_nf] at hfor
      have hex : isForestLink4 (x, ν) = false ∨ isForestLink4 (stepSite4 x ν, μ) = false ∨
          isForestLink4 (stepSite4 x μ, ν) = false := by
        cases c1 : isForestLink4 (x, ν) <;> cases c2 : isForestLink4 (stepSite4 x ν, μ) <;>
          cases c3 : isForestLink4 (stepSite4 x μ, ν) <;>
          simp [c1, c2, c3] at hfor ⊢
      rcases hex with hnf | hnf | hnf
      · refine ⟨⟨⟨l1, by simp [l1, hnf]⟩, fun h => Bool.noConfusion (h.symm.trans hnd.1)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [L6]⟩⟩
      · refine ⟨⟨⟨l2, by simp [l2, hnf]⟩, fun h => Bool.noConfusion (h.symm.trans hnd.2.1)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [L6]⟩⟩
      · refine ⟨⟨⟨l3, by simp [l3, hnf]⟩, fun h => Bool.noConfusion (h.symm.trans hnd.2.2.1)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [L6]⟩⟩
    let v : BoxRemLink4 L T → ℝ := fun r =>
      (if r.1.1 = l1 then (1 : ℝ) else 0) + (if r.1.1 = l2 then 1 else 0) +
      (if r.1.1 = l3 then 1 else 0) + (if r.1.1 = l4 then 1 else 0) +
      (if r.1.1 = l5 then 1 else 0) + (if r.1.1 = l6 then 1 else 0)
    refine ⟨A, hA_ne, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro uD uR
      unfold rectLoop4 fwdStaple4 bwdStaple4
      simp only [mergeBox4_apply_not_dec uD (fun _ => 1) uR hnd.1,
        mergeBox4_apply_not_dec uD (fun _ => 1) uR hnd.2.1,
        mergeBox4_apply_not_dec uD (fun _ => 1) uR hnd.2.2.1,
        mergeBox4_apply_not_dec uD (fun _ => 1) uR hnd.2.2.2.1,
        mergeBox4_apply_not_dec uD (fun _ => 1) uR hnd.2.2.2.2.1,
        mergeBox4_apply_not_dec uD (fun _ => 1) uR hnd.2.2.2.2.2]
    · refine ⟨fun r => by dsimp only [v]; positivity, fun uR uR' r hUV => ?_⟩
      set U0 := mergeBox4 (fun _ => 1) uR
      set U0' := mergeBox4 (fun _ => 1) uR'
      have hlink_diff : ∀ l : Link4 (2 * L) (2 * T),
          su2ChordDist (U0 l) (U0' l) ≤ (if r.1.1 = l then (1 : ℝ) else 0) * su2ChordDist (uR r) (uR' r) := fun l => by
        by_cases hl : r.1.1 = l
        · subst hl; simp only [↓reduceIte, one_mul, U0, U0', mergeBox4_apply_rem]; exact le_rfl
        · simp only [hl, ↓reduceIte, zero_mul]
          have heq : U0 l = U0' l := by
            dsimp only [U0, U0']
            by_cases hf : isForestLink4 l = true
            · rw [mergeBox4_apply_forest _ _ hf, mergeBox4_apply_forest _ _ hf]
            · by_cases hd : isBoxDecLink4 l = true
              · rw [mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩]
              · rw [mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩]
                exact hUV ⟨⟨l, hf⟩, hd⟩ (fun he => hl (congrArg (fun z : BoxRemLink4 L T => z.1.1) he).symm)
          rw [heq]; unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      have hnt_le : ∀ a b : SU2, |SU2.normTrace a - SU2.normTrace b| ≤ su2ChordDist a b := fun a b => by
        unfold SU2.normTrace su2ChordDist su2ChordSq
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        unfold qnormSq qdot; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (a.1 1 - b.1 1), sq_nonneg (a.1 2 - b.1 2), sq_nonneg (a.1 3 - b.1 3)]
      have hinv_c : ∀ p q : SU2, su2ChordDist p⁻¹ q⁻¹ = su2ChordDist p q := fun p q => by
        unfold su2ChordDist su2ChordSq
        have hsub : p⁻¹.1 - q⁻¹.1 = SU2.qconj (p.1 - q.1) := (qconj_sub_dp p.1 q.1).symm
        change Real.sqrt (qnormSq (p⁻¹.1 - q⁻¹.1)) = Real.sqrt (qnormSq (p.1 - q.1))
        rw [hsub, qnormSq_qconj_dp]
      have hmul2 : ∀ p q p' q' : SU2, su2ChordDist (p * q) (p' * q') ≤ su2ChordDist p p' + su2ChordDist q q' :=
        fun p q p' q' => by
          have h : su2ChordDist (p * q * 1) (p' * q' * 1) ≤ su2ChordDist p p' + su2ChordDist q q' + su2ChordDist 1 1 :=
            su2ChordDist_mul3_le_dp p' q' 1 p q 1
          simp only [mul_one] at h
          have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
          linarith
      have hfwd_c : su2ChordDist (fwdStaple4 U0 x μ ν) (fwdStaple4 U0' x μ ν) ≤
          ((if r.1.1 = l1 then 1 else 0) + (if r.1.1 = l2 then 1 else 0) + (if r.1.1 = l3 then 1 else 0)) *
            su2ChordDist (uR r) (uR' r) := by
        unfold fwdStaple4
        have h : su2ChordDist (U0 l1 * U0 l2 * (U0 l3)⁻¹) (U0' l1 * U0' l2 * (U0' l3)⁻¹) ≤
            su2ChordDist (U0 l1) (U0' l1) + su2ChordDist (U0 l2) (U0' l2) + su2ChordDist (U0 l3)⁻¹ (U0' l3)⁻¹ :=
          su2ChordDist_mul3_le_dp (U0' l1) (U0' l2) (U0' l3)⁻¹ (U0 l1) (U0 l2) (U0 l3)⁻¹
        rw [hinv_c] at h; rw [add_mul, add_mul]
        linarith [hlink_diff l1, hlink_diff l2, hlink_diff l3]
      have hbwd_c : su2ChordDist (bwdStaple4 U0 x μ ν) (bwdStaple4 U0' x μ ν) ≤
          ((if r.1.1 = l4 then 1 else 0) + (if r.1.1 = l5 then 1 else 0) + (if r.1.1 = l6 then 1 else 0)) *
            su2ChordDist (uR r) (uR' r) := by
        unfold bwdStaple4
        have h : su2ChordDist ((U0 l4)⁻¹ * U0 l5 * U0 l6) ((U0' l4)⁻¹ * U0' l5 * U0' l6) ≤
            su2ChordDist (U0 l4)⁻¹ (U0' l4)⁻¹ + su2ChordDist (U0 l5) (U0' l5) + su2ChordDist (U0 l6) (U0' l6) :=
          su2ChordDist_mul3_le_dp (U0' l4)⁻¹ (U0' l5) (U0' l6) (U0 l4)⁻¹ (U0 l5) (U0 l6)
        rw [hinv_c] at h; rw [add_mul, add_mul]
        linarith [hlink_diff l4, hlink_diff l5, hlink_diff l6]
      calc |rectLoop4 U0 x μ ν - rectLoop4 U0' x μ ν|
          ≤ su2ChordDist (fwdStaple4 U0 x μ ν * (bwdStaple4 U0 x μ ν)⁻¹)
              (fwdStaple4 U0' x μ ν * (bwdStaple4 U0' x μ ν)⁻¹) := hnt_le _ _
        _ ≤ su2ChordDist (fwdStaple4 U0 x μ ν) (fwdStaple4 U0' x μ ν) +
            su2ChordDist (bwdStaple4 U0 x μ ν)⁻¹ (bwdStaple4 U0' x μ ν)⁻¹ := hmul2 _ _ _ _
        _ = su2ChordDist (fwdStaple4 U0 x μ ν) (fwdStaple4 U0' x μ ν) +
            su2ChordDist (bwdStaple4 U0 x μ ν) (bwdStaple4 U0' x μ ν) := by rw [hinv_c]
        _ ≤ v r * su2ChordDist (uR r) (uR' r) := by dsimp only [v]; linarith
    · intro r hr
      have hnot : r.1.1 ∉ L6 := fun hm => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      simp only [L6, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp only [v]; simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2]
    · have hind1 : ∀ l : Link4 (2 * L) (2 * T),
          (∑ r ∈ A, if r.1.1 = l then (1 : ℝ) else 0) ≤ 1 := fun l => by
        calc ∑ r ∈ A, (if r.1.1 = l then (1 : ℝ) else 0)
            ≤ ∑ r : BoxRemLink4 L T, if r.1.1 = l then (1 : ℝ) else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun r => by split_ifs <;> norm_num
          _ ≤ 1 := by
              by_cases hf : isForestLink4 l = true
              · have h0 : ∀ r : BoxRemLink4 L T, (if r.1.1 = l then (1 : ℝ) else 0) = 0 := fun r => by
                  have hne : r.1.1 ≠ l := fun h => r.1.2 (h ▸ hf)
                  simp [hne]
                simp [h0]
              · by_cases hd : isBoxDecLink4 l = true
                · have h0 : ∀ r : BoxRemLink4 L T, (if r.1.1 = l then (1 : ℝ) else 0) = 0 := fun r => by
                    have hne : r.1.1 ≠ l := fun h => r.2 (h ▸ hd)
                    simp [hne]
                  simp [h0]
                · let lR : BoxRemLink4 L T := ⟨⟨l, hf⟩, hd⟩
                  have heq : (∑ r : BoxRemLink4 L T, if r.1.1 = l then (1 : ℝ) else 0) =
                      ∑ r : BoxRemLink4 L T, if r = lR then (1 : ℝ) else 0 :=
                    Finset.sum_congr rfl fun r _ => by
                      by_cases h : r = lR
                      · subst h; simp [lR]
                      · have hne : r.1.1 ≠ l := fun he => h (Subtype.ext (Subtype.ext he))
                        simp [h, hne]
                  rw [heq]; simp
      dsimp only [v]
      simp only [Finset.sum_add_distrib]
      linarith [hind1 l1, hind1 l2, hind1 l3, hind1 l4, hind1 l5, hind1 l6]
    · intro uR uR' hagree
      have hl_eq : ∀ l ∈ L6, mergeBox4 (fun _ => 1) uR l = mergeBox4 (fun _ => 1) uR' l := fun l hl => by
        by_cases hf : isForestLink4 l = true
        · rw [mergeBox4_apply_forest _ _ hf, mergeBox4_apply_forest _ _ hf]
        · by_cases hd : isBoxDecLink4 l = true
          · rw [mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_dec _ _ ⟨⟨l, hf⟩, hd⟩]
          · rw [mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩, mergeBox4_apply_rem _ _ ⟨⟨l, hf⟩, hd⟩]
            exact hagree ⟨⟨l, hf⟩, hd⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      unfold rectLoop4 fwdStaple4 bwdStaple4
      rw [hl_eq l1 (by simp [L6]), hl_eq l2 (by simp [L6]), hl_eq l3 (by simp [L6]),
        hl_eq l4 (by simp [L6]), hl_eq l5 (by simp [L6]), hl_eq l6 (by simp [L6])]
    · intro r hr
      have hmem : r.1.1 ∈ L6 := (Finset.mem_filter.mp hr).2
      have hμ_lt : boxCoord4 x μ + 1 < boxDim4 (2 * L) (2 * T) μ := by
        unfold isOpenLink4 at he_o; exact decide_eq_true_eq.mp he_o
      simp only [L6, l1, l2, l3, l4, l5, l6, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h
      · have hr1 : r.1.1.1 = x := by rw [h]
        rw [hr1, boxSiteDist4_self]; omega
      · rw [show r.1.1.1 = stepSite4 x ν from congrArg Prod.fst h, boxSiteDist4_comm]
        exact (boxSiteDist4_stepSite4_of_open x ν hfwd_o).trans (by omega)
      · rw [show r.1.1.1 = stepSite4 x μ from congrArg Prod.fst h, boxSiteDist4_comm]
        exact (boxSiteDist4_stepSite4_of_open x μ hμ_lt).trans (by omega)
      · rw [show r.1.1.1 = backSite4 x ν from congrArg Prod.fst h, boxSiteDist4_comm]
        exact (boxSiteDist4_backSite4_of_open x ν hbwd_o).trans (by omega)
      · rw [show r.1.1.1 = backSite4 x ν from congrArg Prod.fst h, boxSiteDist4_comm]
        exact (boxSiteDist4_backSite4_of_open x ν hbwd_o).trans (by omega)
      · rw [show r.1.1.1 = stepSite4 (backSite4 x ν) μ from congrArg Prod.fst h, boxSiteDist4_comm]
        exact (boxSiteDist4_diag_of_open x hν.symm hμ_lt hbwd_o).trans (by omega)
  obtain ⟨A₁, hA₁, v₁, hF_eq, hF_lip, hv₁_supp, hv₁_sum, _, hA₁_rad⟩ :=
    hloop_data e₁ ν₁ hν₁ he₁_open hν₁_fwd hν₁_bwd
  obtain ⟨A₂, hA₂, _, hG_eq, _, _, _, hG_dep, hA₂_rad⟩ :=
    hloop_data e₂ ν₂ hν₂ he₂_open hν₂_fwd hν₂_bwd
  have hFR_cont : Continuous (fun uR : BoxRemLink4 L T → SU2 =>
      rectLoop4 (mergeBox4 (fun _ => 1) uR) e₁.1.1.1 e₁.1.1.2 ν₁) :=
    (continuous_rectLoop4 e₁.1.1.1 e₁.1.1.2 ν₁).comp
      (continuous_mergeBox4.comp ((continuous_const (y := fun _ : BoxDecLink4 L T => (1 : SU2))).prodMk continuous_id))
  have hGR_cont : Continuous (fun uR : BoxRemLink4 L T → SU2 =>
      rectLoop4 (mergeBox4 (fun _ => 1) uR) e₂.1.1.1 e₂.1.1.2 ν₂) :=
    (continuous_rectLoop4 e₂.1.1.1 e₂.1.1.2 ν₂).comp
      (continuous_mergeBox4.comp ((continuous_const (y := fun _ : BoxDecLink4 L T => (1 : SU2))).prodMk continuous_id))
  have hoscG : ∀ uR uR' : BoxRemLink4 L T → SU2,
      |rectLoop4 (mergeBox4 (fun _ => 1) uR) e₂.1.1.1 e₂.1.1.2 ν₂ -
       rectLoop4 (mergeBox4 (fun _ => 1) uR') e₂.1.1.1 e₂.1.1.2 ν₂| ≤ 2 := fun uR uR' => by
    have hbd : ∀ a : SU2, |SU2.normTrace a| ≤ 1 := fun a => by
      unfold SU2.normTrace; rw [abs_le]
      have hsq : (a.1 0) ^ 2 ≤ 1 := by
        have h1 := qnormSq_su2 a; unfold qnormSq qdot at h1
        nlinarith [sq_nonneg (a.1 1), sq_nonneg (a.1 2), sq_nonneg (a.1 3)]
      constructor <;> nlinarith
    have h1 := hbd (fwdStaple4 (mergeBox4 (fun _ => 1) uR) e₂.1.1.1 e₂.1.1.2 ν₂ *
      (bwdStaple4 (mergeBox4 (fun _ => 1) uR) e₂.1.1.1 e₂.1.1.2 ν₂)⁻¹)
    have h2 := hbd (fwdStaple4 (mergeBox4 (fun _ => 1) uR') e₂.1.1.1 e₂.1.1.2 ν₂ *
      (bwdStaple4 (mergeBox4 (fun _ => 1) uR') e₂.1.1.1 e₂.1.1.2 ν₂)⁻¹)
    unfold rectLoop4
    exact (abs_sub _ _).trans (by linarith)
  have hdec := openBox4_double_perfect_strong_coupling_decay L T hL hT hβ_pos hβ_le
    A₁ A₂ hA₁ hA₂
    (continuous_rectLoop4 e₁.1.1.1 e₁.1.1.2 ν₁)
    (continuous_rectLoop4 e₂.1.1.1 e₂.1.1.2 ν₂)
    (fun g U => rectLoop4_gaugeTransform4 g U e₁.1.1.1 e₁.1.1.2 ν₁)
    (fun g U => rectLoop4_gaugeTransform4 g U e₂.1.1.1 e₂.1.1.2 ν₂)
    hF_eq hG_eq hFR_cont hF_lip hv₁_supp hGR_cont hG_dep hoscG
  have hdist : boxSiteDist4 e₁.1.1.1 e₂.1.1.1 ≤ boxLinkFinsetDist4 A₁ A₂ hA₁ hA₂ + 4 := by
    obtain ⟨b, hb, hdb⟩ := Finset.exists_mem_eq_inf' hA₂ (fun b => boxLinkSetDist4 A₁ hA₁ b)
    obtain ⟨a, ha, hda⟩ := Finset.exists_mem_eq_inf' hA₁ (fun a => boxSiteDist4 a.1.1.1 b.1.1.1)
    have heq : boxLinkFinsetDist4 A₁ A₂ hA₁ hA₂ = boxSiteDist4 a.1.1.1 b.1.1.1 := by
      unfold boxLinkFinsetDist4; rw [hdb]; unfold boxLinkSetDist4; rw [hda]
    rw [heq]
    have h1 := boxSiteDist4_triangle e₁.1.1.1 a.1.1.1 e₂.1.1.1
    have h2 := boxSiteDist4_triangle a.1.1.1 b.1.1.1 e₂.1.1.1
    have hr1 : boxSiteDist4 e₁.1.1.1 a.1.1.1 ≤ 2 := by rw [boxSiteDist4_comm]; exact hA₁_rad a ha
    have hr2 : boxSiteDist4 b.1.1.1 e₂.1.1.1 ≤ 2 := hA₂_rad b hb
    omega
  have hα_pos : 0 < alphaDouble4D β := by unfold alphaDouble4D; positivity
  have hα_lt : alphaDouble4D β < 1 := alphaDouble4D_lt_one_of_le_nine_div_25 hβ_pos hβ_le
  have hlam : 0 < (-Real.log (alphaDouble4D β)) / 2 := by
    have := neg_pos.mpr (Real.log_neg hα_pos hα_lt); linarith
  calc |openBoxCov4 (2 * L) (2 * T) β
          (fun U => rectLoop4 U e₁.1.1.1 e₁.1.1.2 ν₁)
          (fun U => rectLoop4 U e₂.1.1.1 e₂.1.1.2 ν₂)|
      ≤ 2 * (∑ r ∈ A₁, v₁ r) * 2 *
          Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A₁ A₂ hA₁ hA₂ : ℝ)) := hdec
    _ ≤ 24 * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * ((boxSiteDist4 e₁.1.1.1 e₂.1.1.1 : ℝ) - 4)) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
        have hdR : (boxSiteDist4 e₁.1.1.1 e₂.1.1.1 : ℝ) - 4 ≤ (boxLinkFinsetDist4 A₁ A₂ hA₁ hA₂ : ℝ) := by
          have : (boxSiteDist4 e₁.1.1.1 e₂.1.1.1 : ℝ) ≤ (boxLinkFinsetDist4 A₁ A₂ hA₁ hA₂ : ℝ) + 4 := by
            exact_mod_cast hdist
          linarith
        nlinarith

end DoublePerfectOpenBox4D

end YMMassGap.QuantumRigidity.DoublePerfect4DDecimationPush
