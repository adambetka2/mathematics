module

public import ym_mass_gap.quantum_rigidity.wasserstein_su2_bessel_push
public import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification

/-!
# vMF Convolution Mollification & Unconditional Literal 4D `SU(2)` Barta–Darboux
# Strong-Coupling Decay and Polyakov Confinement (`0 < β < √3 / 9 ≈ 0.19245`, `13.86× 1/72`)

Removes the `C¹` hypothesis from Module 34's all-`r` Barta–Darboux `S³` Poincaré inequality
(`λ₁(μ_V) ≥ 3`) and Chordal `W₁` contraction (`1 / (2 √3)`) via exact **von Mises–Fisher (vMF)
convolution mollification** on `SU(2) ≅ S³ ⊂ ℝ⁴`:
```
  F_κ(x) := (∫_{SU(2)} f(w) exp(κ ⟨x, w⟩) dw) / (∫_{SU(2)} exp(κ ⟨x, w⟩) dw)   (x ∈ ℝ⁴, κ > 0).
```
For EVERY chordal 1-Lipschitz `f : SU2 → ℝ` (no smoothness assumed!):
1. `F_κ : (Fin 4 → ℝ) → ℝ` is globally `C¹` with continuous Fréchet derivative on all of `ℝ⁴`;
2. By left-invariance of `su2Haar` and right-invariance of `su2ChordDist`, `F_κ` is **EXACTLY
   chordal 1-Lipschitz** on `SU(2)` with constant `1` (zero loss!);
3. By Module 33's asymptotic Riccati lower bound `1 - 3 / (2 κ) ≤ su2Mean κ`, `F_κ → f`
   **uniformly** on `SU(2)` at explicit rate `|F_κ(u) - f(u)| ≤ √(3 / κ) → 0` as `κ → ∞`!

Passing `κ → ∞` lifts Module 34's sharp `1 / (2 √3)` contraction unconditionally onto the
**literal 4D `SU(2)` Wilson torus `Config4 L T`**:
- `su2_vmf_poincare_three_all_lip`: `su2Var V f ≤ 1 / 3` for ALL `V : Fin 4 → ℝ` and ALL
  chordal 1-Lipschitz `f : SU2 → ℝ`;
- `su2_boltzmann_chordal_lipschitz_all_lip`: `|su2Expect V' f - su2Expect V f| ≤ (1 / (2 √3)) ‖V' - V‖`
  for ALL `V, V' : Fin 4 → ℝ` and ALL chordal 1-Lipschitz `f : SU2 → ℝ`;
- `wilson4D_barta_darboux_strong_coupling_decay`: unconditional exponential clustering of
  `wilsonCov4 L T β F G` on `Config4 L T` for ALL `L, T ≥ 2` and ALL **`0 < β < √3 / 9 ≈ 0.19245`**
  (**`13.86×` wider** than `wilson4_d.lean`'s `1 / 72` and **`1.5×` wider** than Module 33's `2 / (9 √3)`!);
- `wilson4D_polyakov_confinement_barta_darboux`: unconditional 4D `SU(2)` Polyakov-loop
  exponential confinement for ALL `L, T ≥ 2` and ALL **`0 < β < √3 / 9 ≈ 0.19245`**!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace YMMassGap.QuantumRigidity.Literal4DBartaDarbouxPush

open Real Filter Topology Metric MeasureTheory Set BigOperators
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush

/-! ## Part 1: Exact `SU(2)` vMF Convolution Mollification & Removal of `C¹` Assumption -/

section VMFMollification

private lemma su2ChordDist_eq_w (p q : SU2) :
    Concrete4DWeakLattice.su2ChordDist p q = WassersteinSU2BesselPush.su2ChordDist p q := rfl

private lemma su2Z_pos_lit (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ≤ Real.exp (qdot u.1 V) := fun u => by
    apply Real.exp_monotone
    have hsq : qdot u.1 V ^ 2 ≤ qnormSq V := by simpa [qnormSq_su2] using qdot_sq_le u.1 V
    have habs : |qdot u.1 V| ≤ Real.sqrt (qnormSq V) :=
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr (by rwa [sq_abs])
    exact neg_le_of_abs_le habs
  have hle := integral_mono (integrable_const (μ := su2Haar) _)
    ((continuous_qdot_su2 V).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Elementary quadratic remainder bound `|exp t - 1 - t| ≤ exp R * t²` for all `|t| ≤ R` (`R ≥ 0`). -/
private lemma abs_exp_sub_one_sub_le {R t : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) :
    |Real.exp t - 1 - t| ≤ Real.exp R * t ^ 2 := by
  have ht_lo : -R ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ R := (abs_le.mp ht).2
  have hlow : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
  rw [abs_of_nonneg hlow]
  let g : ℝ → ℝ := fun s => Real.exp R * s ^ 2 - (Real.exp s - 1 - s)
  have hdg : ∀ s : ℝ, HasDerivAt g (2 * Real.exp R * s - (Real.exp s - 1)) s := fun s => by
    have h1 := (hasDerivAt_pow 2 s).const_mul (Real.exp R)
    have h2 := ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
    convert h1.sub h2 using 1
    · funext y; dsimp only [g]; simp only [Pi.sub_apply, id_eq]
    · simp; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hnonneg : 0 ≤ g t := by
    by_cases hts : 0 ≤ t
    · have hmono : MonotoneOn g (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s _ => (hdg s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hdg s).deriv]
        have hsR : s ≤ R := hs.2.le.trans ht_hi
        have hstep : Real.exp s - 1 ≤ Real.exp R * s := by
          have hd_f : ∀ x : ℝ, HasDerivAt (fun y => Real.exp R * y - (Real.exp y - 1))
              (Real.exp R - Real.exp x) x := fun x => by
            have ha := (hasDerivAt_id x).const_mul (Real.exp R)
            have hb := (Real.hasDerivAt_exp x).sub_const 1
            convert ha.sub hb using 1
            · funext y; simp only [Pi.sub_apply, id_eq]
            · ring
          have hm : MonotoneOn (fun x => Real.exp R * x - (Real.exp x - 1)) (Icc 0 s) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
              (fun x _ => (hd_f x).continuousAt.continuousWithinAt)
              (fun x _ => (hd_f x).differentiableAt.differentiableWithinAt) fun x hx => ?_
            rw [interior_Icc] at hx
            rw [(hd_f x).deriv]
            linarith [Real.exp_le_exp.mpr (hx.2.le.trans hsR)]
          have h0 := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
          simp only [mul_zero, Real.exp_zero, sub_self] at h0; linarith
        nlinarith [Real.exp_pos R, hs.1]
      have := hmono ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
      linarith
    · push Not at hts
      have hanti : AntitoneOn g (Icc t 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun s _ => (hdg s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hdg s).deriv]
        have hexp_ge : 1 ≤ Real.exp R := Real.one_le_exp hR
        have h1 : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
        nlinarith [hs.2]
      have := hanti ⟨le_rfl, hts.le⟩ ⟨hts.le, le_rfl⟩ hts.le
      linarith
  dsimp only [g] at hnonneg; linarith

/-- Continuity of any chordal 1-Lipschitz function on `SU(2)`. -/
private lemma continuous_of_chordal_lip1 {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ Concrete4DWeakLattice.su2ChordDist u v) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / 2, by positivity, fun v hv => ?_⟩
  have hnorm : ∀ k : Fin 4, |v.1 k - u.1 k| ≤ dist v u := fun k => by
    have hk : ‖v.1 k - u.1 k‖ ≤ ‖v.1 - u.1‖ := norm_le_pi_norm (v.1 - u.1) k
    simpa [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using hk
  have hq : qnormSq (v.1 - u.1) ≤ 4 * dist v u ^ 2 := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]
    have h0 := hnorm 0; have h1 := hnorm 1; have h2 := hnorm 2; have h3 := hnorm 3
    have hs : ∀ a b : ℝ, |a| ≤ b → a * a ≤ b ^ 2 := fun a b hab => by
      have : a ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg a)]; exact hab.trans (le_abs_self b))
      nlinarith
    linarith [hs _ _ h0, hs _ _ h1, hs _ _ h2, hs _ _ h3]
  have hd : Concrete4DWeakLattice.su2ChordDist v u ≤ 2 * dist v u := by
    unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity [dist_nonneg (x := v) (y := u)], ?_⟩
    nlinarith [hq]
  have hfu : dist (f v) (f u) = |f v - f u| := Real.dist_eq (f v) (f u)
  rw [hfu]
  calc |f v - f u| ≤ Concrete4DWeakLattice.su2ChordDist v u := hlip v u
    _ ≤ 2 * dist v u := hd
    _ < ε := by linarith

/-- Elementary bound `|qdot h w.1| ≤ 2 * ‖h‖` for `h : Fin 4 → ℝ` and `w : SU2`. -/
private lemma abs_qdot_le_two_norm (h : Fin 4 → ℝ) (w : SU2) :
    |qdot h w.1| ≤ 2 * ‖h‖ := by
  have hcs := qdot_sq_le h w.1
  rw [qnormSq_su2, mul_one] at hcs
  have hqn : qnormSq h ≤ 4 * ‖h‖ ^ 2 := by
    unfold qnormSq qdot
    have hk : ∀ k : Fin 4, h k * h k ≤ ‖h‖ ^ 2 := fun k => by
      have h1 : |h k| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h k
      have h2 : h k ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact h1)
      nlinarith
    linarith [hk 0, hk 1, hk 2, hk 3]
  have hsq : qdot h w.1 ^ 2 ≤ (2 * ‖h‖) ^ 2 := by nlinarith
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (qdot h w.1), norm_nonneg h]

/-- Global `C¹` Fréchet differentiability and continuous derivative of the vMF Laplace transform
`G(x) = ∫ w : SU2, φ w * exp (κ * qdot x w.1) ∂su2Haar` on `Fin 4 → ℝ`. -/
private lemma vmf_laplace_hasFDerivAt_and_cont (κ : ℝ) (hκ : 0 < κ) {φ : SU2 → ℝ} (hφ : Continuous φ) :
    let G : (Fin 4 → ℝ) → ℝ := fun x => ∫ w : SU2, φ w * Real.exp (κ * qdot x w.1) ∂su2Haar
    let DG : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ := fun x =>
      ∑ k : Fin 4,
        (∫ w : SU2, φ w * (κ * w.1 k) * Real.exp (κ * qdot x w.1) ∂su2Haar) •
          ContinuousLinearMap.proj (R := ℝ) k
    Continuous DG ∧ ∀ x : Fin 4 → ℝ, HasFDerivAt G (DG x) x := by
  intro G DG
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hMφ_nn : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 1 (mem_univ _))
  have hφ_abs : ∀ w : SU2, |φ w| ≤ Mφ := fun w => by simpa [Real.norm_eq_abs] using hMφ w (mem_univ _)
  have hDG_apply : ∀ (x h : Fin 4 → ℝ),
      DG x h = ∫ w : SU2, φ w * (κ * qdot h w.1) * Real.exp (κ * qdot x w.1) ∂su2Haar := by
    intro x h
    dsimp only [DG]
    simp
    have hpull : ∀ k : Fin 4,
        (∫ w : SU2, φ w * (κ * w.1 k) * Real.exp (κ * qdot x w.1) ∂su2Haar) * h k =
        ∫ w : SU2, (φ w * (κ * w.1 k) * Real.exp (κ * qdot x w.1)) * h k ∂su2Haar := fun k =>
      (integral_mul_const _ _).symm
    simp_rw [hpull]
    have hint_k : ∀ k : Fin 4, Integrable (fun w : SU2 =>
        (φ w * (κ * w.1 k) * Real.exp (κ * qdot x w.1)) * h k) su2Haar := fun k =>
      (((hφ.mul (continuous_const.mul (continuous_su2_coord k))).mul
        ((continuous_const.mul ((continuous_qdot_su2 x).congr fun w => qdot_comm w.1 x)).rexp)).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Fin.sum_univ_four]
    have hi01 : Integrable (fun w : SU2 =>
        φ w * (κ * w.1 0) * Real.exp (κ * qdot x w.1) * h 0 +
        φ w * (κ * w.1 1) * Real.exp (κ * qdot x w.1) * h 1) su2Haar := (hint_k 0).add (hint_k 1)
    have hi012 : Integrable (fun w : SU2 =>
        (φ w * (κ * w.1 0) * Real.exp (κ * qdot x w.1) * h 0 +
         φ w * (κ * w.1 1) * Real.exp (κ * qdot x w.1) * h 1) +
        φ w * (κ * w.1 2) * Real.exp (κ * qdot x w.1) * h 2) su2Haar := hi01.add (hint_k 2)
    rw [← integral_add (hint_k 0) (hint_k 1),
        ← integral_add hi01 (hint_k 2),
        ← integral_add hi012 (hint_k 3)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    unfold qdot; ring
  -- 1. Continuity of DG (each coordinate integral is locally uniformly bounded on ball x₀ 1!)
  have hDG_coord_cont : ∀ k : Fin 4, Continuous (fun x : Fin 4 → ℝ =>
      (∫ w : SU2, φ w * (κ * w.1 k) * Real.exp (κ * qdot x w.1) ∂su2Haar) •
        (ContinuousLinearMap.proj (R := ℝ) k : (Fin 4 → ℝ) →L[ℝ] ℝ)) := fun k => by
    have hscal : Continuous (fun x : Fin 4 → ℝ =>
        ∫ w : SU2, φ w * (κ * w.1 k) * Real.exp (κ * qdot x w.1) ∂su2Haar) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let R₀ : ℝ := 2 * κ * (‖x₀‖ + 1)
      let C₀ : ℝ := Mφ * κ * Real.exp R₀
      refine MeasureTheory.continuousAt_of_dominated (μ := su2Haar)
        (bound := fun _ => C₀) ?_ ?_ (integrable_const C₀) ?_
      · exact Eventually.of_forall fun x =>
          ((hφ.mul (continuous_const.mul (continuous_su2_coord k))).mul
            ((continuous_const.mul ((continuous_qdot_su2 x).congr fun w => qdot_comm w.1 x)).rexp)).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
        refine Eventually.of_forall fun w => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]
        have hwk : |w.1 k| ≤ 1 := by
          have hw := w.2
          have hsq : w.1 k ^ 2 ≤ 1 := by
            have hsum : (∑ i : Fin 4, w.1 i ^ 2) = 1 := by
              rw [Fin.sum_univ_four]; exact hw
            exact (Finset.single_le_sum (f := fun i : Fin 4 => w.1 i ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans hsum.le
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (w.1 k)]
        have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
          have hd : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have htri := norm_add_le (x - x₀) x₀
          simp only [sub_add_cancel] at htri; linarith
        have hqd : κ * qdot x w.1 ≤ R₀ := by
          have := abs_qdot_le_two_norm x w
          have h1 : qdot x w.1 ≤ 2 * ‖x‖ := (le_abs_self _).trans this
          dsimp only [R₀]; nlinarith
        calc |φ w| * (κ * |w.1 k|) * Real.exp (κ * qdot x w.1)
            ≤ Mφ * (κ * 1) * Real.exp R₀ :=
              mul_le_mul (mul_le_mul (hφ_abs w) (mul_le_mul_of_nonneg_left hwk hκ.le) (by positivity) hMφ_nn)
                (Real.exp_le_exp.mpr hqd) (Real.exp_pos _).le (by positivity)
          _ = C₀ := by dsimp only [C₀]; ring
      · exact Eventually.of_forall fun w => by
          have hqd_c : Continuous (fun x : Fin 4 → ℝ => qdot x w.1) := by
            unfold qdot
            exact ((((continuous_apply 0).mul continuous_const).add
              ((continuous_apply 1).mul continuous_const)).add
              ((continuous_apply 2).mul continuous_const)).add
              ((continuous_apply 3).mul continuous_const)
          exact (continuous_const.mul (continuous_const.mul hqd_c).rexp).continuousAt
    have hproj : Continuous (fun _ : Fin 4 → ℝ => (ContinuousLinearMap.proj (R := ℝ) k : (Fin 4 → ℝ) →L[ℝ] ℝ)) :=
      continuous_const
    exact hscal.smul hproj
  have hDG_cont : Continuous DG := by
    have heq : DG = fun x =>
        ((∫ w : SU2, φ w * (κ * w.1 0) * Real.exp (κ * qdot x w.1) ∂su2Haar) • ContinuousLinearMap.proj (R := ℝ) 0 +
         (∫ w : SU2, φ w * (κ * w.1 1) * Real.exp (κ * qdot x w.1) ∂su2Haar) • ContinuousLinearMap.proj (R := ℝ) 1) +
        ((∫ w : SU2, φ w * (κ * w.1 2) * Real.exp (κ * qdot x w.1) ∂su2Haar) • ContinuousLinearMap.proj (R := ℝ) 2 +
         (∫ w : SU2, φ w * (κ * w.1 3) * Real.exp (κ * qdot x w.1) ∂su2Haar) • ContinuousLinearMap.proj (R := ℝ) 3) := by
      funext x; dsimp only [DG]; rw [Fin.sum_univ_four]; abel
    rw [heq]
    exact ((hDG_coord_cont 0).add (hDG_coord_cont 1)).add ((hDG_coord_cont 2).add (hDG_coord_cont 3))
  -- 2. Exact Fréchet derivative at every x : Fin 4 → ℝ via `abs_exp_sub_one_sub_le`!
  have hG_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt G (DG x) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let Cx : ℝ := Mφ * Real.exp (2 * κ * ‖x‖) * Real.exp (2 * κ) * (4 * κ ^ 2)
    have hCx_nn : 0 ≤ Cx := by positivity
    let δ : ℝ := min 1 (c / (Cx + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hc (by linarith))
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) hδ_pos] with h hh
    have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hh_le1 : ‖h‖ ≤ 1 := (hh_lt.trans_le (min_le_left _ _)).le
    have hh_lec : ‖h‖ ≤ c / (Cx + 1) := (hh_lt.trans_le (min_le_right _ _)).le
    rw [hDG_apply x h]
    have hi1 : Integrable (fun w : SU2 => φ w * Real.exp (κ * qdot (x + h) w.1)) su2Haar :=
      (hφ.mul ((continuous_const.mul ((continuous_qdot_su2 (x + h)).congr fun w => qdot_comm w.1 (x + h))).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun w : SU2 => φ w * Real.exp (κ * qdot x w.1)) su2Haar :=
      (hφ.mul ((continuous_const.mul ((continuous_qdot_su2 x).congr fun w => qdot_comm w.1 x)).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun w : SU2 => φ w * (κ * qdot h w.1) * Real.exp (κ * qdot x w.1)) su2Haar :=
      ((hφ.mul (continuous_const.mul ((continuous_qdot_su2 h).congr fun w => qdot_comm w.1 h))).mul
        ((continuous_const.mul ((continuous_qdot_su2 x).congr fun w => qdot_comm w.1 x)).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi12 : Integrable (fun w : SU2 =>
        φ w * Real.exp (κ * qdot (x + h) w.1) - φ w * Real.exp (κ * qdot x w.1)) su2Haar := hi1.sub hi2
    have hcomb : G (x + h) - G x - (∫ w : SU2, φ w * (κ * qdot h w.1) * Real.exp (κ * qdot x w.1) ∂su2Haar) =
        ∫ w : SU2, φ w * Real.exp (κ * qdot x w.1) *
          (Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1) ∂su2Haar := by
      dsimp only [G]
      rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have hadd : κ * qdot (x + h) w.1 = κ * qdot x w.1 + κ * qdot h w.1 := by
        unfold qdot; simp only [Pi.add_apply]; ring
      dsimp only
      rw [hadd, Real.exp_add]; ring
    rw [hcomb, Real.norm_eq_abs]
    have hi_rem : Integrable (fun w : SU2 =>
        φ w * Real.exp (κ * qdot x w.1) * (Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1)) su2Haar := by
      have hpt : (fun w : SU2 => φ w * Real.exp (κ * qdot x w.1) * (Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1)) =
          fun w => (φ w * Real.exp (κ * qdot (x + h) w.1) - φ w * Real.exp (κ * qdot x w.1)) -
            φ w * (κ * qdot h w.1) * Real.exp (κ * qdot x w.1) := by
        funext w
        have hadd : κ * qdot (x + h) w.1 = κ * qdot x w.1 + κ * qdot h w.1 := by
          unfold qdot; simp only [Pi.add_apply]; ring
        rw [hadd, Real.exp_add]; ring
      rw [hpt]; exact (hi1.sub hi2).sub hi3
    have hpt_bd : ∀ w : SU2,
        |φ w * Real.exp (κ * qdot x w.1) * (Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1)| ≤
          Cx * ‖h‖ ^ 2 := fun w => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hqx : κ * qdot x w.1 ≤ 2 * κ * ‖x‖ := by
        have := (le_abs_self _).trans (abs_qdot_le_two_norm x w); nlinarith
      have hqh_abs : |κ * qdot h w.1| ≤ 2 * κ * ‖h‖ := by
        rw [abs_mul, abs_of_pos hκ]
        have := mul_le_mul_of_nonneg_left (abs_qdot_le_two_norm h w) hκ.le
        linarith
      have hqh_R : |κ * qdot h w.1| ≤ 2 * κ := by nlinarith [hqh_abs]
      have hrem := abs_exp_sub_one_sub_le (by positivity : 0 ≤ 2 * κ) hqh_R
      have hsq : (κ * qdot h w.1) ^ 2 ≤ 4 * κ ^ 2 * ‖h‖ ^ 2 := by
        have := sq_abs (κ * qdot h w.1)
        nlinarith [hqh_abs, abs_nonneg (κ * qdot h w.1), norm_nonneg h]
      calc |φ w| * Real.exp (κ * qdot x w.1) * |Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1|
          ≤ (Mφ * Real.exp (2 * κ * ‖x‖)) * (Real.exp (2 * κ) * (4 * κ ^ 2 * ‖h‖ ^ 2)) :=
            mul_le_mul (mul_le_mul (hφ_abs w) (Real.exp_le_exp.mpr hqx) (Real.exp_pos _).le hMφ_nn)
              (hrem.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)) (abs_nonneg _) (by positivity)
        _ = Cx * ‖h‖ ^ 2 := by dsimp only [Cx]; ring
    calc |∫ w : SU2, φ w * Real.exp (κ * qdot x w.1) *
            (Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1) ∂su2Haar|
        ≤ ∫ w : SU2, |φ w * Real.exp (κ * qdot x w.1) *
            (Real.exp (κ * qdot h w.1) - 1 - κ * qdot h w.1)| ∂su2Haar := abs_integral_le_integral_abs
      _ ≤ ∫ _w : SU2, Cx * ‖h‖ ^ 2 ∂su2Haar :=
            integral_mono hi_rem.abs (integrable_const _) hpt_bd
      _ = Cx * ‖h‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ (Cx + 1) * ‖h‖ * ‖h‖ := by nlinarith [sq_nonneg ‖h‖]
      _ ≤ c * ‖h‖ := by
            have h1 : (Cx + 1) * ‖h‖ ≤ c := (le_div_iff₀ (by linarith : (0 : ℝ) < Cx + 1)).mp hh_lec |> fun h' => by linarith
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  exact ⟨hDG_cont, hG_deriv⟩

/-- Exact vMF convolution mollifier `F_κ : (Fin 4 → ℝ) → ℝ` of `f : SU2 → ℝ` at concentration `κ > 0`. -/
def vmfMollify (κ : ℝ) (f : SU2 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (∫ w : SU2, f w * Real.exp (κ * qdot x w.1) ∂su2Haar) /
  (∫ w : SU2, Real.exp (κ * qdot x w.1) ∂su2Haar)

/-- Exact key properties of `vmfMollify κ f` for ANY chordal 1-Lipschitz `f : SU2 → ℝ` and `κ > 0`:
1. Globally `C¹` with continuous Fréchet derivative on `ℝ⁴`;
2. **Exact** chordal 1-Lipschitzness on `SU(2)` with constant `1`;
3. Explicit uniform convergence rate `|vmfMollify κ f u.1 - f u| ≤ √(3 / κ)` on all of `SU(2)`! -/
private lemma vmfMollify_properties {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ Concrete4DWeakLattice.su2ChordDist u v)
    {κ : ℝ} (hκ : 0 < κ) :
    (∃ DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ,
      Continuous DF ∧ ∀ x : Fin 4 → ℝ, HasFDerivAt (vmfMollify κ f) (DF x) x) ∧
    (∀ u v : SU2, |vmfMollify κ f u.1 - vmfMollify κ f v.1| ≤ WassersteinSU2BesselPush.su2ChordDist u v) ∧
    (∀ u : SU2, |vmfMollify κ f u.1 - f u| ≤ Real.sqrt (3 / κ)) := by
  have hf_cont : Continuous f := continuous_of_chordal_lip1 hlip
  -- 1. Global C¹ differentiability via `vmf_laplace_hasFDerivAt_and_cont`
  let N : (Fin 4 → ℝ) → ℝ := fun x => ∫ w : SU2, f w * Real.exp (κ * qdot x w.1) ∂su2Haar
  let D : (Fin 4 → ℝ) → ℝ := fun x => ∫ w : SU2, (1 : ℝ) * Real.exp (κ * qdot x w.1) ∂su2Haar
  obtain ⟨hDN_c, hN_d⟩ := vmf_laplace_hasFDerivAt_and_cont κ hκ hf_cont
  obtain ⟨hDD_c, hD_d⟩ := vmf_laplace_hasFDerivAt_and_cont κ hκ (continuous_const : Continuous (fun _ : SU2 => (1 : ℝ)))
  have hD_eq : ∀ x : Fin 4 → ℝ, D x = su2Z (fun k => κ * x k) := fun x => by
    dsimp only [D]; unfold su2Z
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only; rw [one_mul]; congr 1; unfold qdot; ring
  have hD_pos : ∀ x : Fin 4 → ℝ, 0 < D x := fun x => by rw [hD_eq x]; exact su2Z_pos_lit _
  have hN_cont : Continuous N := continuous_iff_continuousAt.mpr fun x => (hN_d x).continuousAt
  have hD_cont : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD_d x).continuousAt
  have hF_eq : vmfMollify κ f = fun x => N x / D x := by
    funext x; unfold vmfMollify; dsimp only [N, D]; simp only [one_mul]
  let DN : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ := fun x =>
    ∑ k : Fin 4, (∫ w : SU2, f w * (κ * w.1 k) * Real.exp (κ * qdot x w.1) ∂su2Haar) •
      ContinuousLinearMap.proj (R := ℝ) k
  let DD : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ := fun x =>
    ∑ k : Fin 4, (∫ w : SU2, (1 : ℝ) * (κ * w.1 k) * Real.exp (κ * qdot x w.1) ∂su2Haar) •
      ContinuousLinearMap.proj (R := ℝ) k
  let DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ := fun x =>
    ((D x) ^ 2)⁻¹ • (D x • DN x - N x • DD x)
  have hDF_c : Continuous DF :=
    ((hD_cont.pow 2).inv₀ fun x => pow_ne_zero 2 (hD_pos x).ne').smul
      ((hD_cont.smul hDN_c).sub (hN_cont.smul hDD_c))
  have hF_d : ∀ x : Fin 4 → ℝ, HasFDerivAt (vmfMollify κ f) (DF x) x := fun x => by
    have hmul_eq : vmfMollify κ f = fun y => N y * (D y)⁻¹ := by
      funext y; rw [hF_eq]; exact div_eq_mul_inv (N y) (D y)
    rw [hmul_eq]
    have hinv_d : HasFDerivAt (fun y => (D y)⁻¹) ((-(D x ^ 2)⁻¹) • DD x) x := by
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(D x ^ 2)⁻¹) (D x) := hasDerivAt_inv (hD_pos x).ne'
      have hc := h1.comp_hasFDerivAt x (hD_d x)
      convert hc using 1
      ext v; simp
    have hmul := (hN_d x).mul hinv_d
    convert hmul using 1
    ext v
    dsimp only [DF]
    change (D x ^ 2)⁻¹ * (D x * DN x v - N x * DD x v) = N x * (-(D x ^ 2)⁻¹ * DD x v) + (D x)⁻¹ * DN x v
    field_simp [(hD_pos x).ne']; ring
  -- Left-Haar shift on SU(2): vmfMollify κ f u.1 = su2Expect (κ e0) (fun h => f (u * h))!
  let Vκ : Fin 4 → ℝ := fun k => κ * e0Vec k
  have hZκ_pos : 0 < su2Z Vκ := su2Z_pos_lit Vκ
  have hqdot_shift : ∀ (u h : SU2), κ * qdot u.1 (u * h).1 = qdot h.1 Vκ := fun u h => by
    have h1 : qdot u.1 (u * h).1 = h.1 0 := by
      rw [qdot_su2_eq_normTrace_mul_inv]
      have heq : u * (u * h)⁻¹ = u * h⁻¹ * u⁻¹ := by group
      rw [heq]
      have hconj : ∀ a b : SU2, (a * b * a⁻¹).1 0 = b.1 0 := fun a b => by
        have hc : (a * b * a⁻¹).1 0 = (a⁻¹ * (a * b)).1 0 := by
          change SU2.qmul (a * b).1 a⁻¹.1 0 = SU2.qmul a⁻¹.1 (a * b).1 0; simp [SU2.qmul]; ring
        rw [hc, ← mul_assoc, inv_mul_cancel, one_mul]
      change (u * h⁻¹ * u⁻¹).1 0 = h.1 0
      rw [hconj u h⁻¹]
      change SU2.qconj h.1 0 = h.1 0; simp [SU2.qconj]
    have h2 : qdot h.1 Vκ = κ * h.1 0 := by unfold qdot Vκ e0Vec; simp; ring
    rw [h1, h2]
  have hF_expect : ∀ u : SU2, vmfMollify κ f u.1 = su2Expect Vκ (fun h => f (u * h)) := fun u => by
    unfold vmfMollify su2Expect su2Z
    have hnum : ∫ w : SU2, f w * Real.exp (κ * qdot u.1 w.1) ∂su2Haar =
        ∫ h : SU2, f (u * h) * Real.exp (qdot h.1 Vκ) ∂su2Haar := by
      rw [← integral_su2Haar_mul_left u (fun w => f w * Real.exp (κ * qdot u.1 w.1))]
      refine integral_congr_ae (Eventually.of_forall fun h => by dsimp only; rw [hqdot_shift u h])
    have hden : ∫ w : SU2, Real.exp (κ * qdot u.1 w.1) ∂su2Haar =
        ∫ h : SU2, Real.exp (qdot h.1 Vκ) ∂su2Haar := by
      rw [← integral_su2Haar_mul_left u (fun w => Real.exp (κ * qdot u.1 w.1))]
      refine integral_congr_ae (Eventually.of_forall fun h => by dsimp only; rw [hqdot_shift u h])
    rw [hnum, hden]
  -- 2. Exact chordal 1-Lipschitzness on SU(2)
  have hF_lip : ∀ u v : SU2, |vmfMollify κ f u.1 - vmfMollify κ f v.1| ≤
      WassersteinSU2BesselPush.su2ChordDist u v := by
    intro u v
    rw [hF_expect u, hF_expect v]
    unfold su2Expect
    rw [← sub_div, abs_div, abs_of_pos hZκ_pos, div_le_iff₀ hZκ_pos]
    have hi_u : Integrable (fun h : SU2 => f (u * h) * Real.exp (qdot h.1 Vκ)) su2Haar :=
      ((hf_cont.comp (continuous_const.mul continuous_id)).mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_v : Integrable (fun h : SU2 => f (v * h) * Real.exp (qdot h.1 Vκ)) su2Haar :=
      ((hf_cont.comp (continuous_const.mul continuous_id)).mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi_u hi_v]
    have hsub : (fun h : SU2 => f (u * h) * Real.exp (qdot h.1 Vκ) - f (v * h) * Real.exp (qdot h.1 Vκ)) =
        fun h => (f (u * h) - f (v * h)) * Real.exp (qdot h.1 Vκ) := by funext h; ring
    rw [hsub]
    have hi_sub : Integrable (fun h : SU2 => (f (u * h) - f (v * h)) * Real.exp (qdot h.1 Vκ)) su2Haar := by
      rw [← hsub]; exact hi_u.sub hi_v
    have hi_c : Integrable (fun h : SU2 => WassersteinSU2BesselPush.su2ChordDist u v * Real.exp (qdot h.1 Vκ)) su2Haar :=
      (continuous_const.mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ h : SU2, (f (u * h) - f (v * h)) * Real.exp (qdot h.1 Vκ) ∂su2Haar|
        ≤ ∫ h : SU2, |(f (u * h) - f (v * h)) * Real.exp (qdot h.1 Vκ)| ∂su2Haar :=
          abs_integral_le_integral_abs
      _ ≤ ∫ h : SU2, WassersteinSU2BesselPush.su2ChordDist u v * Real.exp (qdot h.1 Vκ) ∂su2Haar :=
          integral_mono hi_sub.abs hi_c fun h => by
            dsimp only
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc |f (u * h) - f (v * h)|
                ≤ WassersteinSU2BesselPush.su2ChordDist (u * h) (v * h) := hlip (u * h) (v * h)
              _ = WassersteinSU2BesselPush.su2ChordDist u v := (su2_chordal_metric_biinvariant h u v).2.1
      _ = WassersteinSU2BesselPush.su2ChordDist u v * su2Z Vκ := by unfold su2Z; rw [integral_const_mul]
  -- 3. Uniform approximation |vmfMollify κ f u.1 - f u| ≤ √(3 / κ)!
  have hF_approx : ∀ u : SU2, |vmfMollify κ f u.1 - f u| ≤ Real.sqrt (3 / κ) := by
    intro u
    rw [hF_expect u]
    have hmean_d : |su2Expect Vκ (fun h => f (u * h)) - f u| ≤
        su2Expect Vκ (fun h => WassersteinSU2BesselPush.su2ChordDist h 1) := by
      have hf_const : f u = su2Expect Vκ (fun _ => f u) := by
        unfold su2Expect; rw [integral_const_mul]
        exact (mul_div_cancel_right₀ (f u) hZκ_pos.ne').symm
      conv_lhs => rw [hf_const]
      unfold su2Expect
      rw [← sub_div, abs_div, abs_of_pos hZκ_pos]
      refine div_le_div_of_nonneg_right ?_ hZκ_pos.le
      have hi1 : Integrable (fun h : SU2 => f (u * h) * Real.exp (qdot h.1 Vκ)) su2Haar :=
        ((hf_cont.comp (continuous_const.mul continuous_id)).mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun h : SU2 => f u * Real.exp (qdot h.1 Vκ)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hi1 hi2]
      have hsub : (fun h : SU2 => f (u * h) * Real.exp (qdot h.1 Vκ) - f u * Real.exp (qdot h.1 Vκ)) =
          fun h => (f (u * h) - f u) * Real.exp (qdot h.1 Vκ) := by funext h; ring
      rw [hsub]
      have hi_sub : Integrable (fun h : SU2 => (f (u * h) - f u) * Real.exp (qdot h.1 Vκ)) su2Haar := by
        rw [← hsub]; exact hi1.sub hi2
      have hch_cont : Continuous (fun h : SU2 => WassersteinSU2BesselPush.su2ChordDist h 1) := by
        have hsq_eq : ∀ h : SU2, WassersteinSU2BesselPush.su2ChordDist h 1 = Real.sqrt (2 * (1 - h.1 0)) := fun h => by
          unfold WassersteinSU2BesselPush.su2ChordDist qnormSq qdot
          congr 1
          have hh := h.2
          simp only [Pi.sub_apply]
          have h1 : ∀ k : Fin 4, (1 : SU2).1 k = SU2.qone k := fun _ => rfl
          simp only [h1, SU2.qone]
          nlinarith [hh]
        simp_rw [hsq_eq]
        exact (continuous_const.mul (continuous_const.sub (continuous_su2_coord 0))).sqrt
      have hi_ch : Integrable (fun h : SU2 => WassersteinSU2BesselPush.su2ChordDist h 1 * Real.exp (qdot h.1 Vκ)) su2Haar :=
        (hch_cont.mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ h : SU2, (f (u * h) - f u) * Real.exp (qdot h.1 Vκ) ∂su2Haar|
          ≤ ∫ h : SU2, |(f (u * h) - f u) * Real.exp (qdot h.1 Vκ)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ h : SU2, WassersteinSU2BesselPush.su2ChordDist h 1 * Real.exp (qdot h.1 Vκ) ∂su2Haar :=
            integral_mono hi_sub.abs hi_ch fun h => by
              dsimp only
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              calc |f (u * h) - f u| = |f (u * h) - f (u * 1)| := by rw [mul_one]
                _ ≤ WassersteinSU2BesselPush.su2ChordDist (u * h) (u * 1) := hlip (u * h) (u * 1)
                _ = WassersteinSU2BesselPush.su2ChordDist h 1 := (su2_chordal_metric_biinvariant u h 1).1
    -- Jensen / Cauchy–Schwarz: (E[d(h, 1)])² ≤ E[d(h, 1)²] = 2 * (1 - su2Mean κ) ≤ 3 / κ!
    let g : SU2 → ℝ := fun h => WassersteinSU2BesselPush.su2ChordDist h 1
    have hg_sq : ∀ h : SU2, g h ^ 2 = 2 * (1 - h.1 0) := fun h => by
      dsimp only [g]; unfold WassersteinSU2BesselPush.su2ChordDist
      rw [Real.sq_sqrt (qnormSq_nonneg _)]
      have hh := h.2
      unfold qnormSq qdot; simp only [Pi.sub_apply]
      have h10 : (1 : SU2).1 0 = 1 := rfl
      have h11 : (1 : SU2).1 1 = 0 := rfl
      have h12 : (1 : SU2).1 2 = 0 := rfl
      have h13 : (1 : SU2).1 3 = 0 := rfl
      rw [h10, h11, h12, h13]; nlinarith [hh]
    have hg_cont : Continuous g := by
      have hsq : g = fun h => Real.sqrt (2 * (1 - h.1 0)) := funext fun h => by
        have hnn : 0 ≤ g h := (su2_chordal_metric_biinvariant 1 h 1).2.2.2.2
        rw [← Real.sqrt_sq hnn, hg_sq h]
      rw [hsq]
      exact (continuous_const.mul (continuous_const.sub (continuous_su2_coord 0))).sqrt
    have hvar_nn : 0 ≤ su2Var Vκ g := by
      unfold su2Var su2Expect
      exact div_nonneg (integral_nonneg fun h => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZκ_pos.le
    have hvar_eq : su2Var Vκ g = su2Expect Vκ (fun h => g h ^ 2) - (su2Expect Vκ g) ^ 2 := by
      set mg := su2Expect Vκ g
      have hvar_def : su2Var Vκ g = (∫ h : SU2, (g h - mg) ^ 2 * Real.exp (qdot h.1 Vκ) ∂su2Haar) / su2Z Vκ := rfl
      have hexp : (fun h : SU2 => (g h - mg) ^ 2 * Real.exp (qdot h.1 Vκ)) =
          fun h => (g h ^ 2 * Real.exp (qdot h.1 Vκ) - (2 * mg) * (g h * Real.exp (qdot h.1 Vκ))) +
            mg ^ 2 * Real.exp (qdot h.1 Vκ) := by funext h; ring
      have hi1 : Integrable (fun h : SU2 => g h ^ 2 * Real.exp (qdot h.1 Vκ)) su2Haar :=
        ((hg_cont.pow 2).mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun h : SU2 => (2 * mg) * (g h * Real.exp (qdot h.1 Vκ))) su2Haar :=
        (continuous_const.mul (hg_cont.mul (continuous_qdot_su2 Vκ).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun h : SU2 => mg ^ 2 * Real.exp (qdot h.1 Vκ)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun h : SU2 =>
          g h ^ 2 * Real.exp (qdot h.1 Vκ) - (2 * mg) * (g h * Real.exp (qdot h.1 Vκ))) su2Haar :=
        hi1.sub hi2
      rw [hvar_def, hexp, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
      change ((∫ h : SU2, g h ^ 2 * Real.exp (qdot h.1 Vκ) ∂su2Haar) -
        2 * mg * (∫ h : SU2, g h * Real.exp (qdot h.1 Vκ) ∂su2Haar) + mg ^ 2 * su2Z Vκ) / su2Z Vκ =
        (∫ h : SU2, g h ^ 2 * Real.exp (qdot h.1 Vκ) ∂su2Haar) / su2Z Vκ - mg ^ 2
      have hmg : ∫ h : SU2, g h * Real.exp (qdot h.1 Vκ) ∂su2Haar = mg * su2Z Vκ :=
        (div_mul_cancel₀ _ hZκ_pos.ne').symm
      rw [hmg]; field_simp [hZκ_pos.ne']; ring
    have hEg2 : su2Expect Vκ (fun h => g h ^ 2) = 2 * (1 - su2Mean κ) := by
      simp_rw [hg_sq]
      unfold su2Mean su2Expect
      have hsplit : (fun h : SU2 => 2 * (1 - h.1 0) * Real.exp (qdot h.1 Vκ)) =
          fun h => 2 * Real.exp (qdot h.1 Vκ) - 2 * (h.1 0 * Real.exp (qdot h.1 Vκ)) := by funext h; ring
      have hi1 : Integrable (fun h : SU2 => 2 * Real.exp (qdot h.1 Vκ)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 Vκ).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun h : SU2 => 2 * (h.1 0 * Real.exp (qdot h.1 Vκ))) su2Haar :=
        (continuous_const.mul ((continuous_su2_coord 0).mul (continuous_qdot_su2 Vκ).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hsplit, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
      change (2 * su2Z Vκ - 2 * ∫ h : SU2, h.1 0 * Real.exp (qdot h.1 Vκ) ∂su2Haar) / su2Z Vκ =
        2 * (1 - (∫ h : SU2, h.1 0 * Real.exp (qdot h.1 Vκ) ∂su2Haar) / su2Z Vκ)
      field_simp [hZκ_pos.ne']
    have hricc := su2Mean_ge_asymptotic_lower hκ
    have hEg_sq : (su2Expect Vκ g) ^ 2 ≤ 3 / κ := by
      have h1 : (su2Expect Vκ g) ^ 2 ≤ 2 * (1 - su2Mean κ) := by linarith
      have h2 : 2 * (1 - su2Mean κ) ≤ 3 / κ := by
        have h3 : 2 * (3 / (2 * κ)) = 3 / κ := by field_simp [hκ.ne']
        linarith
      exact h1.trans h2
    have hEg_le : su2Expect Vκ g ≤ Real.sqrt (3 / κ) :=
      (Real.le_sqrt (div_nonneg (integral_nonneg fun h =>
        mul_nonneg ((su2_chordal_metric_biinvariant 1 h 1).2.2.2.2) (Real.exp_pos _).le) hZκ_pos.le)
        (by positivity)).mpr hEg_sq
    exact hmean_d.trans hEg_le
  exact ⟨⟨DF, hDF_c, hF_d⟩, hF_lip, hF_approx⟩

/-- **Theorem 1 (Unconditional All-`r` `SU(2)` vMF Poincaré Inequality for ALL Chordal 1-Lipschitz `f`)**:
Removes the `C¹` hypothesis from Module 34's `su2_vmf_poincare_three_on_su2`: for EVERY external
field `V : Fin 4 → ℝ` and EVERY chordal 1-Lipschitz function `f : SU2 → ℝ`,
```
  su2Var V f ≤ 1 / 3.
``` -/
theorem su2_vmf_poincare_three_all_lip (V : Fin 4 → ℝ) {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ Concrete4DWeakLattice.su2ChordDist u v) :
    su2Var V f ≤ 1 / 3 := by
  have hf_cont : Continuous f := continuous_of_chordal_lip1 hlip
  have hZpos : 0 < su2Z V := su2Z_pos_lit V
  -- Bound |su2Var V f - su2Var V (F_κ)| ≤ C * √(3 / κ) → 0 as κ → ∞!
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf 1 (mem_univ _))
  have hf_abs : ∀ u : SU2, |f u| ≤ Mf := fun u => by simpa [Real.norm_eq_abs] using hMf u (mem_univ _)
  by_contra hlt; push Not at hlt
  set ε : ℝ := su2Var V f - 1 / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  -- Choose κ > 0 large enough that δ = √(3/κ) satisfies 8 * (Mf + 1) * δ + 4 * δ² < ε and δ ≤ 1
  let K : ℝ := 8 * (Mf + 1) + 4
  have hK_pos : 0 < K := by positivity
  let κ : ℝ := 3 * (2 * K / ε) ^ 2 + 3
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨⟨DF, hDF_c, hF_d⟩, hF_lip, hF_approx⟩ := vmfMollify_properties hlip hκ_pos
  have hvarF : su2Var V (fun u => vmfMollify κ f u.1) ≤ 1 / 3 :=
    su2_vmf_poincare_three_on_su2 V hDF_c hF_d hF_lip
  set δ : ℝ := Real.sqrt (3 / κ)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_le1 : δ ≤ 1 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [one_pow, div_le_one hκ_pos]; dsimp only [κ]; nlinarith [sq_nonneg (2 * K / ε)]
  have hδ_lt : K * δ < ε := by
    have hsq : δ ^ 2 < (ε / (2 * K)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 3 / κ)]
      rw [div_lt_iff₀ hκ_pos]
      have h1 : 3 * (2 * K / ε) ^ 2 * (ε / (2 * K)) ^ 2 = 3 := by
        field_simp [hK_pos.ne', hε.ne']
      have h2 : 0 < 3 * (ε / (2 * K)) ^ 2 := by positivity
      dsimp only [κ]; linarith
    have hlt' : δ < ε / (2 * K) := by nlinarith [hδ_nn, div_pos hε (by positivity : (0 : ℝ) < 2 * K)]
    have : K * δ < ε / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hlt'; linarith
    linarith
  -- Compare su2Var V f and su2Var V F_κ:
  -- For any two functions with |f - g| ≤ δ and |f| ≤ Mf:
  -- |(f - Ef) - (g - Eg)| ≤ 2δ and |(f - Ef) + (g - Eg)| ≤ 4 Mf + 2δ ≤ 4(Mf + 1),
  -- so |(f - Ef)² - (g - Eg)²| ≤ 8 (Mf + 1) δ ≤ K δ!
  let g : SU2 → ℝ := fun u => vmfMollify κ f u.1
  have hg_cont : Continuous g := (continuous_iff_continuousAt.mpr fun x => (hF_d x).continuousAt).comp continuous_subtypeVal
  have hmean_diff : |su2Expect V f - su2Expect V g| ≤ δ := by
    unfold su2Expect
    rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    have hi1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 V)) su2Haar :=
      (hf_cont.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 V)) su2Haar :=
      (hg_cont.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    have hsub : (fun u : SU2 => f u * Real.exp (qdot u.1 V) - g u * Real.exp (qdot u.1 V)) =
        fun u => (f u - g u) * Real.exp (qdot u.1 V) := by funext u; ring
    rw [hsub]
    have hi_sub : Integrable (fun u : SU2 => (f u - g u) * Real.exp (qdot u.1 V)) su2Haar := by
      rw [← hsub]; exact hi1.sub hi2
    have hi_d : Integrable (fun u : SU2 => δ * Real.exp (qdot u.1 V)) su2Haar :=
      (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ u : SU2, (f u - g u) * Real.exp (qdot u.1 V) ∂su2Haar|
        ≤ ∫ u : SU2, |(f u - g u) * Real.exp (qdot u.1 V)| ∂su2Haar := abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, δ * Real.exp (qdot u.1 V) ∂su2Haar :=
          integral_mono hi_sub.abs hi_d fun u => by
            dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact hF_approx u) (Real.exp_pos _).le
      _ = δ * su2Z V := by unfold su2Z; rw [integral_const_mul]
  have hEf_abs : |su2Expect V f| ≤ Mf := by
    unfold su2Expect
    rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    have hi1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 V)) su2Haar :=
      (hf_cont.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_m : Integrable (fun u : SU2 => Mf * Real.exp (qdot u.1 V)) su2Haar :=
      (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ u : SU2, f u * Real.exp (qdot u.1 V) ∂su2Haar|
        ≤ ∫ u : SU2, |f u * Real.exp (qdot u.1 V)| ∂su2Haar := abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, Mf * Real.exp (qdot u.1 V) ∂su2Haar :=
          integral_mono hi1.abs hi_m fun u => by
            dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hf_abs u) (Real.exp_pos _).le
      _ = Mf * su2Z V := by unfold su2Z; rw [integral_const_mul]
  have hvar_diff : |su2Var V f - su2Var V g| ≤ K * δ := by
    have hvf : su2Var V f = (∫ u : SU2, (f u - su2Expect V f) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := rfl
    have hvg : su2Var V g = (∫ u : SU2, (g u - su2Expect V g) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := rfl
    rw [hvf, hvg, ← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    have hi1 : Integrable (fun u : SU2 => (f u - su2Expect V f) ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
      (((hf_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => (g u - su2Expect V g) ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
      (((hg_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    have hsub : (fun u : SU2 => (f u - su2Expect V f) ^ 2 * Real.exp (qdot u.1 V) -
          (g u - su2Expect V g) ^ 2 * Real.exp (qdot u.1 V)) =
        fun u => ((f u - su2Expect V f) ^ 2 - (g u - su2Expect V g) ^ 2) * Real.exp (qdot u.1 V) := by
      funext u; ring
    rw [hsub]
    have hi_sub : Integrable (fun u : SU2 =>
        ((f u - su2Expect V f) ^ 2 - (g u - su2Expect V g) ^ 2) * Real.exp (qdot u.1 V)) su2Haar := by
      rw [← hsub]; exact hi1.sub hi2
    have hi_k : Integrable (fun u : SU2 => (K * δ) * Real.exp (qdot u.1 V)) su2Haar :=
      (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ u : SU2, ((f u - su2Expect V f) ^ 2 - (g u - su2Expect V g) ^ 2) * Real.exp (qdot u.1 V) ∂su2Haar|
        ≤ ∫ u : SU2, |((f u - su2Expect V f) ^ 2 - (g u - su2Expect V g) ^ 2) * Real.exp (qdot u.1 V)| ∂su2Haar :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, (K * δ) * Real.exp (qdot u.1 V) ∂su2Haar :=
          integral_mono hi_sub.abs hi_k fun u => by
            dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hdiff : |(f u - su2Expect V f) - (g u - su2Expect V g)| ≤ 2 * δ := by
              have h1 : (f u - su2Expect V f) - (g u - su2Expect V g) = (f u - g u) - (su2Expect V f - su2Expect V g) := by ring
              rw [h1]
              calc |(f u - g u) - (su2Expect V f - su2Expect V g)|
                  ≤ |f u - g u| + |su2Expect V f - su2Expect V g| := abs_sub _ _
                _ ≤ δ + δ := add_le_add (by rw [abs_sub_comm]; exact hF_approx u) hmean_diff
                _ = 2 * δ := by ring
            have hsum : |(f u - su2Expect V f) + (g u - su2Expect V g)| ≤ 4 * (Mf + 1) + 2 * δ := by
              have h1 : (f u - su2Expect V f) + (g u - su2Expect V g) =
                  2 * (f u - su2Expect V f) - ((f u - su2Expect V f) - (g u - su2Expect V g)) := by ring
              rw [h1]
              have hfu_c : |f u - su2Expect V f| ≤ 2 * Mf :=
                (abs_sub _ _).trans (by linarith [hf_abs u, hEf_abs])
              calc |2 * (f u - su2Expect V f) - ((f u - su2Expect V f) - (g u - su2Expect V g))|
                  ≤ |2 * (f u - su2Expect V f)| + |(f u - su2Expect V f) - (g u - su2Expect V g)| := abs_sub _ _
                _ = 2 * |f u - su2Expect V f| + |(f u - su2Expect V f) - (g u - su2Expect V g)| := by
                    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ ≤ 4 * Mf + 2 * δ := by linarith
                _ ≤ 4 * (Mf + 1) + 2 * δ := by linarith
            have hfac : (f u - su2Expect V f) ^ 2 - (g u - su2Expect V g) ^ 2 =
                ((f u - su2Expect V f) - (g u - su2Expect V g)) *
                ((f u - su2Expect V f) + (g u - su2Expect V g)) := by ring
            rw [hfac, abs_mul]
            calc |(f u - su2Expect V f) - (g u - su2Expect V g)| *
                  |(f u - su2Expect V f) + (g u - su2Expect V g)|
                ≤ (2 * δ) * (4 * (Mf + 1) + 2 * δ) :=
                  mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
              _ ≤ K * δ := by dsimp only [K]; nlinarith [hδ_nn, hδ_le1]
      _ = (K * δ) * su2Z V := by unfold su2Z; rw [integral_const_mul]
  have hle : su2Var V f ≤ su2Var V g + K * δ := by linarith [(abs_le.mp hvar_diff).2]
  dsimp only [g, ε] at hle hδ_lt
  linarith

/-- **Theorem 2 (Unconditional Sharp `1 / (2 √3)` Chordal `W₁` Contraction for ALL Chordal 1-Lipschitz `f`)**:
Removes the `C¹` hypothesis from Module 34's `su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three`!
For EVERY `V, V' : Fin 4 → ℝ` and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`:
```
  |su2Expect V' f - su2Expect V f| ≤ (1 / (2 * √3)) * √(qnormSq (V' - V)).
``` -/
theorem su2_boltzmann_chordal_lipschitz_all_lip (V V' : Fin 4 → ℝ) {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ Concrete4DWeakLattice.su2ChordDist u v) :
    |su2Expect V' f - su2Expect V f| ≤
      (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) := by
  have hf_cont : Continuous f := continuous_of_chordal_lip1 hlip
  by_contra hlt; push Not at hlt
  set ε : ℝ := |su2Expect V' f - su2Expect V f| - (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V))
  have hε : 0 < ε := by linarith
  let κ : ℝ := 12 / (ε / 2) ^ 2 + 1
  have hκ : 0 < κ := by positivity
  obtain ⟨⟨DF, hDF_c, hF_d⟩, hF_lip, hF_approx⟩ := vmfMollify_properties hlip hκ
  let g : SU2 → ℝ := fun u => vmfMollify κ f u.1
  have hg_cont : Continuous g := (continuous_iff_continuousAt.mpr fun x => (hF_d x).continuousAt).comp continuous_subtypeVal
  have hg_bd : |su2Expect V' g - su2Expect V g| ≤
      (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) :=
    su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three V V' hDF_c hF_d hF_lip
  have hdiff_W : ∀ W : Fin 4 → ℝ, |su2Expect W f - su2Expect W g| ≤ Real.sqrt (3 / κ) := fun W => by
    have hZW := su2Z_pos_lit W
    unfold su2Expect
    rw [← sub_div, abs_div, abs_of_pos hZW, div_le_iff₀ hZW]
    have hi1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 W)) su2Haar :=
      (hf_cont.mul (continuous_qdot_su2 W).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 W)) su2Haar :=
      (hg_cont.mul (continuous_qdot_su2 W).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    have hsub : (fun u : SU2 => f u * Real.exp (qdot u.1 W) - g u * Real.exp (qdot u.1 W)) =
        fun u => (f u - g u) * Real.exp (qdot u.1 W) := by funext u; ring
    rw [hsub]
    have hi_sub : Integrable (fun u : SU2 => (f u - g u) * Real.exp (qdot u.1 W)) su2Haar := by
      rw [← hsub]; exact hi1.sub hi2
    have hi_d : Integrable (fun u : SU2 => Real.sqrt (3 / κ) * Real.exp (qdot u.1 W)) su2Haar :=
      (continuous_const.mul (continuous_qdot_su2 W).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ u : SU2, (f u - g u) * Real.exp (qdot u.1 W) ∂su2Haar|
        ≤ ∫ u : SU2, |(f u - g u) * Real.exp (qdot u.1 W)| ∂su2Haar := abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, Real.sqrt (3 / κ) * Real.exp (qdot u.1 W) ∂su2Haar :=
          integral_mono hi_sub.abs hi_d fun u => by
            dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact hF_approx u) (Real.exp_pos _).le
      _ = Real.sqrt (3 / κ) * su2Z W := by unfold su2Z; rw [integral_const_mul]
  have h2rt : 2 * Real.sqrt (3 / κ) < ε := by
    have hsq : (2 * Real.sqrt (3 / κ)) ^ 2 < ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 / κ)]
      have h1 : (2 : ℝ) ^ 2 * (3 / κ) = 12 / κ := by ring
      rw [h1, div_lt_iff₀ hκ]
      have h2 : 12 / (ε / 2) ^ 2 * ε ^ 2 = 48 := by field_simp [hε.ne']; ring
      dsimp only [κ]; nlinarith [sq_pos_of_pos hε]
    nlinarith [Real.sqrt_nonneg (3 / κ), hε]
  have htri : |su2Expect V' f - su2Expect V f| ≤
      |su2Expect V' f - su2Expect V' g| + |su2Expect V' g - su2Expect V g| + |su2Expect V g - su2Expect V f| := by
    have h1 := abs_add_le (su2Expect V' f - su2Expect V' g) (su2Expect V' g - su2Expect V g)
    have h2 := abs_add_le (su2Expect V' f - su2Expect V g) (su2Expect V g - su2Expect V f)
    have h1' : (su2Expect V' f - su2Expect V' g) + (su2Expect V' g - su2Expect V g) =
        su2Expect V' f - su2Expect V g := by ring
    have h2' : (su2Expect V' f - su2Expect V g) + (su2Expect V g - su2Expect V f) =
        su2Expect V' f - su2Expect V f := by ring
    rw [h1'] at h1; rw [h2'] at h2; linarith
  have hsym : |su2Expect V g - su2Expect V f| = |su2Expect V f - su2Expect V g| := abs_sub_comm _ _
  dsimp only [ε] at h2rt
  linarith [hdiff_W V', hdiff_W V, hg_bd]

end VMFMollification

/-! ## Part 2: Literal 4D `SU(2)` Barta–Darboux Strong-Coupling Decay & Polyakov Confinement (`0 < β < √3 / 9`) -/

section Literal4DBartaDarbouxDobrushin

/-- Exact Barta–Darboux chordal `W₁` 4D Dobrushin interaction matrix `((1 / (2 √3)) * β) * stapleMult4 e e'`,
with row sum `≤ (3 * √3) * β < 1` for ALL `0 < β < √3 / 9 ≈ 0.19245`! -/
def wilson4DBartaDarbouxMatrix {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (e e' : Link4 L T) : ℝ :=
  ((1 / (2 * Real.sqrt 3)) * β) * (stapleMult4 e e' : ℝ)

private lemma su2_boltzmann_barta_scaled (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ u w : SU2, |f u - f w| ≤ c * Concrete4DWeakLattice.su2ChordDist u w) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / (2 * Real.sqrt 3)) * c * Real.sqrt (qnormSq (V' - V)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ W : Fin 4 → ℝ, su2Expect W (fun _ => f 1) = f 1 := fun W => by
      unfold su2Expect; rw [integral_const_mul]
      exact mul_div_cancel_right₀ _ (su2Z_pos_lit W).ne'
    rw [hE V', hE V, sub_self, abs_zero, mul_zero, zero_mul]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : ∀ u w : SU2, |g u - g w| ≤ Concrete4DWeakLattice.su2ChordDist u w := fun u w => by
      dsimp only [g]
      rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := su2_boltzmann_chordal_lipschitz_all_lip V V' hg
    have hsc : ∀ W : Fin 4 → ℝ, su2Expect W f = c * su2Expect W g := fun W => by
      unfold su2Expect g
      have hpt : (fun u : SU2 => f u * Real.exp (qdot u.1 W)) =
          fun u => c * (f u / c * Real.exp (qdot u.1 W)) := by
        funext u; field_simp [hc_pos.ne']
      rw [hpt, integral_const_mul, mul_div_assoc]
    rw [hsc V', hsc V, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |su2Expect V' g - su2Expect V g|
        ≤ c * ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V))) :=
          mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = (1 / (2 * Real.sqrt 3)) * c * Real.sqrt (qnormSq (V' - V)) := by ring

private lemma isChordalLinkLip_singleLinkCond_barta {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L T → ℝ} (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (e : Link4 L T) :
    IsChordalLinkLip (singleLinkCond (wilsonAction4 β) e F)
      (dobrushinUpdate (wilson4DBartaDarbouxMatrix β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DBartaDarbouxMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (by positivity) (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ
      simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F U,
          singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F V]
      set VU : Fin 4 → ℝ := fun k => β * stapleSum4 U e k
      set VV : Fin 4 → ℝ := fun k => β * stapleSum4 V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hZpos : 0 < su2Z VU := su2Z_pos_lit VU
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
        unfold su2Expect
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_cont.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_cont.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hiU hiV]
        have hpt : (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) := by funext u; ring
        rw [hpt]
        have hi_sub : Integrable (fun u : SU2 => (fU u - fV u) * Real.exp (qdot u.1 VU)) su2Haar := by
          rw [← hpt]; exact hiU.sub hiV
        have hi_z : Integrable (fun u : SU2 =>
            (v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono hi_sub.abs hi_z fun u => by
                dsimp only
                rw [abs_mul, abs_of_pos (Real.exp_pos (qdot u.1 VU))]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hdiff_upd : ∀ x, x ≠ e' → Function.update U e u x = Function.update V e u x := fun x hx => by
                  by_cases hxe : x = e
                  · subst hxe; simp
                  · simp [Function.update, hxe, hUV x hx]
                have := hF_lip.2 (Function.update U e u) (Function.update V e u) e' hdiff_upd
                simpa [Function.update, he'] using this
          _ = v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e') * su2Z VU := by
              unfold su2Z; rw [integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * Concrete4DWeakLattice.su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V e u) (Function.update V e w) e fun x hx => by
          simp [Function.update, hx]
        simpa [Function.update] using this
      have hw1 := su2_boltzmann_barta_scaled VV VU (hF_lip.1 e) hfV_lip
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤
          β * (stapleMult4 e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
        have hsq : qnormSq (VU - VV) = β ^ 2 * qnormSq (stapleSum4 U e - stapleSum4 V e) := by
          unfold VU VV qnormSq qdot; simp only [Pi.sub_apply]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        have hst := ((stapleSum4_diff_norm_le hL hT e).2.2 e' he' U V hUV).1
        have hmul := mul_le_mul_of_nonneg_left hst hβ
        linarith
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilson4DBartaDarbouxMatrix β e e' * v e * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / (2 * Real.sqrt 3)) * v e * Real.sqrt (qnormSq (VU - VV)) := hw1
          _ ≤ (1 / (2 * Real.sqrt 3)) * v e * (β * (stapleMult4 e e' : ℝ) * Concrete4DWeakLattice.su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left hVdiff (mul_nonneg (by positivity) (hF_lip.1 e))
          _ = wilson4DBartaDarbouxMatrix β e e' * v e * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by
              unfold wilson4DBartaDarbouxMatrix; ring
      calc |su2Expect VU fU - su2Expect VV fV|
          = |(su2Expect VU fU - su2Expect VU fV) + (su2Expect VU fV - su2Expect VV fV)| := by ring_nf
        _ ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := abs_add_le _ _
        _ ≤ v e' * Concrete4DWeakLattice.su2ChordDist (U e') (V e') +
              wilson4DBartaDarbouxMatrix β e e' * v e * Concrete4DWeakLattice.su2ChordDist (U e') (V e') :=
            add_le_add hterm1 hterm2
        _ = (v e' + wilson4DBartaDarbouxMatrix β e e' * v e) * Concrete4DWeakLattice.su2ChordDist (U e') (V e') := by ring

private lemma continuous_singleLinkCond_lit {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) := by
    refine continuous_pi fun x => ?_
    by_cases hx : x = e
    · subst hx; simpa using continuous_snd
    · convert (continuous_apply x).comp continuous_fst using 1
      ext p; simp [Function.update, hx]
  have hS_upd : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) :=
    (hS.comp hupd).rexp
  have hF_upd : Continuous (fun p : (E → SU2) × SU2 =>
      F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    (hF.comp hupd).mul hS_upd
  have hnum_cont : Continuous (fun U : E → SU2 =>
      ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : (E → SU2) × SU2,
        ‖F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))‖ ≤ M := by
      obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_upd.norm.continuousOn
      exact ⟨_, fun p => hp0 (Set.mem_univ p)⟩
    exact continuous_of_dominated
      (fun U => (hF_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Filter.Eventually.of_forall fun u => hM (U, u))
      (integrable_const M)
      (Filter.Eventually.of_forall fun u => hF_upd.comp (continuous_id.prodMk continuous_const))
  have hden_cont : Continuous (singleLinkZ S e) := by
    unfold singleLinkZ
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : (E → SU2) × SU2,
        ‖Real.exp (S (Function.update p.1 e p.2))‖ ≤ M := by
      obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_upd.norm.continuousOn
      exact ⟨_, fun p => hp0 (Set.mem_univ p)⟩
    exact continuous_of_dominated
      (fun U => (hS_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Filter.Eventually.of_forall fun u => hM (U, u))
      (integrable_const M)
      (Filter.Eventually.of_forall fun u => hS_upd.comp (continuous_id.prodMk continuous_const))
  have hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  unfold singleLinkCond
  exact (hden_cont.inv₀ fun U => (singleLinkZ_pos hS.measurable hS_bd e U).ne').mul hnum_cont

private lemma isChordalLinkLip_abs_sub_le_two_sum {L T : ℕ} [NeZero L] [NeZero T]
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ} (hF : IsChordalLinkLip F v)
    (U V : Config4 L T) :
    |F U - F V| ≤ 2 * ∑ e : Link4 L T, v e := by
  have hle2 : ∀ p q : SU2, Concrete4DWeakLattice.su2ChordDist p q ≤ 2 := fun p q => by
    unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have hcs := qdot_sq_le p.1 q.1
    rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
    have hdot : -1 ≤ qdot p.1 q.1 := by nlinarith [sq_nonneg (qdot p.1 q.1 + 1)]
    have hexp : qnormSq (p.1 - q.1) = qnormSq p.1 + qnormSq q.1 - 2 * qdot p.1 q.1 := by
      unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
    rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
  have hlip : IsLinkLip F (fun e => 2 * v e) := by
    refine ⟨fun e => mul_nonneg (by norm_num) (hF.1 e), fun U' V' e hUV => ?_⟩
    calc |F U' - F V'| ≤ v e * Concrete4DWeakLattice.su2ChordDist (U' e) (V' e) := hF.2 U' V' e hUV
      _ ≤ v e * 2 := mul_le_mul_of_nonneg_left (hle2 _ _) (hF.1 e)
      _ = 2 * v e := mul_comm _ _
  calc |F U - F V| ≤ ∑ e : Link4 L T, 2 * v e := hlip.abs_sub_le U V
    _ = 2 * ∑ e : Link4 L T, v e := (Finset.mul_sum _ _ _).symm

/-- **Theorem 3 (Unconditional `13.86×` Strong-Coupling Decay on Literal 4D `SU(2)` Wilson Torus: `0 < β < √3 / 9 ≈ 0.19245`)**:
Lifts Module 34's Barta–Darboux spectral gap (`λ₁ ≥ 3`) + vMF mollification directly onto the
literal 4D `SU(2)` Wilson covariance `wilsonCov4 L T β` for ALL `L, T ≥ 2`, ALL
`0 < β < Real.sqrt 3 / 9` (`≈ 0.19245`, **13.86× wider** than `wilson4_d.lean`'s `1 / 72` and
**1.5× wider** than Module 33's `2 / (9 √3)`), and ALL chordal link-Lipschitz continuous `F`:
```
  |wilsonCov4 L T β F G| ≤
    2 * (∑ e ∈ A, v e) * oscG *
      exp (-(-log ((3 * √3) * β)) * linkFinsetDist4 A B).
``` -/
theorem wilson4D_barta_darboux_strong_coupling_decay (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  set S : Config4 L T → ℝ := wilsonAction4 β
  have hS_cont : Continuous S := continuous_wilsonAction4 β
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U : Config4 L T, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U : Config4 L T, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : Link4 L T → Link4 L T → ℝ := wilson4DBartaDarbouxMatrix β
  let α : ℝ := (3 * Real.sqrt 3) * β
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < 1 := by
    have h1 : 9 * β < Real.sqrt 3 := by linarith
    dsimp only [α]
    have h2 : 3 * Real.sqrt 3 * (9 * β) < 3 * Real.sqrt 3 * Real.sqrt 3 :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    nlinarith [hs3_sq]
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DBartaDarbouxMatrix; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DBartaDarbouxMatrix stapleMult4; simp
  have hC_sum : ∀ e, ∑ e' : Link4 L T, C e e' ≤ α := fun e => by
    unfold C wilson4DBartaDarbouxMatrix
    rw [← Finset.mul_sum]
    have h18 := (stapleSum4_diff_norm_le hL hT e).1
    have hmul := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ (1 / (2 * Real.sqrt 3)) * β)
    have hsimp : (1 / (2 * Real.sqrt 3)) * β * 18 = α := by
      dsimp only [α]; field_simp [hs3.ne']; nlinarith [hs3_sq]
    linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : stapleMult4 e e' ≠ 0 := by
      intro h0; apply hne; unfold C wilson4DBartaDarbouxMatrix; simp [h0]
    have hsd := (stapleSum4_diff_norm_le hL hT e).2.1 e' hm_ne
    dsimp only [d]; exact_mod_cast linkSetDist4_lip A hA hsd
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (Link4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : Config4 L T → ℝ) (vn : Link4 L T → ℝ),
      Continuous Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsChordalLinkLip Fn vn ∧
      (∑ e : Link4 L T, Real.exp (lam * d e) * vn e ≤
        ∑ e : Link4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧
      gibbsCov S F G = gibbsCov S Fn G := by
    intro n
    induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1,
          continuous_singleLinkCond_lit hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalLinkLip_singleLinkCond_barta hL hT hβ_pos.le hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap,
          ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar
                · subst h; simp [vn1, dobrushinUpdate]
                · simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm]
              have hsplit : ∑ e' ∈ rest, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  (-vn eStar) + ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar := by
                rw [← Finset.add_sum_erase _ _ heStar_mem]
                simp only [↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
              rw [hsplit]
              have hC_rest : ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                refine Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            have := mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)
            linarith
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
  let D : ℝ := (linkFinsetDist4 A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]; exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : Config4 L T := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : Link4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : Link4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := isChordalLinkLip_abs_sub_le_two_sum hFn_lip U U0
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) :=
              mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
              (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : Link4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      dsimp only [d]
      rw [linkSetDist4_eq_zero_of_mem hA he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  dsimp only [lam, α, D] at hle
  linarith

/-- **Theorem 4 (Unconditional `13.86×` Literal 4D `SU(2)` Polyakov-Loop Confinement: `0 < β < √3 / 9 ≈ 0.19245`)**:
For ALL `L, T ≥ 2`, ALL `0 < β < Real.sqrt 3 / 9`, and ALL spatial sites `x, y`:
```
  |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
    4 * T * exp (-(-log ((3 * √3) * β)) * spatialDist3 x y).
``` -/
theorem wilson4D_polyakov_confinement_barta_darboux (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (T : ℝ) * Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (spatialDist3 x y : ℝ)) := by
  let A : Finset (Link4 L T) :=
    Finset.univ.image fun t : Fin T => ((x.1, x.2.1, x.2.2, t), (3 : Fin 4))
  let B : Finset (Link4 L T) :=
    Finset.univ.image fun t : Fin T => ((y.1, y.2.1, y.2.2, t), (3 : Fin 4))
  have hA : A.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hcov_eq : wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4
    rw [wilson4D_polyakov_zero L T β x, zero_mul, sub_zero]
  rw [hcov_eq]
  have hP_cont : ∀ z : Fin L × Fin L × Fin L, Continuous (fun U : Config4 L T => polyakovLoop4 U z) := by
    have hfold_cont : ∀ (l : List (Fin T)) (g : Fin T → Config4 L T → SU2)
        (init : Config4 L T → SU2), Continuous init → (∀ a, Continuous (g a)) →
        Continuous (fun U => l.foldl (fun acc a => acc * g a U) (init U)) := by
      intro l; induction l with
      | nil => intro _ init hinit _; exact hinit
      | cons a tl ih =>
        intro g init hinit hg
        exact ih g (fun U => init U * g a U) (hinit.mul (hg a)) hg
    intro z; unfold polyakovLoop4 polyakovHol4
    exact SU2.continuous_normTrace.comp
      (hfold_cont (List.finRange T) (fun t U => U ((z.1, z.2.1, z.2.2, t), 3))
        (fun _ => 1) continuous_const fun t => continuous_apply _)
  have htri : ∀ p q r : SU2,
      Concrete4DWeakLattice.su2ChordDist p r ≤
      Concrete4DWeakLattice.su2ChordDist p q + Concrete4DWeakLattice.su2ChordDist q r := by
    intro p q r
    unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq
    have hsub : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by funext k; simp
    rw [hsub]
    have ha := qnormSq_nonneg (p.1 - q.1)
    have hb := qnormSq_nonneg (q.1 - r.1)
    have hcs := qdot_sq_le (p.1 - q.1) (q.1 - r.1)
    have hdot : qdot (p.1 - q.1) (q.1 - r.1) ≤
        Real.sqrt (qnormSq (p.1 - q.1)) * Real.sqrt (qnormSq (q.1 - r.1)) := by
      have hsq : (qdot (p.1 - q.1) (q.1 - r.1)) ^ 2 ≤
          (Real.sqrt (qnormSq (p.1 - q.1)) * Real.sqrt (qnormSq (q.1 - r.1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
      exact (le_abs_self _).trans habs
    have hexp : qnormSq ((p.1 - q.1) + (q.1 - r.1)) =
        qnormSq (p.1 - q.1) + qnormSq (q.1 - r.1) + 2 * qdot (p.1 - q.1) (q.1 - r.1) := by
      unfold qnormSq qdot; simp only [Pi.add_apply]; ring
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  have hfold_chord : ∀ (l : List (Fin T)) (hl : l.Nodup) (t₀ : Fin T)
      (a b : SU2) (g₁ g₂ : Fin T → SU2),
      (∀ t, t ≠ t₀ → g₁ t = g₂ t) →
      Concrete4DWeakLattice.su2ChordDist (l.foldl (fun acc t => acc * g₁ t) a)
        (l.foldl (fun acc t => acc * g₂ t) b) ≤
        (if t₀ ∈ l then Concrete4DWeakLattice.su2ChordDist (g₁ t₀) (g₂ t₀) else 0) +
          Concrete4DWeakLattice.su2ChordDist a b := by
    intro l
    induction l with
    | nil => intro _ _ a b _ _ _; simp
    | cons hd tl ih =>
      intro hl t₀ a b g₁ g₂ hneq
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hhd : hd = t₀
      · subst hhd
        have hnot : hd ∉ tl := hl.1
        have htl_eq : ∀ t ∈ tl, g₁ t = g₂ t := fun t ht => hneq t (fun h => hnot (h ▸ ht))
        have hfold_eq : ∀ (l' : List (Fin T)), (∀ t ∈ l', g₁ t = g₂ t) → ∀ (x y : SU2),
            Concrete4DWeakLattice.su2ChordDist (l'.foldl (fun acc t => acc * g₁ t) x)
              (l'.foldl (fun acc t => acc * g₂ t) y) = Concrete4DWeakLattice.su2ChordDist x y := by
          intro l'
          induction l' with
          | nil => intro _ x y; rfl
          | cons t' tl' iht =>
            intro htl' x y
            simp only [List.foldl_cons]
            rw [htl' t' (by simp), iht (fun t ht => htl' t (by simp [ht])), su2ChordDist_eq_w,
              (su2_chordal_metric_biinvariant (g₂ t') x y).2.1, ← su2ChordDist_eq_w]
        rw [hfold_eq tl htl_eq]
        simp only [true_or, ↓reduceIte]
        calc Concrete4DWeakLattice.su2ChordDist (a * g₁ hd) (b * g₂ hd)
            ≤ Concrete4DWeakLattice.su2ChordDist (a * g₁ hd) (a * g₂ hd) +
                Concrete4DWeakLattice.su2ChordDist (a * g₂ hd) (b * g₂ hd) := htri _ _ _
          _ = Concrete4DWeakLattice.su2ChordDist (g₁ hd) (g₂ hd) + Concrete4DWeakLattice.su2ChordDist a b := by
              rw [su2ChordDist_eq_w, (su2_chordal_metric_biinvariant a (g₁ hd) (g₂ hd)).1,
                su2ChordDist_eq_w, (su2_chordal_metric_biinvariant (g₂ hd) a b).2.1,
                ← su2ChordDist_eq_w, ← su2ChordDist_eq_w]
      · have hhd_ne : t₀ ≠ hd := Ne.symm hhd
        simp only [hhd_ne, false_or]
        have hg_eq : g₁ hd = g₂ hd := hneq hd hhd
        rw [hg_eq]
        have hrec := ih hl.2 t₀ (a * g₂ hd) (b * g₂ hd) g₁ g₂ hneq
        have hright : Concrete4DWeakLattice.su2ChordDist (a * g₂ hd) (b * g₂ hd) =
            Concrete4DWeakLattice.su2ChordDist a b := (su2_chordal_metric_biinvariant (g₂ hd) a b).2.1
        rwa [hright] at hrec
  let v : Link4 L T → ℝ := fun e => if e ∈ A then 1 else 0
  have hF_lip : IsChordalLinkLip (fun U : Config4 L T => polyakovLoop4 U x) v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only [v]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, one_mul]
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp he
      have htr_le : ∀ p q : SU2, |SU2.normTrace p - SU2.normTrace q| ≤ Concrete4DWeakLattice.su2ChordDist p q := fun p q => by
        unfold SU2.normTrace Concrete4DWeakLattice.su2ChordDist su2ChordSq
        rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
        unfold qnormSq qdot; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (p.1 1 - q.1 1), sq_nonneg (p.1 2 - q.1 2), sq_nonneg (p.1 3 - q.1 3)]
      refine (htr_le _ _).trans ?_
      unfold polyakovHol4
      have hnodup : (List.finRange T).Nodup := List.nodup_finRange T
      have hmem : t₀ ∈ List.finRange T := List.mem_finRange t₀
      have h1 := hfold_chord (List.finRange T) hnodup t₀ 1 1
        (fun t => U ((x.1, x.2.1, x.2.2, t), 3)) (fun t => V ((x.1, x.2.1, x.2.2, t), 3))
        fun t ht => hUV _ (fun h => ht (by injection h with hs; injection hs with _ hs2; injection hs2 with _ hs3; exact (Prod.mk.inj hs3).2))
      have h0 : Concrete4DWeakLattice.su2ChordDist (1 : SU2) 1 = 0 := by
        unfold Concrete4DWeakLattice.su2ChordDist su2ChordSq qnormSq qdot; simp
      simpa [hmem, h0] using h1
    · simp only [he, ↓reduceIte, zero_mul]
      have heq : polyakovLoop4 U x = polyakovLoop4 V x :=
        polyakovLoop4_dep x fun t => hUV _ fun h => he (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      simp [heq]
  have hoscG : ∀ U V : Config4 L T, |polyakovLoop4 U y - polyakovLoop4 V y| ≤ 2 := fun U V => by
    have h1 := SU2.abs_normTrace_le_one (polyakovHol4 U y)
    have h2 := SU2.abs_normTrace_le_one (polyakovHol4 V y)
    unfold polyakovLoop4
    calc |SU2.normTrace (polyakovHol4 U y) - SU2.normTrace (polyakovHol4 V y)|
        ≤ |SU2.normTrace (polyakovHol4 U y)| + |SU2.normTrace (polyakovHol4 V y)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hdec := wilson4D_barta_darboux_strong_coupling_decay L T hL hT hβ_pos hβ_lt A B hA hB
    (hP_cont x) hF_lip (fun e he => by dsimp only [v]; simp [he])
    (hP_cont y) (fun U V h => polyakovLoop4_dep y fun t => h _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    hoscG
  have hsumA : ∑ e ∈ A, v e ≤ (T : ℝ) := by
    calc ∑ e ∈ A, v e = ∑ _e ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun e he => by dsimp only [v]; simp [he]
      _ = (A.card : ℝ) := by simp
      _ ≤ (T : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (by simp))
  have hdist : spatialDist3 x y ≤ linkFinsetDist4 A B hA hB := by
    unfold linkFinsetDist4
    refine Finset.le_inf' hB _ fun b hb => ?_
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hb
    unfold linkSetDist4
    refine Finset.le_inf' hA _ fun a ha => ?_
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha
    simp only [linkDist4, siteDist4, spatialDist3, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_lt : (3 * Real.sqrt 3) * β < 1 := by
    have h1 : 9 * β < Real.sqrt 3 := by linarith
    have h2 : 3 * Real.sqrt 3 * (9 * β) < 3 * Real.sqrt 3 * Real.sqrt 3 :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    nlinarith [hs3_sq]
  have hlam_pos : 0 < -Real.log ((3 * Real.sqrt 3) * β) :=
    neg_pos.mpr (Real.log_neg (by positivity) hα_lt)
  have hexp_le : Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) ≤
      Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (spatialDist3 x y : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hdist_r : (spatialDist3 x y : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
    nlinarith
  calc |wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y)|
      ≤ 2 * (∑ e ∈ A, v e) * 2 *
          Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ 4 * (T : ℝ) * Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (spatialDist3 x y : ℝ)) := by
          have h1 : 2 * (∑ e ∈ A, v e) * 2 ≤ 4 * (T : ℝ) := by linarith
          have hnn : 0 ≤ 2 * (∑ e ∈ A, v e) * 2 := by
            have : 0 ≤ ∑ e ∈ A, v e := Finset.sum_nonneg fun e _ => hF_lip.1 e
            linarith
          exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)

end Literal4DBartaDarbouxDobrushin

end YMMassGap.QuantumRigidity.Literal4DBartaDarbouxPush
