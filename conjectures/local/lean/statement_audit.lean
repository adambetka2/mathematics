import gromov.local_decomp.statement
import gromov.flat
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Independent audit of ALL new definitions in `Gromov.LocalDecomp.Torus` and
`Gromov.LocalDecomp.Statement` against Mathlib, written and verified BEFORE
proving the main theorems.

Run: `lake env lean --root=local/lean local/lean/statement_audit.lean`
The audited library does not import this file.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Complex Filter Metric Set Topology Gromov Gromov.Targets Gromov.Universal Gromov.Nash
open Gromov.LocalDecomp

namespace LocalDecompStatementAudit

-- ============================================================================
-- Helper lemmas matching Mathlib smoothness & bilinear forms
-- ============================================================================

section Helpers

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def form (g : Mat n) : R n →ₗ[ℝ] R n →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun v w => ∑ i, ∑ j, v i * w j * g i j) ?_ ?_ ?_ ?_
  · intro u v w; simp [add_mul, Finset.sum_add_distrib]
  · intro a v w; simp [mul_assoc, Finset.mul_sum]
  · intro u v w; simp [mul_add, add_mul, Finset.sum_add_distrib]
  · intro a v w; simp [mul_assoc, Finset.mul_sum, mul_left_comm]

theorem basis_sum (v : R n) : ∑ i : Fin n, v i • basisVector i = v := by
  ext j
  simp [basisVector, Finset.sum_apply, Pi.single_apply]

theorem phi_pullback (f : R n → R q) (x v w : R n) :
    form (phi f x) v w = ∑ r, fderiv ℝ f x v r * fderiv ℝ f x w r := by
  let D := fderiv ℝ f x
  have hv (z : R n) (r : Fin q) : D z r = ∑ i, z i * D (basisVector i) r := by
    conv_lhs => rw [← basis_sum z]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, ∑ j, v i * w j * ∑ r, D (basisVector i) r * D (basisVector j) r) =
    ∑ r, D v r * D w r
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i r => ∑ j, v i * w j * (D (basisVector i) r * D (basisVector j) r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hv v, hv w, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem smooth_iff [IsManifold 𝓘(ℝ, R n) ∞ M] {X : M → R q} :
    SmoothMap n X ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X := by
  constructor
  · intro h p
    let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    have hd : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.val p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hp
    have hf := contMDiffAt_iff_contDiffAt.mpr
      (show ContDiffAt ℝ ∞ (localMap X d) (d.val p) from
        patch_of_map h d ⟨_, d.val.map_source hp⟩)
    apply (hf.comp p hd).congr_of_eventuallyEq
    filter_upwards [d.val.open_source.mem_nhds hp] with u hu
    exact congrArg X (d.val.left_inv hu).symm
  · intro h d u hu
    exact (contMDiffAt_iff_contDiffAt.mp
      ((h (d.val.symm u)).comp u (inv_chart (c := d) hu))).contDiffWithinAt

theorem smoothScalar_iff [IsManifold 𝓘(ℝ, R n) ∞ M] {u : M → ℝ} :
    SmoothScalar n u ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, ℝ) ∞ u := by
  constructor
  · intro h p
    let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    have hd : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.val p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hp
    have hf : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, ℝ) ∞ (u ∘ d.val.symm) (d.val p) :=
      contMDiffAt_iff_contDiffAt.mpr (h d ⟨_, d.val.map_source hp⟩)
    apply (hf.comp p hd).congr_of_eventuallyEq
    filter_upwards [d.val.open_source.mem_nhds hp] with y hy
    exact congrArg u (d.val.left_inv hy).symm
  · exact scalar_of_smooth

lemma list_sum_count {n : ℕ} (l : List (Fin n)) : ∑ i : Fin n, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : (∑ i : Fin n, if a == i then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [beq_iff_eq, Ne.symm hia]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
    omega

lemma word_choose_length {n : ℕ} (a : Gromov.Jets.MI n) :
    (Gromov.Jets.word_exists a).choose.length = Gromov.Jets.deg a := by
  rw [← list_sum_count]
  exact Finset.sum_congr rfl fun i _ => (Gromov.Jets.word_exists a).choose_spec i

lemma denom_eq_of_weight {n q k₁ k₂ : ℕ} {b : RingX n q}
    (hk₁ : Expr.weight b ≤ k₁) (hk₂ : Expr.weight b ≤ k₂) (f : R n → R q) (x : R n) :
    denom b k₁ (jet k₁ f x) = denom b k₂ (jet k₂ f x) := by
  unfold denom
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro t ht _
  have hlen : (Gromov.Jets.word_exists t.2).choose.length ≤ Expr.weight b :=
    Finset.le_sup (f := fun u : Index n q => (Gromov.Jets.word_exists u.2).choose.length) ht
  have h1 : (Gromov.Jets.word_exists t.2).choose.length ≤ k₁ := hlen.trans hk₁
  have h2 : (Gromov.Jets.word_exists t.2).choose.length ≤ k₂ := hlen.trans hk₂
  simp only [gather, probe, dite_eq_left h1, dite_eq_left h2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousMultilinearMap.apply_apply, jet]

lemma weight_le_of_mem_coeffs {n q k : ℕ} {b : RingX n q} (hb : b ∈ coeffs n q k) :
    Expr.weight b ≤ k := by
  apply Finset.sup_le
  intro t ht
  rw [word_choose_length]
  exact (coeffs_iff.mp hb t ht).2

end Helpers

-- ============================================================================
-- 1. Audit of `Torus n`, `flatMetric`, `clifford`, and `flatTorusMetric`
-- ============================================================================

theorem flatMetric_bilinear (n : ℕ) (v w : R n) :
    form (Torus.flatMetric n) v w = ∑ i : Fin n, v i * w i := by
  change (∑ i, ∑ j, v i * w j * (if i = j then (1 : ℝ) else 0)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

theorem flatMetric_posDef (n : ℕ) (v : R n) (hv : v ≠ 0) :
    0 < form (Torus.flatMetric n) v v := by
  rw [flatMetric_bilinear]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- `Torus.expMap n : ℝⁿ → Tⁿ` is smooth (`ContMDiff`). -/
theorem torus_expMap_smooth (n : ℕ) :
    ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ (Torus.expMap n) := by
  intro θ
  let a := Torus.centerOf (Torus.expMap n θ)
  have hmem : Torus.expMap n θ ∈ (Torus.angularChart a).source :=
    Torus.mem_angularChart_centerOf _
  rw [contMDiffAt_iff]
  refine ⟨(Torus.continuous_expMap n).continuousAt, ?_⟩
  have htr : ((Torus.angularChart θ).symm.trans (Torus.angularChart a)) =ᶠ[𝓝 θ]
      fun y => y + (Torus.angularChart a (Torus.expMap n θ) - θ) := by
    apply Torus.angularChart_transition_local θ a θ
    refine ⟨fun i => ?_, hmem⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : (extChartAt 𝓘(ℝ, R n) (Torus.expMap n θ) ∘ Torus.expMap n ∘
      (extChartAt 𝓘(ℝ, R n) θ).symm) =ᶠ[𝓝 θ]
      fun y => y + (Torus.angularChart a (Torus.expMap n θ) - θ) := by
    filter_upwards [htr] with y hy
    exact hy
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt

/-- A map `f : Torus n → R q` is smooth (`SmoothMap n`) iff its lift
`f ∘ Torus.expMap n : R n → R q` is `ContDiff ℝ ∞`. -/
theorem torus_smooth_iff_lift {n q : ℕ} {f : Torus n → R q} :
    SmoothMap n f ↔ ContDiff ℝ ∞ (f ∘ Torus.expMap n) := by
  constructor
  · intro hf
    rw [contDiff_iff_contDiffAt]
    intro θ
    let c : Chart n (Torus n) := Torus.stdChart θ
    have hθ : θ ∈ c.val.target := fun i => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (hf c).contDiffAt (c.val.open_target.mem_nhds hθ)
  · rintro hf ⟨_, a, rfl⟩
    exact hf.contDiffOn

/-- The lift of any map on `Torus n` is automatically `2π`-periodic. -/
theorem torus_lift_periodic {n : ℕ} {F : Type*} (f : Torus n → F) :
    Torus.Periodic (f ∘ Torus.expMap n) := by
  intro x i
  apply congrArg f
  refine Torus.ext (funext fun j => ?_)
  change Circle.exp ((x + (2 * Real.pi) • basisVector i) j) = Circle.exp (x j)
  by_cases h : j = i
  · subst h
    simp only [Pi.add_apply, Pi.smul_apply, basisVector, Pi.single_eq_same, smul_eq_mul, mul_one,
      Circle.exp_add]
    have h2pi : Circle.exp (2 * Real.pi) = 1 := by
      apply Subtype.ext
      rw [Circle.coe_exp, Circle.coe_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I]
    rw [h2pi, mul_one]
  · simp [basisVector, Pi.single_eq_of_ne h]

/-- Each coordinate `p ↦ p.coord i` from our angular `Torus n` to Mathlib's
native manifold `Circle` (`IsManifold (𝓡 1) ω Circle`) is smooth (`ContMDiff`). -/
theorem torus_coord_contMDiff_circle (n : ℕ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, R n) (𝓡 1) ∞ (fun p : Torus n => p.coord i) := by
  intro p
  let c := Torus.angularChart (Torus.centerOf p)
  have hp : p ∈ c.source := Torus.mem_angularChart_centerOf p
  have hchart : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (show c ∈ atlas (R n) (Torus n) from ⟨_, rfl⟩)) hp
  have hproj : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, ℝ) ∞ (fun x : R n => x i) (c p) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contMDiff.contMDiffAt
  have hexp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp ((c p) i) :=
    (contMDiff_circleExp (m := ∞)).contMDiffAt
  apply (hexp.comp p (hproj.comp p hchart)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with y hy
  have hli := congrArg (fun z : Torus n => z.coord i) (c.left_inv hy)
  exact hli.symm

/-- Inverse direction for `Circle → Torus 1`: the canonical bijection from
Mathlib's native `Circle` manifold to `Torus 1` is `ContMDiff (𝓡 1) 𝓘(ℝ, R 1) ∞`. -/
theorem circle_to_torus1_contMDiff :
    ContMDiff (𝓡 1) 𝓘(ℝ, R 1) ∞ (fun z : Circle => (⟨fun _ => z⟩ : Torus 1)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  intro z
  let a := Complex.arg (z : ℂ)
  let rot : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) (Circle.exp (-a) : ℂ)
  have hrot (w : ℂ) : rot w = w * (Circle.exp (-a) : ℂ) := mul_comm _ _
  have hcoe : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) z :=
    (contMDiff_coe_sphere (E := ℂ)).contMDiffAt.of_le le_top
  have hmul : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => rot (w : ℂ)) z :=
    rot.contDiff.contMDiff.contMDiffAt.comp z hcoe
  have h1 : rot (z : ℂ) = 1 := by
    rw [hrot]
    have : (z * Circle.exp (-a) : Circle) = 1 := by
      rw [Circle.exp_neg, Torus.circle_exp_arg, mul_inv_cancel]
    simpa [Circle.coe_mul, Circle.coe_one] using congrArg Subtype.val this
  let g : ℂ → ℝ := fun w => Complex.im (Complex.log w)
  have hlog : ContDiffAt ℝ ∞ g (rot (z : ℂ)) := by
    rw [h1]
    have hlog_c : ContDiffAt ℂ ∞ Complex.log 1 :=
      Complex.contDiffAt_log Complex.one_mem_slitPlane
    exact Complex.imCLM.contDiff.contDiffAt.comp 1 (hlog_c.restrict_scalars ℝ)
  have hcomp : ContMDiffAt (𝓡 1) 𝓘(ℝ, R 1) ∞
      (fun w : Circle => fun _ : Fin 1 => a + g (rot (w : ℂ))) z := by
    have h1' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g (rot (z : ℂ)) :=
      contMDiffAt_iff_contDiffAt.mpr hlog
    have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (g ∘ fun w : Circle => rot (w : ℂ)) z :=
      h1'.comp z hmul
    have hs : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => a + g (rot (w : ℂ))) z :=
      contMDiffAt_const.add h2
    exact contMDiffAt_pi_module_iff.mpr fun _ => hs
  have hexp := (torus_expMap_smooth 1 _).comp z hcomp
  apply hexp.congr_of_eventuallyEq
  have hopen : IsOpen {w : Circle | ((w * Circle.exp (-a) : Circle) : ℂ) ∈ slitPlane} :=
    (Torus.circleChart a).open_source
  have hzmem : z ∈ {w : Circle | ((w * Circle.exp (-a) : Circle) : ℂ) ∈ slitPlane} := by
    change ((z * Circle.exp (-a) : Circle) : ℂ) ∈ slitPlane
    rw [Circle.coe_mul, ← hrot, h1]
    exact Complex.one_mem_slitPlane
  filter_upwards [hopen.mem_nhds hzmem] with w hw
  refine Torus.ext (funext fun _ => ?_)
  change w = Circle.exp (a + Complex.im (Complex.log (rot (w : ℂ))))
  rw [hrot, Complex.log_im]
  exact ((Torus.circleChart a).left_inv hw).symm

/-- Local expression of `Torus.clifford n` in any angular chart `stdChart a`. -/
theorem clifford_local_eq (n : ℕ) (a : R n) (x : R n) (r : Fin (2 * n)) :
    localMap (Torus.clifford n) (Torus.stdChart a) x r =
      let i : Fin n := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      if r.val % 2 = 0 then Real.cos (x i) else Real.sin (x i) := by
  simp only [localMap, Torus.stdChart, Torus.angularChart, Torus.clifford, Torus.expMap,
    Function.comp_apply]
  split_ifs <;> simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem clifford_smooth (n : ℕ) : SmoothMap n (Torus.clifford n) := by
  rw [torus_smooth_iff_lift]
  refine contDiff_pi.mpr fun r => ?_
  have heq : (fun x : R n => (Torus.clifford n ∘ Torus.expMap n) x r) =
      fun x => if r.val % 2 = 0 then Real.cos (x ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
        else Real.sin (x ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩) := by
    funext x
    exact clifford_local_eq n 0 x r
  rw [heq]
  split_ifs
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)

theorem clifford_partial (n : ℕ) (a : R n) (x : R n) (j : Fin n) (r : Fin (2 * n)) :
    partialMap (Torus.clifford n) (Torus.stdChart a) x j r =
      if r.val / 2 = j.val then
        if r.val % 2 = 0 then -Real.sin (x j) else Real.cos (x j)
      else 0 := by
  let i : Fin n := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  let piCLM : R n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hcomp : HasFDerivAt
      (fun y : R n => localMap (Torus.clifford n) (Torus.stdChart a) y r)
      ((if r.val % 2 = 0 then -Real.sin (x i) else Real.cos (x i)) • piCLM) x := by
    have he : (fun y : R n => localMap (Torus.clifford n) (Torus.stdChart a) y r) =
        fun y => if r.val % 2 = 0 then Real.cos (piCLM y) else Real.sin (piCLM y) := by
      funext y; exact clifford_local_eq n a y r
    rw [he]
    split_ifs
    · exact (Real.hasDerivAt_cos (piCLM x)).comp_hasFDerivAt x piCLM.hasFDerivAt
    · exact (Real.hasDerivAt_sin (piCLM x)).comp_hasFDerivAt x piCLM.hasFDerivAt
  have hall : DifferentiableAt ℝ (localMap (Torus.clifford n) (Torus.stdChart a)) x :=
    (torus_smooth_iff_lift.mp (clifford_smooth n)).differentiable (by simp) x
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => ℝ) r).hasFDerivAt.comp
    x hall.hasFDerivAt
  have heq := hproj.unique hcomp
  have hv := congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) heq
  change fderiv ℝ (localMap (Torus.clifford n) (Torus.stdChart a)) x (basisVector j) r =
    (if r.val % 2 = 0 then -Real.sin (x i) else Real.cos (x i)) * basisVector j i at hv
  change fderiv ℝ (localMap (Torus.clifford n) (Torus.stdChart a)) x (basisVector j) r = _
  rw [hv]
  simp only [basisVector, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp [i]
  · have hne : r.val / 2 ≠ j.val := fun h => hji (Fin.ext h.symm)
    have hne' : i ≠ j := Ne.symm hji
    simp [hne, hne']

/-- In every standard angular chart, `Torus.flatTorusMetric n` is identically `δ_{ij}`. -/
theorem flatTorusMetric_stdChart (n : ℕ) (a x : R n) :
    Torus.flatTorusMetric n (Torus.stdChart a) x = Torus.flatMetric n := by
  funext j k
  change (∑ r : Fin (2 * n),
    partialMap (Torus.clifford n) (Torus.stdChart a) x j r *
    partialMap (Torus.clifford n) (Torus.stdChart a) x k r) = Torus.flatMetric n j k
  simp_rw [clifford_partial]
  by_cases hjk : j = k
  · subst hjk
    have hsum : (∑ r : Fin (2 * n),
        (if r.val / 2 = j.val then if r.val % 2 = 0 then -Real.sin (x j) else Real.cos (x j) else 0) *
        (if r.val / 2 = j.val then if r.val % 2 = 0 then -Real.sin (x j) else Real.cos (x j) else 0)) =
        (-Real.sin (x j)) * (-Real.sin (x j)) + Real.cos (x j) * Real.cos (x j) := by
      let r0 : Fin (2 * n) := ⟨2 * j.val, by omega⟩
      let r1 : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
      have hne : r0 ≠ r1 := by
        intro h
        have hv : r0.val = r1.val := congrArg Fin.val h
        dsimp [r0, r1] at hv
        omega
      rw [← Finset.sum_subset (s₁ := {r0, r1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        have hd0 : r0.val / 2 = j.val := by dsimp [r0]; omega
        have hm0 : r0.val % 2 = 0 := by dsimp [r0]; omega
        have hd1 : r1.val / 2 = j.val := by dsimp [r1]; omega
        have hm1 : r1.val % 2 ≠ 0 := by dsimp [r1]; omega
        rw [ite_eq_left hd0, ite_eq_left hm0, ite_eq_left hd1, ite_eq_right hm1]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hdiv : r.val / 2 ≠ j.val := by
          intro hd
          rcases Nat.mod_two_eq_zero_or_one r.val with h0 | h1
          · exact hr.1 (Fin.ext (by dsimp [r0]; omega))
          · exact hr.2 (Fin.ext (by dsimp [r1]; omega))
        simp [hdiv]
    rw [hsum, Torus.flatMetric, ite_eq_left rfl]
    nlinarith [Real.sin_sq_add_cos_sq (x j)]
  · rw [Torus.flatMetric, ite_eq_right hjk]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r.val / 2 = j.val
    · have h2 : r.val / 2 ≠ k.val := fun h => hjk (Fin.ext (h1.symm.trans h))
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `Torus.clifford n` is a smooth immersion `Tⁿ → ℝ^{2n}`. -/
theorem clifford_immersion (n : ℕ) : Immersion n (Torus.clifford n) := by
  refine ⟨clifford_smooth n, ?_⟩
  rintro ⟨c, a, rfl⟩ x _
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' : fderiv ℝ (localMap (Torus.clifford n) (Torus.stdChart a)) x v = 0 := hv
  have h0 : form (Torus.flatTorusMetric n (Torus.stdChart a) x) v v = 0 := by
    have hpb := phi_pullback (localMap (Torus.clifford n) (Torus.stdChart a)) x v v
    rw [show Torus.flatTorusMetric n (Torus.stdChart a) x =
        phi (localMap (Torus.clifford n) (Torus.stdChart a)) x from rfl, hpb, hv']
    simp
  rw [flatTorusMetric_stdChart, flatMetric_bilinear] at h0
  by_contra hne
  exact (ne_of_gt (flatMetric_posDef n v hne)) (by rw [flatMetric_bilinear]; exact h0)

theorem flatTorusMetric_smoothTensor (n : ℕ) : SmoothTensor (Torus.flatTorusMetric n) :=
  metric_tensor (clifford_smooth n)

-- ============================================================================
-- 2. Audit of Goal 1 Definitions: Flat Germs, Local Embeddings, Pseudo-Riemannian
-- ============================================================================

/-- Any universal regular flat germ avoiding `denominator.lean`'s `b`
automatically yields a `RegularFlatGerm` with a `Machine n q k`. -/
theorem universalFlatGerm_implies_regularFlatGerm {n q : ℕ}
    (h : UniversalRegularFlatGerm n q) : RegularFlatGerm n q := by
  obtain ⟨b, hb_coeff, hi, _, f₀, r₀, hr₀, hf₀, hflat, hdom⟩ := h
  obtain ⟨A, hA⟩ := Plan.of_multiplier hi
  refine ⟨f₀, r₀, hr₀, hf₀, hflat, Expr.budget A b, fromPlan hA, ?_⟩
  intro x hx
  have hw1 : Expr.weight b ≤ Expr.budget A b := le_max_left _ _
  have hw2 : Expr.weight b ≤ limit n := weight_le_of_mem_coeffs hb_coeff
  change denom b (Expr.budget A b) (jet (Expr.budget A b) f₀ x) ≠ 0
  rw [denom_eq_of_weight hw1 hw2]
  exact hdom x hx

/-- `LocalIsometricEmbedding g q` gives a genuine Mathlib smooth injective
immersion (`ContMDiff` + injective `mfderiv` + `Set.InjOn`) whose exact
bilinear pullback equals `g` on `ball 0 r`. -/
theorem localIsometricEmbedding_mathlib {n q : ℕ} {g : R n → Mat n}
    (h : LocalIsometricEmbedding g q) :
    ∃ r > 0, ∃ f : R n → R q,
      ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f ∧
      Set.InjOn f (ball (0 : R n) r) ∧
      (∀ x ∈ ball (0 : R n) r, Function.Injective (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) f x)) ∧
      ∀ x ∈ ball (0 : R n) r, ∀ v w : R n,
        ∑ s, fderiv ℝ f x v s * fderiv ℝ f x w s = form (g x) v w := by
  obtain ⟨r, hr, f, hf, hinj, himm, hphi⟩ := h
  refine ⟨r, hr, f, hf.contMDiff, hinj, ?_, ?_⟩
  · intro x hx
    have hd : MDifferentiableAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) f x :=
      (hf.contMDiff x).mdifferentiableAt (by simp)
    rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    have h1 : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) x f)
        (extChartAt 𝓘(ℝ, R n) x x) = fderiv ℝ f x := by
      simp [writtenInExtChartAt, extChartAt]
    rw [h1]
    exact (tangentSpaceCastModel 𝓘(ℝ, R q) (f x)).symm.injective.comp
      ((himm x hx).comp (tangentSpaceCastModel 𝓘(ℝ, R n) x).injective)
  · intro x hx v w
    rw [← hphi x hx, phi_pullback]

/-- `pseudoPhi q 0` coincides identically with Euclidean `phi`. -/
theorem pseudoPhi_euclidean {n q : ℕ} (f : R n → R (q + 0)) (x : R n) :
    pseudoPhi q 0 f x = phi f x := by
  funext i j
  simp only [pseudoPhi, phi, pair, gram, gramLinear, signature]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : r.val < q := by omega
  simp [hr]

/-- Exact bilinear pullback identity for `pseudoPhi p m`. -/
theorem pseudoPhi_pullback {n p m : ℕ} (f : R n → R (p + m)) (x v w : R n) :
    form (pseudoPhi p m f x) v w =
      ∑ r : Fin (p + m), signature p m r * fderiv ℝ f x v r * fderiv ℝ f x w r := by
  let D := fderiv ℝ f x
  have hv (z : R n) (r : Fin (p + m)) : D z r = ∑ i, z i * D (basisVector i) r := by
    conv_lhs => rw [← basis_sum z]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, ∑ j, v i * w j *
    ∑ r, signature p m r * D (basisVector i) r * D (basisVector j) r) =
    ∑ r, signature p m r * D v r * D w r
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i r => ∑ j, v i * w j *
    (signature p m r * D (basisVector i) r * D (basisVector j) r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc ∑ i, ∑ j, v i * w j * (signature p m r * D (basisVector i) r * D (basisVector j) r)
      = ∑ i, ∑ j, signature p m r * (v i * D (basisVector i) r) * (w j * D (basisVector j) r) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, (signature p m r * (v i * D (basisVector i) r)) * ∑ j, w j * D (basisVector j) r :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i, signature p m r * (v i * D (basisVector i) r)) * ∑ j, w j * D (basisVector j) r :=
          (Finset.sum_mul _ _ _).symm
    _ = signature p m r * (∑ i, v i * D (basisVector i) r) * ∑ j, w j * D (basisVector j) r := by
          rw [← Finset.mul_sum]
    _ = signature p m r * D v r * D w r := by rw [hv v, hv w]

/-- Exact signature obstruction: NO smooth map into positive-definite Euclidean
space `ℝ^q` can induce a tensor with a negative direction `form (g 0) v v < 0`. -/
theorem no_euclidean_indefinite {n q : ℕ} {g : R n → Mat n}
    (hneg : ∃ v : R n, form (g 0) v v < 0) :
    ¬ LocalIsometricEmbedding g q := by
  rintro ⟨r, hr, f, _, _, _, hphi⟩
  obtain ⟨v, hv⟩ := hneg
  have h0 := hphi 0 (Metric.mem_ball_self hr)
  have hpos : 0 ≤ form (g 0) v v := by
    rw [← h0, phi_pullback]
    exact Finset.sum_nonneg fun s _ => mul_self_nonneg _
  linarith

-- ============================================================================
-- 3. Audit of Goal 2 Definitions: Adjoint Kernel, Cylindrical Bending, Torus
-- ============================================================================

/-- Exact pointwise Green / formal-adjoint identity for `adjointOp`:
for smooth `f, V : ℝⁿ → ℝ^q` and smooth symmetric `E : ℝⁿ → Mat n`,
`div(E · ⟨df, V⟩) = (1/2) ⟨E, L_f(V)⟩ + ⟨V, L_f*(E)⟩`. -/
theorem adjointOp_green_identity {n q : ℕ} {f V : R n → R q} {E : R n → Mat n}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (hE : ContDiff ℝ ∞ E)
    (hsym : ∀ x i j, E x i j = E x j i) (x : R n) :
    (∑ i : Fin n, fderiv ℝ (fun y => ∑ j : Fin n, E y i j *
        ∑ r : Fin q, fderiv ℝ f y (basisVector j) r * V y r) x (basisVector i)) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, E x i j * variation f V x i j) +
        ∑ r : Fin q, V x r * adjointOp f E x r := by
  have hdiff_E (i j : Fin n) : DifferentiableAt ℝ (fun y => E y i j) x :=
    (((contDiff_apply ℝ (fun _ : Fin n => ℝ) j).comp
      (contDiff_apply ℝ (fun _ : Fin n => R n) i)).comp hE).differentiable (by simp) x
  have hdiff_V (r : Fin q) : DifferentiableAt ℝ (fun y => V y r) x :=
    ((contDiff_apply ℝ (fun _ : Fin q => ℝ) r).comp hV).differentiable (by simp) x
  have hdiff_df (j : Fin n) (r : Fin q) :
      DifferentiableAt ℝ (fun y => fderiv ℝ f y (basisVector j) r) x := by
    have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ f y (basisVector j)) :=
      (ContinuousLinearMap.apply ℝ (R q) (basisVector j)).contDiff.comp (hf.fderiv_right (by simp))
    exact ((contDiff_apply ℝ (fun _ : Fin q => ℝ) r).comp h1).differentiable (by simp) x
  have hlhs : ∀ i : Fin n,
      fderiv ℝ (fun y => ∑ j : Fin n, E y i j *
        ∑ r : Fin q, fderiv ℝ f y (basisVector j) r * V y r) x (basisVector i) =
      ∑ j : Fin n, ∑ r : Fin q,
        (fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x (basisVector i) * V x r +
         E x i j * fderiv ℝ f x (basisVector j) r * fderiv ℝ V x (basisVector i) r) := by
    intro i
    have hrew : (fun y => ∑ j : Fin n, E y i j *
        ∑ r : Fin q, fderiv ℝ f y (basisVector j) r * V y r) =
        fun y => ∑ j : Fin n, ∑ r : Fin q,
          (E y i j * fderiv ℝ f y (basisVector j) r) * V y r := by
      funext y
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrew]
    have hd_term (j : Fin n) (r : Fin q) :
        DifferentiableAt ℝ (fun y => (E y i j * fderiv ℝ f y (basisVector j) r) * V y r) x :=
      ((hdiff_E i j).mul (hdiff_df j r)).mul (hdiff_V r)
    rw [fderiv_fun_sum (fun j _ => DifferentiableAt.fun_sum fun r _ => hd_term j r)]
    rw [show (∑ j : Fin n, fderiv ℝ (fun y => ∑ r : Fin q,
          (E y i j * fderiv ℝ f y (basisVector j) r) * V y r) x) (basisVector i) =
        ∑ j : Fin n, fderiv ℝ (fun y => ∑ r : Fin q,
          (E y i j * fderiv ℝ f y (basisVector j) r) * V y r) x (basisVector i) from
      map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector i)) _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_fun_sum (fun r _ => hd_term j r)]
    rw [show (∑ r : Fin q, fderiv ℝ (fun y =>
          (E y i j * fderiv ℝ f y (basisVector j) r) * V y r) x) (basisVector i) =
        ∑ r : Fin q, fderiv ℝ (fun y =>
          (E y i j * fderiv ℝ f y (basisVector j) r) * V y r) x (basisVector i) from
      map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector i)) _ _]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : HasFDerivAt
        (fun y => (E y i j * fderiv ℝ f y (basisVector j) r) * V y r)
        ((E x i j * fderiv ℝ f x (basisVector j) r) • fderiv ℝ (fun y => V y r) x +
          V x r • fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x) x :=
      ((hdiff_E i j).mul (hdiff_df j r)).hasFDerivAt.mul (hdiff_V r).hasFDerivAt
    rw [hmul.fderiv]
    change (E x i j * fderiv ℝ f x (basisVector j) r) *
        fderiv ℝ (fun y => V y r) x (basisVector i) +
      V x r * fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x (basisVector i) = _
    have hVr : fderiv ℝ (fun y => V y r) x (basisVector i) = fderiv ℝ V x (basisVector i) r := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp
        x (hV.differentiable (by simp) x).hasFDerivAt).fderiv
      exact congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector i)) h1
    rw [hVr]
    ring
  simp_rw [hlhs]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
      (fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x (basisVector i) * V x r +
       E x i j * fderiv ℝ f x (basisVector j) r * fderiv ℝ V x (basisVector i) r)) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
        E x i j * fderiv ℝ f x (basisVector j) r * fderiv ℝ V x (basisVector i) r) +
      (∑ r : Fin q, V x r * adjointOp f E x r) := by
    simp_rw [Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp only [adjointOp, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  congr 1
  -- Show `(1/2) * ∑ i, ∑ j, E x i j * variation f V x i j = ∑ i, ∑ j, ∑ r, E x i j * df_j * dV_i`
  have hvar : (∑ i : Fin n, ∑ j : Fin n, E x i j * variation f V x i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
        E x i j * fderiv ℝ f x (basisVector j) r * fderiv ℝ V x (basisVector i) r := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, E x i j * variation f V x i j) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
          E x i j * fderiv ℝ f x (basisVector i) r * fderiv ℝ V x (basisVector j) r) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
          E x i j * fderiv ℝ f x (basisVector j) r * fderiv ℝ V x (basisVector i) r) := by
      simp only [variation, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => by ring
    rw [h1]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
          E x i j * fderiv ℝ f x (basisVector i) r * fderiv ℝ V x (basisVector j) r) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
          E x i j * fderiv ℝ f x (basisVector j) r * fderiv ℝ V x (basisVector i) r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym x j i]
    rw [hswap, two_mul]
  rw [hvar]
  ring

/-- `cylindricalMap hm C` is globally smooth and an exact flat isometric immersion `ℝ^m → ℝ^{m+1}`. -/
theorem cylindricalMap_isometric {m : ℕ} (hm : 0 < m) (C : CylindricalData m) :
    ContDiff ℝ ∞ (cylindricalMap hm C) ∧
      ∀ w : R m, phi (cylindricalMap hm C) w = Torus.flatMetric m := by
  let linU : R m →L[ℝ] R m := Matrix.toLin' C.Q |>.toContinuousLinearMap
  have hsmooth : ContDiff ℝ ∞ (cylindricalMap hm C) := by
    refine contDiff_pi.mpr fun r => ?_
    unfold cylindricalMap
    split_ifs with h0 h1
    · exact ((contDiff_apply ℝ _ (0 : Fin 2)).comp C.smooth).comp
        (((contDiff_apply ℝ _ ⟨0, hm⟩).comp linU.contDiff))
    · exact ((contDiff_apply ℝ _ (1 : Fin 2)).comp C.smooth).comp
        (((contDiff_apply ℝ _ ⟨0, hm⟩).comp linU.contDiff))
    · exact (contDiff_apply ℝ _ ⟨r.val - 1, by omega⟩).comp linU.contDiff
  refine ⟨hsmooth, fun w => ?_⟩
  let u : Fin m → (R m →L[ℝ] ℝ) :=
    fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).comp linU
  have hu_apply (a : Fin m) (z : R m) : u a z = (C.Q *ᵥ z) a := rfl
  have hu_basis (a k : Fin m) : u a (basisVector k) = C.Q a k := by
    simp [u, linU, basisVector]
  have hproj_eq (r : Fin (m + 1)) (k : Fin m) :
      fderiv ℝ (cylindricalMap hm C) w (basisVector k) r =
        fderiv ℝ (fun z => cylindricalMap hm C z r) w (basisVector k) := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) r).hasFDerivAt.comp
      w (hsmooth.differentiable (by simp) w).hasFDerivAt).fderiv
    exact (congrArg (fun L : R m →L[ℝ] ℝ => L (basisVector k)) h1).symm
  have hd0 (k : Fin m) :
      fderiv ℝ (cylindricalMap hm C) w (basisVector k) 0 =
        deriv (fun t => C.γ t 0) ((C.Q *ᵥ w) ⟨0, hm⟩) * C.Q ⟨0, hm⟩ k := by
    rw [hproj_eq]
    let g0 : ℝ → ℝ := fun t => C.γ t 0
    have hfun : (fun z => cylindricalMap hm C z 0) = g0 ∘ (u ⟨0, hm⟩) := by
      funext z; simp [cylindricalMap, g0, hu_apply]
    have hg : HasDerivAt g0 (deriv g0 (u ⟨0, hm⟩ w)) (u ⟨0, hm⟩ w) :=
      (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).comp C.smooth).differentiable
        (by simp) _).hasDerivAt
    have hcomp := (hg.comp_hasFDerivAt w (u ⟨0, hm⟩).hasFDerivAt).fderiv
    rw [hfun, hcomp]
    change deriv g0 (u ⟨0, hm⟩ w) * (u ⟨0, hm⟩) (basisVector k) = _
    rw [hu_apply, hu_basis]
  have hd1 (k : Fin m) :
      fderiv ℝ (cylindricalMap hm C) w (basisVector k) ⟨1, by omega⟩ =
        deriv (fun t => C.γ t 1) ((C.Q *ᵥ w) ⟨0, hm⟩) * C.Q ⟨0, hm⟩ k := by
    rw [hproj_eq]
    let g1 : ℝ → ℝ := fun t => C.γ t 1
    have hfun : (fun z => cylindricalMap hm C z ⟨1, by omega⟩) = g1 ∘ (u ⟨0, hm⟩) := by
      funext z; simp [cylindricalMap, g1, hu_apply]
    have hg : HasDerivAt g1 (deriv g1 (u ⟨0, hm⟩ w)) (u ⟨0, hm⟩ w) :=
      (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).comp C.smooth).differentiable
        (by simp) _).hasDerivAt
    have hcomp := (hg.comp_hasFDerivAt w (u ⟨0, hm⟩).hasFDerivAt).fderiv
    rw [hfun, hcomp]
    change deriv g1 (u ⟨0, hm⟩ w) * (u ⟨0, hm⟩) (basisVector k) = _
    rw [hu_apply, hu_basis]
  have hdr (r : Fin (m + 1)) (hr : 2 ≤ r.val) (k : Fin m) :
      fderiv ℝ (cylindricalMap hm C) w (basisVector k) r = C.Q ⟨r.val - 1, by omega⟩ k := by
    rw [hproj_eq]
    have hfun : (fun z => cylindricalMap hm C z r) = u ⟨r.val - 1, by omega⟩ := by
      funext z
      have h0 : r ≠ 0 := fun h => by subst h; simp at hr
      have h1 : r.val ≠ 1 := by omega
      simp [cylindricalMap, h0, h1, hu_apply]
    rw [hfun, (u ⟨r.val - 1, by omega⟩).hasFDerivAt.fderiv]
    exact hu_basis ⟨r.val - 1, by omega⟩ k
  funext i j
  change (∑ r : Fin (m + 1),
    fderiv ℝ (cylindricalMap hm C) w (basisVector i) r *
    fderiv ℝ (cylindricalMap hm C) w (basisVector j) r) = Torus.flatMetric m i j
  cases m with
  | zero => omega
  | succ m' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1eq : (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ := rfl
    rw [hd0 i, hd0 j, h1eq, hd1 i, hd1 j]
    have htail : (∑ x : Fin m',
        fderiv ℝ (cylindricalMap hm C) w (basisVector i) x.succ.succ *
        fderiv ℝ (cylindricalMap hm C) w (basisVector j) x.succ.succ) =
        ∑ x : Fin m', C.Q x.succ i * C.Q x.succ j := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hdr x.succ.succ (by simp [Fin.succ]) i, hdr x.succ.succ (by simp [Fin.succ]) j]
      simp [Fin.succ]
    rw [htail]
    have hus := C.unitSpeed ((C.Q *ᵥ w) 0)
    have hqij : (∑ a : Fin (m' + 1), C.Q a i * C.Q a j) = Torus.flatMetric (m' + 1) i j := by
      have h := congrFun (congrFun C.ortho i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Torus.flatMetric] using h
    rw [← hqij, Fin.sum_univ_succ]
    change (deriv (fun t => C.γ t 0) ((C.Q *ᵥ w) 0) * C.Q 0 i) *
        (deriv (fun t => C.γ t 0) ((C.Q *ᵥ w) 0) * C.Q 0 j) +
      ((deriv (fun t => C.γ t 1) ((C.Q *ᵥ w) 0) * C.Q 0 i) *
        (deriv (fun t => C.γ t 1) ((C.Q *ᵥ w) 0) * C.Q 0 j) +
        ∑ x : Fin m', C.Q x.succ i * C.Q x.succ j) =
      C.Q 0 i * C.Q 0 j + ∑ x : Fin m', C.Q x.succ i * C.Q x.succ j
    have hfactor :
        (deriv (fun t => C.γ t 0) ((C.Q *ᵥ w) 0) * C.Q 0 i) *
          (deriv (fun t => C.γ t 0) ((C.Q *ᵥ w) 0) * C.Q 0 j) +
        (deriv (fun t => C.γ t 1) ((C.Q *ᵥ w) 0) * C.Q 0 i) *
          (deriv (fun t => C.γ t 1) ((C.Q *ᵥ w) 0) * C.Q 0 j) =
        ((deriv (fun t => C.γ t 0) ((C.Q *ᵥ w) 0)) ^ 2 +
         (deriv (fun t => C.γ t 1) ((C.Q *ᵥ w) 0)) ^ 2) * (C.Q 0 i * C.Q 0 j) := by ring
    rw [← add_assoc, hfactor, hus, one_mul]

/-- Any universal regular flat torus immersion yields a `RegularFlatTorusImmersion`. -/
theorem universalFlatTorus_implies_regularFlatTorus {n q : ℕ} {f₀ : Torus n → R q}
    (h : UniversalRegularFlatTorus n q f₀) : RegularFlatTorusImmersion n q f₀ := by
  obtain ⟨b, hb_coeff, hi, _, hsm, hflat, hdom⟩ := h
  obtain ⟨A, hA⟩ := Plan.of_multiplier hi
  refine ⟨hsm, hflat, Expr.budget A b, fromPlan hA, ?_⟩
  intro c x hx
  have hw1 : Expr.weight b ≤ Expr.budget A b := le_max_left _ _
  have hw2 : Expr.weight b ≤ limit n := weight_le_of_mem_coeffs hb_coeff
  change denom b (Expr.budget A b) (jet (Expr.budget A b) (localMap f₀ c) x) ≠ 0
  rw [denom_eq_of_weight hw1 hw2]
  exact hdom c x hx

-- ============================================================================
-- 4. Audit of Goal 3 Definitions: Conformal Metric, Variations, Openness, Gromov 75
-- ============================================================================

section ConformalAudit

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

/-- `same (conformalMetric f u) g` is equivalent to the exact conformal equation
`f*δ = e^{2u} g` at every chart point. -/
theorem conformalMetric_iff_exp_eq (f : M → R q) (u : M → ℝ) (g : Tensors n M) :
    same (conformalMetric f u) g ↔
      ∀ c : Chart n M, ∀ x ∈ c.val.target,
        metric f c x = Real.exp (2 * u (c.val.symm x)) • g c x := by
  constructor
  · intro h c x hx
    have he := h c hx
    change Real.exp (-2 * u (c.val.symm x)) • metric f c x = g c x at he
    rw [← he, smul_smul, ← Real.exp_add]
    have h0 : 2 * u (c.val.symm x) + -2 * u (c.val.symm x) = 0 := by ring
    rw [h0, Real.exp_zero, one_smul]
  · intro h c x hx
    change Real.exp (-2 * u (c.val.symm x)) • metric f c x = g c x
    rw [h c x hx, smul_smul, ← Real.exp_add]
    have h0 : -2 * u (c.val.symm x) + 2 * u (c.val.symm x) = 0 := by ring
    rw [h0, Real.exp_zero, one_smul]

/-- For smooth `f` and smooth `u`, `conformalMetric f u` is a `SmoothTensor`. -/
theorem conformalMetric_smoothTensor [IsManifold 𝓘(ℝ, R n) ∞ M]
    {f : M → R q} {u : M → ℝ} (hf : SmoothMap n f) (hu : SmoothScalar n u) :
    SmoothTensor (conformalMetric (n := n) f u) := by
  have hm := metric_tensor (n := n) hf
  refine ⟨fun c => ?_, fun c x hx i j => ?_, fun c d x hx hd i j => ?_⟩
  · have huc : ContDiffOn ℝ ∞ (u ∘ c.val.symm) c.val.target :=
      (onPatch_iff c.val.open_target _).mp (hu c)
    have hexp : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * (u ∘ c.val.symm) y)) c.val.target :=
      Real.contDiff_exp.comp_contDiffOn ((contDiffOn_const (c := (-2 : ℝ))).mul huc)
    exact hexp.smul (hm.1 c)
  · simp only [conformalMetric, Pi.smul_apply, smul_eq_mul, hm.2.1 c x hx i j]
  · simp only [conformalMetric, Pi.smul_apply, smul_eq_mul, d.val.left_inv hd,
      hm.2.2 c d x hx hd i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exact Mathlib first variation of `conformalMetric (f + t • V) (u + t • σ)` at `t = 0`:
verifies `conformalLinearized` is the true scalar derivative without assuming it. -/
theorem conformal_first_variation {f V : M → R q} {u σ : M → ℝ}
    (hf : SmoothMap n f) (hV : SmoothMap n V)
    {c : Chart n M} {x : R n} (hx : x ∈ c.val.target) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => conformalMetric (f + t • V) (u + t • σ) c x i j)
      (conformalLinearized f V u σ c x i j) 0 := by
  let p := c.val.symm x
  let a := metric f c x i j
  let b := linearized f V c x i j
  let e := metric V c x i j
  have ht := hasDerivAt_id' (0 : ℝ)
  have hmet : HasDerivAt (fun t : ℝ => metric (f + t • V) c x i j) b 0 := by
    have he : HasDerivAt (fun t : ℝ => a + t * b + t * t * e) b 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
        ((ht.fun_mul ht).mul_const e)
    apply he.congr_of_eventuallyEq
    filter_upwards with t
    have hS : SmoothMap n (t • V) := fun d => (hV d).const_smul t
    have hD (k : Fin n) : partialMap (t • V) c x k = t • partialMap V c x k := by
      unfold partialMap
      rw [show localMap (t • V) c = t • localMap V c from rfl,
        fderiv_const_smul ((patch_of_map hV c ⟨_, hx⟩).differentiableAt (by simp))]
      rfl
    rw [metric_sum hf hS hx]
    simp only [a, b, e, metric, linearized, hD, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-2 * (u p + t * σ p)))
      (Real.exp (-2 * u p) * (-2 * σ p)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -2 * (u p + t * σ p)) (-2 * σ p) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (u p)).fun_add (ht.mul_const (σ p))).const_mul (-2)
    simpa [mul_zero, add_zero] using hlin.exp
  have hprod := hexp.mul hmet
  have heq_fn : (fun t : ℝ => conformalMetric (f + t • V) (u + t • σ) c x i j) =
      fun t => Real.exp (-2 * (u p + t * σ p)) * metric (f + t • V) c x i j := by
    funext t
    simp [conformalMetric, p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq_fn]
  have hval : Real.exp (-2 * u p) * (-2 * σ p) * metric (f + (0 : ℝ) • V) c x i j +
      Real.exp (-2 * (u p + 0 * σ p)) * b = conformalLinearized f V u σ c x i j := by
    simp only [zero_smul, add_zero, zero_mul, conformalLinearized, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, b, p]
    ring
  rw [← hval]
  exact hprod

/-- Exact bilinear pullback identity for Gromov 75 (`WeightedPullbackDecomp`):
verifies `g = ∑ ψ_ν^2 f_ν*δ` on arbitrary tangent vectors `v, w` with Mathlib `ContMDiff`. -/
theorem weightedPullbackDecomp_bilinear [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} {p : ℕ} {qs : Fin p → ℕ}
    (h : WeightedPullbackDecomp M g p qs) :
    ∃ (ψ : Fin p → M → ℝ) (f : (ν : Fin p) → M → R (qs ν)),
      (∀ ν, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, ℝ) ∞ (ψ ν)) ∧
      (∀ ν, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R (qs ν)) ∞ (f ν)) ∧
      ∀ c : Chart n M, ∀ x ∈ c.val.target, ∀ v w : R n,
        form (g c x) v w = ∑ ν : Fin p, (ψ ν (c.val.symm x)) ^ 2 *
          ∑ r, fderiv ℝ (localMap (f ν) c) x v r * fderiv ℝ (localMap (f ν) c) x w r := by
  obtain ⟨ψ, f, hψ, hf, hsum⟩ := h
  refine ⟨ψ, f, fun ν => smoothScalar_iff.mp (hψ ν), fun ν => smooth_iff.mp (hf ν), ?_⟩
  intro c x hx v w
  rw [hsum c x hx]
  have hlin : form (∑ ν : Fin p, (ψ ν (c.val.symm x)) ^ 2 • metric (f ν) c x) v w =
      ∑ ν : Fin p, (ψ ν (c.val.symm x)) ^ 2 * form (metric (f ν) c x) v w := by
    change (∑ i, ∑ j, v i * w j *
      (∑ ν : Fin p, (ψ ν (c.val.symm x)) ^ 2 • metric (f ν) c x) i j) = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change _ = (ψ ν (c.val.symm x)) ^ 2 * ∑ i, ∑ j, v i * w j * metric (f ν) c x i j
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlin]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [show metric (f ν) c x = phi (localMap (f ν) c) x from rfl, phi_pullback]

/-- Exact bilinear pullback identity for `LocalWeightedPullbackDecomp` on `ball 0 r`. -/
theorem localWeightedPullbackDecomp_bilinear {g : R n → Mat n} {p : ℕ} {qs : Fin p → ℕ}
    (h : LocalWeightedPullbackDecomp g p qs) :
    ∃ r > 0, ∃ (ψ : Fin p → R n → ℝ) (f : (ν : Fin p) → R n → R (qs ν)),
      (∀ ν, ContDiff ℝ ∞ (ψ ν)) ∧ (∀ ν, ContDiff ℝ ∞ (f ν)) ∧
      ∀ x ∈ ball (0 : R n) r, ∀ v w : R n,
        form (g x) v w = ∑ ν : Fin p, (ψ ν x) ^ 2 *
          ∑ s, fderiv ℝ (f ν) x v s * fderiv ℝ (f ν) x w s := by
  obtain ⟨r, hr, ψ, f, hψ, hf, hsum⟩ := h
  refine ⟨r, hr, ψ, f, hψ, hf, fun x hx v w => ?_⟩
  rw [hsum x hx]
  have hlin : form (∑ ν : Fin p, (ψ ν x) ^ 2 • phi (f ν) x) v w =
      ∑ ν : Fin p, (ψ ν x) ^ 2 * form (phi (f ν) x) v w := by
    change (∑ i, ∑ j, v i * w j *
      (∑ ν : Fin p, (ψ ν x) ^ 2 • phi (f ν) x) i j) = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change _ = (ψ ν x) ^ 2 * ∑ i, ∑ j, v i * w j * phi (f ν) x i j
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlin]
  refine Finset.sum_congr rfl fun ν _ => by rw [phi_pullback]

end ConformalAudit

-- ============================================================================
-- 5. Audit of Whitney Topology for `RelativeGeneric` and `ConformalLocallyOpen`
-- ============================================================================

section WhitneyAudit

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

structure Source (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  val : M → R q
  reg : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ val

structure ScalarSource (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  val : M → ℝ
  reg : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, ℝ) ∞ val

structure Tensor (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  val : Tensors n M
  reg : SmoothTensor val
  off : ∀ d, ∀ u ∉ d.val.target, val d u = 0

lemma close_self {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Window n M) (f : Chart n M → R n → F) : Close w f f := by
  intro i p _
  simpa only [sub_self, norm_zero] using w.pos i

lemma refine_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : Window n M) :
    ∃ w : Window n M, ∀ f g : Chart n M → R n → F,
      Close w f g → Close u f g ∧ Close v f g := by
  let e := Equiv.natSumNatEquivNat.symm
  let C := Sum.elim u.chart v.chart
  let K := Sum.elim u.K v.K
  let δ := Sum.elim u.eps v.eps
  have hc : ∀ i, IsCompact (K i) := by rintro (i | i); exact u.compact i; exact v.compact i
  have hi : ∀ i, K i ⊆ (C i).val.source := by rintro (i | i); exact u.inside i; exact v.inside i
  have hp : ∀ i, 0 < δ i := by rintro (i | i); exact u.pos i; exact v.pos i
  let k := max u.order v.order
  let w : Window n M := ⟨k, C ∘ e, K ∘ e, fun i => hc _, fun i => hi _,
    (u.localFinite.sumElim v.localFinite).comp_injective e.injective, δ ∘ e, fun i => hp _⟩
  refine ⟨w, ?_⟩
  intro f g h
  have h' (i : ℕ ⊕ ℕ) (p : M) (hpi : p ∈ K i) (a : ℕ) (ha : a ≤ k) :
      ‖jet a (f (C i)) ((C i).val p) - jet a (g (C i)) ((C i).val p)‖ < δ i := by
    have H := h (e.symm i) p
    simp only [w, Function.comp_apply, Equiv.apply_symm_apply] at H
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg
      (jet k (f (C i)) ((C i).val p) - jet k (g (C i)) ((C i).val p)))).mpr ?_ |>.trans_lt (H hpi)
    intro j
    exact norm_le_pi_norm (jet k (f (C i)) ((C i).val p) -
      jet k (g (C i)) ((C i).val p)) ⟨j.val, by omega⟩
  exact ⟨fun i p hp => h' (.inl i) p hp _ (le_max_left _ _),
    fun i p hp => h' (.inr i) p hp _ (le_max_right _ _)⟩

lemma recenter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Chart n M → R n → F} (w : Window n M) (h : Close w f g)
    (hf : ∀ d, ContDiffOn ℝ ∞ (f d) d.val.target)
    (hg : ∀ d, ContDiffOn ℝ ∞ (g d) d.val.target) :
    ∃ v : Window n M, ∀ u, Close v g u → Close w f u := by
  let D (i : ℕ) (p : M) := ‖jet w.order (f (w.chart i)) ((w.chart i).val p) -
    jet w.order (g (w.chart i)) ((w.chart i).val p)‖
  have margin (i : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ p ∈ w.K i, D i p + t ≤ w.eps i := by
    by_cases hK : (w.K i).Nonempty
    · have hd : ContinuousOn (D i) (w.K i) := by
        intro p hp
        have hcp := w.inside i hp
        have hu := (w.chart i).val.open_target.mem_nhds ((w.chart i).val.map_source hcp)
        exact (((jet_smooth ((hf _).contDiffAt hu) w.order).continuousAt.sub
          (jet_smooth ((hg _).contDiffAt hu) w.order).continuousAt).norm.comp
            ((w.chart i).val.continuousAt hcp)).continuousWithinAt
      obtain ⟨p, hp, hm⟩ := (w.compact i).exists_isMaxOn hK hd
      refine ⟨_, sub_pos.mpr (h i p hp), fun y hy => ?_⟩
      change D i y + (w.eps i - D i p) ≤ w.eps i
      linarith [show D i y ≤ D i p from hm hy]
    exact ⟨1, one_pos, fun p hp => (hK ⟨p, hp⟩).elim⟩
  choose δ hδ hm using margin
  refine ⟨{ w with eps := δ, pos := hδ }, ?_⟩
  intro u hu i p hp
  rw [← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle _ (jet w.order (g (w.chart i)) ((w.chart i).val p)) _)
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_lt_add_right (hu i p hp) _).trans_le (hm i p hp)

def clean (h : Tensors n M) : Tensors n M := fun d => d.val.target.indicator (h d)

lemma clean_on (h : Tensors n M) : same (clean h) h :=
  fun _ _ hx => Set.indicator_of_mem hx _

lemma same_jet {g h : Tensors n M} (e : same g h) (k : ℕ) {c : Chart n M} {x : R n}
    (hx : x ∈ c.val.target) : jet k (g c) x = jet k (h c) x := by
  have he : g c =ᶠ[𝓝 x] h c := (e c).eventuallyEq_of_mem (c.val.open_target.mem_nhds hx)
  exact funext fun i => (he.iteratedFDeriv ℝ i.val).eq_of_nhds

lemma close_transport {g g' h h' : Tensors n M} (a : same g g') (b : same h h')
    (w : Window n M) : Close w g h ↔ Close w g' h' := by
  unfold Close
  refine forall_congr' fun i => forall_congr' fun p => forall_congr' fun hp => ?_
  have hx := (w.chart i).val.map_source (w.inside i hp)
  rw [same_jet a w.order hx, same_jet b w.order hx]

def canon (h : Tensors n M) (H : SmoothTensor h) : Tensor n M := by
  have eq := clean_on h
  refine ⟨clean h, ⟨fun d => (H.1 d).congr (eq d), ?_, ?_⟩, fun d u hu =>
    Set.indicator_of_notMem hu _⟩
  · intro d u hu i j; rw [eq d hu]; exact H.2.1 d u hu i j
  · intro d e u hu he i j; rw [eq d hu, eq e (e.val.map_source he)]; exact H.2.2 d e u hu he i j

lemma tensor_eq {g h : Tensor n M} (e : same g.val h.val) : g = h := by
  have a : g.val = h.val := by
    funext d u
    by_cases hu : u ∈ d.val.target
    · exact e d hu
    · rw [g.off _ _ hu, h.off _ _ hu]
  cases g; cases h; congr

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

@[instance_reducible] def strong {F A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (eval : A → Chart n M → R n → F) : TopologicalSpace A where
  IsOpen S := ∀ X ∈ S, ∃ w : Window n M, ∀ Y, Close w (eval X) (eval Y) → Y ∈ S
  isOpen_univ := by
    obtain ⟨C⟩ := Cover.exists_cover n M
    exact fun _ _ => ⟨C.window 0 (fun _ => 1) (fun _ => one_pos), fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro S T hS hT a ha
    obtain ⟨u, hu⟩ := hS a ha.1
    obtain ⟨v, hv⟩ := hT a ha.2
    obtain ⟨w, hw⟩ := refine_pair (n := n) (M := M) (F := F) u v
    exact ⟨w, fun b hb => ⟨hu b (hw _ _ hb).1, hv b (hw _ _ hb).2⟩⟩
  isOpen_sUnion := by
    rintro S hS a ⟨T, hT, ha⟩
    obtain ⟨w, hw⟩ := hS T hT a ha
    exact ⟨w, fun b hb => mem_sUnion_of_mem (hw b hb) hT⟩

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma window_open {F A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (eval : A → Chart n M → R n → F)
    (hs : ∀ a d, ContDiffOn ℝ ∞ (eval a d) d.val.target) (a : A) (w : Window n M) :
    @IsOpen A (strong eval) {b | Close w (eval a) (eval b)} := by
  intro b hb
  obtain ⟨v, hv⟩ := recenter w hb (hs a) (hs b)
  exact ⟨v, fun _ h => hv _ h⟩

local instance sourceTop : TopologicalSpace (Source n q M) :=
  strong (n := n) (fun f : Source n q M => localMap f.val)
local instance scalarTop : TopologicalSpace (ScalarSource n M) :=
  strong (n := n) (fun u : ScalarSource n M => localScalar u.val)
local instance tensorTop : TopologicalSpace (Tensor n M) :=
  strong (n := n) Tensor.val

def ImmSpace (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Set (Source n q M) := {f | Immersion n f.val}

def inImm {U : Set (M → R q)} (_hsub : ∀ X ∈ U, Immersion n X) :
    Set (ImmSpace n q M) := {f | f.val.val ∈ U}

/-- `RelativeGeneric n U` is equivalent to being open and dense in Mathlib's
subspace topology on the space of smooth immersions `ImmSpace n q M`. -/
theorem relativeGeneric_iff {U : Set (M → R q)} (hsub : ∀ X ∈ U, Immersion n X) :
    RelativeGeneric n U ↔
      IsOpen (inImm (n := n) hsub) ∧ Dense (inImm (n := n) hsub) := by
  constructor
  · intro ⟨_, hopen, hdense⟩
    refine ⟨?_, ?_⟩
    · rw [isOpen_induced_iff]
      let V : Set (Source n q M) :=
        ⋃ (f : {f : Source n q M // f.val ∈ U}),
          {g : Source n q M | Close (hopen f.val.val f.property).choose (localMap f.val.val) (localMap g.val)}
      refine ⟨V, isOpen_iUnion fun f => window_open (n := n)
          (fun g : Source n q M => localMap g.val) (fun g => smooth_iff.mpr g.reg) f.val _, ?_⟩
      ext ⟨g, hg⟩
      simp only [mem_preimage, V, mem_iUnion, mem_ofPred_eq, inImm]
      constructor
      · rintro ⟨⟨f, hf⟩, hclose⟩
        exact (hopen f.val hf).choose_spec g.val hg hclose
      · intro hgU
        exact ⟨⟨g, hgU⟩, close_self _ _⟩
    · exact dense_iff_inter_open.mpr fun V hV ⟨⟨f, hf⟩, hfv⟩ => by
        obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
        obtain ⟨w, hw⟩ := hW f hfv
        obtain ⟨Y, hYU, hYclose⟩ := hdense f.val hf w
        let g : Source n q M := ⟨Y, smooth_iff.mp (hsub Y hYU).1⟩
        exact ⟨⟨g, hsub Y hYU⟩, hw g hYclose, hYU⟩
  · rintro ⟨ho, hd⟩
    refine ⟨hsub, ?_, ?_⟩
    · intro X hX
      obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp ho
      let f : Source n q M := ⟨X, smooth_iff.mp (hsub X hX).1⟩
      have hfV : f ∈ V := by
        have : (⟨f, hsub X hX⟩ : ImmSpace n q M) ∈ (Subtype.val ⁻¹' V) := by
          rw [hEq]; exact hX
        exact this
      obtain ⟨w, hw⟩ := hV f hfV
      refine ⟨w, fun Y hY hclose => ?_⟩
      let g : Source n q M := ⟨Y, smooth_iff.mp hY.1⟩
      have hgV : g ∈ V := hw g hclose
      have : (⟨g, hY⟩ : ImmSpace n q M) ∈ inImm (n := n) hsub := by
        rw [← hEq]; exact hgV
      exact this
    · intro X hX w
      let f : Source n q M := ⟨X, smooth_iff.mp hX.1⟩
      let V : Set (Source n q M) := {g | Close w (localMap X) (localMap g.val)}
      have hV : IsOpen V := window_open (n := n) (fun g : Source n q M => localMap g.val)
        (fun g => smooth_iff.mpr g.reg) f w
      have hS : IsOpen ((Subtype.val : ImmSpace n q M → Source n q M) ⁻¹' V) :=
        hV.preimage continuous_subtypeVal
      obtain ⟨⟨g, hg⟩, hgw, hgU⟩ := dense_iff_inter_open.mp hd _ hS
        ⟨⟨f, hX⟩, close_self w (localMap X)⟩
      exact ⟨g.val, hgU, hgw⟩

/-- The nonlinear conformal metric-inducing map `(f, u) ↦ e^{-2u} f*δ` into
`Tensor n M`. -/
def Ψ (f : Source n q M) (u : ScalarSource n M) : Tensor n M :=
  canon (conformalMetric f.val u.val)
    (conformalMetric_smoothTensor (smooth_iff.mpr f.reg) (smoothScalar_iff.mpr u.reg))

def confMapsIn (U : Set (M → R q)) : Set (Source n q M) := {f | f.val ∈ U}

/-- `ConformalLocallyOpen n U` is equivalent to Mathlib's `IsOpenMap` for the
conformal metric map `(f, u) ↦ e^{-2u} f*δ` on `confMapsIn U × ScalarSource n M`
equipped with the product strong Whitney topology! -/
theorem conformalLocallyOpen_iff_isOpenMap {U : Set (M → R q)}
    (hsub : ∀ X ∈ U, Immersion n X) :
    ConformalLocallyOpen n U ↔
      IsOpenMap (fun p : confMapsIn (n := n) U × ScalarSource n M => Ψ p.1.val p.2) := by
  constructor
  · intro loc S hs
    rintro _ ⟨⟨⟨f, hfU⟩, u⟩, hmem, rfl⟩
    obtain ⟨A, B, hA, hB, hfA, huB, hAB⟩ := isOpen_prod_iff.mp hs _ _ hmem
    obtain ⟨V₁, hV₁, hAeq⟩ := isOpen_induced_iff.mp hA
    have hfV₁ : f ∈ V₁ := by
      have : (⟨f, hfU⟩ : confMapsIn (n := n) U) ∈ Subtype.val ⁻¹' V₁ := by rw [hAeq]; exact hfA
      exact this
    obtain ⟨v₁, hv₁⟩ := hV₁ f hfV₁
    obtain ⟨v₂, hv₂⟩ := hB u huB
    obtain ⟨w, hw⟩ := loc f.val hfU u.val (smoothScalar_iff.mpr u.reg) v₁ v₂
    refine ⟨w, fun h hh => ?_⟩
    have hc := (close_transport (clean_on (conformalMetric f.val u.val))
      (show same h.val h.val from fun _ _ _ => rfl) w).mp hh
    obtain ⟨Y, u', hYU, hu', hY1, hu2, he⟩ := hw h.val h.reg hc
    let g : Source n q M := ⟨Y, smooth_iff.mp (hsub Y hYU).1⟩
    let s : ScalarSource n M := ⟨u', smoothScalar_iff.mp hu'⟩
    have hgA : (⟨g, hYU⟩ : confMapsIn (n := n) U) ∈ A := by
      rw [← hAeq]; exact hv₁ g hY1
    have hsB : s ∈ B := hv₂ s hu2
    refine ⟨(⟨g, hYU⟩, s), hAB ⟨hgA, hsB⟩, tensor_eq ?_⟩
    exact fun d _ hx => (clean_on (conformalMetric Y u') d hx).trans (he d hx)
  · intro ho X hX u hu v₁ v₂
    let f : Source n q M := ⟨X, smooth_iff.mp (hsub X hX).1⟩
    let s : ScalarSource n M := ⟨u, smoothScalar_iff.mp hu⟩
    let V₁ : Set (Source n q M) := {g | Close v₁ (localMap X) (localMap g.val)}
    let V₂ : Set (ScalarSource n M) := {t | Close v₂ (localScalar u) (localScalar t.val)}
    have hV₁ : IsOpen V₁ := window_open (n := n) (fun g : Source n q M => localMap g.val)
      (fun g => smooth_iff.mpr g.reg) f v₁
    have hV₂ : IsOpen V₂ := window_open (n := n) (fun t : ScalarSource n M => localScalar t.val)
      (fun t d => (onPatch_iff d.val.open_target _).mp (smoothScalar_iff.mpr t.reg d)) s v₂
    let S : Set (confMapsIn (n := n) U × ScalarSource n M) :=
      ((Subtype.val : confMapsIn (n := n) U → Source n q M) ⁻¹' V₁) ×ˢ V₂
    have hS : IsOpen S := (hV₁.preimage continuous_subtypeVal).prod hV₂
    obtain ⟨w, hw⟩ := ho S hS (Ψ f s)
      ⟨(⟨f, hX⟩, s), ⟨close_self v₁ (localMap X), close_self v₂ (localScalar u)⟩, rfl⟩
    refine ⟨w, fun h hh hc => ?_⟩
    obtain ⟨⟨⟨g, hgU⟩, t⟩, ⟨hg1, ht2⟩, he⟩ := hw (canon h hh)
      ((close_transport (clean_on (conformalMetric X u)) (clean_on h) w).mpr hc)
    refine ⟨g.val, t.val, hgU, smoothScalar_iff.mpr t.reg, hg1, ht2, ?_⟩
    intro d x hx
    have hval := congrArg (fun z : Tensor n M => z.val d x) he
    exact (clean_on (conformalMetric g.val t.val) d hx).symm.trans (hval.trans (clean_on h d hx))

/-- Smooth symmetric tensor fields as an `ℝ`-submodule of `Tensors n M`. -/
def fields (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Submodule ℝ (Tensors n M) where
  carrier := {h | SmoothTensor h}
  zero_mem' := ⟨fun _ => contDiffOn_const, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' := by
    intro h k hh hk
    refine ⟨fun d => (hh.1 d).add (hk.1 d), fun d u hu i j => ?_, fun d e u hu he i j => ?_⟩
    · simp only [Pi.add_apply, hh.2.1 d u hu i j, hk.2.1 d u hu i j]
    · simp only [Pi.add_apply, hh.2.2 d e u hu he i j, hk.2.2 d e u hu he i j, mul_add,
        Finset.sum_add_distrib]
  smul_mem' := by
    intro a h hh
    refine ⟨fun d => (hh.1 d).const_smul a, fun d u hu i j => ?_, fun d e u hu he i j => ?_⟩
    · simp only [Pi.smul_apply, hh.2.1 d u hu i j]
    · simp only [Pi.smul_apply, smul_eq_mul, hh.2.2 d e u hu he i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Explicit family of genuine `ℝ`-linear conformal right-inverse operators
`P f : fields n M →ₗ[ℝ] (M → R q) × (M → ℝ)` solving the genuine Mathlib
scalar directional derivative equation at `t = 0`. -/
def ConformalDifferentialInverse (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {q : ℕ} (U : Set (M → R q)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Set (Inputs n q a))
    (r : Chart n M → ConfRule n q a b)
    (P : U → (fields n M →ₗ[ℝ] ((M → R q) × (M → ℝ)))),
    (∀ d, IsOpen (Ω d) ∧ ContDiffOn ℝ ∞ (r d) (Ω d)) ∧
    (∀ f : U, ∀ d, ∀ u ∈ d.val.target, (u, jet a (localMap f.val d) u) ∈ Ω d) ∧
    ∀ (f : U) (h : fields n M),
      ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (P f h).1 ∧
      ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, ℝ) ∞ (P f h).2 ∧
      ∀ d : Chart n M, ∀ u ∈ d.val.target,
        (localMap (P f h).1 d u, localScalar (P f h).2 d u) =
          r d (u, jet a (localMap f.val d) u) (jet b (h.val d) u) ∧
        ∀ i j, HasDerivAt
          (fun t : ℝ => conformalMetric (f.val + t • (P f h).1) (0 + t • (P f h).2) d u i j)
          (h.val d u i j) 0

def confReadAt {a b : ℕ} (r : Chart n M → ConfRule n q a b) (X : M → R q)
    (p : M) (h : fields n M) : R q × ℝ :=
  let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
  r d (d.val p, jet a (localMap X d) (d.val p)) (jet b (h.val d) (d.val p))

def confOperator {a b : ℕ} (r : Chart n M → ConfRule n q a b) (X : M → R q) :
    fields n M →ₗ[ℝ] ((M → R q) × (M → ℝ)) where
  toFun h := (fun p => (confReadAt r X p h).1, fun p => (confReadAt r X p h).2)
  map_add' h k := by
    have hpt (p : M) : confReadAt r X p (h + k) = confReadAt r X p h + confReadAt r X p k := by
      let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
      have hu := d.val.open_target.mem_nhds (d.val.map_source (mem_chart_source _ _))
      let L := r d (d.val p, jet a (localMap X d) (d.val p))
      change L (jet b (h.val d + k.val d) (d.val p)) =
        L (jet b (h.val d) (d.val p)) + L (jet b (k.val d) (d.val p))
      rw [Nash.jet_add (((show SmoothTensor h.val from h.property).1 d).contDiffAt hu)
        (((show SmoothTensor k.val from k.property).1 d).contDiffAt hu), map_add]
    exact Prod.ext (funext fun p => congrArg Prod.fst (hpt p))
      (funext fun p => congrArg Prod.snd (hpt p))
  map_smul' t h := by
    have hpt (p : M) : confReadAt r X p (t • h) = t • confReadAt r X p h := by
      let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
      have hu := d.val.open_target.mem_nhds (d.val.map_source (mem_chart_source _ _))
      have hc := ((show SmoothTensor h.val from h.property).1 d).contDiffAt hu
      let L := r d (d.val p, jet a (localMap X d) (d.val p))
      change L (jet b (t • h.val d) (d.val p)) = t • L (jet b (h.val d) (d.val p))
      rw [← map_smul]
      exact congrArg L (funext fun _ => iteratedFDeriv_const_smul_apply (hc.of_le (by simp)))
    exact Prod.ext (funext fun p => congrArg Prod.fst (hpt p))
      (funext fun p => congrArg Prod.snd (hpt p))

omit [Nonempty M] [T2Space M] [SecondCountableTopology M] in
/-- `ConformalInfinitesimal n U` is equivalent to an explicit family of genuine
`ℝ`-linear differential right-inverse operators solving the true Mathlib
`HasDerivAt` directional derivative equation! -/
theorem conformalInfinitesimal_iff {U : Set (M → R q)} (hsub : ∀ X ∈ U, Immersion n X) :
    ConformalInfinitesimal n U ↔ ConformalDifferentialInverse n U := by
  constructor
  · rintro ⟨a, b, Ω, r, hr, hΩ, H⟩
    refine ⟨a, b, Ω, r, fun f => confOperator r f.val, hr, fun f => hΩ _ f.property, ?_⟩
    intro f h
    obtain ⟨V, σ, hV, hσ, heq, hrule⟩ := H f.val f.property h.val h.property
    have eq1 : (confOperator r f.val h).1 = V := by
      funext p
      let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
      have hp : p ∈ d.val.source := mem_chart_source _ _
      have hrp := congrArg Prod.fst (hrule d _ (d.val.map_source hp))
      exact hrp.symm.trans (congrArg V (d.val.left_inv hp))
    have eq2 : (confOperator r f.val h).2 = σ := by
      funext p
      let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
      have hp : p ∈ d.val.source := mem_chart_source _ _
      have hrp := congrArg Prod.snd (hrule d _ (d.val.map_source hp))
      exact hrp.symm.trans (congrArg σ (d.val.left_inv hp))
    rw [eq1, eq2]
    refine ⟨smooth_iff.mp hV, smoothScalar_iff.mp hσ, fun d u hu => ⟨hrule d u hu, ?_⟩⟩
    intro i j
    rw [← heq d hu]
    exact conformal_first_variation (hsub _ f.property).1 hV hu i j
  · rintro ⟨a, b, Ω, r, P, hr, hΩ, H⟩
    refine ⟨a, b, Ω, r, hr, fun X hX => hΩ ⟨X, hX⟩, ?_⟩
    intro X hX h hh
    obtain ⟨hV, hσ, hpt⟩ := H ⟨X, hX⟩ ⟨h, hh⟩
    refine ⟨(P ⟨X, hX⟩ ⟨h, hh⟩).1, (P ⟨X, hX⟩ ⟨h, hh⟩).2,
      smooth_iff.mpr hV, smoothScalar_iff.mpr hσ, ?_, fun d u hu => (hpt d u hu).1⟩
    intro d u hu
    funext i j
    exact (conformal_first_variation (hsub X hX).1 (smooth_iff.mpr hV) hu i j).unique
      ((hpt d u hu).2 i j)

theorem symmetricGermAt_iff_reg {n : ℕ} {g : R n → Mat n} {x₀ : R n} :
    SymmetricGermAt g x₀ ↔ Reg g x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ i j, g x i j = g x j i := by
  constructor
  · rintro ⟨⟨U, hU, hx₀, hgU⟩, hsymm⟩
    exact ⟨(hU.eventually_mem hx₀).mono fun z hz => hgU.contDiffAt (hU.mem_nhds hz), hsymm⟩
  · rintro ⟨hreg, hsymm⟩
    exact ⟨hreg.openSet, hsymm⟩

end WhitneyAudit

end LocalDecompStatementAudit
end

#print axioms LocalDecompStatementAudit.flatMetric_bilinear
#print axioms LocalDecompStatementAudit.flatMetric_posDef
#print axioms LocalDecompStatementAudit.torus_expMap_smooth
#print axioms LocalDecompStatementAudit.torus_smooth_iff_lift
#print axioms LocalDecompStatementAudit.torus_lift_periodic
#print axioms LocalDecompStatementAudit.torus_coord_contMDiff_circle
#print axioms LocalDecompStatementAudit.circle_to_torus1_contMDiff
#print axioms LocalDecompStatementAudit.flatTorusMetric_stdChart
#print axioms LocalDecompStatementAudit.clifford_immersion
#print axioms LocalDecompStatementAudit.flatTorusMetric_smoothTensor
#print axioms LocalDecompStatementAudit.universalFlatGerm_implies_regularFlatGerm
#print axioms LocalDecompStatementAudit.localIsometricEmbedding_mathlib
#print axioms LocalDecompStatementAudit.pseudoPhi_euclidean
#print axioms LocalDecompStatementAudit.pseudoPhi_pullback
#print axioms LocalDecompStatementAudit.no_euclidean_indefinite
#print axioms LocalDecompStatementAudit.adjointOp_green_identity
#print axioms LocalDecompStatementAudit.cylindricalMap_isometric
#print axioms LocalDecompStatementAudit.universalFlatTorus_implies_regularFlatTorus
#print axioms LocalDecompStatementAudit.smoothScalar_iff
#print axioms LocalDecompStatementAudit.conformalMetric_iff_exp_eq
#print axioms LocalDecompStatementAudit.conformalMetric_smoothTensor
#print axioms LocalDecompStatementAudit.conformal_first_variation
#print axioms LocalDecompStatementAudit.weightedPullbackDecomp_bilinear
#print axioms LocalDecompStatementAudit.localWeightedPullbackDecomp_bilinear
#print axioms LocalDecompStatementAudit.relativeGeneric_iff
#print axioms LocalDecompStatementAudit.conformalLocallyOpen_iff_isOpenMap
#print axioms LocalDecompStatementAudit.conformalInfinitesimal_iff
#print axioms LocalDecompStatementAudit.symmetricGermAt_iff_reg
