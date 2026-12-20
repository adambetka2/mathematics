module

public import gromov.local_decomp.statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
Universal multiplier bridge and explicit 1D flat regular germ (`n = 1, q = 2 = s_1 + 1`):
the unit circle `t ↦ (cos t, sin t)` avoids `denominator.lean`'s universal real denominator
`b(j^{limit 1} f₀) = 0` at every `t ∈ ℝ`, establishing `UniversalRegularFlatGerm 1 2`
and `RegularFlatGerm 1 2`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Metric Set Topology MvPolynomial
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp

-- ============================================================================
-- Universal Multiplier Bridge (reusable for all n, q)
-- ============================================================================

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

lemma word_choose_length {n : ℕ} (a : MI n) :
    (word_exists a).choose.length = deg a := by
  rw [← list_sum_count]
  exact Finset.sum_congr rfl fun i _ => (word_exists a).choose_spec i

lemma weight_le_of_mem_coeffs {n q k : ℕ} {b : RingX n q} (hb : b ∈ coeffs n q k) :
    Expr.weight b ≤ k := by
  apply Finset.sup_le
  intro t ht
  rw [word_choose_length]
  exact (coeffs_iff.mp hb t ht).2

lemma denom_eq_of_weight {n q k₁ k₂ : ℕ} {b : RingX n q}
    (hk₁ : Expr.weight b ≤ k₁) (hk₂ : Expr.weight b ≤ k₂) (f : R n → R q) (x : R n) :
    denom b k₁ (jet k₁ f x) = denom b k₂ (jet k₂ f x) := by
  unfold denom
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro t ht _
  have hlen : (word_exists t.2).choose.length ≤ Expr.weight b :=
    Finset.le_sup (f := fun u : Index n q => (word_exists u.2).choose.length) ht
  have h1 : (word_exists t.2).choose.length ≤ k₁ := hlen.trans hk₁
  have h2 : (word_exists t.2).choose.length ≤ k₂ := hlen.trans hk₂
  simp only [gather, probe, dite_eq_left h1, dite_eq_left h2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousMultilinearMap.apply_apply, jet]

/-- Any multiplier `w ∈ coeffs n q k ∩ ideal n q` with `k ≤ limit n` that is nonzero
at `jet k f x` certifies that `Gromov.Universal.denominator n q (limit n)`'s
universal denominator `b` is nonzero at `jet (limit n) f x`. -/
lemma universal_denom_ne_zero {n q k : ℕ} {w b : RingX n q}
    (hk : k ≤ limit n) (hw_c : w ∈ coeffs n q k) (hw_i : w ∈ ideal n q)
    (hb_prop : ∀ p : Point n q ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit n)))
    (f : R n → R q) (x : R n) (hne : denom w k (jet k f x) ≠ 0) :
    denom b (limit n) (jet (limit n) f x) ≠ 0 := by
  intro hz
  let p : Point n q ℝ := MvPolynomial.aeval (gather (limit n) (jet (limit n) f x))
  have hbad : Bad p (limit n) := (hb_prop p).2.mp hz
  have hw_lim : w ∈ coeffs n q (limit n) := coeff_mono hk hw_c
  have hpw : p w = 0 := (bad_iff p).mp hbad w hw_lim hw_i
  have heq : denom w k (jet k f x) = p w :=
    denom_eq_of_weight (weight_le_of_mem_coeffs hw_c)
      ((weight_le_of_mem_coeffs hw_c).trans hk) f x
  exact hne (heq.trans hpw)

/-- Bridge from `UniversalRegularFlatGerm` to `RegularFlatGerm`. -/
theorem regularFlatGerm_of_universal {n q : ℕ} (h : UniversalRegularFlatGerm n q) :
    RegularFlatGerm n q := by
  obtain ⟨b, hb_coeff, hi, _, f₀, r₀, hr₀, hf₀, hflat, hdom⟩ := h
  obtain ⟨A, hA⟩ := Plan.of_multiplier hi
  refine ⟨f₀, r₀, hr₀, hf₀, hflat, Expr.budget A b, fromPlan hA, ?_⟩
  intro x hx
  have hw1 : Expr.weight b ≤ Expr.budget A b := le_max_left _ _
  have hw2 : Expr.weight b ≤ limit n := weight_le_of_mem_coeffs hb_coeff
  change denom b (Expr.budget A b) (jet (Expr.budget A b) f₀ x) ≠ 0
  rw [denom_eq_of_weight hw1 hw2]
  exact hdom x hx

/-- Evaluating the algebraic total derivative `total q i g` on a smooth map `f`
agrees with the Fréchet partial derivative of `y ↦ denom g L (jet L f y)` along `basisVector i`.
This eliminates all need to compute higher-order jets manually! -/
theorem denom_total {n q k L : ℕ} {f : R n → R q} (hf : ContDiff ℝ ∞ f)
    {g : RingX n q} (hg : g ∈ coeffs n q k) (hL : k + 1 ≤ L) (i : Fin n) (x : R n) :
    denom (total q i g) L (jet L f x) =
      fderiv ℝ (fun y => denom g L (jet L f y)) x (basisVector i) := by
  let p0 : (Set.univ : Set (R n)) := ⟨0, trivial⟩
  let Z : RealChart.Fields p0 q := fields isOpen_univ p0 (fun _ => hf.contDiffAt)
  have hev_g (y : R n) :
      denom g L (jet L f y) = ((Expr.fieldModel isOpen_univ Z).ev g).val ⟨y, trivial⟩ := by
    have hw : Expr.weight g ≤ L := (weight_le_of_mem_coeffs hg).trans (by omega)
    exact (Expr.read_weight (gather_reads isOpen_univ p0 ⟨y, trivial⟩ (fun _ => hf.contDiffAt) L) hw).trans
      (Expr.field_eval isOpen_univ Z g ⟨y, trivial⟩).symm
  have htg : total q i g ∈ coeffs n q (k + 1) := deriv_raises i hg
  have hev_tg :
      denom (total q i g) L (jet L f x) =
        ((Expr.fieldModel isOpen_univ Z).ev (total q i g)).val ⟨x, trivial⟩ := by
    have hw : Expr.weight (total q i g) ≤ L := (weight_le_of_mem_coeffs htg).trans hL
    exact (Expr.read_weight (gather_reads isOpen_univ p0 ⟨x, trivial⟩ (fun _ => hf.contDiffAt) L) hw).trans
      (Expr.field_eval isOpen_univ Z (total q i g) ⟨x, trivial⟩).symm
  rw [hev_tg, ← (Expr.fieldModel isOpen_univ Z).chain i g]
  change RealChart.partialD p0 i ((Expr.fieldModel isOpen_univ Z).ev g).val ⟨x, trivial⟩ = _
  unfold RealChart.partialD
  have hfn : (fun y : R n => ((Expr.fieldModel isOpen_univ Z).ev g).val (RealChart.retract p0 y)) =
      fun y : R n => denom g L (jet L f y) := by
    funext y
    rw [hev_g y]
    simp [RealChart.retract]
  rw [hfn]
  rfl

/-- Helper evaluating a single coordinate `gather k (jet k f x) (r, unitMI i)` for `1 ≤ k`. -/
lemma gather_unitMI {n q k : ℕ} (hk : 1 ≤ k) {f : R n → R q} (hf : ContDiff ℝ ∞ f)
    (x : R n) (r : Fin q) (i : Fin n) :
    gather k (jet k f x) (r, unitMI i) = fderiv ℝ f x (basisVector i) r := by
  let p0 : (Set.univ : Set (R n)) := ⟨0, trivial⟩
  let Z : RealChart.Fields p0 q := fields isOpen_univ p0 (fun _ => hf.contDiffAt)
  have h1 : gather k (jet k f x) (r, unitMI i) = denom (U (n := n) (q := q) r i) k (jet k f x) := by
    simp [denom, U]
  have hw : Expr.weight (U (n := n) (q := q) r i) ≤ k :=
    (weight_le_of_mem_coeffs (first_mem (k := 0) r i)).trans hk
  rw [h1]
  unfold denom
  rw [Expr.read_weight (gather_reads isOpen_univ p0 ⟨x, trivial⟩ (fun _ => hf.contDiffAt) k) hw,
    ← Expr.field_eval isOpen_univ Z (U r i) ⟨x, trivial⟩]
  have hm := RealChart.model_U isOpen_univ (RealChart.underlying Z)
    (fun s => (Z s).property) r i ⟨x, trivial⟩
  change ((Expr.fieldModel isOpen_univ Z).ev (U r i)).val ⟨x, trivial⟩ = _
  rw [show Expr.fieldModel isOpen_univ Z = RealChart.model isOpen_univ (RealChart.underlying Z)
      (fun s => (Z s).property) from rfl, hm]
  unfold RealChart.partialD
  have hfn : (fun y : R n => RealChart.underlying Z r (RealChart.retract p0 y)) =
      fun y : R n => f y r := by
    funext y; simp [RealChart.underlying, Z, fields, RealChart.retract]
  rw [hfn]
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp
    x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector i)) hproj

/-- Helper evaluating `gather k (jet k f x) (r, unitMI j + unitMI i)` for `2 ≤ k`
on a smooth function `f : R n → R q`. -/
lemma gather_pair {n q k : ℕ} (hk : 2 ≤ k) {f : R n → R q} (hf : ContDiff ℝ ∞ f)
    (x : R n) (r : Fin q) (i j : Fin n) :
    gather k (jet k f x) (r, unitMI j + unitMI i) =
      fderiv ℝ (fun y => fderiv ℝ f y (basisVector j) r) x (basisVector i) := by
  have h1 : gather k (jet k f x) (r, unitMI j + unitMI i) =
      denom (total q i (U (n := n) (q := q) r j)) k (jet k f x) := by
    simp [denom, U, total_X]
  rw [h1, denom_total hf (first_mem (k := 0) r j) hk i x]
  have hfn : (fun y : R n => denom (U (n := n) (q := q) r j) k (jet k f y)) =
      fun y : R n => fderiv ℝ f y (basisVector j) r := by
    funext y
    simp only [denom, U, aeval_X]
    exact gather_unitMI (by omega) hf y r j
  rw [hfn]

-- ============================================================================
-- Explicit 1D Wronskian Multiplier and Unit Circle Germ (n = 1, q = 2)
-- ============================================================================

/-- The 1D Wronskian multiplier `W = f₀' f₁'' - f₁' f₀'' ∈ coeffs 1 2 2 ∩ ideal 1 2`. -/
def wronskian1 : RingX 1 2 :=
  U (n := 1) (q := 2) 0 0 * total 2 0 (U 1 0) - U (n := 1) (q := 2) 1 0 * total 2 0 (U 0 0)

lemma wronskian1_mem_coeffs : wronskian1 ∈ coeffs 1 2 2 := by
  unfold wronskian1
  have hU (r : Fin 2) : U (n := 1) (q := 2) r 0 ∈ coeffs 1 2 2 :=
    coeff_mono (by decide : 1 ≤ 2) (first_mem (k := 0) r 0)
  have hH (r : Fin 2) : total 2 0 (U (n := 1) (q := 2) r 0) ∈ coeffs 1 2 2 :=
    deriv_raises (k := 1) 0 (first_mem (k := 0) r 0)
  exact sub_mem (mul_mem (hU 0) (hH 1)) (mul_mem (hU 1) (hH 0))

lemma wronskian1_mem_ideal : wronskian1 ∈ ideal 1 2 := by
  intro d
  have hd : d = Sym2.mk (0 : Fin 1) 0 := by
    rcases d with ⟨i, j⟩
    fin_cases i; fin_cases j; rfl
  subst hd
  have hF (r : Fin 2) :
      F 1 2 r = ((2 : RingX 1 2) * total 2 0 (U r 0)) • valueRow 2 (Sym2.mk (0 : Fin 1) 0) +
        ((2 : RingX 1 2) * U r 0) • next 2 0 (valueRow 2 (Sym2.mk (0 : Fin 1) 0)) := by
    rw [F_div]
    rw [divergence_expansion (rationalTotal 2) (next 2) (next_product 2)]
    simp only [hessian, Fin.sum_univ_one, weighted_mk, ↓reduceIte, map_add, smul_add,
      rationalTotal, Derivation.restrictScalars_apply, two_mul, add_smul]
  have hmem : U (n := 1) (q := 2) 0 0 • F 1 2 1 - U (n := 1) (q := 2) 1 0 • F 1 2 0 ∈
      equations (F 1 2) :=
    (equations (F 1 2)).sub_mem
      ((equations (F 1 2)).smul_mem _ (word_mem (F 1 2) 1 []))
      ((equations (F 1 2)).smul_mem _ (word_mem (F 1 2) 0 []))
  have hcomb :
      U (n := 1) (q := 2) 0 0 • F 1 2 1 - U (n := 1) (q := 2) 1 0 • F 1 2 0 =
        ((2 : RingX 1 2) * wronskian1) • valueRow 2 (Sym2.mk (0 : Fin 1) 0) := by
    rw [hF 1, hF 0]
    simp only [smul_add, smul_smul, wronskian1]
    have h1 : U (n := 1) (q := 2) 0 0 * ((2 : RingX 1 2) * U 1 0) =
        U (n := 1) (q := 2) 1 0 * ((2 : RingX 1 2) * U 0 0) := by ring
    rw [h1, add_sub_add_right_eq_sub, ← sub_smul]
    congr 1
    ring
  rw [hcomb] at hmem
  have hscale := (equations (F 1 2)).smul_mem (C (1 / 2 : ℝ)) hmem
  rw [smul_smul] at hscale
  have hcoef : C (1 / 2 : ℝ) * ((2 : RingX 1 2) * wronskian1) = wronskian1 := by
    have h2 : (2 : RingX 1 2) = C (2 : ℝ) := (map_ofNat C 2).symm
    rw [h2, ← mul_assoc, ← map_mul]
    norm_num
  rwa [hcoef] at hscale

/-- Unit circle immersion `f₀ : ℝ¹ → ℝ²`, `t ↦ (cos t, sin t)`. -/
def circleMap (x : R 1) : R 2 :=
  fun r => if r = 0 then Real.cos (x 0) else Real.sin (x 0)

lemma circleMap_smooth : ContDiff ℝ ∞ circleMap := by
  refine contDiff_pi.mpr fun r => ?_
  unfold circleMap
  split_ifs
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)

lemma circleMap_deriv (x : R 1) :
    fderiv ℝ circleMap x (basisVector 0) 0 = -Real.sin (x 0) ∧
    fderiv ℝ circleMap x (basisVector 0) 1 = Real.cos (x 0) := by
  let p0 : R 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have hp0 : p0 (basisVector 0) = 1 := by simp [p0, basisVector]
  have hd (r : Fin 2) :
      fderiv ℝ circleMap x (basisVector 0) r =
        fderiv ℝ (fun y => circleMap y r) x (basisVector 0) := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) r).hasFDerivAt.comp
      x (circleMap_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L : R 1 →L[ℝ] ℝ => L (basisVector 0)) h1).symm
  constructor
  · rw [hd 0]
    have hfun : (fun y => circleMap y 0) = Real.cos ∘ p0 := by funext y; rfl
    rw [hfun, ((Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt).fderiv]
    change -Real.sin (p0 x) * p0 (basisVector 0) = _
    rw [hp0, mul_one]; rfl
  · rw [hd 1]
    have hfun : (fun y => circleMap y 1) = Real.sin ∘ p0 := by funext y; rfl
    rw [hfun, ((Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt).fderiv]
    change Real.cos (p0 x) * p0 (basisVector 0) = _
    rw [hp0, mul_one]; rfl

lemma circleMap_snd_deriv (x : R 1) :
    fderiv ℝ (fun y => fderiv ℝ circleMap y (basisVector 0) 0) x (basisVector 0) = -Real.cos (x 0) ∧
    fderiv ℝ (fun y => fderiv ℝ circleMap y (basisVector 0) 1) x (basisVector 0) = -Real.sin (x 0) := by
  let p0 : R 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have hp0 : p0 (basisVector 0) = 1 := by simp [p0, basisVector]
  constructor
  · have hfun : (fun y => fderiv ℝ circleMap y (basisVector 0) 0) = (-Real.sin) ∘ p0 := by
      funext y; exact (circleMap_deriv y).1
    rw [hfun, (((Real.hasDerivAt_sin (p0 x)).neg).comp_hasFDerivAt x p0.hasFDerivAt).fderiv]
    change -Real.cos (p0 x) * p0 (basisVector 0) = _
    rw [hp0, mul_one]; rfl
  · have hfun : (fun y => fderiv ℝ circleMap y (basisVector 0) 1) = Real.cos ∘ p0 := by
      funext y; exact (circleMap_deriv y).2
    rw [hfun, ((Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt).fderiv]
    change -Real.sin (p0 x) * p0 (basisVector 0) = _
    rw [hp0, mul_one]; rfl

lemma circleMap_flat (x : R 1) : phi circleMap x = Torus.flatMetric 1 := by
  funext i j
  fin_cases i; fin_cases j
  change (∑ r : Fin 2, fderiv ℝ circleMap x (basisVector 0) r *
    fderiv ℝ circleMap x (basisVector 0) r) = 1
  rw [Fin.sum_univ_two, (circleMap_deriv x).1, (circleMap_deriv x).2]
  nlinarith [Real.sin_sq_add_cos_sq (x 0)]

lemma circleMap_wronskian (x : R 1) :
    denom wronskian1 2 (jet 2 circleMap x) = 1 := by
  unfold denom wronskian1
  simp only [U, total_X, map_sub, map_mul, aeval_X]
  rw [gather_unitMI (by decide : 1 ≤ 2) circleMap_smooth x 0 0,
    gather_unitMI (by decide : 1 ≤ 2) circleMap_smooth x 1 0,
    gather_pair (by decide : 2 ≤ 2) circleMap_smooth x 1 0 0,
    gather_pair (by decide : 2 ≤ 2) circleMap_smooth x 0 0 0,
    (circleMap_deriv x).1, (circleMap_deriv x).2,
    (circleMap_snd_deriv x).1, (circleMap_snd_deriv x).2]
  nlinarith [Real.sin_sq_add_cos_sq (x 0)]

lemma limit_one_ge_two : 2 ≤ limit 1 := by
  unfold limit Universal.start side slots
  decide

/-- Global non-vanishing of `Gromov.Universal.denominator 1 2 (limit 1)` along `circleMap`. -/
theorem circleMap_universal_regular :
    ∃ b ∈ coeffs 1 2 (limit 1), b ∈ ideal 1 2 ∧
      (∀ p : Point 1 2 ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit 1))) ∧
      ∀ x : R 1, denom b (limit 1) (jet (limit 1) circleMap x) ≠ 0 := by
  obtain ⟨b, hb_c, hb_i, hb_p⟩ := denominator 1 2 (limit 1)
  refine ⟨b, hb_c, hb_i, hb_p, fun x => ?_⟩
  exact universal_denom_ne_zero limit_one_ge_two wronskian1_mem_coeffs wronskian1_mem_ideal
    hb_p circleMap x (by rw [circleMap_wronskian]; exact one_ne_zero)

/-- Unconditional 1D universal regular flat germ into `ℝ^2` (`q = s_1 + 1 = 2`). -/
theorem universalRegularFlatGerm_one : UniversalRegularFlatGerm 1 2 := by
  obtain ⟨b, hb_c, hb_i, hb_p, hne⟩ := circleMap_universal_regular
  exact ⟨b, hb_c, hb_i, hb_p, circleMap, 1, one_pos, circleMap_smooth,
    fun x _ => circleMap_flat x, fun x _ => hne x⟩

theorem regularFlatGerm_one : RegularFlatGerm 1 2 :=
  regularFlatGerm_of_universal universalRegularFlatGerm_one

end Gromov.LocalDecomp
end
