module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ym_mass_gap.continuum_target.short_distance
public import ym_mass_gap.quantum_rigidity.su_n_algebra

/-! Classical gauge tensor labels and their place in the local field filtration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped ContDiff
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget

namespace YMMassGap.QuantumRigidity.ContinuumGTGMaster

attribute [local instance] ContinuumTarget.Gauge.group

/-- For every `g : Gauge`, `g.Ad 1` is the identity on `Vec g.d`. -/
theorem gauge_ad_one (g : Gauge) (v : Vec g.d) : g.Ad 1 v = v := by
  have h := g.action 1 1 v
  rw [one_mul] at h
  exact (g.Ad 1).injective h.symm

/-- For every `g : Gauge`, `g.Ad u⁻¹` is the left inverse of `g.Ad u`. -/
theorem gauge_ad_inv (g : Gauge) (u : g.G) (v : Vec g.d) : g.Ad u⁻¹ (g.Ad u v) = v := by
  rw [← g.action u⁻¹ u v, inv_mul_cancel, gauge_ad_one]

/-- Differentiate conjugation to transport the Lie bracket. -/
theorem gauge_ad_bracket (g : Gauge) (u : g.G) (v w : Vec g.d) :
    g.Ad u (g.alg.bracket v w) = g.alg.bracket (g.Ad u v) (g.Ad u w) := by
  let A := (g.Ad u).toLinearMap.toContinuousLinearMap
  have h1 : HasDerivAt (fun t : ℝ => g.Ad u (g.Ad (g.Exp (t • v)) w))
      (g.Ad u (g.alg.bracket v w)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (g.tangent v w)
  have h2 : HasDerivAt (fun t : ℝ => g.Ad (g.Exp (t • g.Ad u v)) (g.Ad u w))
      (g.alg.bracket (g.Ad u v) (g.Ad u w)) 0 :=
    g.tangent (g.Ad u v) (g.Ad u w)
  have hfun : (fun t : ℝ => g.Ad (g.Exp (t • g.Ad u v)) (g.Ad u w)) =
      fun t : ℝ => g.Ad u (g.Ad (g.Exp (t • v)) w) := by
    funext t
    rw [← (g.Ad u).map_smul t v, g.conjugation u (t • v), g.action, g.action, gauge_ad_inv]
  rw [hfun] at h2
  exact h1.unique h2

/-- Bilinear coordinate expansion of `L.bracket X Y b` in the standard basis `eVec`. -/
private theorem bracket_coord_expand {d : ℕ} (L : MetricLieAlg d) (X Y : Vec d) (b : Fin d) :
    L.bracket X Y b =
      ∑ a : Fin d, ∑ c : Fin d, (L.bracket (eVec a) (eVec c) b) * (X a * Y c) := by
  have hX : X = ∑ a : Fin d, X a • eVec a := by
    funext i; simp [eVec, Pi.single_apply]
  have hY : Y = ∑ c : Fin d, Y c • eVec c := by
    funext i; simp [eVec, Pi.single_apply]
  conv_lhs => rw [hX, hY, L.bracket_sum_left]
  simp only [L.bracket_smul_left, L.bracket_sum_right, L.bracket_smul_right,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Each coordinate `[F_{i₁j₁}, F_{i₂j₂}]_b` is a dimension-4 differential polynomial on `g.Jet`. -/
theorem poly_bracket_coord (g : Gauge) (i₁ j₁ i₂ j₂ : Index) (b : Fin g.d) :
    g.Poly 4 (fun J => g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂) b) := by
  have heq : (fun J : g.Jet => g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂) b) =
      fun J => ∑ a : Fin g.d, ∑ c : Fin g.d,
        (g.alg.bracket (eVec a) (eVec c) b) *
          (J 0 Fin.elim0 i₁ j₁ a * J 0 Fin.elim0 i₂ j₂ c) := by
    funext J; exact bracket_coord_expand g.alg _ _ b
  rw [heq]
  refine g.poly_sum Finset.univ _ fun a => g.poly_sum Finset.univ _ fun c => ?_
  have hm : g.Poly (0 + (2 + 2)) (fun J => (g.alg.bracket (eVec a) (eVec c) b) *
      (J 0 Fin.elim0 i₁ j₁ a * J 0 Fin.elim0 i₂ j₂ c)) :=
    Gauge.Poly.mul (Gauge.Poly.const _)
      (Gauge.Poly.mul (Gauge.Poly.slot Fin.elim0 i₁ j₁ a) (Gauge.Poly.slot Fin.elim0 i₂ j₂ c))
  simpa using hm

/-- **Native Continuum GTG Cubic Bianchi Tensor Label (`dim = 6`)**:
For every compact simple `g : Gauge`, `⟨[F_{i₁j₁}, F_{i₂j₂}], F_{i₃j₃}⟩` is a genuine
gauge-invariant continuum `g.Label` of engineering dimension `6` (the continuum limit of
Strassen's cubic structure-constant tensor `Ĉ_{3,N}`). -/
def gtgCubicBianchiLabel (g : Gauge) (i₁ j₁ i₂ j₂ i₃ j₃ : Index) : g.Label where
  dim := 6
  val := fun J =>
    euclInner (g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂)) (J 0 Fin.elim0 i₃ j₃)
  poly := by
    refine g.poly_sum Finset.univ (fun b J =>
      g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂) b * J 0 Fin.elim0 i₃ j₃ b) ?_
    intro b
    exact Gauge.Poly.mul (poly_bracket_coord g i₁ j₁ i₂ j₂ b) (Gauge.Poly.slot Fin.elim0 i₃ j₃ b)
  invariant := fun u J => by
    dsimp only [Gauge.rotate]
    rw [← gauge_ad_bracket g u, g.metric u]

theorem gtgCubicBianchiLabel_eval (g : Gauge) (A : YMField 4 g.d) (x : X)
    (i₁ j₁ i₂ j₂ i₃ j₃ : Index) :
    (gtgCubicBianchiLabel g i₁ j₁ i₂ j₂ i₃ j₃).val (g.jet A x) =
      euclInner (g.alg.bracket (ymCurvature g.alg A x i₁ j₁) (ymCurvature g.alg A x i₂ j₂))
        (ymCurvature g.alg A x i₃ j₃) := rfl

/-- **Native Continuum GTG Commutator-Squared Label (`dim = 8`)**:
For every compact simple `g : Gauge`, `‖[F_{i₁j₁}, F_{i₂j₂}]‖²` is a genuine nonnegative
gauge-invariant continuum `g.Label` of engineering dimension `8` (the exact continuum limit of
the lattice GTG commutator `1 - (1/2) Tr(P Q P⁻¹ Q⁻¹)`). -/
def gtgCommutatorLabel (g : Gauge) (i₁ j₁ i₂ j₂ : Index) : g.Label where
  dim := 8
  val := fun J =>
    euclInner (g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂))
      (g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂))
  poly := by
    refine g.poly_sum Finset.univ (fun b J =>
      g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂) b *
      g.alg.bracket (J 0 Fin.elim0 i₁ j₁) (J 0 Fin.elim0 i₂ j₂) b) ?_
    intro b
    exact Gauge.Poly.mul (poly_bracket_coord g i₁ j₁ i₂ j₂ b) (poly_bracket_coord g i₁ j₁ i₂ j₂ b)
  invariant := fun u J => by
    dsimp only [Gauge.rotate]
    rw [← gauge_ad_bracket g u, g.metric u]

theorem gtgCommutatorLabel_eval (g : Gauge) (A : YMField 4 g.d) (x : X) (i₁ j₁ i₂ j₂ : Index) :
    (gtgCommutatorLabel g i₁ j₁ i₂ j₂).val (g.jet A x) =
      euclInner (g.alg.bracket (ymCurvature g.alg A x i₁ j₁) (ymCurvature g.alg A x i₂ j₂))
        (g.alg.bracket (ymCurvature g.alg A x i₁ j₁) (ymCurvature g.alg A x i₂ j₂)) := rfl

theorem gtgCommutatorLabel_nonneg (g : Gauge) (i₁ j₁ i₂ j₂ : Index) (J : g.Jet) :
    0 ≤ (gtgCommutatorLabel g i₁ j₁ i₂ j₂).val J := by
  dsimp only [gtgCommutatorLabel, euclInner]
  exact Finset.sum_nonneg fun (b : Fin g.d) _ => mul_self_nonneg _

/-- Explicit smooth linear 4D connection realizing `F_{01}(0) = v`, `F_{23}(0) = w`, and
`F_{02}(0) = [v, w]` on any metric Lie algebra `L`. -/
def gtgWitnessConnection {d : ℕ} (L : MetricLieAlg d) (v w : Vec d) : YMField 4 d :=
  fun x j =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => x 0 • v
    | ⟨2, _⟩ => x 0 • L.bracket v w
    | ⟨3, _⟩ => x 2 • w

private lemma pderiv_coord_smul {d : ℕ} (i k : Fin 4) (u : Vec d) (x : Vec 4) :
    pderiv i (fun y : Vec 4 => y k • u) x = (if i = k then (1 : ℝ) else 0) • u := by
  unfold pderiv
  let L : Vec 4 →L[ℝ] Vec d := (ContinuousLinearMap.proj (R := ℝ) k).smulRight u
  have hL : (fun y : Vec 4 => y k • u) = L := rfl
  rw [hL, L.fderiv]
  change (eVec i k) • u = _
  simp [eVec, Pi.single_apply, eq_comm]

private lemma pderiv_const_zero {d : ℕ} (i : Fin 4) (x : Vec 4) :
    pderiv i (fun _ : Vec 4 => (0 : Vec d)) x = 0 := by
  unfold pderiv
  simp

/-- A smooth connection on which both gauge invariants are positive. -/
theorem gtg_labels_nontrivial_on_smooth_connection (g : Gauge) :
    ∃ A : YMField 4 g.d, ContDiff ℝ ∞ A ∧
      0 < (gtgCubicBianchiLabel g 0 1 2 3 0 2).val (g.jet A 0) ∧
      0 < (gtgCommutatorLabel g 0 1 2 3).val (g.jet A 0) := by
  obtain ⟨v, w, hne⟩ := g.nonabelian
  let A := gtgWitnessConnection g.alg v w
  have hA0 : ∀ j : Fin 4, A 0 j = 0 := by
    intro j; fin_cases j <;> simp [A, gtgWitnessConnection]
  have hF01 : ymCurvature g.alg A 0 0 1 = v := by
    unfold ymCurvature
    have h1 : (fun y : Vec 4 => A y 1) = fun y => y 0 • v := rfl
    have h2 : (fun y : Vec 4 => A y 0) = fun _ => 0 := rfl
    rw [h1, h2, pderiv_coord_smul, pderiv_const_zero, hA0 0, hA0 1, g.alg.bracket_zero_left]
    simp
  have hF23 : ymCurvature g.alg A 0 2 3 = w := by
    unfold ymCurvature
    have h1 : (fun y : Vec 4 => A y 3) = fun y => y 2 • w := rfl
    have h2 : (fun y : Vec 4 => A y 2) = fun y => y 0 • g.alg.bracket v w := rfl
    rw [h1, h2, pderiv_coord_smul, pderiv_coord_smul, hA0 2, hA0 3, g.alg.bracket_zero_left]
    simp
  have hF02 : ymCurvature g.alg A 0 0 2 = g.alg.bracket v w := by
    unfold ymCurvature
    have h1 : (fun y : Vec 4 => A y 2) = fun y => y 0 • g.alg.bracket v w := rfl
    have h2 : (fun y : Vec 4 => A y 0) = fun _ => 0 := rfl
    rw [h1, h2, pderiv_coord_smul, pderiv_const_zero, hA0 0, hA0 2, g.alg.bracket_zero_left]
    simp
  have hsmooth : ContDiff ℝ ∞ A := by
    rw [contDiff_pi]
    intro j
    fin_cases j
    · exact contDiff_const
    · let L1 : Vec 4 →L[ℝ] Vec g.d := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).smulRight v
      exact L1.contDiff
    · let L2 : Vec 4 →L[ℝ] Vec g.d :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).smulRight (g.alg.bracket v w)
      exact L2.contDiff
    · let L3 : Vec 4 →L[ℝ] Vec g.d := (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).smulRight w
      exact L3.contDiff
  have hpos : 0 < euclInner (g.alg.bracket v w) (g.alg.bracket v w) := by
    have hne_coord : ∃ b : Fin g.d, g.alg.bracket v w b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨b, hb⟩ := hne_coord
    unfold euclInner
    have hle : g.alg.bracket v w b * g.alg.bracket v w b ≤
        ∑ c : Fin g.d, g.alg.bracket v w c * g.alg.bracket v w c :=
      Finset.single_le_sum (fun c _ => mul_self_nonneg _) (Finset.mem_univ b)
    exact lt_of_lt_of_le (mul_self_pos.mpr hb) hle
  refine ⟨A, hsmooth, ?_, ?_⟩
  · rw [gtgCubicBianchiLabel_eval, hF01, hF23, hF02]
    exact hpos
  · rw [gtgCommutatorLabel_eval, hF01, hF23]
    exact hpos

/-- **Abelian `U(1)` Continuum GTG Nullity**:
On Abelian `u1Alg` (`[X, Y] = 0`), both the cubic Bianchi tensor and commutator-squared
expressions vanish identically on EVERY smooth 4D connection `A : YMField 4 1`! -/
theorem abelian_u1_gtg_labels_vanish (A : YMField 4 1) (x : X)
    (i₁ j₁ i₂ j₂ i₃ j₃ : Index) :
    euclInner (u1Alg.bracket (ymCurvature u1Alg A x i₁ j₁) (ymCurvature u1Alg A x i₂ j₂))
      (ymCurvature u1Alg A x i₃ j₃) = 0 ∧
    euclInner (u1Alg.bracket (ymCurvature u1Alg A x i₁ j₁) (ymCurvature u1Alg A x i₂ j₂))
      (u1Alg.bracket (ymCurvature u1Alg A x i₁ j₁) (ymCurvature u1Alg A x i₂ j₂)) = 0 := by
  simp [u1Alg_abelian, euclInner]

/-- The reference spans the cubic and squared commutator labels at dimensions six and eight. -/
theorem gtg_labels_in_canonical_reference (g : Gauge) (R : Reference g)
    (i₁ j₁ i₂ j₂ i₃ j₃ : Index) :
    (∃ c : (d : ℕ) → Fin (R.count d) → ℝ,
      ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        (gtgCubicBianchiLabel g i₁ j₁ i₂ j₂ i₃ j₃).val (g.jet P x) =
          ∑ d ∈ Finset.range 7, ∑ j, c d j * (R.output d j).val (g.jet P x)) ∧
    (∃ c : (d : ℕ) → Fin (R.count d) → ℝ,
      ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        (gtgCommutatorLabel g i₁ j₁ i₂ j₂).val (g.jet P x) =
          ∑ d ∈ Finset.range 9, ∑ j, c d j * (R.output d j).val (g.jet P x)) :=
  ⟨R.span (gtgCubicBianchiLabel g i₁ j₁ i₂ j₂ i₃ j₃),
   R.span (gtgCommutatorLabel g i₁ j₁ i₂ j₂)⟩

end YMMassGap.QuantumRigidity.ContinuumGTGMaster
