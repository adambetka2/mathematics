import Gromov.Physics.YangMills.Prolonged.Statement

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.YangMills
open Gromov.Physics.YangMills.Prolonged

namespace Gromov.Physics.YangMills.Prolonged.StatementAudit

example {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (s r m k : Fin n) :
    ymCurvatureDeriv2 L A x s r m k =
      ymCovDeriv L A (fun y => ymCurvatureDeriv L A y r m k) x s :=
  rfl

example {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) :
    ymGram2 L A x =
      ymGram L A x +
      ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        (L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ *
          L.adMat (ymCurvatureDeriv2 L A x s r m k) :=
  rfl

example {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (ρ : YMGauge n d)
    (x : Vec n) (i : Fin n) (a : Fin d) :
    ymRightInv2 L A ρ x i a = (ymLeftInv2 L A).adj.apply ρ x (i, a) :=
  rfl

example {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) :
    YMProlongedIrreducible L A x ↔ 0 < (ymGram2 L A x).det :=
  ⟨fun h => h.det_pos, fun h => ⟨h⟩⟩

example {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (s r m k i j l : Fin n) (x : Vec n) :
    (ymCurvDeriv2Op L A s r m k).c3 i j l x =
      if i = s then (ymCurvDerivOp L A r m k).c2 j l x else 0 := by
  ext b p
  simp only [ymCurvDeriv2Op, DiffOp3.sub, DiffOp3.add, DiffOp3.neg, DiffOp3.leftMul,
    DiffOp3.ofDiffOp2, DiffOp3.pderivLeftOfDiffOp2, Matrix.mul_zero, neg_zero, add_zero]
  change ((if i = s then (ymCurvDerivOp L A r m k).c2 j l x b p else 0) + 0) = _
  split_ifs <;> simp

private lemma quad_transpose_mul_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w : Vec d) :
    ∑ a : Fin d, ∑ b : Fin d, w a * w b * (Mᵀ * M) a b = euclInner (M *ᵥ w) (M *ᵥ w) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, euclInner, Matrix.mulVec, dotProduct]
  calc
    ∑ a, ∑ b, w a * w b * ∑ c, M c a * M c b
        = ∑ a, ∑ b, ∑ c, (M c a * w a) * (M c b * w b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ a, ∑ c, ∑ b, (M c a * w a) * (M c b * w b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, (M c a * w a) * (M c b * w b) := Finset.sum_comm
    _ = ∑ c, (∑ a, M c a * w a) * (∑ b, M c b * w b) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]

private lemma gram_term_symm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    IsSymm (Mᵀ * M) := fun a b => by
  have htr : (Mᵀ * M)ᵀ = Mᵀ * M := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact congrFun (congrFun htr b) a

private lemma ymGram_symm_audit {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) :
    IsSymm (ymGram L A x) := fun a b => by
  unfold ymGram
  simp only [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact gram_term_symm _ a b
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    exact gram_term_symm _ a b

private lemma ymGram_posSemidef_audit {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (x : Vec n)
    (w : Vec d) : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b := by
  have hterm : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      0 ≤ ∑ a : Fin d, ∑ b : Fin d, w a * w b * (Mᵀ * M) a b := fun M => by
    rw [quad_transpose_mul_self]; exact euclInner_self_nonneg _
  unfold ymGram
  simp only [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  refine add_nonneg ?_ ?_
  · have hswap1 :
        (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
          w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ *
            L.adMat (ymCurvature L A x i j)) a b) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ *
            L.adMat (ymCurvature L A x i j)) a b := by
      calc _ = ∑ a, ∑ i, ∑ b, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ b, ∑ j, _ := Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ j, ∑ b, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm _
  · have hswap :
        (∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          w a * w b * ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ *
            L.adMat (ymCurvatureDeriv L A x k i j)) a b) =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          w a * w b * ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ *
            L.adMat (ymCurvatureDeriv L A x k i j)) a b := by
      calc _ = ∑ a, ∑ k, ∑ b, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ a, ∑ b, ∑ i, ∑ j, _ := Finset.sum_comm
        _ = ∑ k, ∑ a, ∑ i, ∑ b, ∑ j, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ a, ∑ b, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ a, ∑ j, ∑ b, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      hterm _

example {n d : ℕ} (L : MetricLieAlg d) (A : YMField n d) (x : Vec n)
    (hirr : YMInfinitesimallyIrreducible L A x) :
    YMProlongedIrreducible L A x := by
  have hsym1 : IsSymm (ymGram L A x) := ymGram_symm_audit L A x
  have hsym2 : IsSymm (ymGram2 L A x) := fun a b => by
    unfold ymGram2
    simp only [Matrix.add_apply, Matrix.sum_apply]
    rw [hsym1 a b]
    congr 1
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => gram_term_symm _ a b
  have hpd1 : PosDef (ymGram L A x) := by
    intro w hw
    have hnn := ymGram_posSemidef_audit L A x w
    by_contra hle
    have h0 : ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b = 0 := by linarith
    have hGw : ymGram L A x *ᵥ w = 0 := by
      funext c
      have hquad_nonneg : ∀ t : ℝ, 0 ≤ ∑ a : Fin d, ∑ b : Fin d,
          (w a + t * eVec c a) * (w b + t * eVec c b) * ymGram L A x a b := fun t =>
        ymGram_posSemidef_audit L A x (w + t • eVec c)
      have hexp : ∀ t : ℝ,
          ∑ a : Fin d, ∑ b : Fin d, (w a + t * eVec c a) * (w b + t * eVec c b) * ymGram L A x a b =
          2 * t * (ymGram L A x *ᵥ w) c + t ^ 2 * ymGram L A x c c := fun t => by
        have hsplit : ∀ a b : Fin d,
            (w a + t * eVec c a) * (w b + t * eVec c b) * ymGram L A x a b =
            w a * w b * ymGram L A x a b +
            t * (eVec c a * w b * ymGram L A x a b) +
            t * (w a * eVec c b * ymGram L A x a b) +
            t ^ 2 * (eVec c a * eVec c b * ymGram L A x a b) := fun a b => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h0, zero_add]
        have h1 : ∑ a : Fin d, ∑ b : Fin d, eVec c a * w b * ymGram L A x a b =
            (ymGram L A x *ᵥ w) c := by
          rw [Finset.sum_comm]
          simp [eVec, Pi.single_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun b _ => mul_comm _ _
        have h2 : ∑ a : Fin d, ∑ b : Fin d, w a * eVec c b * ymGram L A x a b =
            (ymGram L A x *ᵥ w) c := by
          simp [eVec, Pi.single_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun a _ => by rw [hsym1 a c]; ring
        have h3 : ∑ a : Fin d, ∑ b : Fin d, eVec c a * eVec c b * ymGram L A x a b =
            ymGram L A x c c := by
          simp [eVec, Pi.single_apply]
        rw [h1, h2, h3]; ring
      by_contra hne
      let v := (ymGram L A x *ᵥ w) c
      let q := ymGram L A x c c
      have hq : 0 ≤ q := by
        have := ymGram_posSemidef_audit L A x (eVec c)
        simpa [eVec, Pi.single_apply, q] using this
      let t : ℝ := -v / (q + 1)
      have hq1 : 0 < q + 1 := by linarith
      have hnn_t := hquad_nonneg t
      rw [hexp t] at hnn_t
      have hneg : 2 * t * v + t ^ 2 * q < 0 := by
        have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hne
        have hcalc : 2 * t * v + t ^ 2 * q = -(v ^ 2 * (q + 2) / (q + 1) ^ 2) := by
          dsimp [t]; field_simp [hq1.ne']; ring
        rw [hcalc]
        have hnum : 0 < v ^ 2 * (q + 2) := by positivity
        have hden : 0 < (q + 1) ^ 2 := by positivity
        linarith [div_pos hnum hden]
      change 0 ≤ 2 * t * v + t ^ 2 * q at hnn_t
      linarith
    have hdet : (ymGram L A x).det ≠ 0 := hirr.ne'
    have hw0 : w = 0 := by
      have hmul : ((ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) * ymGram L A x = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      calc w = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (((ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) * ymGram L A x) *ᵥ w := by rw [hmul]
        _ = ((ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) *ᵥ (ymGram L A x *ᵥ w) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hGw, Matrix.mulVec_zero]
    exact hw hw0
  have hpd2 : PosDef (ymGram2 L A x) := by
    intro w hw
    unfold ymGram2
    simp only [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : 0 < ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b := hpd1 w hw
    have h2 : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        w a * w b * ((L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ *
          L.adMat (ymCurvatureDeriv2 L A x s r m k)) a b := by
      have hswap :
          (∑ a : Fin d, ∑ b : Fin d, ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
            w a * w b * ((L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ *
              L.adMat (ymCurvatureDeriv2 L A x s r m k)) a b) =
          ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d,
            w a * w b * ((L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ *
              L.adMat (ymCurvatureDeriv2 L A x s r m k)) a b := by
        calc _ = ∑ a, ∑ s, ∑ b, ∑ r, ∑ m, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s, ∑ a, ∑ b, ∑ r, ∑ m, ∑ k, _ := Finset.sum_comm
          _ = ∑ s, ∑ a, ∑ r, ∑ b, ∑ m, ∑ k, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s, ∑ r, ∑ a, ∑ b, ∑ m, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s, ∑ r, ∑ a, ∑ m, ∑ b, ∑ k, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s, ∑ r, ∑ m, ∑ a, ∑ b, ∑ k, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s, ∑ r, ∑ m, ∑ a, ∑ k, ∑ b, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ =>
        Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => ?_
      rw [quad_transpose_mul_self]
      exact euclInner_self_nonneg _
    linarith
  exact ⟨det_pos_of_posDef hsym2 hpd2⟩

private def auditSO3ZRotMat (x : Vec 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![Real.cos (x 0), -Real.sin (x 0), 0],
     ![Real.sin (x 0),  Real.cos (x 0), 0],
     ![0,               0,              1] ]

private def auditSO3ZRotTheta : YMField 3 3 := fun _ i =>
  if i = 0 then -(eVec (2 : Fin 3)) else 0

private def auditSO3ZRot : YMGaugeTransform su2 (Set.univ : Set (Vec 3)) where
  g := auditSO3ZRotMat
  θ := auditSO3ZRotTheta
  g_smooth := fun x _ i j => by
    have hx0 : ContDiffAt ℝ ∞ (fun y : Vec 3 => y 0) x :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiffAt
    fin_cases i <;> fin_cases j <;> simp [auditSO3ZRotMat]
    · exact Real.contDiff_cos.contDiffAt.comp x hx0
    · exact (Real.contDiff_sin.contDiffAt.comp x hx0).neg
    · exact contDiffAt_const
    · exact Real.contDiff_sin.contDiffAt.comp x hx0
    · exact Real.contDiff_cos.contDiffAt.comp x hx0
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
  θ_smooth := fun _ _ => contDiffAt_const
  g_orth := fun x _ => by
    have hcs : Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 0)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [auditSO3ZRotMat]
    · linarith
    · ring
    · ring
    · linarith
  g_bracket := fun x _ X Y => by
    have hcs : Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 0)
    funext a
    fin_cases a <;>
      simp [auditSO3ZRotMat, su2, su2Bracket, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · ring
    · calc X 0 * Y 1 - X 1 * Y 0
          = (Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2) * (X 0 * Y 1 - X 1 * Y 0) := by rw [hcs, one_mul]
        _ = _ := by ring
  g_pderiv := fun x _ i v => by
    have hx0 : ContDiff ℝ ∞ (fun y : Vec 3 => y 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)
    have hcd : ContDiff ℝ ∞ (fun y : Vec 3 => auditSO3ZRotMat y *ᵥ v) := by
      refine contDiff_pi.mpr fun a => ?_
      fin_cases a <;> simp [auditSO3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · exact ((Real.contDiff_cos.comp hx0).mul contDiff_const).add
          (((Real.contDiff_sin.comp hx0).mul contDiff_const).neg)
      · exact ((Real.contDiff_sin.comp hx0).mul contDiff_const).add
          ((Real.contDiff_cos.comp hx0).mul contDiff_const)
      · exact contDiff_const
    have hx0_d : HasDerivAt (fun s : ℝ => (x + s • eVec i) 0) (if i = 0 then 1 else 0) 0 := by
      have h : (fun s : ℝ => (x + s • eVec i) 0) = fun s => x 0 + s * (if i = 0 then 1 else 0) := by
        funext s; by_cases hi : i = 0 <;> simp [hi, eVec]
      rw [h]
      simpa using (hasDerivAt_const (0 : ℝ) (x 0)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (if i = 0 then (1 : ℝ) else 0))
    have hcos_d : HasDerivAt (fun s : ℝ => Real.cos ((x + s • eVec i) 0))
        (-Real.sin (x 0) * (if i = 0 then 1 else 0)) 0 := by
      simpa [zero_smul, add_zero] using hx0_d.cos
    have hsin_d : HasDerivAt (fun s : ℝ => Real.sin ((x + s • eVec i) 0))
        (Real.cos (x 0) * (if i = 0 then 1 else 0)) 0 := by
      simpa [zero_smul, add_zero] using hx0_d.sin
    have h0 : pderiv i (fun y => (auditSO3ZRotMat y *ᵥ v) 0) x =
        (-su2.bracket (auditSO3ZRotTheta x i) (auditSO3ZRotMat x *ᵥ v)) 0 := by
      have hfn : (fun y : Vec 3 => (auditSO3ZRotMat y *ᵥ v) 0) =
          fun y => Real.cos (y 0) * v 0 + -(Real.sin (y 0)) * v 1 := by
        funext y; simp [auditSO3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn]
      have hd_line : HasDerivAt (fun s : ℝ =>
          Real.cos ((x + s • eVec i) 0) * v 0 + -(Real.sin ((x + s • eVec i) 0)) * v 1)
          ((-Real.sin (x 0) * (if i = 0 then 1 else 0)) * v 0 +
           (-(Real.cos (x 0) * (if i = 0 then 1 else 0))) * v 1) 0 :=
        (hcos_d.mul_const (v 0)).fun_add (hsin_d.neg.mul_const (v 1))
      have hp := hasDerivAt_pderiv_line (f := fun y => Real.cos (y 0) * v 0 + -(Real.sin (y 0)) * v 1)
        (x := x) i ((contDiff_pi.mp hcd 0).contDiffAt.differentiableAt (by simp) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [auditSO3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      rw [hp.unique hd_line]
      by_cases hi : i = 0
      · simp [hi, auditSO3ZRotTheta, auditSO3ZRotMat, su2, su2Bracket, eVec,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · simp [hi, auditSO3ZRotTheta, auditSO3ZRotMat, su2, su2Bracket,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : pderiv i (fun y => (auditSO3ZRotMat y *ᵥ v) 1) x =
        (-su2.bracket (auditSO3ZRotTheta x i) (auditSO3ZRotMat x *ᵥ v)) 1 := by
      have hfn : (fun y : Vec 3 => (auditSO3ZRotMat y *ᵥ v) 1) =
          fun y => Real.sin (y 0) * v 0 + Real.cos (y 0) * v 1 := by
        funext y; simp [auditSO3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn]
      have hd_line : HasDerivAt (fun s : ℝ =>
          Real.sin ((x + s • eVec i) 0) * v 0 + Real.cos ((x + s • eVec i) 0) * v 1)
          ((Real.cos (x 0) * (if i = 0 then 1 else 0)) * v 0 +
           (-Real.sin (x 0) * (if i = 0 then 1 else 0)) * v 1) 0 :=
        (hsin_d.mul_const (v 0)).fun_add (hcos_d.mul_const (v 1))
      have hp := hasDerivAt_pderiv_line (f := fun y => Real.sin (y 0) * v 0 + Real.cos (y 0) * v 1)
        (x := x) i ((contDiff_pi.mp hcd 1).contDiffAt.differentiableAt (by simp) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [auditSO3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      rw [hp.unique hd_line]
      by_cases hi : i = 0 <;>
        simp [hi, auditSO3ZRotTheta, auditSO3ZRotMat, su2, su2Bracket, eVec,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : pderiv i (fun y => (auditSO3ZRotMat y *ᵥ v) 2) x =
        (-su2.bracket (auditSO3ZRotTheta x i) (auditSO3ZRotMat x *ᵥ v)) 2 := by
      have hfn : (fun y : Vec 3 => (auditSO3ZRotMat y *ᵥ v) 2) = fun _ => v 2 := by
        funext y; simp [auditSO3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn, pderiv_const]
      by_cases hi : i = 0 <;>
        simp [hi, auditSO3ZRotTheta, auditSO3ZRotMat, su2, su2Bracket, eVec,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    funext a
    rw [← pderiv_pi_apply i a (hcd.contDiffAt.differentiableAt (by simp))]
    match a with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  θ_mc := fun x _ i j => by
    simp only [auditSO3ZRotTheta, pderiv_const, sub_self, zero_add]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [hi, hj, su2.bracket_self, su2.bracket_zero_left, su2.bracket_zero_right]

example : auditSO3ZRot.g 0 ≠ auditSO3ZRot.g ![Real.pi / 2, 0, 0] ∧
    auditSO3ZRot.θ 0 0 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp [auditSO3ZRot, auditSO3ZRotMat] at h00
  · have h2 := congrFun h 2
    simp [auditSO3ZRot, auditSO3ZRotTheta, eVec] at h2

example (e₁ e₂ : Vec 3) (x : Vec 3) :
    ymCubicConn e₁ e₂ x 0 = 0 ∧
    ymCubicConn e₁ e₂ x 1 = x 0 • e₁ ∧
    ymCubicConn e₁ e₂ x 2 = (x 0) ^ 3 • e₂ :=
  ⟨rfl, rfl, rfl⟩

example : su2.bracket (eVec (0 : Fin 3)) (eVec (1 : Fin 3)) ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp [su2, su2Bracket, eVec] at h2

example (U : Set (Vec 3)) (hne : U.Nonempty) :
    ¬ YMIrreducibleOn su2 U ymReducibleWitness := by
  intro hirr
  obtain ⟨x₀, hx₀⟩ := hne
  have h0 : (eVec (0 : Fin 3)) = 0 :=
    hirr (fun _ => eVec 0) contDiff_const (fun x _ i => by
      unfold ymCovDeriv ymReducibleWitness ymReducibleConn
      rw [pderiv_const, zero_add]
      fin_cases i
      · exact su2.bracket_zero_left _
      · rw [su2.bracket_smul_left, su2.bracket_self, smul_zero]
      · exact su2.bracket_zero_left _) x₀ hx₀
  have := congrFun h0 0
  simp [eVec] at this

example (hLin : TargetLinearRightInverse) (hWit : TargetCubicWitness) :
    (ymGram su2 ymCubicWitness 0).det = 0 ∧
    (ymGram2 su2 ymCubicWitness 0).det = 10656 ∧
    YMIrreducibleOn su2 Set.univ ymCubicWitness ∧
    ∀ {ρ : YMGauge 3 3}, ContDiff ℝ ∞ ρ →
      let e := ymRightInv2 su2 ymCubicWitness ρ
      ContDiff ℝ ∞ e ∧
      (∀ {K : Set (Vec 3)}, IsClosed K → Off K ρ → Off K e) ∧
      (∀ x : Vec 3, ymGauss su2 ymCubicWitness e x = ρ x) := by
  obtain ⟨hgen, hdet10656, hall⟩ := hWit
  have hne : su2.bracket (eVec (0 : Fin 3)) (eVec (1 : Fin 3)) ≠ 0 := by
    intro h; have := congrFun h 2; simp [su2, su2Bracket, eVec] at this
  have h1 := hgen (eVec 0) (eVec 1) hne
  have hcd : ContDiff ℝ ∞ ymCubicWitness := h1.1
  have hdet0 : (ymGram su2 ymCubicWitness 0).det = 0 := h1.2.2.2.2.1
  have hres := hLin su2 isOpen_univ (fun _ _ => hcd.contDiffAt) (fun x _ => hall x)
  refine ⟨hdet0, hdet10656, hres.1, fun {ρ} hρ => ?_⟩
  have hsol := hres.2 (fun _ _ => hρ.contDiffAt)
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => hsol.1 x trivial,
    hsol.2.1, fun x => hsol.2.2.2 x trivial⟩

example (hNL : TargetNonlinearLocalized) (hWit : TargetCubicWitness) (R : ℝ) (hR : 0 < R) :
    ∃ ε > 0, ∀ (E a : YMField 3 3) (ρ : YMGauge 3 3),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
      Off (Metric.closedBall (0 : Vec 3) (R / 2)) a → Small 3 a ε →
      Off (Metric.closedBall (0 : Vec 3) (R / 2)) ρ →
      ∃ e : YMField 3 3,
        ContDiff ℝ ∞ e ∧
        Off (Metric.closedBall (0 : Vec 3) (R / 2)) e ∧
        (∀ x : Vec 3, ymGauss su2 (ymCubicWitness + a) (E + e) x =
          ymGauss su2 ymCubicWitness E x + ρ x) ∧
        (a = 0 → ρ = 0 → e = 0) := by
  obtain ⟨hgen, _, hall⟩ := hWit
  have hne : su2.bracket (eVec (0 : Fin 3)) (eVec (1 : Fin 3)) ≠ 0 := by
    intro h; have := congrFun h 2; simp [su2, su2Bracket, eVec] at this
  have hcd : ContDiff ℝ ∞ ymCubicWitness := (hgen (eVec 0) (eVec 1) hne).1
  have hKL : Metric.closedBall (0 : Vec 3) (R / 2) ⊆ interior (Metric.closedBall (0 : Vec 3) R) :=
    (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  exact hNL su2 Metric.isClosed_closedBall (isCompact_closedBall 0 R) hKL hcd
    (fun x _ => hall x)

end Gromov.Physics.YangMills.Prolonged.StatementAudit
end
