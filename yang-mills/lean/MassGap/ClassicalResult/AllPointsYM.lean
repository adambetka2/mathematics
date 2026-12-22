module

public import MassGap.Defs
public import Gromov.Physics.YangMills.Nonlinear
public import Gromov.Curved.Source
public import Gromov.Curved.Certificate
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Manifold
open Filter Topology Set
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap

section GeneralGram

variable {n d : ℕ}

private lemma sum_quad_transpose_mul (M : Matrix (Fin d) (Fin d) ℝ) (w : Vec d) :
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

theorem ymGram0_det_pos_of_ker (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hker : ∀ w : Vec d, (∀ i j, L.bracket (ymCurvature L A x i j) w = 0) → w = 0) :
    0 < (ymGram0 L A x).det := by
  have hsym : IsSymm (ymGram0 L A x) := fun a b => by
    have htr : (ymGram0 L A x)ᵀ = ymGram0 L A x := by
      unfold ymGram0
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun htr b) a
  have hpos : PosDef (ymGram0 L A x) := by
    intro w hw
    have hsum : ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram0 L A x a b =
        ∑ i : Fin n, ∑ j : Fin n,
          euclInner (L.bracket (ymCurvature L A x i j) w)
            (L.bracket (ymCurvature L A x i j) w) := by
      unfold ymGram0
      simp_rw [Matrix.sum_apply, Finset.mul_sum]
      have h1 : ∀ a, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
          w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)) a b =
          ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin d,
          w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)) a b :=
        fun a => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ a : Fin d, ∑ j : Fin n, ∑ b : Fin d,
              w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)) a b
          = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d,
              w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)) a b :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [sum_quad_transpose_mul, L.adMat_mulVec]
    rw [hsum]
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w) (L.bracket (ymCurvature L A x i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    by_contra hle
    have h0 : ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w) (L.bracket (ymCurvature L A x i j) w) = 0 := by
      linarith
    have hker1 : ∀ i j, L.bracket (ymCurvature L A x i j) w = 0 := fun i j => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp h0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        euclInner_self_nonneg _).mp hi j (Finset.mem_univ j)
      exact euclInner_self_eq_zero.mp hj
    exact hw (hker w hker1)
  exact det_pos_of_posDef hsym hpos

theorem ymGram_det_pos_of_ker (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hker : ∀ w : Vec d,
      (∀ i j, L.bracket (ymCurvature L A x i j) w = 0) →
      (∀ k i j, L.bracket (ymCurvatureDeriv L A x k i j) w = 0) → w = 0) :
    YMInfinitesimallyIrreducible L A x := by
  unfold YMInfinitesimallyIrreducible
  have hsym : IsSymm (ymGram L A x) := fun a b => by
    have htr : (ymGram L A x)ᵀ = ymGram L A x := by
      unfold ymGram
      rw [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun htr b) a
  have hpos : PosDef (ymGram L A x) := by
    intro w hw
    have hsum : ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b =
        (∑ i : Fin n, ∑ j : Fin n, euclInner (L.bracket (ymCurvature L A x i j) w)
          (L.bracket (ymCurvature L A x i j) w)) +
        (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          euclInner (L.bracket (ymCurvatureDeriv L A x k i j) w)
            (L.bracket (ymCurvatureDeriv L A x k i j) w)) := by
      unfold ymGram
      simp_rw [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      · calc
          ∑ a, ∑ b, ∑ i, ∑ j, w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ *
              L.adMat (ymCurvature L A x i j)) a b
              = ∑ i, ∑ j, ∑ a, ∑ b, w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ *
                  L.adMat (ymCurvature L A x i j)) a b := by
                have h1 : ∀ a, ∑ b, ∑ i, ∑ j, w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ *
                    L.adMat (ymCurvature L A x i j)) a b =
                    ∑ i, ∑ j, ∑ b, w a * w b * ((L.adMat (ymCurvature L A x i j))ᵀ *
                    L.adMat (ymCurvature L A x i j)) a b := fun a => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                simp_rw [h1]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [sum_quad_transpose_mul, L.adMat_mulVec]
      · calc
          ∑ a, ∑ b, ∑ k, ∑ i, ∑ j, w a * w b * ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ *
              L.adMat (ymCurvatureDeriv L A x k i j)) a b
              = ∑ k, ∑ i, ∑ j, ∑ a, ∑ b, w a * w b * ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ *
                  L.adMat (ymCurvatureDeriv L A x k i j)) a b := by
                have h1 : ∀ a, ∑ b, ∑ k, ∑ i, ∑ j, w a * w b *
                    ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ *
                      L.adMat (ymCurvatureDeriv L A x k i j)) a b =
                    ∑ k, ∑ i, ∑ j, ∑ b, w a * w b *
                    ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ *
                      L.adMat (ymCurvatureDeriv L A x k i j)) a b := fun a => by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                simp_rw [h1]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by rw [sum_quad_transpose_mul, L.adMat_mulVec]
    rw [hsum]
    have hnn1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w)
          (L.bracket (ymCurvature L A x i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    have hnn2 : 0 ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv L A x k i j) w)
          (L.bracket (ymCurvatureDeriv L A x k i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    by_contra hle
    have h01 : ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w)
          (L.bracket (ymCurvature L A x i j) w) = 0 := by linarith
    have h02 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv L A x k i j) w)
          (L.bracket (ymCurvatureDeriv L A x k i j) w) = 0 := by linarith
    have hker1 : ∀ i j, L.bracket (ymCurvature L A x i j) w = 0 := fun i j => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp h01 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        euclInner_self_nonneg _).mp hi j (Finset.mem_univ j)
      exact euclInner_self_eq_zero.mp hj
    have hker2 : ∀ k i j, L.bracket (ymCurvatureDeriv L A x k i j) w = 0 := fun k i j => by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          euclInner_self_nonneg _).mp h02 k (Finset.mem_univ k)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp hk i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        euclInner_self_nonneg _).mp hi j (Finset.mem_univ j)
      exact euclInner_self_eq_zero.mp hj
    exact hw (hker w hker1 hker2)
  exact det_pos_of_posDef hsym hpos

end GeneralGram

section SU3Witness

variable {n : ℕ}

lemma su3_common_centralizer_trivial {w : Vec 8}
    (h1 : su3.bracket (eVec (2 : Fin 8)) w = 0)
    (h2 : su3.bracket (eVec (0 : Fin 8) + eVec (3 : Fin 8)) w = 0) :
    w = 0 := by
  have he : ∀ (a c : Fin 8), su3.bracket (eVec a) w c = ∑ b : Fin 8, su3F a b c * w b := by
    intro a c
    simp only [su3, su3Bracket]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun b _ => by simp [eVec]
    · intro i _ hi
      refine Finset.sum_eq_zero fun b _ => by simp [eVec, hi]
  have h1c : ∀ c : Fin 8, ∑ b : Fin 8, su3F 2 b c * w b = 0 := fun c => by
    rw [← he 2 c, h1]; rfl
  have hw1 : w 1 = 0 := by
    have h := h1c 0
    simp only [Fin.sum_univ_eight, su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  have hw0 : w 0 = 0 := by
    have h := h1c 1
    simp only [Fin.sum_univ_eight, su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  have hw4 : w 4 = 0 := by
    have h := h1c 3
    simp only [Fin.sum_univ_eight, su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  have hw3 : w 3 = 0 := by
    have h := h1c 4
    simp only [Fin.sum_univ_eight, su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  have hw6 : w 6 = 0 := by
    have h := h1c 5
    simp only [Fin.sum_univ_eight, su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  have hw5 : w 5 = 0 := by
    have h := h1c 6
    simp only [Fin.sum_univ_eight, su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  rw [su3.bracket_add_left] at h2
  have h2c : ∀ c : Fin 8, (∑ b : Fin 8, su3F 0 b c * w b) + (∑ b : Fin 8, su3F 3 b c * w b) = 0 :=
    fun c => by
      have hc := congrFun h2 c
      simpa only [Pi.add_apply, Pi.zero_apply, he] using hc
  have hw2 : w 2 = 0 := by
    have h := h2c 1
    simp only [Fin.sum_univ_eight, hw0, hw1, hw3, hw4, hw5, hw6, mul_zero, add_zero, zero_add,
      su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half] at h
    norm_num at h; linarith
  have hw7 : w 7 = 0 := by
    have h := h2c 4
    have h074 : su3F 0 7 4 = 0 := by
      change evalZ3Half (su3CoeffInt 0 7 4) = 0
      simp [su3CoeffInt, su3TripleCoeff, evalZ3Half]
    have h374 : su3F 3 7 4 = -(Real.sqrt 3 / 2) := by
      change evalZ3Half (su3CoeffInt 3 7 4) = -(Real.sqrt 3 / 2)
      simp [su3CoeffInt, su3TripleCoeff, evalZ3Half]; ring
    simp only [Fin.sum_univ_eight, hw0, hw1, hw2, hw3, hw4, hw5, hw6, mul_zero, add_zero, zero_add,
      h074, h374] at h
    have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  funext a
  fin_cases a <;> assumption

def su3Witness (hn : 2 ≤ n) : YMField n 8 := fun x i =>
  if i = ⟨1, by omega⟩ then
    x ⟨0, by omega⟩ • eVec (2 : Fin 8) +
      ((1 / 2 : ℝ) * (x ⟨0, by omega⟩) ^ 2) • (eVec (0 : Fin 8) + eVec (3 : Fin 8))
  else 0

lemma su3Witness_smooth (hn : 2 ≤ n) : ContDiff ℝ ∞ (su3Witness hn) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold su3Witness
  split_ifs
  · exact ((contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨0, by omega⟩).smul contDiff_const).add
      ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨0, by omega⟩).pow 2)).smul
        contDiff_const)
  · exact contDiff_const

private lemma pderiv_coord_sub (i : Fin n) (c : ℝ) (x : Vec n) :
    pderiv i (fun y : Vec n => y i - c) x = 1 := by
  have hd : DifferentiableAt ℝ (fun y : Vec n => y i) x :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffAt (n := ∞) |>.differentiableAt (by simp)
  rw [pderiv_sub i hd (differentiableAt_const c), pderiv_coord, ite_eq_left rfl, pderiv_const, sub_zero]

private lemma pderiv_half_sq_sub (i : Fin n) (c : ℝ) (x : Vec n) :
    pderiv i (fun y : Vec n => (1 / 2 : ℝ) * (y i - c) ^ 2) x = x i - c := by
  have hd_lin : HasDerivAt (fun s : ℝ => (x + s • eVec i) i - c) 1 0 := by
    simpa [eVec, Pi.single_apply] using
      ((hasDerivAt_const (0 : ℝ) (x i)).fun_add (hasDerivAt_id (0 : ℝ))).sub_const c
  have hd_sq : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ((x + s • eVec i) i - c) ^ 2) (x i - c) 0 := by
    have h := (hd_lin.pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    simp [eVec]
  have hlin := hasDerivAt_pderiv_line (f := fun y : Vec n => (1 / 2 : ℝ) * (y i - c) ^ 2) (x := x) i
    ((contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const).pow 2)).contDiffAt
      (n := ∞) |>.differentiableAt (by simp))
  exact hlin.unique hd_sq

private lemma pderiv_smul_const_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) {f : Vec n → ℝ} {x : Vec n} (hf : DifferentiableAt ℝ f x) (v : F) :
    pderiv i (fun y => f y • v) x = pderiv i f x • v := by
  have h := (hf.hasFDerivAt.smul_const v).fderiv
  change fderiv ℝ (fun y => f y • v) x (eVec i) = _
  rw [h]
  rfl

theorem su3Witness_infinitesimallyIrreducible (hn : 2 ≤ n) (x : Vec n) :
    YMInfinitesimallyIrreducible su3 (su3Witness hn) x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let u : Vec 8 := eVec (2 : Fin 8)
  let v : Vec 8 := eVec (0 : Fin 8) + eVec (3 : Fin 8)
  have hA0 : (fun y : Vec n => su3Witness hn y i0) = fun _ => (0 : Vec 8) := by
    funext y; simp [su3Witness, i0]
  have hF01 : ∀ y : Vec n, ymCurvature su3 (su3Witness hn) y i0 i1 = u + y i0 • v := fun y => by
    unfold ymCurvature
    have h0 : su3Witness hn y i0 = 0 := congrFun hA0 y
    rw [hA0, h0, pderiv_const, su3.bracket_zero_left, sub_zero, add_zero]
    have hA1 : (fun z : Vec n => su3Witness hn z i1) =
        fun z => z i0 • u + ((1 / 2 : ℝ) * (z i0) ^ 2) • v := by
      funext z; simp [su3Witness, i0, i1, u, v]
    rw [hA1]
    have hd1 : DifferentiableAt ℝ (fun z : Vec n => z i0) y :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt (n := ∞) |>.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun z : Vec n => (1 / 2 : ℝ) * (z i0) ^ 2) y :=
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).pow 2)).contDiffAt (n := ∞)
        |>.differentiableAt (by simp)
    rw [pderiv_add i0 (hd1.smul_const u) (hd2.smul_const v),
      pderiv_smul_const_vec i0 hd1 u, pderiv_smul_const_vec i0 hd2 v, pderiv_coord, ite_eq_left rfl,
      one_smul]
    have hsq : pderiv i0 (fun z : Vec n => (1 / 2 : ℝ) * (z i0) ^ 2) y = y i0 := by
      simpa only [sub_zero] using pderiv_half_sq_sub i0 0 y
    rw [hsq]
  have hDF01 : ymCurvatureDeriv su3 (su3Witness hn) x i0 i0 i1 = v := by
    unfold ymCurvatureDeriv
    have h0 : su3Witness hn x i0 = 0 := congrFun hA0 x
    rw [h0, su3.bracket_zero_left, add_zero]
    have hfn : (fun y : Vec n => ymCurvature su3 (su3Witness hn) y i0 i1) = fun y => u + y i0 • v :=
      funext hF01
    rw [hfn]
    have hd1 : DifferentiableAt ℝ (fun z : Vec n => z i0) x :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt (n := ∞) |>.differentiableAt (by simp)
    rw [pderiv_add i0 (differentiableAt_const u) (hd1.smul_const v), pderiv_const, zero_add,
      pderiv_smul_const_vec i0 hd1 v, pderiv_coord, ite_eq_left rfl, one_smul]
  refine ymGram_det_pos_of_ker su3 fun w hker1 hker2 => ?_
  have h1 := hker1 i0 i1
  have h2 := hker2 i0 i0 i1
  rw [hF01 x] at h1
  rw [hDF01] at h2
  rw [su3.bracket_add_left, su3.bracket_smul_left, h2, smul_zero, add_zero] at h1
  exact su3_common_centralizer_trivial h1 h2

private lemma polynomial_nonzero_in_Ioo (P : Polynomial ℝ) (hP : P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ P.eval t ≠ 0 := by
  by_contra h
  push Not at h
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  have hsub : Set.Ioo (0 : ℝ) ε ⊆ (P.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h t ht.1 ht.2
  exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)

theorem su3_infinitesimallyIrreducible_dense (hn : 2 ≤ n) {A : YMField n 8} {x₀ : Vec n}
    (hA : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ A y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : YMField n 8) (t : ℝ), ContDiff ℝ ∞ B ∧ 0 < t ∧ t < ε ∧
      YMInfinitesimallyIrreducible su3 (fun y => A y + t • B y) x₀ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let u : Vec 8 := eVec (2 : Fin 8)
  let v₀ : Vec 8 := eVec (0 : Fin 8) + eVec (3 : Fin 8)
  let v : Vec 8 := v₀ - (2 : ℝ) • su3.bracket (A x₀ i0) u
  let B : YMField n 8 := fun y i =>
    if i = i1 then
      (y i0 - x₀ i0) • u + ((1 / 2 : ℝ) * (y i0 - x₀ i0) ^ 2) • v
    else 0
  have hB_cd : ContDiff ℝ ∞ B := by
    refine contDiff_pi.mpr fun i => ?_
    dsimp only [B]
    split_ifs
    · exact (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).smul contDiff_const).add
        ((contDiff_const.mul
          (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).pow 2)).smul
            contDiff_const)
    · exact contDiff_const
  have hB_x0 : ∀ i, B x₀ i = 0 := fun i => by
    dsimp only [B]
    split_ifs <;> simp
  have hB0 : ∀ y, B y i0 = 0 := fun y => by simp [B, i0, i1]
  have hdB1 : ∀ y : Vec n, pderiv i0 (fun z => B z i1) y = u + (y i0 - x₀ i0) • v := fun y => by
    have hfn : (fun z : Vec n => B z i1) =
        fun z => (z i0 - x₀ i0) • u + ((1 / 2 : ℝ) * (z i0 - x₀ i0) ^ 2) • v := by
      funext z; simp [B]
    rw [hfn]
    have hd1 : DifferentiableAt ℝ (fun z : Vec n => z i0 - x₀ i0) y :=
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).contDiffAt (n := ∞)
        |>.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun z : Vec n => (1 / 2 : ℝ) * (z i0 - x₀ i0) ^ 2) y :=
      (contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).pow 2)).contDiffAt
        (n := ∞) |>.differentiableAt (by simp)
    rw [pderiv_add i0 (hd1.smul_const u) (hd2.smul_const v),
      pderiv_smul_const_vec i0 hd1 u, pderiv_smul_const_vec i0 hd2 v,
      pderiv_coord_sub, one_smul, pderiv_half_sq_sub]
  have hF01_At : ∀ (t : ℝ) (y : Vec n), ContDiffAt ℝ ∞ A y →
      ymCurvature su3 (fun z => A z + t • B z) y i0 i1 =
      ymCurvature su3 A y i0 i1 +
        t • (u + (y i0 - x₀ i0) • v + su3.bracket (A y i0) (B y i1)) := fun t y hAy => by
    unfold ymCurvature
    have hBi0 : (fun z => A z i0 + t • B z i0) = fun z => A z i0 := by
      funext z; simp [hB0 z]
    have hBi1_d : pderiv i0 (fun z => A z i1 + t • B z i1) y =
        pderiv i0 (fun z => A z i1) y + t • (u + (y i0 - x₀ i0) • v) := by
      rw [pderiv_add i0 ((contDiffAt_pi.mp hAy i1).differentiableAt (by simp))
            (((contDiff_pi.mp hB_cd i1).contDiffAt.const_smul t).differentiableAt (by simp)),
          pderiv_const_smul i0 t ((contDiff_pi.mp hB_cd i1).contDiffAt.differentiableAt (by simp)),
          hdB1 y]
    simp only [Pi.add_apply, Pi.smul_apply] at hBi0 hBi1_d ⊢
    rw [hBi0, hBi1_d, hB0 y, smul_zero, add_zero, su3.bracket_add_right, su3.bracket_smul_right]
    simp only [smul_add]
    abel
  have hF01_x0 : ∀ t : ℝ, ymCurvature su3 (fun z => A z + t • B z) x₀ i0 i1 =
      ymCurvature su3 A x₀ i0 i1 + t • u := fun t => by
    rw [hF01_At t x₀ hA.self_of_nhds, hB_x0 i1, su3.bracket_zero_right, add_zero, sub_self,
      zero_smul, add_zero]
  have hDF01_x0 : ∀ t : ℝ, ymCurvatureDeriv su3 (fun z => A z + t • B z) x₀ i0 i0 i1 =
      ymCurvatureDeriv su3 A x₀ i0 i0 i1 + t • v₀ := fun t => by
    unfold ymCurvatureDeriv
    have hnear : (fun y => ymCurvature su3 (fun z => A z + t • B z) y i0 i1) =ᶠ[𝓝 x₀]
        fun y => ymCurvature su3 A y i0 i1 +
          t • (u + (y i0 - x₀ i0) • v + su3.bracket (A y i0) (B y i1)) :=
      hA.mono fun y hy => hF01_At t y hy
    rw [pderiv_congr i0 hnear]
    have hFA_cd : ContDiffAt ℝ ∞ (fun y => ymCurvature su3 A y i0 i1) x₀ := by
      unfold ymCurvature
      exact ((pderiv_contDiffAt i0 (contDiffAt_pi.mp hA.self_of_nhds i1)).sub
        (pderiv_contDiffAt i1 (contDiffAt_pi.mp hA.self_of_nhds i0))).add
        (su3.bracket_contDiffAt (contDiffAt_pi.mp hA.self_of_nhds i0)
          (contDiffAt_pi.mp hA.self_of_nhds i1))
    have hlin_cd : ContDiffAt ℝ ∞ (fun y : Vec n => u + (y i0 - x₀ i0) • v) x₀ :=
      contDiffAt_const.add
        (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt.sub contDiffAt_const).smul
          contDiffAt_const)
    have hbr_cd : ContDiffAt ℝ ∞ (fun y => su3.bracket (A y i0) (B y i1)) x₀ :=
      su3.bracket_contDiffAt (contDiffAt_pi.mp hA.self_of_nhds i0) (contDiff_pi.mp hB_cd i1).contDiffAt
    rw [pderiv_add i0 (hFA_cd.differentiableAt (by simp))
          (((hlin_cd.add hbr_cd).const_smul t).differentiableAt (by simp)),
        pderiv_const_smul i0 t ((hlin_cd.add hbr_cd).differentiableAt (by simp)),
        pderiv_add i0 (hlin_cd.differentiableAt (by simp)) (hbr_cd.differentiableAt (by simp)),
        su3.pderiv_bracket i0 ((contDiffAt_pi.mp hA.self_of_nhds i0).differentiableAt (by simp))
          ((contDiff_pi.mp hB_cd i1).contDiffAt.differentiableAt (by simp))]
    have hd_lin : pderiv i0 (fun y : Vec n => u + (y i0 - x₀ i0) • v) x₀ = v := by
      have hd1 : DifferentiableAt ℝ (fun z : Vec n => z i0 - x₀ i0) x₀ :=
        ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).contDiffAt (n := ∞)
          |>.differentiableAt (by simp)
      rw [pderiv_add i0 (differentiableAt_const u) (hd1.smul_const v), pderiv_const, zero_add,
        pderiv_smul_const_vec i0 hd1 v, pderiv_coord_sub, one_smul]
    have hdB1_x0 : pderiv i0 (fun z => B z i1) x₀ = u := by
      simpa only [sub_self, zero_smul, add_zero] using hdB1 x₀
    rw [hd_lin, hB_x0 i1, su3.bracket_zero_right, zero_add, hdB1_x0, hF01_x0 t]
    simp only [Pi.add_apply, Pi.smul_apply, hB0 x₀, smul_zero, add_zero]
    rw [su3.bracket_add_right, su3.bracket_smul_right]
    funext a
    simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

  let u₀ : Vec 8 := ymCurvature su3 A x₀ i0 i1
  let va : Vec 8 := ymCurvatureDeriv su3 A x₀ i0 i0 i1
  let Gsub (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
    (su3.adMat (u₀ + t • u))ᵀ * su3.adMat (u₀ + t • u) +
    (su3.adMat (va + t • v₀))ᵀ * su3.adMat (va + t • v₀)
  have had_lin : ∀ (X Y : Vec 8) (t : ℝ) (a b : Fin 8),
      su3.adMat (X + t • Y) a b = su3.adMat X a b + t * su3.adMat Y a b := by
    intro X Y t a b
    simp only [MetricLieAlg.adMat, su3.bracket_add_left, su3.bracket_smul_left,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let Pmat : Matrix (Fin 8) (Fin 8) (Polynomial ℝ) :=
    Matrix.of fun a b =>
      (∑ c : Fin 8,
        (Polynomial.C (su3.adMat u₀ c a) + Polynomial.X * Polynomial.C (su3.adMat u c a)) *
        (Polynomial.C (su3.adMat u₀ c b) + Polynomial.X * Polynomial.C (su3.adMat u c b))) +
      (∑ c : Fin 8,
        (Polynomial.C (su3.adMat va c a) + Polynomial.X * Polynomial.C (su3.adMat v₀ c a)) *
        (Polynomial.C (su3.adMat va c b) + Polynomial.X * Polynomial.C (su3.adMat v₀ c b)))
  have hPeval (t : ℝ) : Pmat.det.eval t = (Gsub t).det := by
    change Polynomial.evalRingHom t Pmat.det = (Gsub t).det
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [Pmat, Gsub, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, had_lin,
      map_add, map_sum, map_mul]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

  let Grev (s : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
    (su3.adMat (s • u₀ + u))ᵀ * su3.adMat (s • u₀ + u) +
    (su3.adMat (s • va + v₀))ᵀ * su3.adMat (s • va + v₀)
  have hGrev0_pos : 0 < (Grev 0).det := by
    have hsym : IsSymm (Grev 0) := fun a b => by
      have htr : (Grev 0)ᵀ = Grev 0 := by
        simp [Grev, Matrix.transpose_add, Matrix.transpose_mul]
      exact congrFun (congrFun htr b) a
    have hpos : PosDef (Grev 0) := by
      intro w hw
      have hsum : ∑ a : Fin 8, ∑ b : Fin 8, w a * w b * Grev 0 a b =
          euclInner (su3.bracket u w) (su3.bracket u w) +
          euclInner (su3.bracket v₀ w) (su3.bracket v₀ w) := by
        simp only [Grev, zero_smul, zero_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        rw [sum_quad_transpose_mul, sum_quad_transpose_mul, su3.adMat_mulVec, su3.adMat_mulVec]
      rw [hsum]
      by_contra hle
      have h1 : euclInner (su3.bracket u w) (su3.bracket u w) = 0 := by
        linarith [euclInner_self_nonneg (su3.bracket u w), euclInner_self_nonneg (su3.bracket v₀ w)]
      have h2 : euclInner (su3.bracket v₀ w) (su3.bracket v₀ w) = 0 := by
        linarith [euclInner_self_nonneg (su3.bracket u w), euclInner_self_nonneg (su3.bracket v₀ w)]
      exact hw (su3_common_centralizer_trivial (euclInner_self_eq_zero.mp h1)
        (euclInner_self_eq_zero.mp h2))
    exact det_pos_of_posDef hsym hpos
  have hGrev_cont : Continuous (fun s : ℝ => (Grev s).det) := by
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    have hstep : ∀ (X Y : Vec 8), Continuous (fun s : ℝ =>
        ((su3.adMat (s • X + Y))ᵀ * su3.adMat (s • X + Y)) a b) := fun X Y => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hcd : ContDiff ℝ ∞ (fun s : ℝ => ∑ c : Fin 8,
          su3.adMat (s • X + Y) c a * su3.adMat (s • X + Y) c b) :=
        ContDiff.sum fun c _ => by
          have hlin : ∀ i, ContDiff ℝ ∞ (fun s : ℝ => su3.adMat (s • X + Y) c i) := fun i => by
            have heq : (fun s : ℝ => su3.adMat (s • X + Y) c i) =
                fun s => s * su3.adMat X c i + su3.adMat Y c i := by
              funext s
              simp [MetricLieAlg.adMat, su3.bracket_add_left, su3.bracket_smul_left]
            rw [heq]; exact (contDiff_id.mul contDiff_const).add contDiff_const
          exact (hlin a).mul (hlin b)
      exact hcd.continuous
    exact (hstep u₀ u).add (hstep va v₀)
  have hGrev_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (Grev s).det :=
    hGrev_cont.continuousAt (isOpen_Ioi.mem_nhds hGrev0_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hGrev_ev
  have hs_pos : 0 < δ / 2 := by positivity
  have hs_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs_pos]; linarith
  have hGrev_s_pos : 0 < (Grev (δ / 2)).det := hball hs_mem
  have hP_ne : Pmat.det ≠ 0 := by
    intro h0
    let t_big : ℝ := (δ / 2)⁻¹
    have ht_ne : t_big ≠ 0 := inv_ne_zero hs_pos.ne'
    have hinv : t_big * (δ / 2) = 1 := inv_mul_cancel₀ hs_pos.ne'
    have hscale : Gsub t_big = (t_big ^ 2) • Grev (δ / 2) := by
      have had_rev : ∀ (X Y : Vec 8) (c i : Fin 8),
          su3.adMat ((δ / 2) • X + Y) c i = (δ / 2) * su3.adMat X c i + su3.adMat Y c i := by
        intro X Y c i
        simp [MetricLieAlg.adMat, su3.bracket_add_left, su3.bracket_smul_left]
      have hterm : ∀ (X Y : Vec 8) (a b c : Fin 8),
          (su3.adMat X c a + t_big * su3.adMat Y c a) *
            (su3.adMat X c b + t_big * su3.adMat Y c b) =
          t_big ^ 2 * (((δ / 2) * su3.adMat X c a + su3.adMat Y c a) *
            ((δ / 2) * su3.adMat X c b + su3.adMat Y c b)) := by
        intro X Y a b c
        have h1 : t_big * ((δ / 2) * su3.adMat X c a + su3.adMat Y c a) =
            su3.adMat X c a + t_big * su3.adMat Y c a := by
          rw [mul_add, ← mul_assoc, hinv, one_mul]
        have h2 : t_big * ((δ / 2) * su3.adMat X c b + su3.adMat Y c b) =
            su3.adMat X c b + t_big * su3.adMat Y c b := by
          rw [mul_add, ← mul_assoc, hinv, one_mul]
        rw [← h1, ← h2]; ring
      ext a b
      simp only [Gsub, Grev, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, had_lin, had_rev]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun c _ => hterm u₀ u a b c)
        (Finset.sum_congr rfl fun c _ => hterm va v₀ a b c)
    have hdet_big : (Gsub t_big).det = (t_big ^ 2) ^ 8 * (Grev (δ / 2)).det := by
      rw [hscale, Matrix.det_smul, Fintype.card_fin]
    have hpos_big : 0 < (Gsub t_big).det := by
      rw [hdet_big]
      exact mul_pos (pow_pos (sq_pos_of_ne_zero ht_ne) 8) hGrev_s_pos
    have hzero_big : (Gsub t_big).det = 0 := by
      rw [← hPeval t_big, h0, Polynomial.eval_zero]
    linarith
  obtain ⟨t, ht0, htε, hPt⟩ := polynomial_nonzero_in_Ioo Pmat.det hP_ne hε
  rw [hPeval t] at hPt
  refine ⟨B, t, hB_cd, ht0, htε, ?_⟩
  refine ymGram_det_pos_of_ker su3 fun w hker1 hker2 => ?_
  have hw1 : su3.adMat (u₀ + t • u) *ᵥ w = 0 := by
    rw [su3.adMat_mulVec]; simpa only [u₀, u, hF01_x0 t] using hker1 i0 i1
  have hw2 : su3.adMat (va + t • v₀) *ᵥ w = 0 := by
    rw [su3.adMat_mulVec]; simpa only [va, v₀, hDF01_x0 t] using hker2 i0 i0 i1
  have hGw : Gsub t *ᵥ w = 0 := by
    dsimp only [Gsub]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw1, hw2,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hinv : ((Gsub t).det⁻¹ • (Gsub t).adjugate) * Gsub t = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hPt, one_smul]
  calc w = (1 : Matrix (Fin 8) (Fin 8) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
    _ = (((Gsub t).det⁻¹ • (Gsub t).adjugate) * Gsub t) *ᵥ w := by rw [hinv]
    _ = ((Gsub t).det⁻¹ • (Gsub t).adjugate) *ᵥ (Gsub t *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hGw, Matrix.mulVec_zero]

end SU3Witness

section AllPointsSU2

open Gromov.Targets Gromov.Jets Gromov.Universal

def ymPack {n d : ℕ} (A : YMField n d) : R n → R (n * d) :=
  fun x r => A x (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

def ymUnpack {n d : ℕ} (X : R n → R (n * d)) : YMField n d :=
  fun x i a => X x (finProdFinEquiv (i, a))

lemma ymUnpack_ymPack {n d : ℕ} (A : YMField n d) : ymUnpack (ymPack A) = A := by
  funext x i a; simp only [ymUnpack, ymPack, Equiv.symm_apply_apply]

lemma ymPack_ymUnpack {n d : ℕ} (X : R n → R (n * d)) : ymPack (ymUnpack X) = X := by
  funext x r; simp only [ymUnpack, ymPack, Prod.mk.eta, Equiv.apply_symm_apply]

lemma ymPack_contDiff_iff {n d : ℕ} {A : YMField n d} :
    ContDiff ℝ ∞ (ymPack A) ↔ ContDiff ℝ ∞ A := by
  constructor
  · intro h
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => ?_
    simpa [ymPack] using contDiff_pi.mp h (finProdFinEquiv (i, a))
  · intro h
    refine contDiff_pi.mpr fun r => ?_
    exact contDiff_pi.mp (contDiff_pi.mp h (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

def YMStrongGeneric (n d : ℕ) (U : Set (YMField n d)) : Prop :=
  (∀ A ∈ U, ContDiff ℝ ∞ A) ∧
  (∀ A ∈ U, ∃ w : Gromov.Targets.Window n (R n), ∀ B : YMField n d, ContDiff ℝ ∞ B →
    Gromov.Targets.Close w (Gromov.Targets.localMap (ymPack A))
      (Gromov.Targets.localMap (ymPack B)) → B ∈ U) ∧
  (∀ A : YMField n d, ContDiff ℝ ∞ A → ∀ w : Gromov.Targets.Window n (R n),
    ∃ B ∈ U, Gromov.Targets.Close w (Gromov.Targets.localMap (ymPack A))
      (Gromov.Targets.localMap (ymPack B)))

abbrev CurvPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private lemma card_curvPair_double (n : ℕ) :
    2 * Fintype.card (CurvPair n) + n = n * n := by
  have h1 : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } =
      Fintype.card { p : Fin n × Fin n // p.2 < p.1 } := by
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ => ⟨(p.2, p.1), hp⟩
        invFun := fun ⟨p, hp⟩ => ⟨(p.2, p.1), hp⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h2 : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = n := by
    refine (Fintype.card_congr
      { toFun := fun ⟨p, _⟩ => p.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hij⟩ => Subtype.ext (Prod.ext rfl hij)
        right_inv := fun _ => rfl }).trans (Fintype.card_fin n)
  have hpart : Fintype.card (Fin n × Fin n) =
      Fintype.card { p : Fin n × Fin n // p.1 < p.2 } +
      Fintype.card { p : Fin n × Fin n // p.2 < p.1 } +
      Fintype.card { p : Fin n × Fin n // p.1 = p.2 } := by
    classical
    rw [← Fintype.card_sum, ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun p =>
          if hlt : p.1 < p.2 then Sum.inl (Sum.inl ⟨p, hlt⟩)
          else if hgt : p.2 < p.1 then Sum.inl (Sum.inr ⟨p, hgt⟩)
          else Sum.inr ⟨p, le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)⟩
        invFun := fun s => match s with
          | Sum.inl (Sum.inl ⟨p, _⟩) => p
          | Sum.inl (Sum.inr ⟨p, _⟩) => p
          | Sum.inr ⟨p, _⟩ => p
        left_inv := fun p => by
          by_cases hlt : p.1 < p.2
          · simp [hlt]
          · by_cases hgt : p.2 < p.1
            · simp [hlt, hgt]
            · simp [hlt, hgt]
        right_inv := fun s => by
          rcases s with (⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
          · simp [hp]
          · simp [hp, not_lt.mpr hp.le]
          · simp [hp] }
  rw [Fintype.card_prod, Fintype.card_fin] at hpart
  dsimp only [CurvPair]
  omega

private lemma card_curvPair_lower {n : ℕ} (hn : 3 ≤ n) :
    n + 1 ≤ 2 * (Fintype.card (CurvPair n) - 1) := by
  have hd := card_curvPair_double n
  have hmul : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

def su2CurvVar {n : ℕ} (a : Fin 3) (p : CurvPair n) : Index n (n * 3) :=
  (finProdFinEquiv (p.1.2, a), unitMI p.1.1)

def su2Jet0 {n : ℕ} (i : Fin n) (a : Fin 3) : RingX n (n * 3) :=
  MvPolynomial.X (finProdFinEquiv (i, a), 0)

def su2Jet1 {n : ℕ} (i j : Fin n) (a : Fin 3) : RingX n (n * 3) :=
  MvPolynomial.X (finProdFinEquiv (j, a), unitMI i)

def su2BracketPoly {n : ℕ} (i j : Fin n) : Fin 3 → RingX n (n * 3)
  | 0 => su2Jet0 i 1 * su2Jet0 j 2 - su2Jet0 i 2 * su2Jet0 j 1
  | 1 => su2Jet0 i 2 * su2Jet0 j 0 - su2Jet0 i 0 * su2Jet0 j 2
  | 2 => su2Jet0 i 0 * su2Jet0 j 1 - su2Jet0 i 1 * su2Jet0 j 0

def su2CurvPoly {n : ℕ} (a : Fin 3) (p : CurvPair n) : RingX n (n * 3) :=
  su2Jet1 p.1.1 p.1.2 a - su2Jet1 p.1.2 p.1.1 a + su2BracketPoly p.1.1 p.1.2 a

def su2MinorPoly {n : ℕ} (a₀ a' : Fin 3) (p₀ p' : CurvPair n) : RingX n (n * 3) :=
  su2CurvPoly a₀ p₀ * su2CurvPoly a' p' - su2CurvPoly a₀ p' * su2CurvPoly a' p₀

def su2CurvMinorSum (n : ℕ) : RingX n (n * 3) :=
  ∑ a₀ : Fin 3, ∑ a' : Fin 3, ∑ p₀ : CurvPair n, ∑ p' : CurvPair n,
    (su2MinorPoly a₀ a' p₀ p') ^ 2

def su2Jet1Support (n : ℕ) : Finset (Index n (n * 3)) :=
  (Finset.univ.image fun r : Fin (n * 3) => (r, (0 : MI n))) ∪
  ((Finset.univ : Finset (Fin (n * 3) × Fin n)).image fun q => (q.1, unitMI q.2))

def su2CoverFamily (n : ℕ) : Finset (RingX n (n * 3)) :=
  ((Finset.univ : Finset (Fin 3 × CurvPair n)).image fun q => su2CurvPoly q.1 q.2) ∪
  ((Finset.univ : Finset ((Fin 3 × Fin 3) × (CurvPair n × CurvPair n))).image fun q =>
    su2MinorPoly q.1.1 q.1.2 q.2.1 q.2.2)

private lemma mem_su2Jet1Support_zero {n : ℕ} (r : Fin (n * 3)) :
    (r, (0 : MI n)) ∈ su2Jet1Support n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)

private lemma mem_su2Jet1Support_unit {n : ℕ} (r : Fin (n * 3)) (i : Fin n) :
    (r, unitMI i) ∈ su2Jet1Support n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, i), Finset.mem_univ _, rfl⟩)

private lemma su2Jet0_mem_subring {n : ℕ} (i : Fin n) (a : Fin 3) :
    su2Jet0 i a ∈ subringOf (su2Jet1Support n) :=
  MvPolynomial.X_mem_supported.mpr (mem_su2Jet1Support_zero _)

private lemma su2Jet1_mem_subring {n : ℕ} (i j : Fin n) (a : Fin 3) :
    su2Jet1 i j a ∈ subringOf (su2Jet1Support n) :=
  MvPolynomial.X_mem_supported.mpr (mem_su2Jet1Support_unit _ _)

private lemma su2BracketPoly_mem_subring {n : ℕ} (i j : Fin n) (a : Fin 3) :
    su2BracketPoly i j a ∈ subringOf (su2Jet1Support n) := by
  fin_cases a <;>
    exact sub_mem (mul_mem (su2Jet0_mem_subring _ _) (su2Jet0_mem_subring _ _))
      (mul_mem (su2Jet0_mem_subring _ _) (su2Jet0_mem_subring _ _))

private lemma su2CurvPoly_mem_subring {n : ℕ} (a : Fin 3) (p : CurvPair n) :
    su2CurvPoly a p ∈ subringOf (su2Jet1Support n) :=
  add_mem (sub_mem (su2Jet1_mem_subring _ _ _) (su2Jet1_mem_subring _ _ _))
    (su2BracketPoly_mem_subring _ _ _)

private lemma su2MinorPoly_mem_subring {n : ℕ} (a₀ a' : Fin 3) (p₀ p' : CurvPair n) :
    su2MinorPoly a₀ a' p₀ p' ∈ subringOf (su2Jet1Support n) :=
  sub_mem (mul_mem (su2CurvPoly_mem_subring _ _) (su2CurvPoly_mem_subring _ _))
    (mul_mem (su2CurvPoly_mem_subring _ _) (su2CurvPoly_mem_subring _ _))

private lemma unitMI_ne_zero' {n : ℕ} (i : Fin n) : unitMI i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [unitMI] at hi

private lemma unitMI_injective' {n : ℕ} {i j : Fin n} (h : unitMI i = unitMI j) : i = j := by
  by_contra hne
  have hi := congrFun h i
  simp [unitMI, hne] at hi

lemma pderiv_su2CurvVar_su2CurvPoly {n : ℕ} (a b : Fin 3) (p q : CurvPair n) :
    MvPolynomial.pderiv (su2CurvVar b q) (su2CurvPoly a p) =
      if a = b ∧ p = q then (1 : RingX n (n * 3)) else 0 := by
  have hbr0 : MvPolynomial.pderiv (su2CurvVar b q) (su2BracketPoly p.1.1 p.1.2 a) = 0 := by
    have h0 : ∀ k c, MvPolynomial.pderiv (su2CurvVar b q) (su2Jet0 k c) = 0 := fun k c => by
      unfold su2Jet0 su2CurvVar
      rw [MvPolynomial.pderiv_X]
      have hne : (finProdFinEquiv (k, c), (0 : MI n)) ≠ (finProdFinEquiv (q.1.2, b), unitMI q.1.1) := by
        intro heq
        exact unitMI_ne_zero' q.1.1 (congrArg Prod.snd heq).symm
      simp [hne]
    fin_cases a <;> simp [su2BracketPoly, h0]
  have hrev0 : MvPolynomial.pderiv (su2CurvVar b q) (su2Jet1 p.1.2 p.1.1 a) = 0 := by
    unfold su2Jet1 su2CurvVar
    rw [MvPolynomial.pderiv_X]
    have hne : (finProdFinEquiv (p.1.1, a), unitMI p.1.2) ≠
        (finProdFinEquiv (q.1.2, b), unitMI q.1.1) := by
      intro heq
      have h1 := finProdFinEquiv.injective (congrArg Prod.fst heq)
      have h2 := unitMI_injective' (congrArg Prod.snd heq)
      have hp1 : p.1.1 = q.1.2 := congrArg Prod.fst h1
      have hp2 : p.1.2 = q.1.1 := h2
      have hlt1 := p.2
      have hlt2 := q.2
      rw [hp1, hp2] at hlt1
      exact lt_asymm hlt1 hlt2
    simp [hne]
  unfold su2CurvPoly
  rw [map_add, map_sub, hbr0, hrev0, add_zero, sub_zero]
  unfold su2Jet1 su2CurvVar
  rw [MvPolynomial.pderiv_X]
  have hiff : (finProdFinEquiv (p.1.2, a), unitMI p.1.1) =
      (finProdFinEquiv (q.1.2, b), unitMI q.1.1) ↔ a = b ∧ p = q := by
    constructor
    · intro heq
      have h1 := finProdFinEquiv.injective (congrArg Prod.fst heq)
      have h2 := unitMI_injective' (congrArg Prod.snd heq)
      refine ⟨congrArg Prod.snd h1, Subtype.ext (Prod.ext h2 (congrArg Prod.fst h1))⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h : a = b ∧ p = q
  · simp [h]
  · simp [h, mt hiff.mp h]

theorem su2_curv_cover {n : ℕ} (hn : 3 ≤ n) :
    Gromov.Curved.Poly.Cover (su2Jet1Support n) (su2CoverFamily n) (su2CurvMinorSum n) := by
  classical
  intro pt hpt
  have hmin0 : ∀ a₀ a' p₀ p', pt (su2MinorPoly a₀ a' p₀ p') = 0 := by
    simp only [su2CurvMinorSum, map_sum, map_pow] at hpt
    intro a₀ a' p₀ p'
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hpt a₀ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h1 a' (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h2 p₀ (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h3 p' (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp h4
  by_cases hall : ∀ (a : Fin 3) (p : CurvPair n), pt (su2CurvPoly a p) = 0
  ·
    have hcard : n + 1 ≤ Fintype.card (Fin 3 × CurvPair n) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have hlow := card_curvPair_lower hn
      omega
    let e := (Fintype.equivFin (Fin 3 × CurvPair n)).symm
    let sel : Fin (n + 1) → Fin 3 × CurvPair n := fun k => e (Fin.castLE hcard k)
    have hsel_inj : Function.Injective sel :=
      e.injective.comp (Fin.castLE_injective hcard)
    let g : Fin (n + 1) → RingX n (n * 3) := fun k => su2CurvPoly (sel k).1 (sel k).2
    let u : Fin (n + 1) → Index n (n * 3) := fun k => su2CurvVar (sel k).1 (sel k).2
    refine ⟨g, u, fun k => ⟨?_, su2CurvPoly_mem_subring _ _, hall _ _, mem_su2Jet1Support_unit _ _⟩, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨sel k, Finset.mem_univ _, rfl⟩)
    · have hjac : jac pt g u = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        ext i j
        simp only [jac, Matrix.of_apply, g, u, pderiv_su2CurvVar_su2CurvPoly, Matrix.one_apply]
        have hiff : ((sel i).1 = (sel j).1 ∧ (sel i).2 = (sel j).2) ↔ i = j := by
          constructor
          · rintro ⟨h1, h2⟩; exact hsel_inj (Prod.ext h1 h2)
          · rintro rfl; exact ⟨rfl, rfl⟩
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, mt hiff.mp hij]
      rw [hjac, Matrix.det_one]
      exact one_ne_zero
  ·
    push Not at hall
    obtain ⟨a₀, p₀, hne⟩ := hall
    let SubA := { a : Fin 3 // a ≠ a₀ }
    let SubP := { p : CurvPair n // p ≠ p₀ }
    have hcardA : Fintype.card SubA = 2 := by
      simp [SubA, Fintype.card_subtype_compl]
    have hcardP : Fintype.card SubP = Fintype.card (CurvPair n) - 1 := by
      simp [SubP, Fintype.card_subtype_compl]
    have hcard : n + 1 ≤ Fintype.card (SubA × SubP) := by
      rw [Fintype.card_prod, hcardA, hcardP]
      exact card_curvPair_lower hn
    let e := (Fintype.equivFin (SubA × SubP)).symm
    let sel : Fin (n + 1) → SubA × SubP := fun k => e (Fin.castLE hcard k)
    have hsel_inj : Function.Injective sel :=
      e.injective.comp (Fin.castLE_injective hcard)
    let g : Fin (n + 1) → RingX n (n * 3) :=
      fun k => su2MinorPoly a₀ (sel k).1.val p₀ (sel k).2.val
    let u : Fin (n + 1) → Index n (n * 3) :=
      fun k => su2CurvVar (sel k).1.val (sel k).2.val
    refine ⟨g, u, fun k => ⟨?_, su2MinorPoly_mem_subring _ _ _ _, hmin0 _ _ _ _,
      mem_su2Jet1Support_unit _ _⟩, ?_⟩
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨((a₀, (sel k).1.val), (p₀, (sel k).2.val)), Finset.mem_univ _, rfl⟩)
    · have hjac : jac pt g u = Matrix.diagonal (fun _ : Fin (n + 1) => pt (su2CurvPoly a₀ p₀)) := by
        ext i j
        simp only [jac, Matrix.of_apply, g, u, su2MinorPoly, map_sub, Derivation.leibniz,
          smul_eq_mul, pderiv_su2CurvVar_su2CurvPoly, Matrix.diagonal_apply]
        have ha_ne : a₀ ≠ (sel j).1.val := (sel j).1.property.symm
        have hp_ne : p₀ ≠ (sel j).2.val := (sel j).2.property.symm
        have hiff : ((sel i).1.val = (sel j).1.val ∧ (sel i).2.val = (sel j).2.val) ↔ i = j := by
          constructor
          · rintro ⟨h1, h2⟩
            exact hsel_inj (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
          · rintro rfl; exact ⟨rfl, rfl⟩
        simp only [ha_ne, hp_ne, false_and, and_false, ↓reduceIte, mul_zero, add_zero]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, mt hiff.mp hij]
      rw [hjac, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => hne

private lemma word_exists_zero_eq {n : ℕ} : (word_exists (0 : MI n)).choose = [] := by
  have h := (word_exists (0 : MI n)).choose_spec
  refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
  have hc := h a
  have hpos : 0 < (word_exists (0 : MI n)).choose.count a := List.count_pos_iff.mpr ha
  simp at hc
  omega

private lemma word_exists_unitMI_eq {n : ℕ} (i : Fin n) :
    (word_exists (unitMI i)).choose = [i] := by
  have h := (word_exists (unitMI i)).choose_spec
  have hperm : (word_exists (unitMI i)).choose.Perm [i] := by
    refine List.perm_iff_count.mpr fun j => ?_
    rw [h j]
    by_cases hij : j = i
    · subst hij; simp [unitMI]
    · simp [unitMI, hij, Ne.symm hij]
  exact List.perm_singleton.mp hperm

private lemma weight_su2CurvMinorSum_le_one (n : ℕ) :
    Expr.weight (su2CurvMinorSum n) ≤ 1 := by
  have hmem : su2CurvMinorSum n ∈ subringOf (su2Jet1Support n) :=
    Subalgebra.sum_mem _ fun _ _ => Subalgebra.sum_mem _ fun _ _ =>
      Subalgebra.sum_mem _ fun _ _ => Subalgebra.sum_mem _ fun _ _ =>
        pow_mem (su2MinorPoly_mem_subring _ _ _ _) 2
  have hvars : (su2CurvMinorSum n).vars ⊆ su2Jet1Support n := MvPolynomial.mem_supported.mp hmem
  unfold Expr.weight
  refine Finset.sup_le fun t ht => ?_
  have htS := hvars ht
  rcases Finset.mem_union.mp htS with h0 | h1
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h0
    rw [← hr]; simp [word_exists_zero_eq]
  · obtain ⟨⟨r, i⟩, _, hr⟩ := Finset.mem_image.mp h1
    rw [← hr]; simp [word_exists_unitMI_eq]

private lemma gather_su2Jet0 {n : ℕ} (A : YMField n 3) (x : Vec n) (i : Fin n) (a : Fin 3) :
    gather 1 (jet 1 (ymPack A) x) (finProdFinEquiv (i, a), 0) = A x i a := by
  unfold gather
  rw [word_exists_zero_eq]
  simp only [probe, List.length_nil, Nat.zero_le, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.apply_apply, jet,
    iteratedFDeriv_zero_apply, ymPack, Equiv.symm_apply_apply]

private lemma gather_su2Jet1 {n : ℕ} {A : YMField n 3} {x : Vec n} (hA : ContDiffAt ℝ ∞ A x)
    (i j : Fin n) (a : Fin 3) :
    gather 1 (jet 1 (ymPack A) x) (finProdFinEquiv (j, a), unitMI i) =
      Gromov.Physics.pderiv i (fun y => A y j) x a := by
  unfold gather
  rw [word_exists_unitMI_eq]
  simp only [probe, List.length_singleton, le_refl, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.apply_apply, jet]
  have heq1 : iteratedFDeriv ℝ 1 (ymPack A) x (axes [i]) =
      fderiv ℝ (ymPack A) x (basisVector i) := by
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [heq1]
  have hP : ContDiffAt ℝ ∞ (ymPack A) x := by
    refine contDiffAt_pi.mpr fun r => ?_
    exact contDiffAt_pi.mp (contDiffAt_pi.mp hA (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2
  have hdP : DifferentiableAt ℝ (ymPack A) x := hP.differentiableAt (by simp)
  have hdAj : DifferentiableAt ℝ (fun y => A y j) x :=
    (contDiffAt_pi.mp hA j).differentiableAt (by simp)
  have hcomp : Gromov.Physics.pderiv i (ymPack A) x (finProdFinEquiv (j, a)) =
      Gromov.Physics.pderiv i (fun y => A y j a) x := by
    rw [← pderiv_pi_apply i (finProdFinEquiv (j, a)) hdP]
    simp only [ymPack, Equiv.symm_apply_apply]
  change Gromov.Physics.pderiv i (ymPack A) x (finProdFinEquiv (j, a)) = _
  rw [hcomp, pderiv_pi_apply i a hdAj]

private lemma eval_su2CurvPoly {n : ℕ} {A : YMField n 3} {x : Vec n} (hA : ContDiffAt ℝ ∞ A x)
    (a : Fin 3) (p : CurvPair n) :
    MvPolynomial.aeval (gather 1 (jet 1 (ymPack A) x)) (su2CurvPoly a p) =
      ymCurvature su2 A x p.1.1 p.1.2 a := by
  unfold su2CurvPoly ymCurvature
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
  have h1 : MvPolynomial.aeval (gather 1 (jet 1 (ymPack A) x)) (su2Jet1 p.1.1 p.1.2 a) =
      Gromov.Physics.pderiv p.1.1 (fun y => A y p.1.2) x a := by
    simp only [su2Jet1, MvPolynomial.aeval_X]; exact gather_su2Jet1 hA p.1.1 p.1.2 a
  have h2 : MvPolynomial.aeval (gather 1 (jet 1 (ymPack A) x)) (su2Jet1 p.1.2 p.1.1 a) =
      Gromov.Physics.pderiv p.1.2 (fun y => A y p.1.1) x a := by
    simp only [su2Jet1, MvPolynomial.aeval_X]; exact gather_su2Jet1 hA p.1.2 p.1.1 a
  have hbr : MvPolynomial.aeval (gather 1 (jet 1 (ymPack A) x)) (su2BracketPoly p.1.1 p.1.2 a) =
      su2.bracket (A x p.1.1) (A x p.1.2) a := by
    fin_cases a <;>
      simp [su2BracketPoly, su2Jet0, gather_su2Jet0, su2, su2Bracket]
  rw [h1, h2, hbr]

theorem su2_irreducible_of_denom_ne_zero {n : ℕ} {A : YMField n 3} {x : Vec n}
    (hA : ContDiffAt ℝ ∞ A x)
    (hne : denom (su2CurvMinorSum n) 1 (jet 1 (ymPack A) x) ≠ 0) :
    0 < (ymGram0 su2 A x).det ∧ YMInfinitesimallyIrreducible su2 A x := by
  have hex : ∃ a₀ a' p₀ p',
      MvPolynomial.aeval (gather 1 (jet 1 (ymPack A) x)) (su2MinorPoly a₀ a' p₀ p') ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold denom su2CurvMinorSum
    simp only [map_sum, map_pow]
    refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun a' _ =>
      Finset.sum_eq_zero fun p₀ _ => Finset.sum_eq_zero fun p' _ => ?_
    rw [hall a₀ a' p₀ p']; norm_num
  obtain ⟨a₀, a', p₀, p', hmin⟩ := hex
  let u : Vec 3 := ymCurvature su2 A x p₀.1.1 p₀.1.2
  let v : Vec 3 := ymCurvature su2 A x p'.1.1 p'.1.2
  have hdet2 : u a₀ * v a' - u a' * v a₀ ≠ 0 := by
    unfold su2MinorPoly at hmin
    simp only [map_sub, map_mul, eval_su2CurvPoly hA] at hmin
    change u a₀ * v a' - v a₀ * u a' ≠ 0 at hmin
    rwa [mul_comm (v a₀) (u a')] at hmin
  let p : Vec 3 := su2.bracket u v
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hc0 : u ⟨1, by omega⟩ * v ⟨2, by omega⟩ - u ⟨2, by omega⟩ * v ⟨1, by omega⟩ = 0 :=
      congrFun hp0 0
    have hc1 : u ⟨2, by omega⟩ * v ⟨0, by omega⟩ - u ⟨0, by omega⟩ * v ⟨2, by omega⟩ = 0 :=
      congrFun hp0 1
    have hc2 : u ⟨0, by omega⟩ * v ⟨1, by omega⟩ - u ⟨1, by omega⟩ * v ⟨0, by omega⟩ = 0 :=
      congrFun hp0 2
    apply hdet2
    fin_cases a₀ <;> fin_cases a' <;> dsimp only <;> linarith
  have hker_curv : ∀ w : Vec 3,
      (∀ i j, su2.bracket (ymCurvature su2 A x i j) w = 0) → w = 0 := fun w hker => by
    have hw1 : su2.bracket u w = 0 := hker p₀.1.1 p₀.1.2
    have hw2 : su2.bracket v w = 0 := hker p'.1.1 p'.1.2
    have hcr : su2.bracket p w = 0 := by
      have hj := su2.bracket_jacobi u v w
      rw [hw2, su2.bracket_zero_right, zero_add,
        su2.bracket_antisymm w u, su2.bracket_neg_right, hw1,
        su2.bracket_zero_right, neg_zero, zero_add, su2.bracket_antisymm] at hj
      exact neg_eq_zero.mp hj
    have hdot : euclInner p w = 0 := by
      have had := su2.ad_invariant u v w
      rw [hw1] at had
      simp only [euclInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at had
      exact had
    have hp_sq : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      have hpos := euclInner_self_pos hp_ne
      simpa only [euclInner, Fin.sum_univ_three, ← sq] using hpos
    have hc0 : p 1 * w 2 - p 2 * w 1 = 0 := congrFun hcr 0
    have hc1 : p 2 * w 0 - p 0 * w 2 = 0 := congrFun hcr 1
    have hc2 : p 0 * w 1 - p 1 * w 0 = 0 := congrFun hcr 2
    have hd0 : p 0 * w 0 + p 1 * w 1 + p 2 * w 2 = 0 := by
      simpa only [euclInner, Fin.sum_univ_three] using hdot
    have hlag : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
        (p 0 * w 0 + p 1 * w 1 + p 2 * w 2) ^ 2 +
        (p 1 * w 2 - p 2 * w 1) ^ 2 +
        (p 2 * w 0 - p 0 * w 2) ^ 2 +
        (p 0 * w 1 - p 1 * w 0) ^ 2 := by ring
    have hzero_lag : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) = 0 := by
      rw [hlag, hd0, hc0, hc1, hc2]; ring
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 :=
      (mul_eq_zero.mp hzero_lag).resolve_left hp_sq.ne'
    funext a
    fin_cases a <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  exact ⟨ymGram0_det_pos_of_ker su2 hker_curv,
    ymGram_det_pos_of_ker su2 fun w h1 _ => hker_curv w h1⟩

private lemma chart_eq_refl_rn {n : ℕ} (c : Chart n (R n)) :
    c.val = OpenPartialHomeomorph.refl (R n) := by
  have hc : c.val ∈ ({OpenPartialHomeomorph.refl (R n)} : Set (OpenPartialHomeomorph (R n) (R n))) :=
    c.property
  exact Set.mem_singleton_iff.mp hc

private lemma smoothMap_iff_contDiff_rn {n q : ℕ} (X : R n → R q) :
    SmoothMap n X ↔ ContDiff ℝ ∞ X := by
  constructor
  · intro h
    have hc : OpenPartialHomeomorph.refl (R n) ∈ atlas (R n) (R n) := by simp [atlas]
    have h1 := h ⟨OpenPartialHomeomorph.refl (R n), hc⟩
    simpa [localMap, contDiffOn_univ] using h1
  · intro h c
    have hceq := chart_eq_refl_rn c
    have hloc : localMap X c = X := by funext x; simp [localMap, hceq]
    rw [hloc, hceq]
    exact h.contDiffOn

private lemma admissible_eq_clear_rn {n q : ℕ} (C : Gromov.Targets.Cover n (R n))
    (b : RingX n q) (k : ℕ) :
    C.admissible b k = {X : R n → R q | ContDiff ℝ ∞ X ∧ ∀ x, denom b k (jet k X x) ≠ 0} := by
  ext X
  constructor
  · rintro ⟨hsm, hgood⟩
    refine ⟨(smoothMap_iff_contDiff_rn X).mp hsm, fun x => ?_⟩
    obtain ⟨i, hi⟩ := C.covers x
    have hceq := chart_eq_refl_rn (C.chart i)
    have hmem : x ∈ (C.chart i).val '' C.K i := by
      rw [hceq]; exact ⟨x, interior_subset hi, rfl⟩
    have hg := hgood i x hmem
    have hloc : localMap X (C.chart i) = X := by funext y; simp [localMap, hceq]
    simpa [Gromov.Targets.domain, hloc] using hg
  · rintro ⟨hsm, hne⟩
    refine ⟨(smoothMap_iff_contDiff_rn X).mpr hsm, fun i y _ => ?_⟩
    have hceq := chart_eq_refl_rn (C.chart i)
    have hloc : localMap X (C.chart i) = X := by funext z; simp [localMap, hceq]
    simpa [Gromov.Targets.domain, hloc] using hne y

theorem ym_su2_all_points_irreducible {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Set (YMField n 3),
      YMStrongGeneric n 3 U ∧
      Gromov.Curved.Generic n (n * 3) (ymPack '' U) ∧
      ∀ A ∈ U, (∀ x : Vec n, 0 < (ymGram0 su2 A x).det ∧ YMInfinitesimallyIrreducible su2 A x) ∧
        YMIrreducibleOn su2 Set.univ A := by
  obtain ⟨C⟩ := Gromov.Targets.Cover.exists_cover n (R n)
  let U : Set (YMField n 3) :=
    { A | ContDiff ℝ ∞ A ∧ ∀ x : Vec n, denom (su2CurvMinorSum n) 1 (jet 1 (ymPack A) x) ≠ 0 }
  have hS_ne : (su2Jet1Support n).Nonempty :=
    ⟨(⟨0, by omega⟩, 0), mem_su2Jet1Support_zero _⟩
  have hcov := su2_curv_cover hn
  have hwt := weight_su2CurvMinorSum_le_one n
  have hpack_img : ymPack '' U = C.admissible (su2CurvMinorSum n) 1 := by
    rw [admissible_eq_clear_rn C (su2CurvMinorSum n) 1]
    ext X
    constructor
    · rintro ⟨A, ⟨hA, hne⟩, rfl⟩
      exact ⟨ymPack_contDiff_iff.mpr hA, hne⟩
    · rintro ⟨hX, hne⟩
      refine ⟨ymUnpack X, ⟨ymPack_contDiff_iff.mp (by rw [ymPack_ymUnpack]; exact hX), ?_⟩,
        ymPack_ymUnpack X⟩
      simpa only [ymPack_ymUnpack] using hne
  have hgen : YMStrongGeneric n 3 U := by
    refine ⟨fun _ hA => hA.1, ?_, ?_⟩
    · intro A hA
      have hmem : ymPack A ∈ C.admissible (su2CurvMinorSum n) 1 := by
        rw [← hpack_img]; exact ⟨A, hA, rfl⟩
      obtain ⟨w, hw⟩ := C.strong_open (su2CurvMinorSum n) 1 (ymPack A) hmem
      refine ⟨w, fun B hB hcl => ?_⟩
      have hBadm : ymPack B ∈ C.admissible (su2CurvMinorSum n) 1 :=
        hw (ymPack B) ((smoothMap_iff_contDiff_rn _).mpr (ymPack_contDiff_iff.mpr hB)) hcl
      rw [admissible_eq_clear_rn] at hBadm
      exact ⟨hB, hBadm.2⟩
    · intro A hA w
      obtain ⟨Y, hY, hcl⟩ := Gromov.Curved.Poly.strong_dense C hS_ne hcov hwt
        (ymPack A) ((smoothMap_iff_contDiff_rn _).mpr (ymPack_contDiff_iff.mpr hA)) w
      rw [admissible_eq_clear_rn] at hY
      refine ⟨ymUnpack Y, ⟨ymPack_contDiff_iff.mp (by rw [ymPack_ymUnpack]; exact hY.1), ?_⟩, ?_⟩
      · simpa only [ymPack_ymUnpack] using hY.2
      · simpa only [ymPack_ymUnpack] using hcl
  have hcurved : Gromov.Curved.Generic n (n * 3) (ymPack '' U) := by
    rw [hpack_img]
    exact Gromov.Curved.Poly.manifold_generic C hS_ne hcov hwt
  refine ⟨U, hgen, hcurved, fun A hA => ?_⟩
  have hpt : ∀ x : Vec n, 0 < (ymGram0 su2 A x).det ∧ YMInfinitesimallyIrreducible su2 A x :=
    fun x => su2_irreducible_of_denom_ne_zero hA.1.contDiffAt (hA.2 x)
  exact ⟨hpt, ymInfinitesimallyIrreducible_implies_irreducible su2 isOpen_univ
    (fun _ _ => hA.1.contDiffAt) (fun x _ => (hpt x).2)⟩

theorem ym_su2_all_points_irreducible_n3 :
    ∃ U : Set (YMField 3 3),
      YMStrongGeneric 3 3 U ∧
      Gromov.Curved.Generic 3 9 (ymPack '' U) ∧
      ∀ A ∈ U, (∀ x : Vec 3, 0 < (ymGram0 su2 A x).det ∧ YMInfinitesimallyIrreducible su2 A x) ∧
        YMIrreducibleOn su2 Set.univ A :=
  ym_su2_all_points_irreducible (by omega : 3 ≤ 3)

theorem ym_su2_all_points_irreducible_n4 :
    ∃ U : Set (YMField 4 3),
      YMStrongGeneric 4 3 U ∧
      Gromov.Curved.Generic 4 12 (ymPack '' U) ∧
      ∀ A ∈ U, (∀ x : Vec 4, 0 < (ymGram0 su2 A x).det ∧ YMInfinitesimallyIrreducible su2 A x) ∧
        YMIrreducibleOn su2 Set.univ A :=
  ym_su2_all_points_irreducible (by omega : 3 ≤ 4)

theorem ym_su2_all_points_gauss_gluing {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Set (YMField n 3),
      YMStrongGeneric n 3 U ∧
      ∀ A ∈ U,
        (∀ x : Vec n, YMInfinitesimallyIrreducible su2 A x) ∧
        (∀ {K : Set (Vec n)}, IsClosed K →
          ∀ {E : YMField n 3} {ρ : YMGauge n 3},
            ContDiff ℝ ∞ E → ContDiff ℝ ∞ ρ → Gromov.Nash.Off K ρ →
            ∃ e : YMField n 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec n, ymGauss su2 A (E + e) x = ymGauss su2 A E x + ρ x) ∧
              (ρ = 0 → e = 0)) ∧
        (∀ {K : Set (Vec n)}, IsClosed K →
          ∀ {E : YMField n 3},
            ContDiff ℝ ∞ E → Gromov.Nash.Off K (ymGauss su2 A E) →
            ∃ e : YMField n 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec n, ymGauss su2 A (E + e) x = 0)) ∧
        (∀ {K : Set (Vec n)}, IsCompact K →
          ∃ ε > 0, ∀ (E a : YMField n 3) (ρ : YMGauge n 3),
            ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
            Gromov.Nash.Off K a → Gromov.Nash.Small 2 a ε → Gromov.Nash.Off K ρ →
            ∃ e : YMField n 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec n, ymGauss su2 (A + a) (E + e) x = ymGauss su2 A E x + ρ x) ∧
              (a = 0 → ρ = 0 → e = 0)) := by
  obtain ⟨U, hgen, _, hall⟩ := ym_su2_all_points_irreducible hn
  refine ⟨U, hgen, fun A hA => ?_⟩
  have hA_cd : ContDiff ℝ ∞ A := hgen.1 A hA
  have hirr : ∀ x : Vec n, YMInfinitesimallyIrreducible su2 A x := fun x => ((hall A hA).1 x).2
  refine ⟨hirr, ?_, ?_, ?_⟩
  · intro K hK E ρ hE hρ hρ_off
    have ha0_cd : ContDiff ℝ ∞ (0 : YMField n 3) := contDiff_const
    have ha0_off : Gromov.Nash.Off K (0 : YMField n 3) := fun _ _ => rfl
    obtain ⟨e, he_cd, he_off, he_eq, he_stat⟩ :=
      ym_nonlinear_localized_correction su2 isOpen_univ hK (subset_univ K)
        (A := A) (E := E) (a := (0 : YMField n 3)) (ρ := ρ)
        hA_cd hE ha0_cd hρ ha0_off hρ_off
        (fun x _ => by rw [add_zero]; exact hirr x)
    exact ⟨e, he_cd, he_off, fun x => by simpa only [add_zero] using he_eq x, he_stat rfl⟩
  · intro K hK E hE hdef_off
    have ha0_cd : ContDiff ℝ ∞ (0 : YMField n 3) := contDiff_const
    have ha0_off : Gromov.Nash.Off K (0 : YMField n 3) := fun _ _ => rfl
    obtain ⟨e, he_cd, he_off, he_eq⟩ :=
      ym_nonlinear_gauss_restoration su2 isOpen_univ hK (subset_univ K)
        (A := A) (E := E) (a := (0 : YMField n 3))
        hA_cd hE ha0_cd ha0_off hdef_off
        (fun x _ => by rw [add_zero]; exact hirr x)
    exact ⟨e, he_cd, he_off, fun x => by simpa only [add_zero] using he_eq x⟩
  · intro K hK
    let Lset : Set (Vec n) := Metric.cthickening 1 K
    have hL : IsCompact Lset := hK.cthickening
    have hKL : K ⊆ interior Lset :=
      (Metric.self_subset_thickening zero_lt_one K).trans
        (interior_maximal (Metric.thickening_subset_cthickening 1 K) Metric.isOpen_thickening)
    exact ym_nonlinear_perturbation_exists su2 hK.isClosed hL hKL hA_cd (fun x _ => hirr x)

theorem ym_su2_all_points_gauss_gluing_n3 :
    ∃ U : Set (YMField 3 3),
      YMStrongGeneric 3 3 U ∧
      ∀ A ∈ U,
        (∀ x : Vec 3, YMInfinitesimallyIrreducible su2 A x) ∧
        (∀ {K : Set (Vec 3)}, IsClosed K →
          ∀ {E : YMField 3 3} {ρ : YMGauge 3 3},
            ContDiff ℝ ∞ E → ContDiff ℝ ∞ ρ → Gromov.Nash.Off K ρ →
            ∃ e : YMField 3 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec 3, ymGauss su2 A (E + e) x = ymGauss su2 A E x + ρ x) ∧
              (ρ = 0 → e = 0)) ∧
        (∀ {K : Set (Vec 3)}, IsClosed K →
          ∀ {E : YMField 3 3},
            ContDiff ℝ ∞ E → Gromov.Nash.Off K (ymGauss su2 A E) →
            ∃ e : YMField 3 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec 3, ymGauss su2 A (E + e) x = 0)) ∧
        (∀ {K : Set (Vec 3)}, IsCompact K →
          ∃ ε > 0, ∀ (E a : YMField 3 3) (ρ : YMGauge 3 3),
            ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
            Gromov.Nash.Off K a → Gromov.Nash.Small 2 a ε → Gromov.Nash.Off K ρ →
            ∃ e : YMField 3 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec 3, ymGauss su2 (A + a) (E + e) x = ymGauss su2 A E x + ρ x) ∧
              (a = 0 → ρ = 0 → e = 0)) :=
  ym_su2_all_points_gauss_gluing (by omega : 3 ≤ 3)

theorem ym_su2_all_points_gauss_gluing_n4 :
    ∃ U : Set (YMField 4 3),
      YMStrongGeneric 4 3 U ∧
      ∀ A ∈ U,
        (∀ x : Vec 4, YMInfinitesimallyIrreducible su2 A x) ∧
        (∀ {K : Set (Vec 4)}, IsClosed K →
          ∀ {E : YMField 4 3} {ρ : YMGauge 4 3},
            ContDiff ℝ ∞ E → ContDiff ℝ ∞ ρ → Gromov.Nash.Off K ρ →
            ∃ e : YMField 4 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec 4, ymGauss su2 A (E + e) x = ymGauss su2 A E x + ρ x) ∧
              (ρ = 0 → e = 0)) ∧
        (∀ {K : Set (Vec 4)}, IsClosed K →
          ∀ {E : YMField 4 3},
            ContDiff ℝ ∞ E → Gromov.Nash.Off K (ymGauss su2 A E) →
            ∃ e : YMField 4 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec 4, ymGauss su2 A (E + e) x = 0)) ∧
        (∀ {K : Set (Vec 4)}, IsCompact K →
          ∃ ε > 0, ∀ (E a : YMField 4 3) (ρ : YMGauge 4 3),
            ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
            Gromov.Nash.Off K a → Gromov.Nash.Small 2 a ε → Gromov.Nash.Off K ρ →
            ∃ e : YMField 4 3, ContDiff ℝ ∞ e ∧ Gromov.Nash.Off K e ∧
              (∀ x : Vec 4, ymGauss su2 (A + a) (E + e) x = ymGauss su2 A E x + ρ x) ∧
              (a = 0 → ρ = 0 → e = 0)) :=
  ym_su2_all_points_gauss_gluing (by omega : 3 ≤ 4)

end AllPointsSU2

end YMMassGap
end
