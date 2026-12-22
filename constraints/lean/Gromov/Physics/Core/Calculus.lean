module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set

namespace Gromov.Physics

abbrev Vec (n : ℕ) := Fin n → ℝ

abbrev SMat (n : ℕ) := Fin n → Fin n → ℝ

def eVec {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1

def toMat {n : ℕ} (A : SMat n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of A

@[simp] lemma toMat_apply {n : ℕ} (A : SMat n) (i j : Fin n) : toMat A i j = A i j := rfl

def matDet {n : ℕ} (A : SMat n) : ℝ := (toMat A).det

def matAdj {n : ℕ} (A : SMat n) : SMat n := fun i j => (toMat A).adjugate i j

def matInv {n : ℕ} (A : SMat n) : SMat n := fun i j => (toMat A)⁻¹ i j

def matOne (n : ℕ) : SMat n := fun i j => (1 : Matrix (Fin n) (Fin n) ℝ) i j

@[simp] lemma toMat_matInv {n : ℕ} (A : SMat n) : toMat (matInv A) = (toMat A)⁻¹ := rfl
@[simp] lemma toMat_matAdj {n : ℕ} (A : SMat n) : toMat (matAdj A) = (toMat A).adjugate := rfl
@[simp] lemma toMat_matOne (n : ℕ) : toMat (matOne n) = (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

variable {n d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def euclInner (u v : Vec d) : ℝ := ∑ a : Fin d, u a * v a

lemma euclInner_comm (u v : Vec d) : euclInner u v = euclInner v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma euclInner_add_left (u v w : Vec d) :
    euclInner (u + v) w = euclInner u w + euclInner v w := by
  simp only [euclInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma euclInner_add_right (u v w : Vec d) :
    euclInner u (v + w) = euclInner u v + euclInner u w := by
  simp only [euclInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma euclInner_smul_left (c : ℝ) (u v : Vec d) :
    euclInner (c • u) v = c * euclInner u v := by
  simp only [euclInner, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma euclInner_smul_right (c : ℝ) (u v : Vec d) :
    euclInner u (c • v) = c * euclInner u v := by
  simp only [euclInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma euclInner_neg_left (u v : Vec d) : euclInner (-u) v = -euclInner u v := by
  simp only [euclInner, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma euclInner_neg_right (u v : Vec d) : euclInner u (-v) = -euclInner u v := by
  simp only [euclInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma euclInner_self_nonneg (u : Vec d) : 0 ≤ euclInner u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma euclInner_self_eq_zero {u : Vec d} : euclInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext a
    have ha : u a * u a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h a (Finset.mem_univ a)
    exact mul_self_eq_zero.mp ha
  · rintro rfl; simp [euclInner]

lemma euclInner_self_pos {u : Vec d} (hu : u ≠ 0) : 0 < euclInner u u :=
  lt_of_le_of_ne (euclInner_self_nonneg u) (Ne.symm (mt euclInner_self_eq_zero.mp hu))

def pderiv (i : Fin n) (f : Vec n → F) (x : Vec n) : F :=
  fderiv ℝ f x (eVec i)

lemma pderiv_eq_fderiv (i : Fin n) (f : Vec n → F) (x : Vec n) :
    pderiv i f x = fderiv ℝ f x (eVec i) := rfl

lemma pderiv_congr {f g : Vec n → F} {x : Vec n} (i : Fin n) (h : f =ᶠ[𝓝 x] g) :
    pderiv i f x = pderiv i g x := by
  simp only [pderiv, h.fderiv_eq]

lemma pderiv_const (i : Fin n) (c : F) (x : Vec n) :
    pderiv i (fun _ => c) x = 0 := by
  simp [pderiv]

lemma pderiv_add {f g : Vec n → F} {x : Vec n} (i : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  change fderiv ℝ (f + g) x (eVec i) = _
  rw [fderiv_add hf hg]
  rfl

lemma pderiv_sub {f g : Vec n → F} {x : Vec n} (i : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  change fderiv ℝ (f - g) x (eVec i) = _
  rw [fderiv_sub hf hg]
  rfl

lemma pderiv_neg {f : Vec n → F} {x : Vec n} (i : Fin n) :
    pderiv i (fun y => -f y) x = -pderiv i f x := by
  change fderiv ℝ (-f) x (eVec i) = _
  rw [fderiv_neg]
  rfl

lemma pderiv_const_smul {f : Vec n → F} {x : Vec n} (i : Fin n) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c • f y) x = c • pderiv i f x := by
  change fderiv ℝ (c • f) x (eVec i) = _
  rw [fderiv_const_smul hf]
  rfl

lemma pderiv_const_mul {f : Vec n → ℝ} {x : Vec n} (i : Fin n) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x :=
  pderiv_const_smul i c hf

lemma pderiv_mul {f g : Vec n → ℝ} {x : Vec n} (i : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (eVec i) = _
  rw [h]
  change f x * fderiv ℝ g x (eVec i) + g x * fderiv ℝ f x (eVec i) = _
  unfold pderiv
  ring

lemma pderiv_sum {ι : Type*} (s : Finset ι) {f : ι → Vec n → F} {x : Vec n} (i : Fin n)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  have h : HasFDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [pderiv, h.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ F (eVec i)) _ s

lemma pderiv_pi_apply {ι : Type*} [Fintype ι] {f : Vec n → ι → ℝ} {x : Vec n}
    (i : Fin n) (a : ι) (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => f y a) x = pderiv i f x a := by
  let P : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  have h : HasFDerivAt (P ∘ f) (P.comp (fderiv ℝ f x)) x :=
    P.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (P ∘ f) x (eVec i) = pderiv i f x a
  rw [h.fderiv]
  rfl

lemma pderiv_contDiffAt {f : Vec n → F} {x : Vec n} (i : Fin n) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (pderiv i f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma pderiv_contDiff {f : Vec n → F} (i : Fin n) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pderiv i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasDerivAt_pderiv_line {f : Vec n → F} {x : Vec n} (i : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • eVec i)) (pderiv i f x) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • eVec i) (eVec i) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (eVec i))
    simpa only [zero_add, one_smul] using h1
  have h0 : x + (0 : ℝ) • eVec i = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • eVec i) := by
    rw [h0]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

theorem pderiv_comm {f : Vec n → F} {x : Vec n} (i j : Fin n) (hf : ContDiffAt ℝ ∞ f x) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hstep : ∀ a b : Fin n,
      pderiv a (pderiv b f) x = fderiv ℝ (fderiv ℝ f) x (eVec a) (eVec b) := by
    intro a b
    let ev : (Vec n →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (eVec b)
    have heval : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdf.hasFDerivAt
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (eVec a) = _
    rw [heval.fderiv]
    rfl
  rw [hstep i j, hstep j i]
  exact hsymm.eq (eVec i) (eVec j)

lemma pderiv_coord (i j : Fin n) (x : Vec n) :
    pderiv i (fun y : Vec n => y j) x = if i = j then 1 else 0 := by
  let P : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have h : HasFDerivAt P P x := P.hasFDerivAt
  change fderiv ℝ P x (eVec i) = _
  rw [h.fderiv]
  simp only [P, ContinuousLinearMap.proj_apply, eVec, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

def IsSymm (A : SMat n) : Prop := ∀ i j, A i j = A j i

def PosDef (g : SMat n) : Prop :=
  ∀ v : Vec n, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j * g i j

lemma isSymm_iff_transpose {A : SMat n} :
    IsSymm A ↔ (toMat A)ᵀ = toMat A := by
  constructor
  · intro h; ext i j; exact h j i
  · intro h i j; exact congrFun (congrFun h j) i

lemma isSymm_iff_isHermitian {A : SMat n} :
    IsSymm A ↔ (toMat A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_iff_transpose]

theorem posDef_iff_matrixPosDef {g : SMat n} :
    (IsSymm g ∧ PosDef g) ↔ Matrix.PosDef (toMat g) := by
  unfold Matrix.PosDef
  rw [isSymm_iff_isHermitian]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hp x hx
    have hv : (x : Vec n) ≠ 0 := fun h => hx (DFunLike.coe_injective h)
    have hpos := hp (x : Vec n) hv
    have heq : (x.sum fun i xi => x.sum fun j xj => star xi * toMat g i j * xj) =
        ∑ i, ∑ j, (x : Vec n) i * (x : Vec n) j * g i j := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [star_trivial]; ring
    rwa [heq]
  · intro hp v hv
    let x : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm v
    have hx : x ≠ 0 := by
      intro h; apply hv
      have h0 : (Finsupp.equivFunOnFinite x : Vec n) = 0 := by rw [h]; rfl
      simpa [x] using h0
    have hpos := hp hx
    have heq : (x.sum fun i xi => x.sum fun j xj => star xi * toMat g i j * xj) =
        ∑ i, ∑ j, v i * v j * g i j := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [x, star_trivial]; ring
    rwa [← heq]

theorem det_pos_of_posDef {g : SMat n} (hs : IsSymm g) (hp : PosDef g) : 0 < matDet g :=
  (posDef_iff_matrixPosDef.mp ⟨hs, hp⟩).det_pos

theorem det_ne_zero_of_posDef {g : SMat n} (hs : IsSymm g) (hp : PosDef g) : matDet g ≠ 0 :=
  (det_pos_of_posDef hs hp).ne'

lemma inv_mul_eq_one {g : SMat n} (hdet : matDet g ≠ 0) :
    toMat (matInv g) * toMat g = 1 :=
  Matrix.nonsing_inv_mul (toMat g) (isUnit_iff_ne_zero.mpr hdet)

lemma mul_inv_eq_one {g : SMat n} (hdet : matDet g ≠ 0) :
    toMat g * toMat (matInv g) = 1 :=
  Matrix.mul_nonsing_inv (toMat g) (isUnit_iff_ne_zero.mpr hdet)

lemma inv_mul_sum {g : SMat n} (hdet : matDet g ≠ 0) (i j : Fin n) :
    ∑ m, matInv g i m * g m j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (inv_mul_eq_one hdet) i) j
  simpa [matInv, toMat, Matrix.mul_apply, Matrix.one_apply] using h

lemma mul_inv_sum {g : SMat n} (hdet : matDet g ≠ 0) (i j : Fin n) :
    ∑ m, g i m * matInv g m j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (mul_inv_eq_one hdet) i) j
  simpa [matInv, toMat, Matrix.mul_apply, Matrix.one_apply] using h

lemma isSymm_inv {g : SMat n} (hs : IsSymm g) : IsSymm (matInv g) := by
  rw [isSymm_iff_transpose] at hs ⊢
  rw [toMat_matInv, Matrix.transpose_nonsing_inv, hs]

lemma posDef_inv {g : SMat n} (hs : IsSymm g) (hp : PosDef g) : PosDef (matInv g) := by
  have hdet := det_ne_zero_of_posDef hs hp
  intro v hv
  let w : Vec n := fun i => ∑ j, matInv g i j * v j
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    funext i
    have h1 : ∑ k, g i k * w k = 0 := by simp [hw0]
    have h2 : ∑ k, g i k * w k = v i := by
      simp only [w, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ k, g i k * (matInv g k j * v j) = (if i = j then 1 else 0) * v j := by
        intro j
        rw [← mul_inv_sum hdet i j, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp [this]
    have hvi : v i = 0 := h2.symm.trans h1
    exact hvi
  have hpos := hp w hw
  have heq : ∑ i, ∑ j, w i * w j * g i j = ∑ i, ∑ j, v i * v j * matInv g i j := by
    have hstep : ∀ i, ∑ j, w j * g i j = v i := by
      intro i
      simp only [w, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ j, matInv g j k * v k * g i j = (if i = k then 1 else 0) * v k := by
        intro k
        rw [← mul_inv_sum hdet i k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp [this]
    calc
      ∑ i, ∑ j, w i * w j * g i j
          = ∑ i, w i * (∑ j, w j * g i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, w i * v i := by simp only [hstep]
      _ = ∑ i, ∑ j, v i * v j * matInv g i j := by
            simp only [w, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [isSymm_inv hs i j]; ring
  rwa [← heq]

lemma isSymm_one : IsSymm (matOne n) := fun i j => by
  simp [matOne, Matrix.one_apply, eq_comm]

lemma posDef_one : PosDef (matOne n) := by
  intro v hv
  have heq : ∑ i, ∑ j, v i * v j * matOne n i j = euclInner v v := by
    simp [matOne, Matrix.one_apply, euclInner]
  rw [heq]
  exact euclInner_self_pos hv

theorem gram_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (hinj : ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0) :
    (Mᵀ * M).PosDef := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro x hx
    have hv : (x : ι → ℝ) ≠ 0 := fun h => hx (DFunLike.coe_injective h)
    have hMv : M *ᵥ (x : ι → ℝ) ≠ 0 := fun h => hv (hinj _ h)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hMv
    have heq : (x.sum fun i xi => x.sum fun j xj => star xi * (Mᵀ * M) i j * xj) =
        ∑ r : κ, (M *ᵥ (x : ι → ℝ)) r * (M *ᵥ (x : ι → ℝ)) r := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      have hinner : ∀ i : ι, (x.sum fun j xj => star (x i) * (Mᵀ * M) i j * xj) =
          ∑ j : ι, star (x i) * (Mᵀ * M) i j * x j := fun i =>
        Finsupp.sum_fintype _ _ (by simp)
      simp_rw [hinner, Matrix.mul_apply, Matrix.transpose_apply, star_trivial,
        Matrix.mulVec, dotProduct]
      calc
        ∑ i, ∑ j, (x : ι → ℝ) i * (∑ r, M r i * M r j) * (x : ι → ℝ) j
            = ∑ i, ∑ j, ∑ r, ((x : ι → ℝ) i * M r i) * ((x : ι → ℝ) j * M r j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ i, ∑ r, ∑ j, ((x : ι → ℝ) i * M r i) * ((x : ι → ℝ) j * M r j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ r, ∑ i, ∑ j, ((x : ι → ℝ) i * M r i) * ((x : ι → ℝ) j * M r j) :=
              Finset.sum_comm
        _ = ∑ r, (∑ i, M r i * (x : ι → ℝ) i) * (∑ j, M r j * (x : ι → ℝ) j) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact Finset.sum_pos' (fun r _ => mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ k ∈ s.erase i, f k t₀) * f' i) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℝ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have heq : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert ha
    rw [heq]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have htail : ∑ i ∈ s, (∏ k ∈ (insert a s).erase i, f k t₀) * f' i =
        f a t₀ * ∑ i ∈ s, (∏ k ∈ s.erase i, f k t₀) * f' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]
    rw [htail]; ring

lemma contDiff_smat_entry (i j : Fin n) : ContDiff ℝ ∞ (fun A : SMat n => A i j) :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec n) i)).contDiff

lemma contDiff_matrix_det : ContDiff ℝ ∞ (matDet (n := n)) := by
  have h : matDet (n := n) =
      fun A => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A (σ i) i := by
    funext A
    unfold matDet
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_finset_prod Finset.univ fun i _ => contDiff_smat_entry (σ i) i

lemma contDiff_matrix_adjugate : ContDiff ℝ ∞ (matAdj (n := n)) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h : (fun A : SMat n => matAdj A i j) =
      fun A => matDet (fun r c => (toMat A).updateRow j (Pi.single i 1) r c) := by
    funext A
    exact Matrix.adjugate_apply (toMat A) i j
  rw [h]
  refine contDiff_matrix_det.comp ?_
  refine contDiff_pi.mpr fun r => contDiff_pi.mpr fun c => ?_
  by_cases hrc : r = j
  · subst hrc
    simpa [Matrix.updateRow_self] using
      (contDiff_const (c := (Pi.single (M := fun _ => ℝ) i (1 : ℝ) c : ℝ)))
  · simpa [Matrix.updateRow_ne hrc] using contDiff_smat_entry r c

lemma contDiffAt_matrix_inv {A : SMat n} (hdet : matDet A ≠ 0) :
    ContDiffAt ℝ ∞ (matInv (n := n)) A := by
  have hev : matInv (n := n) =ᶠ[𝓝 A] fun B => (matDet B)⁻¹ • matAdj B := by
    filter_upwards [(contDiff_matrix_det.continuous.isOpen_preimage _ isOpen_ne).mem_nhds hdet]
      with B hB
    funext i j
    change (toMat B)⁻¹ i j = (toMat B).det⁻¹ * (toMat B).adjugate i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((contDiff_matrix_det.contDiffAt.inv hdet).smul
    contDiff_matrix_adjugate.contDiffAt).congr_of_eventuallyEq hev

lemma contDiffOn_matrix_inv :
    ContDiffOn ℝ ∞ (matInv (n := n)) { A : SMat n | matDet A ≠ 0 } :=
  fun _ hA => (contDiffAt_matrix_inv hA).contDiffWithinAt

lemma isOpen_det_ne_zero : IsOpen { A : SMat n | matDet A ≠ 0 } :=
  contDiff_matrix_det.continuous.isOpen_preimage _ isOpen_ne

lemma isOpen_det_pos : IsOpen { A : SMat n | 0 < matDet A } :=
  contDiff_matrix_det.continuous.isOpen_preimage _ isOpen_Ioi

lemma contDiffAt_sqrt_det {A : SMat n} (hdet : 0 < matDet A) :
    ContDiffAt ℝ ∞ (fun B : SMat n => Real.sqrt (matDet B)) A :=
  ContDiffAt.sqrt contDiff_matrix_det.contDiffAt hdet.ne'

theorem hasDerivAt_matrix_det {M : ℝ → SMat n} {M' : SMat n} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => matDet (M t)) (∑ i, ∑ j, matAdj (M t₀) j i * M' i j) t₀ := by
  have hdet_eq : ∀ t, matDet (M t) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M t i (σ i) := by
    intro t
    unfold matDet
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  have hderiv : HasDerivAt (fun t => matDet (M t))
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin n, (∏ k ∈ Finset.univ.erase i, M t₀ k (σ k)) * M' i (σ i)) t₀ := by
    simp_rw [hdet_eq]
    refine HasDerivAt.fun_sum fun σ _ =>
      (hasDerivAt_finset_prod Finset.univ fun i _ => hM i (σ i)).const_mul _
  convert hderiv using 1
  let A₀ : Matrix (Fin n) (Fin n) ℝ := toMat (M t₀)
  have hrow : ∀ i : Fin n,
      (A₀.updateRow i (M' i)).det =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ k ∈ Finset.univ.erase i, M t₀ k (σ k)) * M' i (σ i)) := by
    intro i
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (A₀.updateRow i (M' i)) k (σ k))
      (Finset.mem_univ i), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [A₀, Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]
    · simp [Matrix.updateRow_self]
  have hrow_adj : ∀ i : Fin n,
      (A₀.updateRow i (M' i)).det = ∑ j : Fin n, matAdj (M t₀) j i * M' i j := by
    intro i
    have hdet_zero : (A₀.updateRow i 0).det = 0 := by
      have h0 := Matrix.det_updateRow_smul A₀ i (0 : ℝ) (0 : Fin n → ℝ)
      simpa using h0
    have hdet_sum : ∀ (s : Finset (Fin n)) (v : Fin n → Fin n → ℝ),
        (A₀.updateRow i (∑ j ∈ s, v j)).det = ∑ j ∈ s, (A₀.updateRow i (v j)).det := by
      intro s v
      induction s using Finset.induction_on with
      | empty => simpa using hdet_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]
    have hvec : M' i = ∑ j : Fin n, M' i j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
      funext c; simp [Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [hdet_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.det_updateRow_smul, ← Matrix.adjugate_apply, mul_comm]
    rfl
  calc
    ∑ i, ∑ j, matAdj (M t₀) j i * M' i j
        = ∑ i, (A₀.updateRow i (M' i)).det := Finset.sum_congr rfl fun i _ => (hrow_adj i).symm
    _ = ∑ i, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ k ∈ Finset.univ.erase i, M t₀ k (σ k)) * M' i (σ i)) :=
        Finset.sum_congr rfl fun i _ => hrow i
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ i, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ k ∈ Finset.univ.erase i, M t₀ k (σ k)) * M' i (σ i)) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i, (∏ k ∈ Finset.univ.erase i, M t₀ k (σ k)) * M' i (σ i) :=
        Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm

theorem hasDerivAt_matrix_det_inv {M : ℝ → SMat n} {M' : SMat n} {t₀ : ℝ}
    (hdet : matDet (M t₀) ≠ 0) (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => matDet (M t))
      (matDet (M t₀) * ∑ i, ∑ j, matInv (M t₀) j i * M' i j) t₀ := by
  have h := hasDerivAt_matrix_det hM
  convert h using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hadj : matDet (M t₀) * matInv (M t₀) j i = matAdj (M t₀) j i := by
    have hdet' : (toMat (M t₀)).det ≠ 0 := hdet
    change (toMat (M t₀)).det * ((toMat (M t₀))⁻¹ j i) = (toMat (M t₀)).adjugate j i
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      ← mul_assoc, mul_inv_cancel₀ hdet', one_mul]
  rw [← mul_assoc, hadj]

theorem pderiv_matrix_det {g : Vec n → SMat n} {x : Vec n} (k : Fin n)
    (hg : DifferentiableAt ℝ g x) (hdet : matDet (g x) ≠ 0) :
    pderiv k (fun y => matDet (g y)) x =
      matDet (g x) * ∑ i, ∑ j, matInv (g x) j i * pderiv k (fun y => g y i j) x := by
  have hdiff_det : DifferentiableAt ℝ (fun y => matDet (g y)) x :=
    (contDiff_matrix_det.contDiffAt.differentiableAt (by simp)).comp x hg
  have h1 := hasDerivAt_pderiv_line k hdiff_det
  have h2 : HasDerivAt (fun t : ℝ => matDet (g (x + t • eVec k)))
      (matDet (g x) * ∑ i, ∑ j, matInv (g x) j i * pderiv k (fun y => g y i j) x) 0 := by
    have hentry : ∀ i j, HasDerivAt (fun t : ℝ => g (x + t • eVec k) i j)
        (pderiv k (fun y => g y i j) x) 0 := fun i j => by
      let Pi : SMat n →L[ℝ] Vec n := ContinuousLinearMap.proj (R := ℝ) i
      let Pj : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
      have hij : DifferentiableAt ℝ (fun y => g y i j) x :=
        (Pj.comp Pi).differentiableAt.comp x hg
      exact hasDerivAt_pderiv_line k hij
    simpa using hasDerivAt_matrix_det_inv (M := fun t => g (x + t • eVec k)) (t₀ := 0)
      (by simpa using hdet) hentry
  exact h1.unique h2

theorem hasDerivAt_matrix_inv {M : ℝ → SMat n} {M' : SMat n} {t₀ : ℝ}
    (hdet : matDet (M t₀) ≠ 0) (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀)
    (a b : Fin n) :
    HasDerivAt (fun t => matInv (M t) a b)
      (-∑ p, ∑ q, matInv (M t₀) a p * M' p q * matInv (M t₀) q b) t₀ := by
  have hMd : DifferentiableAt ℝ M t₀ :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => (hM i j).differentiableAt
  have hMinv : DifferentiableAt ℝ (fun t => matInv (M t)) t₀ :=
    ((contDiffAt_matrix_inv hdet).differentiableAt (by simp)).comp t₀ hMd
  have hinv_entry : ∀ i j, DifferentiableAt ℝ (fun t => matInv (M t) i j) t₀ := fun i j => by
    let Pi : SMat n →L[ℝ] Vec n := ContinuousLinearMap.proj (R := ℝ) i
    let Pj : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    exact (Pj.comp Pi).differentiableAt.comp t₀ hMinv
  have hopen : ∀ᶠ t in 𝓝 t₀, matDet (M t) ≠ 0 :=
    hMd.continuousAt (isOpen_det_ne_zero.mem_nhds hdet)
  have hprod_eq : ∀ i j, (fun t => ∑ p, matInv (M t) i p * M t p j) =ᶠ[𝓝 t₀]
      fun _ => if i = j then (1 : ℝ) else 0 := fun i j =>
    hopen.mono fun t ht => inv_mul_sum ht i j
  have hprod_deriv : ∀ i j,
      ∑ p, (deriv (fun t => matInv (M t) i p) t₀ * M t₀ p j + matInv (M t₀) i p * M' p j) = 0 := by
    intro i j
    have hd1 : HasDerivAt (fun t => ∑ p, matInv (M t) i p * M t p j)
        (∑ p, (deriv (fun t => matInv (M t) i p) t₀ * M t₀ p j + matInv (M t₀) i p * M' p j)) t₀ :=
      HasDerivAt.fun_sum fun p _ => (hinv_entry i p).hasDerivAt.mul (hM p j)
    have hd2 : HasDerivAt (fun t => ∑ p, matInv (M t) i p * M t p j) 0 t₀ :=
      (hasDerivAt_const t₀ _).congr_of_eventuallyEq (hprod_eq i j)
    exact hd1.unique hd2
  have hval : deriv (fun t => matInv (M t) a b) t₀ =
      -∑ p, ∑ q, matInv (M t₀) a p * M' p q * matInv (M t₀) q b := by
    have hsum0 : ∑ q, (∑ p, (deriv (fun t => matInv (M t) a p) t₀ * M t₀ p q +
        matInv (M t₀) a p * M' p q)) * matInv (M t₀) q b = 0 := by
      simp [hprod_deriv]
    have hsplit : ∑ q, (∑ p, (deriv (fun t => matInv (M t) a p) t₀ * M t₀ p q +
        matInv (M t₀) a p * M' p q)) * matInv (M t₀) q b =
        deriv (fun t => matInv (M t) a b) t₀ +
          ∑ p, ∑ q, matInv (M t₀) a p * M' p q * matInv (M t₀) q b := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        have : ∀ p, ∑ q, deriv (fun t => matInv (M t) a p) t₀ * M t₀ p q * matInv (M t₀) q b =
            deriv (fun t => matInv (M t) a p) t₀ * (if p = b then 1 else 0) := by
          intro p
          rw [← mul_inv_sum hdet p b, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        simp [this]
      · exact Finset.sum_comm
    linarith
  rw [← hval]
  exact (hinv_entry a b).hasDerivAt

theorem pderiv_matrix_inv {g : Vec n → SMat n} {x : Vec n} (k a b : Fin n)
    (hg : DifferentiableAt ℝ g x) (hdet : matDet (g x) ≠ 0) :
    pderiv k (fun y => matInv (g y) a b) x =
      -∑ p, ∑ q, matInv (g x) a p * pderiv k (fun y => g y p q) x * matInv (g x) q b := by
  let Pa : SMat n →L[ℝ] Vec n := ContinuousLinearMap.proj (R := ℝ) a
  let Pb : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
  have hinv_diff : DifferentiableAt ℝ (fun y => matInv (g y) a b) x :=
    (Pb.comp Pa).differentiableAt.comp x
      (((contDiffAt_matrix_inv hdet).differentiableAt (by simp)).comp x hg)
  have h1 := hasDerivAt_pderiv_line k hinv_diff
  have hentry : ∀ i j, HasDerivAt (fun t : ℝ => g (x + t • eVec k) i j)
      (pderiv k (fun y => g y i j) x) 0 := fun i j => by
    let Pi : SMat n →L[ℝ] Vec n := ContinuousLinearMap.proj (R := ℝ) i
    let Pj : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    have hij : DifferentiableAt ℝ (fun y => g y i j) x :=
      (Pj.comp Pi).differentiableAt.comp x hg
    exact hasDerivAt_pderiv_line k hij
  have h2 := hasDerivAt_matrix_inv (M := fun t => g (x + t • eVec k)) (t₀ := 0)
    (by simpa using hdet) hentry a b
  simpa using h1.unique h2

end Gromov.Physics
end
