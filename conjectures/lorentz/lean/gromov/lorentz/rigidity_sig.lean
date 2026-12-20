module

public import gromov.lorentz.statement
public import gromov.lorentz.pseudo77
public import gromov.rigidity.manifold
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
Objective 1, Part D: Cartan rigidity (Gromov 76) in arbitrary constant indefinite targets
ℝ^{qp, qm} at qp + qm < s_n, both locally (`RigidSig`) and globally on connected open sets
(`GlobalRigidSig`).

Algebraic reduction via `GaussRing R = R[i]` (`i^2 = -1`, instantiated at both `R = ℝ` and
`R = Fn p` with zero extra Mathlib builds):
For any unit signature `η : Sig q`, `zeta η r = 1` if `η r = 1` else `I` satisfies
`(zeta η r)^2 = η r`. Scaling coordinate jet streams by `zeta η r` transports the indefinite
metric relations `Φ_η(Y) = Φ_η(X)` directly into `Paired.relations n q` over `GaussRing (Fn p)`.
Pulling back `Paired.sufficient` via `normSqPoly η f = (Re f_ℂ)^2 + (Im f_ℂ)^2` produces a
nonzero real polynomial forcing `a.det ≠ 0` and exact agreement of all indefinite Gram entries
`gramStreamSig η`. Indefinite frame matching yields a constant pseudo-orthogonal congruence
`Y = B X + c` with `Bᵀ J_η B = J_η`, and invertibility of `a.matrix (jets X)` at every point
gives local uniqueness of `(B, c)`, hence global rigidity on any connected open set `V`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Topology Set Matrix MvPolynomial Gromov.Targets Gromov.Rigidity Gromov.Rigidity.Paired
  Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Theory Gromov.Curved.Conormal

namespace Gromov.Lorentz

/-! ### 1. Generic Gaussian extension `GaussRing R = R[i]` (i² = -1) -/

@[ext]
structure GaussRing (A : Type) where
  re : A
  im : A

abbrev GaussR := GaussRing ℝ

namespace GaussRing

variable {A B : Type}

section RingInst
variable [CommRing A]

instance : Zero (GaussRing A) := ⟨⟨0, 0⟩⟩
instance : One (GaussRing A) := ⟨⟨1, 0⟩⟩
instance : Add (GaussRing A) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (GaussRing A) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (GaussRing A) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (GaussRing A) := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] lemma zero_re : (0 : GaussRing A).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussRing A).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussRing A).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussRing A).im = 0 := rfl
@[simp] lemma add_re (z w : GaussRing A) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : GaussRing A) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : GaussRing A) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : GaussRing A) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : GaussRing A) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : GaussRing A) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : GaussRing A) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : GaussRing A) : (z * w).im = z.re * w.im + z.im * w.re := rfl

instance : CommRing (GaussRing A) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

def I : GaussRing A := ⟨0, 1⟩

lemma I_sq : (I : GaussRing A) * I = ⟨-1, 0⟩ := by ext <;> simp [I]

def ofBase (a : A) : GaussRing A := ⟨a, 0⟩

def ofBaseHom : A →+* GaussRing A where
  toFun := ofBase
  map_one' := rfl
  map_mul' a b := by ext <;> simp [ofBase]
  map_zero' := rfl
  map_add' a b := by ext <;> simp [ofBase]

@[simp] lemma ofBaseHom_apply (a : A) : ofBaseHom a = ofBase a := rfl

lemma sum_re {ι : Type*} (s : Finset ι) (f : ι → GaussRing A) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_im {ι : Type*} (s : Finset ι) (f : ι → GaussRing A) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end RingInst

section AlgInst
variable [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

instance : SMul ℝ (GaussRing A) := ⟨fun r z => ⟨r • z.re, r • z.im⟩⟩

@[simp] lemma smul_re (r : ℝ) (z : GaussRing A) : (r • z).re = r • z.re := rfl
@[simp] lemma smul_im (r : ℝ) (z : GaussRing A) : (r • z).im = r • z.im := rfl

instance : Algebra ℝ (GaussRing A) where
  algebraMap := ofBaseHom.comp (algebraMap ℝ A)
  commutes' _ _ := mul_comm _ _
  smul_def' r z := by
    ext <;> simp [ofBase, Algebra.smul_def]

@[simp] lemma algebraMap_re (r : ℝ) : (algebraMap ℝ (GaussRing A) r).re = algebraMap ℝ A r := rfl
@[simp] lemma algebraMap_im (r : ℝ) : (algebraMap ℝ (GaussRing A) r).im = 0 := rfl

def mapAlg (φ : A →ₐ[ℝ] B) : GaussRing A →ₐ[ℝ] GaussRing B where
  toFun z := ⟨φ z.re, φ z.im⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp [map_sub, map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  commutes' r := by ext <;> simp

def liftDeriv (d : Derivation ℝ A A) : Derivation ℝ (GaussRing A) (GaussRing A) where
  toFun z := ⟨d z.re, d z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' r z := by ext <;> simp
  map_one_eq_zero' := by ext <;> simp
  leibniz' z w := by
    ext <;> simp [Derivation.leibniz, smul_eq_mul] <;> ring

/-- Signature square-root vector `zeta η r` in `GaussRing A` satisfying `(zeta η r)^2 = η r`. -/
def zeta {q : ℕ} (η : Sig q) (r : Fin q) : GaussRing A :=
  if η r = 1 then 1 else I

lemma zeta_sq {q : ℕ} {η : Sig q} (hη : IsUnitSig η) (r : Fin q) :
    (zeta η r : GaussRing A) * zeta η r = algebraMap ℝ (GaussRing A) (η r) := by
  unfold zeta
  split_ifs with h
  · rw [h, map_one, one_mul]
  · have hneg : η r = -1 := by
      have hsq : η r ^ 2 = 1 := hη r
      have hfac : (η r - 1) * (η r + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact False.elim (h (sub_eq_zero.mp h1))
      · linarith
    rw [hneg, map_neg, map_one]
    ext <;> simp [I]

lemma mapAlg_zeta {q : ℕ} (φ : A →ₐ[ℝ] B) (η : Sig q) (r : Fin q) :
    mapAlg φ (zeta η r) = zeta η r := by
  unfold zeta
  split_ifs
  · exact map_one _
  · ext <;> simp [mapAlg, I]

lemma liftDeriv_zeta {q : ℕ} (d : Derivation ℝ A A) (η : Sig q) (r : Fin q) :
    liftDeriv d (zeta η r : GaussRing A) = 0 := by
  unfold zeta
  split_ifs <;> (ext <;> simp [liftDeriv, I])

end AlgInst

def normSq (z : GaussR) : ℝ := z.re ^ 2 + z.im ^ 2

lemma normSq_mul (z w : GaussR) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]; ring

lemma normSq_eq_zero_iff (z : GaussR) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    simp only [normSq] at h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    ext <;> assumption
  · rintro rfl; simp [normSq]

lemma mul_ne_zero' {z w : GaussR} (hz : z ≠ 0) (hw : w ≠ 0) : z * w ≠ 0 := by
  intro h
  have h0 : normSq (z * w) = 0 := (normSq_eq_zero_iff _).mpr h
  rw [normSq_mul] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hz ((normSq_eq_zero_iff z).mp h1)
  · exact hw ((normSq_eq_zero_iff w).mp h2)

lemma pow_ne_zero' {z : GaussR} (hz : z ≠ 0) (k : ℕ) : z ^ k ≠ 0 := by
  induction k with
  | zero =>
    intro h
    have : (1 : ℝ) = 0 := congrArg GaussRing.re h
    norm_num at this
  | succ k ih =>
    rw [pow_succ]
    exact mul_ne_zero' ih hz

lemma zeta_ne_zero {q : ℕ} (η : Sig q) (r : Fin q) : (zeta η r : GaussR) ≠ 0 := by
  unfold zeta
  split_ifs
  · intro h; have : (1 : ℝ) = 0 := congrArg GaussRing.re h; norm_num at this
  · intro h; have : (1 : ℝ) = 0 := congrArg GaussRing.im h; norm_num at this

end GaussRing

/-! ### 2. Complex scaling of `Universal.RingX n q` and indefinite certificates -/

section CertSig

variable {n q : ℕ}

/-- Scale `MvPolynomial (Universal.Index n q) ℝ` into `MvPolynomial (Universal.Index n q) GaussR`
by `X (r, α) ↦ C (zeta η r) * X (r, α)`. -/
def scaleG (η : Sig q) : Universal.RingX n q →ₐ[ℝ] MvPolynomial (Universal.Index n q) GaussR :=
  MvPolynomial.aeval (fun t => MvPolynomial.C (GaussRing.zeta η t.1) * MvPolynomial.X t)

/-- Real and imaginary polynomial parts of `p : MvPolynomial σ GaussR`. -/
def rePoly {σ : Type*} (p : MvPolynomial σ GaussR) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).re

def imPoly {σ : Type*} (p : MvPolynomial σ GaussR) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).im

/-- Real squared-modulus polynomial `normSqPoly η f = (Re (scaleG η f))^2 + (Im (scaleG η f))^2`. -/
def normSqPoly (η : Sig q) (f : Universal.RingX n q) : Universal.RingX n q :=
  rePoly (scaleG η f) ^ 2 + imPoly (scaleG η f) ^ 2

lemma eval_scaleG (η : Sig q) (f : Universal.RingX n q) (v : Universal.Index n q → ℝ) :
    MvPolynomial.eval (fun t => algebraMap ℝ GaussR (v t)) (scaleG η f) =
      MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (v t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [scaleG]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul_X x t hx =>
    rw [map_mul, map_mul, map_mul, hx]
    simp [scaleG]

lemma eval_rePoly_imPoly {σ : Type*} (p : MvPolynomial σ GaussR) (v : σ → ℝ) :
    MvPolynomial.eval v (rePoly p) = (MvPolynomial.eval (fun t => algebraMap ℝ GaussR (v t)) p).re ∧
    MvPolynomial.eval v (imPoly p) = (MvPolynomial.eval (fun t => algebraMap ℝ GaussR (v t)) p).im := by
  have heval : MvPolynomial.eval (fun t => algebraMap ℝ GaussR (v t)) p =
      ∑ m ∈ p.support, p.coeff m * algebraMap ℝ GaussR (m.prod fun t e => v t ^ e) := by
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow]
  constructor
  · rw [heval, GaussRing.sum_re, rePoly, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial]
    simp [GaussRing.mul_re, GaussRing.algebraMap_re, GaussRing.algebraMap_im]
  · rw [heval, GaussRing.sum_im, imPoly, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial]
    simp [GaussRing.mul_im, GaussRing.algebraMap_re, GaussRing.algebraMap_im]

lemma eval_normSqPoly (η : Sig q) (f : Universal.RingX n q) (v : Universal.Index n q → ℝ) :
    MvPolynomial.eval v (normSqPoly η f) =
      GaussRing.normSq (MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (v t)) f) := by
  have ⟨hre, him⟩ := eval_rePoly_imPoly (scaleG η f) v
  simp only [normSqPoly, map_add, map_pow, hre, him, eval_scaleG, GaussRing.normSq]

lemma scaleG_coeff (η : Sig q) (f : Universal.RingX n q) (m : Universal.Index n q →₀ ℕ) :
    (scaleG η f).coeff m =
      algebraMap ℝ GaussR (f.coeff m) * ∏ t ∈ m.support, GaussRing.zeta η t.1 ^ m t := by
  classical
  induction f using MvPolynomial.induction_on' generalizing m with
  | monomial d a =>
    have hmon : scaleG (n := n) η (MvPolynomial.monomial d a) =
        MvPolynomial.monomial d (algebraMap ℝ GaussR a * ∏ t ∈ d.support, GaussRing.zeta η t.1 ^ d t) := by
      rw [MvPolynomial.monomial_eq, map_mul]
      have hC : scaleG (n := n) η (MvPolynomial.C a) = MvPolynomial.C (algebraMap ℝ GaussR a) := by
        simp [scaleG]
      rw [hC]
      change MvPolynomial.C (algebraMap ℝ GaussR a) *
          scaleG (n := n) η (∏ t ∈ d.support, MvPolynomial.X t ^ d t) = _
      rw [map_prod]
      have hprod : ∏ t ∈ d.support, scaleG (n := n) η (MvPolynomial.X t ^ d t) =
          MvPolynomial.C (∏ t ∈ d.support, GaussRing.zeta η t.1 ^ d t) *
            ∏ t ∈ d.support, MvPolynomial.X t ^ d t := by
        calc ∏ t ∈ d.support, scaleG (n := n) η (MvPolynomial.X t ^ d t)
            = ∏ t ∈ d.support, (MvPolynomial.C (GaussRing.zeta η t.1 ^ d t) * MvPolynomial.X t ^ d t) := by
              refine Finset.prod_congr rfl fun t _ => ?_
              rw [map_pow]
              simp only [scaleG, MvPolynomial.aeval_X, mul_pow, map_pow]
          _ = (∏ t ∈ d.support, MvPolynomial.C (GaussRing.zeta η t.1 ^ d t)) *
              ∏ t ∈ d.support, MvPolynomial.X t ^ d t := Finset.prod_mul_distrib
          _ = MvPolynomial.C (∏ t ∈ d.support, GaussRing.zeta η t.1 ^ d t) *
              ∏ t ∈ d.support, MvPolynomial.X t ^ d t := by rw [map_prod]
      rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq]
      rfl
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp₁, hp₂, add_mul]

lemma normSqPoly_ne_zero (η : Sig q) {f : Universal.RingX n q} (hf : f ≠ 0) :
    normSqPoly η f ≠ 0 := by
  intro hzero
  have hall : ∀ v : Universal.Index n q → ℝ, MvPolynomial.eval v (normSqPoly η f) = 0 := fun v => by
    rw [hzero, map_zero]
  have hscale_zero : ∀ v : Universal.Index n q → ℝ,
      MvPolynomial.eval v (rePoly (scaleG η f)) = 0 ∧
      MvPolynomial.eval v (imPoly (scaleG η f)) = 0 := by
    intro v
    have h1 := hall v
    rw [eval_normSqPoly, GaussRing.normSq_eq_zero_iff] at h1
    have ⟨hre, him⟩ := eval_rePoly_imPoly (scaleG η f) v
    rw [eval_scaleG, h1] at hre him
    exact ⟨hre, him⟩
  have hre0 : rePoly (scaleG η f) = 0 :=
    MvPolynomial.funext fun v => by rw [(hscale_zero v).1, map_zero]
  have him0 : imPoly (scaleG η f) = 0 :=
    MvPolynomial.funext fun v => by rw [(hscale_zero v).2, map_zero]
  have hf0 : f = 0 := by
    ext m
    have hc_re : ((scaleG η f).coeff m).re = 0 := by
      have := congrArg (fun p => p.coeff m) hre0
      simp only [rePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at this
      by_cases hm : m ∈ (scaleG η f).support
      · rw [Finset.sum_eq_single m] at this
        · simpa using this
        · intro b _ hbm; exact ite_eq_right fun h => (hbm h.symm).elim
        · intro h; exact False.elim (h hm)
      · rw [MvPolynomial.notMem_support_iff.mp hm]; rfl
    have hc_im : ((scaleG η f).coeff m).im = 0 := by
      have := congrArg (fun p => p.coeff m) him0
      simp only [imPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at this
      by_cases hm : m ∈ (scaleG η f).support
      · rw [Finset.sum_eq_single m] at this
        · simpa using this
        · intro b _ hbm; exact ite_eq_right fun h => (hbm h.symm).elim
        · intro h; exact False.elim (h hm)
      · rw [MvPolynomial.notMem_support_iff.mp hm]; rfl
    have hc0 : (scaleG η f).coeff m = 0 := by ext <;> assumption
    rw [scaleG_coeff] at hc0
    have hprod_ne : (∏ t ∈ m.support, (GaussRing.zeta η t.1 : GaussR) ^ m t) ≠ 0 := by
      induction m.support using Finset.induction_on with
      | empty =>
        intro h; have : (1 : ℝ) = 0 := congrArg GaussRing.re h; norm_num at this
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact GaussRing.mul_ne_zero' (GaussRing.pow_ne_zero' (GaussRing.zeta_ne_zero η a.1) _) ih
    have hfm : algebraMap ℝ GaussR (f.coeff m) = 0 := by
      by_contra hne
      exact GaussRing.mul_ne_zero' hne hprod_ne hc0
    simpa [AddMonoidAlgebra.coeff_zero] using congrArg GaussRing.re hfm
  exact hf hf0

lemma normSqPoly_vars_subset (η : Sig q) (f : Universal.RingX n q) :
    (normSqPoly η f).vars ⊆ f.vars := by
  have hsup : (scaleG η f).support ⊆ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro hf0
    apply hm
    rw [scaleG_coeff, hf0, map_zero, zero_mul]
  have hre_sub : (rePoly (scaleG η f)).vars ⊆ f.vars := by
    intro t ht
    rw [MvPolynomial.mem_vars_iff_mem_support] at ht ⊢
    obtain ⟨m, hm, hmt⟩ := ht
    have hmsup : m ∈ (scaleG η f).support := by
      by_contra hnot
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      simp only [rePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun d hd => by
        split_ifs with h
        · subst h; exact False.elim (hnot hd)
        · rfl
    exact ⟨m, hsup hmsup, hmt⟩
  have him_sub : (imPoly (scaleG η f)).vars ⊆ f.vars := by
    intro t ht
    rw [MvPolynomial.mem_vars_iff_mem_support] at ht ⊢
    obtain ⟨m, hm, hmt⟩ := ht
    have hmsup : m ∈ (scaleG η f).support := by
      by_contra hnot
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      simp only [imPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun d hd => by
        split_ifs with h
        · subst h; exact False.elim (hnot hd)
        · rfl
    exact ⟨m, hsup hmsup, hmt⟩
  intro t ht
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ ht) with h1 | h2
  · exact hre_sub (MvPolynomial.vars_pow _ 2 h1)
  · exact him_sub (MvPolynomial.vars_pow _ 2 h2)

/-- Indefinite Gram form of a jet stream `x : Theory.Stream n q L` with signature `η`. -/
def gramStreamSig {L : Type} [CommRing L] [Algebra ℝ L] (η : Sig q)
    (x : Theory.Stream n q L) (a b : MI n) : L :=
  ∑ r : Fin q, algebraMap ℝ L (η r) * x r a * x r b

/-- Indefinite qualification: `f` forces `a.det ≠ 0` and exact agreement of all `gramStreamSig η`
entries on any `GaussR`-evaluation killing `Paired.relations n q`. -/
def QualifiedSig (η : Sig q) (f : Universal.RingX n q) : Prop :=
  ∃ a : Orders n q, ∀ p : Pol n q →ₐ[ℝ] GaussR,
    relations n q ≤ RingHom.ker p.toRingHom →
    (∀ x : Universal.Index n q → ℝ,
      (∀ t, p (Paired.side false (MvPolynomial.X t)) = GaussRing.zeta η t.1 * algebraMap ℝ GaussR (x t)) →
      MvPolynomial.eval x f ≠ 0 →
      MvPolynomial.eval x a.det ≠ 0 ∧
      ∀ r j, p (change q (a.a r) (a.tag j)) = 0)

theorem sufficientSig (hn : 2 ≤ n) (hq : q < slots n) (η : Sig q)
    (B : Finset (Universal.Index n q)) :
    ∃ f, QualifiedSig η f ∧ f ≠ 0 ∧ Disjoint f.vars B := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := Orders.choose i B
  let T := Fin q × Entry n q
  let v : T → Pol n q := fun t => change q (a.a t.1) (a.tag t.2)
  choose g hne hd k hk using fun t : T =>
    Theory.clear (Paired.side false) (v t) i commute stable (shift_side i false)
      (formal hn hq (a.positive t.1) (a.pos t.2)) B
  let f₀ : Universal.RingX n q := a.det * ∏ t, g t
  have hf₀_ne : f₀ ≠ 0 := mul_ne_zero a.det_ne (Finset.prod_ne_zero_iff.mpr fun t _ => hne t)
  have hf₀_disj : Disjoint f₀.vars B := by
    have hb : f₀ ∈ supported ℝ (↑B : Set (Universal.Index n q))ᶜ :=
      mul_mem (a.det_supported ha) (Subalgebra.prod_mem _ fun t _ =>
        mem_supported.mpr fun _ ht => Finset.disjoint_left.mp (hd t) ht)
    exact Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hb ht
  refine ⟨normSqPoly η f₀, ⟨a, ?_⟩, normSqPoly_ne_zero η hf₀_ne,
    Finset.disjoint_of_subset_left (normSqPoly_vars_subset η f₀) hf₀_disj⟩
  intro p hp x hx hfx
  have hcomp_eq : ∀ qpoly : Universal.RingX n q,
      p (Paired.side false qpoly) =
        MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (x t)) qpoly := by
    intro qpoly
    induction qpoly using MvPolynomial.induction_on with
    | C c => simp [Paired.side]
    | add u w hu hw => simp [map_add, hu, hw]
    | mul_X u t hu => simp [map_mul, hu, hx t]
  have hf₀_G_ne : p (Paired.side false f₀) ≠ 0 := by
    rw [hcomp_eq f₀]
    rw [eval_normSqPoly, ne_eq, GaussRing.normSq_eq_zero_iff] at hfx
    exact hfx
  simp only [f₀, map_mul, map_prod] at hf₀_G_ne
  have hdet_G_ne : p (Paired.side false a.det) ≠ 0 := fun h => hf₀_G_ne (by rw [h, zero_mul])
  have hprod_G_ne : ∏ t : T, p (Paired.side false (g t)) ≠ 0 := fun h => hf₀_G_ne (by rw [h, mul_zero])
  constructor
  · intro hdet_real
    apply hdet_G_ne
    rw [hcomp_eq a.det]
    have hdet_mat : MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (x t)) a.det =
        (∏ r : Fin q, GaussRing.zeta η r) * algebraMap ℝ GaussR (MvPolynomial.eval x a.det) := by
      have hmat : ∀ M : Matrix (Fin q) (Fin q) (Universal.RingX n q),
          MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (x t)) M.det =
            (M.map (MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (x t)))).det :=
        fun M => RingHom.map_det _ M
      unfold Orders.det
      rw [hmat, RingHom.map_det (MvPolynomial.eval x), RingHom.map_det (algebraMap ℝ GaussR)]
      have hmul : (a.matrix (fun r α => (MvPolynomial.X (r, α) : Universal.RingX n q))).map
            (MvPolynomial.aeval (fun t => GaussRing.zeta η t.1 * algebraMap ℝ GaussR (x t))) =
          Matrix.diagonal (GaussRing.zeta η) *
            ((a.matrix (fun r α => (MvPolynomial.X (r, α) : Universal.RingX n q))).map (MvPolynomial.eval x)).map
              (algebraMap ℝ GaussR) := by
        apply Matrix.ext; intro r s
        simp [Orders.matrix, Matrix.mul_apply, Matrix.diagonal]
      rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
      rfl
    rw [hdet_mat, hdet_real, map_zero, mul_zero]
  · intro r j
    let t : T := (r, j)
    have hgt_ne : p (Paired.side false (g t)) ≠ 0 := by
      intro h0
      apply hprod_G_ne
      exact Finset.prod_eq_zero (Finset.mem_univ t) h0
    have he : p (Paired.side false (g t) * v t ^ k t) = 0 := hp (hk t)
    rw [map_mul, map_pow] at he
    by_contra hvt
    exact GaussRing.mul_ne_zero' hgt_ne (GaussRing.pow_ne_zero' hvt (k t)) he

theorem certificateSig (hn : 2 ≤ n) (hq : q < slots n) (hp : 0 < q) (η : Sig q) :
    ∃ (b : Universal.RingX n q) (S : Finset (Universal.Index n q))
      (G : Finset (Universal.RingX n q)), S.Nonempty ∧ Curved.Poly.Cover S G b ∧
        ∀ x : Universal.Point n q ℝ, x b ≠ 0 → ∃ f, QualifiedSig η f ∧ x f ≠ 0 :=
  Theory.certificate hp fun B _ => sufficientSig hn hq η B

end CertSig

/-! ### 3. Indefinite frame matching, patch rigidity, and global continuation -/

section MatchAndPatchSig

variable {n q : ℕ}

lemma match_frameSig {L : Type} [CommRing L] [Algebra ℝ L]
    {η : Sig q} (hη : IsUnitSig η) (a : Orders n q) (x y : Theory.Stream n q L)
    (hx : IsUnit (a.matrix x).det)
    (he : ∀ r j, gramStreamSig η y (a.a r) (a.tag j) = gramStreamSig η x (a.a r) (a.tag j)) :
    ∃ B : Matrix (Fin q) (Fin q) L,
      Bᵀ * (diagSig η).map (algebraMap ℝ L) * B = (diagSig η).map (algebraMap ℝ L) ∧
      ∀ j, Paired.col y (a.tag j) = B *ᵥ Paired.col x (a.tag j) := by
  let J : Matrix (Fin q) (Fin q) L := (diagSig η).map (algebraMap ℝ L)
  have hJJ : J * J = 1 := by
    ext r s
    simp only [J, diagSig, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, ← map_mul]
        have hr : η r * η r = 1 := by simpa [sq] using hη r
        rw [hr, map_one]
      · intro k _ hkr; simp [hkr]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    · simp only [hrs, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ => by
        by_cases h1 : r = k
        · subst h1; simp [hrs]
        · simp [h1]
  have hJmulVec (u : Fin q → L) (r : Fin q) : (J *ᵥ u) r = algebraMap ℝ L (η r) * u r := by
    simp [J, diagSig, mulVec, dotProduct, Matrix.diagonal, apply_ite]
  let M := a.matrix x
  let N := a.matrix y
  let B := N * M⁻¹
  have hb : B * M = N := by
    rw [show B = N * M⁻¹ from rfl, mul_assoc, Matrix.nonsing_inv_mul M hx, mul_one]
  have hgram_mat (u : Theory.Stream n q L) (r : Fin q) (v : MI n) :
      (((a.matrix u)ᵀ * J) *ᵥ Paired.col u v) r = gramStreamSig η u (a.a r) v := by
    rw [← Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Orders.matrix,
      Matrix.of_apply, gramStreamSig]
    refine Finset.sum_congr rfl fun k _ => ?_
    change u k (a.a r) * (J *ᵥ Paired.col u v) k = _
    rw [hJmulVec]
    simp only [Paired.col]
    ring
  have hg : Nᵀ * J * N = Mᵀ * J * M := by
    ext r s
    have h1 : (Nᵀ * J * N) r s = (((a.matrix y)ᵀ * J) *ᵥ Paired.col y (a.a s)) r := by
      simp [N, Matrix.mul_apply, mulVec, dotProduct, Paired.col, Orders.matrix]
    have h2 : (Mᵀ * J * M) r s = (((a.matrix x)ᵀ * J) *ᵥ Paired.col x (a.a s)) r := by
      simp [M, Matrix.mul_apply, mulVec, dotProduct, Paired.col, Orders.matrix]
    rw [h1, h2, hgram_mat y r (a.a s), hgram_mat x r (a.a s)]
    exact he r (.inl s)
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hx
  have ht : IsUnit Mᵀ := (Matrix.isUnit_transpose M).mpr hu
  have ho : Bᵀ * J * B = J := by
    apply ht.mul_right_inj.mp
    apply hu.mul_left_inj.mp
    calc Mᵀ * (Bᵀ * J * B) * M
        = (Mᵀ * Bᵀ) * J * (B * M) := by simp only [Matrix.mul_assoc]
      _ = (B * M)ᵀ * J * (B * M) := by rw [← Matrix.transpose_mul]
      _ = Nᵀ * J * N := by rw [hb]
      _ = Mᵀ * J * M := hg
  refine ⟨B, ho, fun j => ?_⟩
  have hf : (Nᵀ * J) *ᵥ Paired.col y (a.tag j) = (Mᵀ * J) *ᵥ Paired.col x (a.tag j) := by
    funext r
    rw [hgram_mat y r (a.tag j), hgram_mat x r (a.tag j)]
    exact he r j
  have hf' : Mᵀ *ᵥ ((Bᵀ * J) *ᵥ Paired.col y (a.tag j)) = Mᵀ *ᵥ (J *ᵥ Paired.col x (a.tag j)) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hb,
      Matrix.mulVec_mulVec]
    exact hf
  have hc : (Bᵀ * J) *ᵥ Paired.col y (a.tag j) = J *ᵥ Paired.col x (a.tag j) :=
    Matrix.mulVec_injective_of_isUnit ht hf'
  have hBJ_inv : (J * Bᵀ * J) * B = 1 := by
    calc (J * Bᵀ * J) * B = J * (Bᵀ * J * B) := by simp only [Matrix.mul_assoc]
      _ = J * J := by rw [ho]
      _ = 1 := hJJ
  have hB_left : (B * J) * (Bᵀ * J) = 1 := by
    have hB_det : IsUnit B.det :=
      isUnit_iff_exists_inv'.mpr ⟨(J * Bᵀ * J).det, by
        rw [← Matrix.det_mul, hBJ_inv, Matrix.det_one]⟩
    have hBinv : B⁻¹ = J * Bᵀ * J := by
      calc B⁻¹ = 1 * B⁻¹ := (Matrix.one_mul _).symm
        _ = ((J * Bᵀ * J) * B) * B⁻¹ := by rw [hBJ_inv]
        _ = (J * Bᵀ * J) * (B * B⁻¹) := Matrix.mul_assoc _ _ _
        _ = J * Bᵀ * J := by rw [Matrix.mul_nonsing_inv B hB_det, Matrix.mul_one]
    have hcomm : B * (J * Bᵀ * J) = 1 := by
      rw [← hBinv]
      exact Matrix.mul_nonsing_inv B hB_det
    simpa only [Matrix.mul_assoc] using hcomm
  have hstep := congrArg (fun v => (B * J) *ᵥ v) hc
  rw [Matrix.mulVec_mulVec, hB_left, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, hJJ, Matrix.mul_one] at hstep
  exact hstep

theorem motionSig {L : Type} [CommRing L] [Algebra ℝ L]
    {η : Sig q} (hη : IsUnitSig η) (a : Orders n q) (x y : Theory.Stream n q L)
    (d : Fin n → Derivation ℝ L L) (hx : IsUnit (a.matrix x).det)
    (he : ∀ r j, gramStreamSig η y (a.a r) (a.tag j) = gramStreamSig η x (a.a r) (a.tag j))
    (hX : Follows x d) (hY : Follows y d) :
    ∃ (B : Matrix (Fin q) (Fin q) L) (c : Fin q → L),
      Bᵀ * (diagSig η).map (algebraMap ℝ L) * B = (diagSig η).map (algebraMap ℝ L) ∧
      (∀ i r s, d i (B r s) = 0) ∧ (∀ i r, d i (c r) = 0) ∧
      Paired.col y 0 = B *ᵥ Paired.col x 0 + c := by
  unfold Follows at hX hY
  obtain ⟨B, hB, h⟩ := match_frameSig hη a x y hx he
  have shift (i r j) (j' : Entry n q) (hj : a.tag j + unitMI i = a.tag j') :
      ∑ s, d i (B r s) * x s (a.tag j) = 0 := by
    have e := congrArg (d i) (congrFun (h j) r)
    simp only [Paired.col, mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, hX, hY,
      hj, Finset.sum_add_distrib] at e
    have e' := congrFun (h j') r
    simp only [Paired.col, mulVec, dotProduct] at e'
    rw [e', eq_comm, add_eq_left] at e
    exact (Finset.sum_congr rfl fun s _ => mul_comm _ _).trans e
  have hD (i) : B.map (d i) = 0 := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr hx).mul_left_inj.mp
    rw [zero_mul]
    exact Matrix.ext fun r s => shift i r (.inl s) (.inr (.inr (s, i))) rfl
  have h0 (i r s) : d i (B r s) = 0 := congrFun (congrFun (hD i) r) s
  refine ⟨B, Paired.col y 0 - B *ᵥ Paired.col x 0, hB, h0, fun i r => ?_, by abel⟩
  have e := congrFun (h (.inr (.inl i))) r
  simp only [Orders.tag, Paired.col, mulVec, dotProduct] at e
  simp only [Pi.sub_apply, Paired.col, mulVec, dotProduct, map_sub, map_sum, Derivation.leibniz,
    smul_eq_mul, h0, hX, hY, zero_add, mul_zero, add_zero, e, sub_self]

def IsometricOnSig (η : Sig q) (O : Set (R n)) (X Y : R n → R q) : Prop :=
  ∀ x ∈ O, ∀ i j,
    (∑ r, η r * fderiv ℝ Y x (basisVector i) r * fderiv ℝ Y x (basisVector j) r) =
    ∑ r, η r * fderiv ℝ X x (basisVector i) r * fderiv ℝ X x (basisVector j) r

/-- Evaluate `Pol n q` in `GaussRing (Fn p)`, scaling coordinate streams by `zeta η r`. -/
def bothSigFn {O : Set (R n)} (hO : IsOpen O) (p : O) {X Y : R n → R q}
    (hX : OnPatch O X) (hY : OnPatch O Y) (η : Sig q) : Pol n q →ₐ[ℝ] GaussRing (Fn p) :=
  MvPolynomial.aeval fun t =>
    GaussRing.zeta η t.2.1 *
      GaussRing.ofBase (if t.1 then Paired.jets hO p hY t.2.1 t.2.2 else Paired.jets hO p hX t.2.1 t.2.2)

lemma bothSigFn_horizontal {O : Set (R n)} (hO : IsOpen O) (p : O) {X Y : R n → R q}
    (hX : OnPatch O X) (hY : OnPatch O Y) (η : Sig q) (i : Fin n) (f : Pol n q) :
    bothSigFn hO p hX hY η (Paired.D q i f) =
      GaussRing.liftDeriv (differentiate hO p i) (bothSigFn hO p hX hY η f) := by
  have hw (t : Addr n q) :
      bothSigFn hO p hX hY η (Paired.D q i (MvPolynomial.X t)) =
      GaussRing.liftDeriv (differentiate hO p i) (bothSigFn hO p hX hY η (MvPolynomial.X t)) := by
    obtain ⟨j, r, a⟩ := t
    change bothSigFn hO p hX hY η (rise q i (stream j r a)) =
      GaussRing.liftDeriv (differentiate hO p i) (bothSigFn hO p hX hY η (stream j r a))
    rw [Paired.shift]
    simp only [bothSigFn, stream, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
      GaussRing.liftDeriv_zeta, mul_zero, add_zero]
    cases j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      ext <;> simp [GaussRing.liftDeriv, GaussRing.ofBase, follows hO p hX i r a]
    · simp only [↓reduceIte]
      congr 1
      ext <;> simp [GaussRing.liftDeriv, GaussRing.ofBase, follows hO p hY i r a]
  induction f using MvPolynomial.induction_on with
  | C a =>
    change bothSigFn hO p hX hY η (rise q i (MvPolynomial.C a)) = _
    simp [rise, bothSigFn]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f t hf => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hf, hw t]

lemma bothSigFn_change {O : Set (R n)} (hO : IsOpen O) (p : O) {X Y : R n → R q}
    (hX : OnPatch O X) (hY : OnPatch O Y) {η : Sig q} (hη : IsUnitSig η) (a b : MI n) :
    bothSigFn hO p hX hY η (change q a b) =
      GaussRing.ofBase (gramStreamSig η (Paired.jets hO p hY) a b -
        gramStreamSig η (Paired.jets hO p hX) a b) := by
  simp only [change, Rigidity.gram, bothSigFn, stream, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
    ↓reduceIte, Bool.false_eq_true, gramStreamSig]
  have hofSub (u v : Fn p) : GaussRing.ofBase (u - v) = GaussRing.ofBase u - GaussRing.ofBase v :=
    map_sub GaussRing.ofBaseHom u v
  have hofSum (f : Fin q → Fn p) : GaussRing.ofBase (∑ r, f r) = ∑ r, GaussRing.ofBase (f r) :=
    map_sum GaussRing.ofBaseHom f Finset.univ
  rw [hofSub, hofSum, hofSum]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_
  · calc GaussRing.zeta η r * GaussRing.ofBase (Paired.jets hO p hY r a) *
          (GaussRing.zeta η r * GaussRing.ofBase (Paired.jets hO p hY r b))
        = (GaussRing.zeta η r * GaussRing.zeta η r) *
          GaussRing.ofBase (Paired.jets hO p hY r a) * GaussRing.ofBase (Paired.jets hO p hY r b) := by ring
      _ = _ := by
        rw [GaussRing.zeta_sq hη r]
        change GaussRing.ofBaseHom (algebraMap ℝ (Fn p) (η r)) *
          GaussRing.ofBaseHom (Paired.jets hO p hY r a) * GaussRing.ofBaseHom (Paired.jets hO p hY r b) =
          GaussRing.ofBaseHom (algebraMap ℝ (Fn p) (η r) * Paired.jets hO p hY r a * Paired.jets hO p hY r b)
        rw [map_mul, map_mul]
  · calc GaussRing.zeta η r * GaussRing.ofBase (Paired.jets hO p hX r a) *
          (GaussRing.zeta η r * GaussRing.ofBase (Paired.jets hO p hX r b))
        = (GaussRing.zeta η r * GaussRing.zeta η r) *
          GaussRing.ofBase (Paired.jets hO p hX r a) * GaussRing.ofBase (Paired.jets hO p hX r b) := by ring
      _ = _ := by
        rw [GaussRing.zeta_sq hη r]
        change GaussRing.ofBaseHom (algebraMap ℝ (Fn p) (η r)) *
          GaussRing.ofBaseHom (Paired.jets hO p hX r a) * GaussRing.ofBaseHom (Paired.jets hO p hX r b) =
          GaussRing.ofBaseHom (algebraMap ℝ (Fn p) (η r) * Paired.jets hO p hX r a * Paired.jets hO p hX r b)
        rw [map_mul, map_mul]

lemma bothSigFn_respects {O : Set (R n)} (hO : IsOpen O) (p : O) {X Y : R n → R q}
    (hX : OnPatch O X) (hY : OnPatch O Y) {η : Sig q} (hη : IsUnitSig η)
    (h : IsometricOnSig η O X Y) :
    relations n q ≤ RingHom.ker (bothSigFn hO p hX hY η).toRingHom := by
  intro f hf
  change Consequence f at hf
  change bothSigFn hO p hX hY η f = 0
  induction hf with
  | metric i j =>
    rw [bothSigFn_change hO p hX hY hη]
    suffices h0 : gramStreamSig η (Paired.jets hO p hY) (unitMI i) (unitMI j) -
        gramStreamSig η (Paired.jets hO p hX) (unitMI i) (unitMI j) = 0 by
      rw [h0]; rfl
    rw [sub_eq_zero]
    apply Subtype.ext
    funext z
    change atPt p z _ = atPt p z _
    simp only [gramStreamSig, map_sum, map_mul, first]
    exact h z z.property i j
  | zero => exact map_zero _
  | add _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | mul _ _ h1 => rw [map_mul, h1, mul_zero]
  | deriv i _ h1 => rw [bothSigFn_horizontal, h1, map_zero]

theorem patchSig {O : Set (R n)} (hO : IsOpen O) (p : O) {X Y : R n → R q}
    (hX : OnPatch O X) (hY : OnPatch O Y) {η : Sig q} (hη : IsUnitSig η)
    (hc : Convex ℝ O) (h : IsometricOnSig η O X Y)
    {f : Universal.RingX n q} (hf : QualifiedSig η f)
    (hn : Fits O X f (Universal.Expr.weight f)) :
    ∃ (B : Matrix (Fin q) (Fin q) ℝ) (c : R q),
      Bᵀ * diagSig η * B = diagSig η ∧
      (∀ z ∈ O, Y z = B *ᵥ X z + c) ∧
      ∀ (B₁ B₂ : Matrix (Fin q) (Fin q) ℝ) (c₁ c₂ : R q),
        (∀ᶠ z in 𝓝 p.val, B₁ *ᵥ X z + c₁ = B₂ *ᵥ X z + c₂) → B₁ = B₂ ∧ c₁ = c₂ := by
  obtain ⟨a, ha⟩ := hf
  have hval_eval (z : O) (qpoly : Universal.RingX n q) :
      MvPolynomial.eval (fun t => atPt p z (Paired.jets hO p hX t.1 t.2)) qpoly =
        raw (fields hO p hX) z qpoly := by
    induction qpoly using MvPolynomial.induction_on with
    | C c => simp [raw, evaluate]
    | add u w hu hw => simp [map_add, hu, hw]
    | mul_X u t hu =>
      simp only [map_mul, hu, MvPolynomial.eval_X]
      congr 1
      exact model_eval hO (fun r y => X y.val r)
        (fun r => (fields hO p hX r).property) (MvPolynomial.X t) z
  have hw (z : O) : raw (fields hO p hX) z a.det ≠ 0 ∧
      ∀ r j, atPt p z (gramStreamSig η (Paired.jets hO p hY) (a.a r) (a.tag j) -
        gramStreamSig η (Paired.jets hO p hX) (a.a r) (a.tag j)) = 0 := by
    let e : Pol n q →ₐ[ℝ] GaussR := (GaussRing.mapAlg (atPt p z)).comp (bothSigFn hO p hX hY η)
    have he : relations n q ≤ RingHom.ker e.toRingHom := by
      intro g hg
      change GaussRing.mapAlg (atPt p z) (bothSigFn hO p hX hY η g) = 0
      rw [show bothSigFn hO p hX hY η g = 0 from bothSigFn_respects hO p hX hY hη h hg, map_zero]
    have hx_eq (t : Universal.Index n q) :
        e (Paired.side false (MvPolynomial.X t)) =
          GaussRing.zeta η t.1 * algebraMap ℝ GaussR (atPt p z (Paired.jets hO p hX t.1 t.2)) := by
      simp only [e, AlgHom.comp_apply, Paired.side, MvPolynomial.rename_X]
      change GaussRing.mapAlg (atPt p z) (bothSigFn hO p hX hY η (MvPolynomial.X (false, t))) = _
      simp only [bothSigFn, MvPolynomial.aeval_X, Bool.false_eq_true, ↓reduceIte, map_mul,
        GaussRing.mapAlg_zeta]
      rfl
    have hfz : MvPolynomial.eval (fun t => atPt p z (Paired.jets hO p hX t.1 t.2)) f ≠ 0 := by
      rw [hval_eval z f]
      exact (fits_iff hO p hX f le_rfl).mp hn z
    obtain ⟨hdet, hchg⟩ := ha e he (fun t => atPt p z (Paired.jets hO p hX t.1 t.2)) hx_eq hfz
    refine ⟨by rwa [← hval_eval z a.det], fun r j => ?_⟩
    have h0 := hchg r j
    simp only [e, AlgHom.comp_apply, bothSigFn_change hO p hX hY hη] at h0
    exact congrArg GaussRing.re h0
  have hinv : IsUnit (a.matrix (Paired.jets hO p hX)).det :=
    invertible hO p hX a (fun z => (hw z).1)
  have hg (r j) : gramStreamSig η (Paired.jets hO p hY) (a.a r) (a.tag j) =
      gramStreamSig η (Paired.jets hO p hX) (a.a r) (a.tag j) := by
    apply sub_eq_zero.mp
    exact Subtype.ext (funext fun z => (hw z).2 r j)
  obtain ⟨B, c, hB, hb, hd, he⟩ := motionSig hη a _ _ (differentiate hO p)
    hinv hg (follows hO p hX) (follows hO p hY)
  refine ⟨B.map (atPt p p), fun r => atPt p p (c r), ?_, fun z hz => ?_, ?_⟩
  · have hm := congrArg (fun A : Matrix (Fin q) (Fin q) (Fn p) => A.map (atPt p p)) hB
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    have hJmap : ((diagSig η).map (algebraMap ℝ (Fn p))).map (atPt p p) = diagSig η := by
      ext r s
      simp [diagSig, Matrix.diagonal]
    have hBT : Bᵀ.map (atPt p p) = (B.map (atPt p p))ᵀ := rfl
    rwa [hJmap, hBT] at hm
  · let w : O := ⟨z, hz⟩
    funext r
    have hm := congrArg (atPt p w) (congrFun he r)
    simp only [Paired.col, Pi.add_apply, mulVec, dotProduct, map_add, map_sum, map_mul, value,
      frozen hO p hc (c r) (fun i => hd i r)] at hm
    simp only [Pi.add_apply, mulVec, dotProduct, Matrix.map_apply]
    rw [show Y z r = _ from hm]
    congr 1
    exact Finset.sum_congr rfl fun s _ =>
      congrArg (· * X z s) (frozen hO p hc (B r s) (fun i => hb i r s) w)
  · -- Local uniqueness of `(B, c)` at `p` from invertibility of `a.matrix (Paired.jets X)` at `p`.
    intro B₁ B₂ c₁ c₂ hev
    have hdiff_jets : ∀ (α : MI n), α ≠ 0 → ∀ r : Fin q,
        ∀ᶠ z in 𝓝 p.val, ∑ s : Fin q, (B₁ r s - B₂ r s) *
          (Paired.jets hO p hX s α).val (retract p z) = 0 := by
      intro α hα
      induction α using mi_induction with
      | base => exact False.elim (hα rfl)
      | step β i ih =>
        intro r
        by_cases hβ : β = 0
        · subst hβ
          rw [zero_add]
          let F : R n → ℝ := fun z => ∑ s : Fin q, (B₁ r s - B₂ r s) * X z s
          have hF_const : F =ᶠ[𝓝 p.val] fun _ => c₂ r - c₁ r := by
            filter_upwards [hev] with z hz
            have hzr := congrFun hz r
            simp only [Pi.add_apply, mulVec, dotProduct] at hzr
            simp only [F, sub_mul, Finset.sum_sub_distrib]
            linarith
          have hF_deriv : ∀ᶠ z in 𝓝 p.val, fderiv ℝ F z (basisVector i) = 0 := by
            filter_upwards [hF_const.eventuallyEq_nhds] with z hz
            rw [hz.fderiv_eq, fderiv_const_apply]
            rfl
          filter_upwards [hF_deriv, hO.eventually_mem p.property] with z hz hzO
          have hfd_sum : fderiv ℝ F z (basisVector i) =
              ∑ s : Fin q, (B₁ r s - B₂ r s) * fderiv ℝ (fun y => X y s) z (basisVector i) := by
            have hdiff_s (s : Fin q) : DifferentiableAt ℝ (fun y => (B₁ r s - B₂ r s) * X y s) z :=
              ((contDiffAt_pi.mp (hX ⟨z, hzO⟩) s).differentiableAt (by simp)).const_mul _
            have h1 : fderiv ℝ F z = ∑ s : Fin q, fderiv ℝ (fun y => (B₁ r s - B₂ r s) * X y s) z :=
              fderiv_fun_sum fun s _ => hdiff_s s
            rw [h1]
            change ContinuousLinearMap.apply ℝ ℝ (basisVector i)
              (∑ s : Fin q, fderiv ℝ (fun y => (B₁ r s - B₂ r s) * X y s) z) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            change fderiv ℝ (fun y => (B₁ r s - B₂ r s) * X y s) z (basisVector i) = _
            rw [fderiv_const_mul ((contDiffAt_pi.mp (hX ⟨z, hzO⟩) s).differentiableAt (by simp))]
            rfl
          have hterm (s : Fin q) :
              (Paired.jets hO p hX s (unitMI i)).val (retract p z) =
                fderiv ℝ (fun y => X y s) z (basisVector i) := by
            have h1 := first hO p hX ⟨z, hzO⟩ s i
            have hre : retract p z = ⟨z, hzO⟩ := retract_val p ⟨z, hzO⟩
            rw [hre]
            change atPt p ⟨z, hzO⟩ (Paired.jets hO p hX s (unitMI i)) = _
            rw [h1]
            have e : X = fun y k => X y k := rfl
            conv_lhs => rw [e, fderiv_pi (φ := fun k y => X y k)
              (fun k => (contDiffAt_pi.mp (hX ⟨z, hzO⟩) k).differentiableAt (by simp))]
            rfl
          simp_rw [hterm]
          rw [← hfd_sum]
          exact hz
        · have hprev := ih hβ r
          let G : R n → ℝ := fun z =>
            ∑ s : Fin q, (B₁ r s - B₂ r s) * (Paired.jets hO p hX s β).val (retract p z)
          have hprev' : G =ᶠ[𝓝 p.val] fun _ => 0 := hprev
          have hG_deriv : ∀ᶠ z in 𝓝 p.val, fderiv ℝ G z (basisVector i) = 0 := by
            filter_upwards [hprev'.eventuallyEq_nhds] with z hz
            rw [hz.fderiv_eq, fderiv_const_apply]
            rfl
          filter_upwards [hG_deriv, hO.eventually_mem p.property] with z hz hzO
          have hsm_s (s : Fin q) :
              DifferentiableAt ℝ (fun y => (Paired.jets hO p hX s β).val (retract p y)) z :=
            ((Paired.jets hO p hX s β).property ⟨z, hzO⟩).differentiableAt (by simp)
          have hfd_sum : fderiv ℝ G z (basisVector i) =
              ∑ s : Fin q, (B₁ r s - B₂ r s) *
                fderiv ℝ (fun y => (Paired.jets hO p hX s β).val (retract p y)) z (basisVector i) := by
            have h1 : fderiv ℝ G z =
                ∑ s : Fin q, fderiv ℝ (fun y => (B₁ r s - B₂ r s) *
                  (Paired.jets hO p hX s β).val (retract p y)) z :=
              fderiv_fun_sum fun s _ => (hsm_s s).const_mul _
            rw [h1]
            change ContinuousLinearMap.apply ℝ ℝ (basisVector i)
              (∑ s : Fin q, fderiv ℝ (fun y => (B₁ r s - B₂ r s) *
                (Paired.jets hO p hX s β).val (retract p y)) z) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            change fderiv ℝ (fun y => (B₁ r s - B₂ r s) *
              (Paired.jets hO p hX s β).val (retract p y)) z (basisVector i) = _
            rw [fderiv_const_mul (hsm_s s)]
            rfl
          have hterm (s : Fin q) :
              (Paired.jets hO p hX s (β + unitMI i)).val (retract p z) =
                fderiv ℝ (fun y => (Paired.jets hO p hX s β).val (retract p y)) z (basisVector i) := by
            have hre : retract p z = ⟨z, hzO⟩ := retract_val p ⟨z, hzO⟩
            rw [hre, ← follows hO p hX i s β]
            rfl
          simp_rw [hterm]
          rw [← hfd_sum]
          exact hz
    let M₀ : Matrix (Fin q) (Fin q) ℝ := (a.matrix (Paired.jets hO p hX)).map (atPt p p)
    have hM₀_unit : IsUnit M₀.det := by
      have h1 : M₀.det = atPt p p (a.matrix (Paired.jets hO p hX)).det := (RingHom.map_det _ _).symm
      rw [h1]
      exact hinv.map (atPt p p).toRingHom
    have hprod_zero : (B₁ - B₂) * M₀ = 0 := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply, M₀, Matrix.map_apply,
        Orders.matrix, Matrix.of_apply]
      have h0 := (hdiff_jets (a.a s) (a.positive s) r).self_of_nhds
      simpa [retract_val, atPt] using h0
    have hBeq : B₁ = B₂ := by
      have hunitM : IsUnit M₀ := (Matrix.isUnit_iff_isUnit_det M₀).mpr hM₀_unit
      have hsub0 : B₁ - B₂ = 0 := by
        apply hunitM.mul_left_inj.mp
        rwa [zero_mul]
      exact sub_eq_zero.mp hsub0
    subst hBeq
    refine ⟨rfl, ?_⟩
    have hp_eq := hev.self_of_nhds
    exact add_left_cancel hp_eq

end MatchAndPatchSig

/-! ### 4. Manifold local and global Cartan rigidity in arbitrary signature η -/

section ManifoldRigiditySig

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def ForcesSig (η : Sig q) (b : RingX n q) : Prop :=
  ∀ x : Point n q ℝ, x b ≠ 0 → ∃ f, QualifiedSig η f ∧ x f ≠ 0

lemma nearSig {η : Sig q} (hη : IsUnitSig η) {O : Set (R n)} (hO : IsOpen O) (p : O)
    {X Y : R n → R q} (hX : OnPatch O X) (hY : OnPatch O Y) (h : IsometricOnSig η O X Y)
    {b : RingX n q} (ht : ForcesSig η b)
    (hb : denom b (Expr.weight b) (jet (Expr.weight b) X p.val) ≠ 0) :
    CongruentSig η X Y p.val ∧
      ∀ (B₁ B₂ : Matrix (Fin q) (Fin q) ℝ) (c₁ c₂ : R q),
        (∀ᶠ z in 𝓝 p.val, B₁ *ᵥ X z + c₁ = B₂ *ᵥ X z + c₂) → B₁ = B₂ ∧ c₁ = c₂ := by
  have hr (f : RingX n q) : denom f (Expr.weight f) (jet (Expr.weight f) X p.val) =
      raw (fields hO p hX) p f :=
    Expr.read_weight (gather_reads hO p p hX _) le_rfl
  obtain ⟨f, hf, hn⟩ := ht _ ((hr b).symm.trans_ne hb)
  let k := Expr.weight f
  have hv : ∀ᶠ z in 𝓝 p.val, denom f k (jet k X z) ≠ 0 :=
    ((denom_smooth f k).continuous.continuousAt.comp (jet_smooth (hX p) k).continuousAt).eventually
      (isOpen_ne.mem_nhds ((hr f).trans_ne hn))
  obtain ⟨r, hp, hs⟩ := Metric.mem_nhds_iff.mp ((hO.eventually_mem p.property).and hv)
  have he (z : ↥(Metric.ball p.val r)) : z.val ∈ O := (hs z.property).1
  obtain ⟨B, c, hB, hYeq, huniq⟩ := patchSig Metric.isOpen_ball ⟨p.val, Metric.mem_ball_self hp⟩
    (X := X) (Y := Y) (fun z => hX ⟨_, he z⟩) (fun z => hY ⟨_, he z⟩) hη (convex_ball _ _)
    (fun z hz => h z (hs hz).1) hf (fun z hz => (hs hz).2)
  exact ⟨⟨B, c, hB, Filter.eventually_of_mem (Metric.ball_mem_nhds _ hp) fun z hz => hYeq z hz⟩,
    huniq⟩

theorem rigidAndGlobalSig {η : Sig q} (hη : IsUnitSig η) {b : RingX n q} (C : Cover n M)
    (ht : ForcesSig η b) {X : M → R q} (hX : X ∈ C.admissible b (Expr.weight b)) :
    RigidSig η n X ∧ GlobalRigidSig η n X := by
  have hpoint (V : Set M) (hV : IsOpen V) (Y : M → R q) (hY : RealizesSig η n X Y V)
      (p : M) (hp : p ∈ V) :
      CongruentSig η X Y p ∧
        ∀ (B₁ B₂ : Matrix (Fin q) (Fin q) ℝ) (c₁ c₂ : R q),
          (∀ᶠ z in 𝓝 p, B₁ *ᵥ X z + c₁ = B₂ *ᵥ X z + c₂) → B₁ = B₂ ∧ c₁ = c₂ := by
    obtain ⟨i, hi⟩ := C.covers p
    let c := C.chart i
    have hs : p ∈ c.val.source := C.small_inside i (interior_subset hi)
    let O := c.val.target ∩ c.val.symm ⁻¹' V
    have ho : IsOpen O := c.val.symm.isOpen_inter_preimage hV
    let x : O := ⟨c.val p, c.val.map_source hs,
      show c.val.symm (c.val p) ∈ V by rwa [c.val.left_inv hs]⟩
    have hx : OnPatch O (localMap X c) := fun z =>
      (hX.1 c).contDiffAt (c.val.open_target.mem_nhds z.property.1)
    have hy : OnPatch O (localMap Y c) := fun z => (hY c _ z.property.1 z.property.2).1
    have he : IsometricOnSig η O (localMap X c) (localMap Y c) :=
      fun z hz j l => congrFun (congrFun (hY c z hz.1 hz.2).2 j) l
    obtain ⟨⟨B, v, hB, e⟩, huniq⟩ := nearSig hη ho x hx hy he ht (hX.2 i _ ⟨p, interior_subset hi, rfl⟩)
    refine ⟨⟨B, v, hB, ?_⟩, ?_⟩
    · filter_upwards [e.filter_mono (c.val.continuousAt hs).tendsto,
        c.val.open_source.eventually_mem hs] with z hz hz'
      change Y (c.val.symm (c.val z)) = B *ᵥ X (c.val.symm (c.val z)) + v at hz
      rwa [c.val.left_inv hz'] at hz
    · intro B₁ B₂ c₁ c₂ hev
      apply huniq B₁ B₂ c₁ c₂
      have hev' : ∀ᶠ u in 𝓝 (c.val p), B₁ *ᵥ X (c.val.symm u) + c₁ = B₂ *ᵥ X (c.val.symm u) + c₂ := by
        have htend : Tendsto c.val.symm (𝓝 (c.val p)) (𝓝 p) := by
          have hc_at : Tendsto c.val.symm (𝓝 (c.val p)) (𝓝 (c.val.symm (c.val p))) :=
            (c.val.symm.continuousAt (c.val.map_source hs)).tendsto
          rwa [c.val.left_inv hs] at hc_at
        exact hev.filter_mono htend
      exact hev'
  have hrigid : RigidSig η n X := fun V hV Y hY p hp => (hpoint V hV Y hY p hp).1
  refine ⟨hrigid, fun V hV hVconn Y hY => ?_⟩
  obtain ⟨p₀, hp₀⟩ := hVconn.nonempty
  obtain ⟨B₀, c₀, hB₀, hev₀⟩ := hrigid V hV Y hY p₀ hp₀
  let S : Set M := {p | p ∈ V ∧ ∀ᶠ z in 𝓝 p, Y z = B₀ *ᵥ X z + c₀}
  let T : Set M := {p | p ∈ V ∧ ¬ ∀ᶠ z in 𝓝 p, Y z = B₀ *ᵥ X z + c₀}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hpV, hpe⟩
    filter_upwards [hV.mem_nhds hpV, eventually_eventually_nhds.mpr hpe] with q hqV hqe
    exact ⟨hqV, hqe⟩
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hpV, hpn⟩
    obtain ⟨B₁, c₁, _, hev₁⟩ := hrigid V hV Y hY p hpV
    filter_upwards [hV.mem_nhds hpV, eventually_eventually_nhds.mpr hev₁] with q hqV hqe₁
    refine ⟨hqV, fun hqe₀ => hpn ?_⟩
    have hagree : ∀ᶠ z in 𝓝 q, B₁ *ᵥ X z + c₁ = B₀ *ᵥ X z + c₀ := by
      filter_upwards [hqe₁, hqe₀] with z hz1 hz0
      rw [← hz1, ← hz0]
    obtain ⟨rfl, rfl⟩ := (hpoint V hV Y hY q hqV).2 B₁ B₀ c₁ c₀ hagree
    exact hev₁
  have hV_sub : V ⊆ S ∪ T := fun p hp => by
    by_cases h : ∀ᶠ z in 𝓝 p, Y z = B₀ *ᵥ X z + c₀
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hVS_ne : (V ∩ S).Nonempty := ⟨p₀, hp₀, hp₀, hev₀⟩
  have hdisj : V ∩ (S ∩ T) = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, S, T, Set.mem_ofPred_eq]
    tauto
  have hVT_empty : V ∩ T = ∅ := by
    by_contra hne
    have hne' : (V ∩ T).Nonempty := Set.ne_empty_iff_nonempty.mp hne
    have hmeet := hVconn.isPreconnected S T hS_open hT_open hV_sub hVS_ne hne'
    rw [hdisj] at hmeet
    exact Set.not_nonempty_empty hmeet
  refine ⟨B₀, c₀, hB₀, fun p hp => ?_⟩
  have hpS : p ∈ S := by
    rcases hV_sub hp with h | h
    · exact h
    · exfalso
      have : p ∈ V ∩ T := ⟨hp, h⟩
      rw [hVT_empty] at this
      exact this
  exact hpS.2.self_of_nhds

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem genericSig {η : Sig q} (hη : IsUnitSig η) (hn : 2 ≤ n) (hq : q < slots n) (hp : 0 < q) :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧
      ∀ X ∈ U, RigidSig η n X ∧ GlobalRigidSig η n X := by
  obtain ⟨b, S, G, hs, hb, ht⟩ := certificateSig hn hq hp η
  obtain ⟨C⟩ := Cover.exists_cover n M
  let U := C.admissible b (Expr.weight b) ∩ {X : M → R q | Immersion n X}
  refine ⟨U, ⟨fun _ h => h.2, ?_, ?_⟩, fun _ h => rigidAndGlobalSig hη C ht h.1⟩
  · intro X hX
    obtain ⟨w, hw⟩ := C.strong_open _ _ X hX.1
    exact ⟨w, fun Y hY H => ⟨hw Y hY.1 H, hY⟩⟩
  intro X hX w
  obtain ⟨v, hv⟩ := immersion_open C hX
  obtain ⟨u, hu⟩ := refine_windows w v X
  obtain ⟨Y, hY, he⟩ := Curved.Poly.strong_dense C hs hb le_rfl X hX.1 u
  exact ⟨Y, ⟨hY, hv _ hY.1 (hu _ he).2⟩, (hu _ he).1⟩

theorem cartan76_pseudo_euclidean : Cartan76PseudoEuclidean := by
  intro n qp qm hn hq M _ _ _ _ _ _
  by_cases hp : 0 < qp + qm
  · have hn' : 2 ≤ n := by
      by_contra ht
      have : n = 1 := by omega
      simp [this, slots] at hq
      omega
    exact genericSig (stdSig_isUnit qp qm) hn' hq hp
  have hzero : qp + qm = 0 := by omega
  let U : Set (M → R (qp + qm)) := {X | Immersion n X}
  refine ⟨U, ⟨fun _ h => h, ?_, ?_⟩, ?_⟩
  · intro X hX
    obtain ⟨C⟩ := Cover.exists_cover n M
    exact ⟨C.window 0 (fun _ => 1) (fun _ => one_pos), fun _ h _ => h⟩
  · intro X hX w
    exact ⟨X, hX, fun j _ _ => by simpa using w.pos j⟩
  · intro X _
    refine ⟨fun V _ Y _ p _ => ⟨1, 0, by simp, Eventually.of_forall fun _ => ?_⟩,
      fun V _ _ Y _ => ⟨1, 0, by simp, fun _ _ => ?_⟩⟩
    · funext r; exact False.elim (Nat.not_lt_zero r.val (hzero ▸ r.isLt))
    · funext r; exact False.elim (Nat.not_lt_zero r.val (hzero ▸ r.isLt))

end ManifoldRigiditySig

end Gromov.Lorentz
end
