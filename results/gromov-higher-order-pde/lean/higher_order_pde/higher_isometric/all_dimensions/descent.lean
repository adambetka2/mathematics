module

public import higher_order_pde.higher_isometric.all_dimensions.frame
public import gromov.prime
public import gromov.motion
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-!
Exact algebraic tangential `m`-descent for the Gromov 73–74 (`l = 2`) system
`Ψ₂(f) = (g(f), K⁺(f))` in arbitrary dimension `n ≥ 1` and ambient codimension `q`:
1. Coordinate-free 4-jet full-column-rank condition `FullColRank p ξ` via `MvPolynomial (Fin n) L`.
2. Equivalence `colMat_inj_of_fullColRank` with the 5-block frame column matrix `colMat g i₀`.
3. Four decoupled `InLoc` extraction lemmas (`kill_C4`, `kill_B4_and_A4ab`, `kill_A4_norm`, `kill_E2`).
4. Weighted induction `HypStar` and main theorem `psi2_descent_impossible`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open HigherOrderPDE.Waring (repT symOfTuple_repT exists_perm_of_symOfTuple_eq total_comm_ringX)

namespace HigherOrderPDE.HigherIsometric.AllDimensions

/-! ### 1. Coordinate-Free 4-Jet Space and `FullColRank` -/

section FullColRankDef

variable {n q : ℕ} {L : Type*} [Field L] [Algebra ℝ L]

/-- Homogeneous degree-`d` polynomials in `n` variables over `L`. -/
abbrev Homog (L : Type*) [CommSemiring L] (n d : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) L d

/-- Space of 4-jets `(u₁, u₂, u₃, u₄)` represented as homogeneous polynomials of degrees `1, 2, 3, 4`. -/
abbrev FourJet (L : Type*) [CommSemiring L] (n : ℕ) :=
  Homog L n 1 × Homog L n 2 × Homog L n 3 × Homog L n 4

/-- Directional derivative `∂_ξ = ∑ i, ξ i • ∂/∂y_i` on `MvPolynomial (Fin n) L`. -/
def dirDeriv (ξ : Fin n → L) :
    Derivation L (MvPolynomial (Fin n) L) (MvPolynomial (Fin n) L) :=
  ∑ i : Fin n, ξ i • MvPolynomial.pderiv (R := L) i

omit [Algebra ℝ L] in
lemma dirDeriv_apply (ξ : Fin n → L) (P : MvPolynomial (Fin n) L) :
    dirDeriv ξ P = ∑ i : Fin n, ξ i • MvPolynomial.pderiv i P := by
  unfold dirDeriv
  simp

omit [Algebra ℝ L] in
lemma dirDeriv_X (ξ : Fin n → L) (j : Fin n) :
    dirDeriv ξ (MvPolynomial.X j) = MvPolynomial.C (ξ j) := by
  rw [dirDeriv_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [MvPolynomial.pderiv_X_self, Algebra.smul_def, mul_one]; rfl
  · intro i _ hij; rw [MvPolynomial.pderiv_X_of_ne hij.symm, smul_zero]

omit [Algebra ℝ L] in
lemma dirDeriv_smul_vec (c : L) (ξ : Fin n → L) (P : MvPolynomial (Fin n) L) :
    dirDeriv (c • ξ) P = c • dirDeriv ξ P := by
  simp only [dirDeriv_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Evaluation of a polynomial `P ∈ MvPolynomial (Fin n) L` against the jet coordinates
`p (X (r, α))` at `p : Point n q L`, linearly in the coefficients of `P`. -/
def evalPoly (p : Point n q L) (r : Fin q) : MvPolynomial (Fin n) L →ₗ[L] L where
  toFun P := ∑ α ∈ P.support, P.coeff α * p (MvPolynomial.X (r, fun i => α i))
  map_add' P Q := by
    have hP : (∑ α ∈ P.support, P.coeff α * p (MvPolynomial.X (r, fun i => α i))) =
        ∑ α ∈ P.support ∪ Q.support, P.coeff α * p (MvPolynomial.X (r, fun i => α i)) :=
      Finset.sum_subset Finset.subset_union_left fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    have hQ : (∑ α ∈ Q.support, Q.coeff α * p (MvPolynomial.X (r, fun i => α i))) =
        ∑ α ∈ P.support ∪ Q.support, Q.coeff α * p (MvPolynomial.X (r, fun i => α i)) :=
      Finset.sum_subset Finset.subset_union_right fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    have hPQ : (∑ α ∈ (P + Q).support, (P + Q).coeff α * p (MvPolynomial.X (r, fun i => α i))) =
        ∑ α ∈ P.support ∪ Q.support, (P + Q).coeff α * p (MvPolynomial.X (r, fun i => α i)) :=
      Finset.sum_subset MvPolynomial.support_add fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hPQ, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by
      rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]
  map_smul' a P := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hS : (∑ α ∈ (a • P).support, (a • P).coeff α * p (MvPolynomial.X (r, fun i => α i))) =
        ∑ α ∈ P.support, (a • P).coeff α * p (MvPolynomial.X (r, fun i => α i)) :=
      Finset.sum_subset MvPolynomial.support_smul fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hS]
    refine Finset.sum_congr rfl fun α _ => by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_assoc]

lemma evalPoly_monomial (p : Point n q L) (r : Fin q) (α : Fin n →₀ ℕ) (c : L) :
    evalPoly p r (MvPolynomial.monomial α c) = c * p (MvPolynomial.X (r, fun i => α i)) := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α c).support,
    (MvPolynomial.monomial α c).coeff β * p (MvPolynomial.X (r, fun i => β i)) = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

lemma evalPoly_X (p : Point n q L) (r : Fin q) (i : Fin n) :
    evalPoly p r (MvPolynomial.X i) = p (U r i) := by
  rw [MvPolynomial.X, evalPoly_monomial, one_mul, U]
  refine congrArg p (congrArg MvPolynomial.X (Prod.ext rfl (funext fun j => ?_)))
  simp [unitMI, Finsupp.single_apply, eq_comm]

/-- Linear 4-jet map `FourJet L n →ₗ[L] (Fin q → L)` induced by `p : Point n q L`. -/
def fourJetMap (p : Point n q L) : FourJet L n →ₗ[L] (Fin q → L) where
  toFun u r := evalPoly p r (u.1.1 + u.2.1.1 + u.2.2.1.1 + u.2.2.2.1)
  map_add' u v := by
    ext r
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, ← map_add]
    congr 1; ring
  map_smul' c u := by
    ext r
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    rw [← smul_add, ← smul_add, ← smul_add, map_smul, smul_eq_mul]

/-- Coordinate-free full column-rank condition for the Gromov `l = 2` system at `(p, ξ)`:
no nonzero 4-jet `u = (u₁, u₂, u₃, u₄)` annihilated by `fourJetMap p` satisfies
`∂_ξ² u₃ = 0` and `∂_ξ u₄ = 0`. -/
def FullColRank (p : Point n q L) (ξ : Fin n → L) : Prop :=
  ∀ u : FourJet L n,
    fourJetMap p u = 0 →
    dirDeriv ξ (dirDeriv ξ u.2.2.1.1) = 0 →
    dirDeriv ξ u.2.2.2.1 = 0 →
    u = 0

omit [Algebra ℝ L] in
lemma dirDeriv_smul_poly (ξ : Fin n → L) (c : L) (P : MvPolynomial (Fin n) L) :
    dirDeriv ξ (c • P) = c • dirDeriv ξ P :=
  (dirDeriv ξ).toLinearMap.map_smul c P

lemma fullColRank_smul {p : Point n q L} {ξ : Fin n → L} {c : L} (hc : c ≠ 0)
    (h : FullColRank p ξ) : FullColRank p (c • ξ) := by
  intro u hz h3 h4
  rw [dirDeriv_smul_vec, dirDeriv_smul_vec, dirDeriv_smul_poly, smul_smul] at h3
  rw [dirDeriv_smul_vec] at h4
  have h3' : dirDeriv ξ (dirDeriv ξ u.2.2.1.1) = 0 :=
    (smul_eq_zero.mp h3).resolve_left (mul_ne_zero hc hc)
  have h4' : dirDeriv ξ u.2.2.2.1 = 0 := (smul_eq_zero.mp h4).resolve_left hc
  exact h u hz h3' h4'

end FullColRankDef

/-! ### 2. Five-Block Frame Column Matrix and Equivalence with `FullColRank` -/

section ColMatrix

variable {n q : ℕ} {L : Type*} [Field L] [Algebra ℝ L]

/-- Tangential coordinate indices `{j : Fin n // j ≠ i₀}`. -/
abbrev Tang (n : ℕ) (i₀ : Fin n) := {j : Fin n // j ≠ i₀}

/-- Unordered symmetric `d`-tuple of tangential indices. -/
def symOfTang {i₀ : Fin n} {d : ℕ} (I : Fin d → Tang n i₀) : Sym (Tang n i₀) d :=
  ⟨Multiset.ofList (List.ofFn I), by simp⟩

/-- Representative tuple for `s : Sym (Tang n i₀) d`. -/
def repS {i₀ : Fin n} {d : ℕ} (s : Sym (Tang n i₀) d) : Fin d → Tang n i₀ :=
  fun k => (s.1.toList).get ⟨k.val, by simp⟩

lemma symOfTang_repS {i₀ : Fin n} {d : ℕ} (s : Sym (Tang n i₀) d) :
    symOfTang (repS s) = s := by
  apply Subtype.ext
  change Multiset.ofList (List.ofFn (repS s)) = s.1
  have hlist : List.ofFn (repS s) = s.1.toList := by
    refine List.ext_get ?_ ?_
    · simp
    · intro k h1 h2; simp [repS]
  rw [hlist, Multiset.coe_toList]

lemma exists_perm_of_symOfTang_eq {i₀ : Fin n} {d : ℕ} {I J : Fin d → Tang n i₀}
    (h : symOfTang I = symOfTang J) : ∃ σ : Equiv.Perm (Fin d), I ∘ σ = J := by
  have ht : symOfTuple (fun k => (I k).1) = symOfTuple (fun k => (J k).1) := by
    apply Subtype.ext
    have hm : (symOfTang I).1.map Subtype.val = (symOfTang J).1.map Subtype.val :=
      congrArg (fun s : Sym (Tang n i₀) d => s.1.map Subtype.val) h
    simpa [symOfTang, symOfTuple, List.map_ofFn, Function.comp_def] using hm
  obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq ht
  exact ⟨σ, funext fun k => Subtype.ext (congrFun hσ k)⟩

/-- Five-block column index type `ColIdx n i₀` of cardinality `qThreshold n`. -/
abbrev ColIdx (n : ℕ) (i₀ : Fin n) :=
  Fin n ⊕ SymSlotP n 2 ⊕ Sym (Tang n i₀) 3 ⊕ Sym (Tang n i₀) 2 ⊕ Sym (Tang n i₀) 4

/-- The `q × qThreshold n` frame column matrix `colMat g i₀`. -/
def colMat (g : RingX n q) (i₀ : Fin n) : Matrix (Fin q) (ColIdx n i₀) (RingX n q) :=
  Matrix.of fun r c =>
    match c with
    | .inl k => Uf g i₀ r k
    | .inr (.inl s) => Hf g i₀ r (repT s 0) (repT s 1)
    | .inr (.inr (.inl s)) => X3f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1
    | .inr (.inr (.inr (.inl s))) => X3f g i₀ r i₀ (repS s 0).1 (repS s 1).1
    | .inr (.inr (.inr (.inr s))) =>
        X4f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 (repS s 3).1

/-- Linear forms `L_k = ∑ i, p(A k i) • X i` in `MvPolynomial (Fin n) L`. -/
def frameLin (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (k : Fin n) : MvPolynomial (Fin n) L :=
  ∑ i : Fin n, p (frameA g i₀ k i) • MvPolynomial.X i

omit [Algebra ℝ L] in
private lemma isHomogeneous_smul {d : ℕ} (c : L) {P : MvPolynomial (Fin n) L}
    (hP : P.IsHomogeneous d) : (c • P).IsHomogeneous d :=
  (MvPolynomial.homogeneousSubmodule (Fin n) L d).smul_mem c hP

lemma frameLin_isHomog (p : Point n q L) (g : RingX n q) (i₀ k : Fin n) :
    (frameLin p g i₀ k).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  exact isHomogeneous_smul _ (MvPolynomial.isHomogeneous_X L i)

lemma dirDeriv_frameLin_tang (p : Point n q L) (g : RingX n q) (i₀ : Fin n)
    {a : Fin n} (ha : a ≠ i₀) :
    dirDeriv (gradient p g) (frameLin p g i₀ a) = 0 := by
  unfold frameLin
  rw [map_sum]
  have hterm (i : Fin n) :
      dirDeriv (gradient p g) (p (frameA g i₀ a i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) =
        MvPolynomial.C (p (frameA g i₀ a i) * gradient p g i) := by
    rw [dirDeriv_smul_poly, dirDeriv_X, MvPolynomial.smul_eq_C_mul, ← map_mul]
  simp_rw [hterm, ← map_sum]
  have hsum : (∑ i : Fin n, p (frameA g i₀ a i) * gradient p g i) = 0 := by
    have h1 := congrArg p (frameA_mul_frameC g i₀ a i₀)
    simp only [frameC, ↓reduceIte, ha, map_sum, map_mul, map_zero] at h1
    exact h1
  rw [hsum, map_zero]

lemma dirDeriv_frameLin_normal (p : Point n q L) (g : RingX n q) (i₀ : Fin n) :
    dirDeriv (gradient p g) (frameLin p g i₀ i₀) = MvPolynomial.C (p (alphaG g i₀)) := by
  unfold frameLin
  rw [map_sum]
  have hterm (i : Fin n) :
      dirDeriv (gradient p g) (p (frameA g i₀ i₀ i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) =
        MvPolynomial.C (p (frameA g i₀ i₀ i) * gradient p g i) := by
    rw [dirDeriv_smul_poly, dirDeriv_X, MvPolynomial.smul_eq_C_mul, ← map_mul]
  simp_rw [hterm, ← map_sum]
  have hsum : (∑ i : Fin n, p (frameA g i₀ i₀ i) * gradient p g i) = p (alphaG g i₀) := by
    have h1 := congrArg p (frameA_mul_frameC g i₀ i₀ i₀)
    simp only [frameC, ↓reduceIte, map_sum, map_mul] at h1
    exact h1
  rw [hsum]

lemma evalPoly_frameLin (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (r : Fin q) (k : Fin n) :
    evalPoly p r (frameLin p g i₀ k) = p (Uf g i₀ r k) := by
  unfold frameLin Uf
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, evalPoly_X, smul_eq_mul, map_mul]

lemma evalPoly_frameLin2 (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (r : Fin q) (k l : Fin n) :
    evalPoly p r (frameLin p g i₀ k * frameLin p g i₀ l) = p (Hf g i₀ r k l) := by
  unfold frameLin Hf
  rw [Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, map_mul p, map_mul p]
  congr 1
  have hm : (MvPolynomial.X i : MvPolynomial (Fin n) L) * MvPolynomial.X j =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hm, evalPoly_monomial, one_mul, H]
  refine congrArg p (congrArg MvPolynomial.X (Prod.ext rfl (funext fun t => ?_)))
  simp [unitMI, Finsupp.single_apply, eq_comm]

lemma evalPoly_frameLin3 (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (r : Fin q)
    (k l m : Fin n) :
    evalPoly p r (frameLin p g i₀ k * frameLin p g i₀ l * frameLin p g i₀ m) =
      p (X3f g i₀ r k l m) := by
  unfold frameLin X3f
  have hexp :
      (∑ i : Fin n, p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
      (∑ j : Fin n, p (frameA g i₀ l j) • MvPolynomial.X j) *
      (∑ t : Fin n, p (frameA g i₀ m t) • MvPolynomial.X t) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
        (p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
        (p (frameA g i₀ l j) • MvPolynomial.X j) *
        (p (frameA g i₀ m t) • MvPolynomial.X t) := by
    calc _ = (∑ i : Fin n, ∑ j : Fin n,
            (p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
            (p (frameA g i₀ l j) • MvPolynomial.X j)) *
            (∑ t : Fin n, p (frameA g i₀ m t) • MvPolynomial.X t) := by
          congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hexp]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, map_smul, smul_eq_mul,
    map_mul p, map_mul p, map_mul p]
  congr 1
  have hm : (MvPolynomial.X i : MvPolynomial (Fin n) L) * MvPolynomial.X j * MvPolynomial.X t =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single t 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  rw [hm, evalPoly_monomial, one_mul, X3]
  refine congrArg p (congrArg MvPolynomial.X (Prod.ext rfl (funext fun u => ?_)))
  simp [unitMI, Finsupp.single_apply, eq_comm]

lemma evalPoly_frameLin4 (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (r : Fin q)
    (k l m s : Fin n) :
    evalPoly p r (frameLin p g i₀ k * frameLin p g i₀ l * frameLin p g i₀ m * frameLin p g i₀ s) =
      p (X4f g i₀ r k l m s) := by
  unfold frameLin X4f
  have hexp :
      (∑ i : Fin n, p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
      (∑ j : Fin n, p (frameA g i₀ l j) • MvPolynomial.X j) *
      (∑ t : Fin n, p (frameA g i₀ m t) • MvPolynomial.X t) *
      (∑ u : Fin n, p (frameA g i₀ s u) • MvPolynomial.X u) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
        (p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
        (p (frameA g i₀ l j) • MvPolynomial.X j) *
        (p (frameA g i₀ m t) • MvPolynomial.X t) *
        (p (frameA g i₀ s u) • MvPolynomial.X u) := by
    calc _ = (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
            (p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
            (p (frameA g i₀ l j) • MvPolynomial.X j) *
            (p (frameA g i₀ m t) • MvPolynomial.X t)) *
            (∑ u : Fin n, p (frameA g i₀ s u) • MvPolynomial.X u) := by
          congr 1
          calc _ = (∑ i : Fin n, ∑ j : Fin n,
                  (p (frameA g i₀ k i) • (MvPolynomial.X i : MvPolynomial (Fin n) L)) *
                  (p (frameA g i₀ l j) • MvPolynomial.X j)) *
                  (∑ t : Fin n, p (frameA g i₀ m t) • MvPolynomial.X t) := by
                congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            _ = _ := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hexp]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, map_smul, smul_eq_mul,
    map_mul p, map_mul p, map_mul p, map_mul p]
  congr 1
  have hm : (MvPolynomial.X i : MvPolynomial (Fin n) L) * MvPolynomial.X j *
      MvPolynomial.X t * MvPolynomial.X u =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1 +
        Finsupp.single t 1 + Finsupp.single u 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul, one_mul]
  rw [hm, evalPoly_monomial, one_mul, X4]
  refine congrArg p (congrArg MvPolynomial.X (Prod.ext rfl (funext fun v => ?_)))
  simp [unitMI, Finsupp.single_apply, eq_comm]

private lemma finsupp_sum_apply {α : Type*} (s : Finset α) (f : α → Fin n →₀ ℕ) (x : Fin n) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => simp [ih]

private lemma list_count_eq_sum {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (x : α) (l : List α) :
    l.count x = (l.map fun y => if x = y then (1 : ℕ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    by_cases hxa : x = a
    · subst hxa; simp [ih, Nat.add_comm]
    · simp [hxa, Ne.symm hxa, ih]

private lemma finsupp_symOfTuple_inj {d : ℕ} {s₁ s₂ : SymSlotP n d}
    (h : (∑ t : Fin d, Finsupp.single (repT s₁ t) 1) = ∑ t : Fin d, Finsupp.single (repT s₂ t) 1) :
    s₁ = s₂ := by
  rw [← symOfTuple_repT s₁, ← symOfTuple_repT s₂]
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro x
  simp only [symOfTuple, Multiset.coe_count]
  have hx := congrArg (fun f : Fin n →₀ ℕ => f x) h
  simp only [finsupp_sum_apply, Finsupp.single_apply] at hx
  have hcnt (I : Fin d → Fin n) :
      (List.ofFn I).count x = ∑ t : Fin d, if x = I t then (1 : ℕ) else 0 := by
    rw [list_count_eq_sum, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hcnt, hcnt]
  exact hx

private lemma finsupp_symOfTang_inj {i₀ : Fin n} {d : ℕ} {s₁ s₂ : Sym (Tang n i₀) d}
    (h : (∑ t : Fin d, Finsupp.single (repS s₁ t).1 1) =
         ∑ t : Fin d, Finsupp.single (repS s₂ t).1 1) :
    s₁ = s₂ := by
  rw [← symOfTang_repS s₁, ← symOfTang_repS s₂]
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro x
  simp only [symOfTang, Multiset.coe_count]
  have hx := congrArg (fun f : Fin n →₀ ℕ => f x.1) h
  simp only [finsupp_sum_apply, Finsupp.single_apply] at hx
  have hcnt (I : Fin d → Tang n i₀) :
      @List.count _ instBEqOfDecidableEq x (List.ofFn I) =
        ∑ t : Fin d, if x.1 = (I t).1 then (1 : ℕ) else 0 := by
    let : BEq (Tang n i₀) := instBEqOfDecidableEq
    have h1 := list_count_eq_sum x (List.ofFn I)
    rw [h1, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun t _ => by simp [Subtype.ext_iff]
  change @List.count _ instBEqOfDecidableEq x (List.ofFn (repS s₁)) =
         @List.count _ instBEqOfDecidableEq x (List.ofFn (repS s₂))
  rw [hcnt, hcnt]
  exact hx

/-- Coordinate-free `FullColRank p (gradient p g)` implies injectivity of `((colMat g i₀).map p).mulVec`
whenever `p (alphaG g i₀) ≠ 0`. -/
theorem colMat_inj_of_fullColRank (p : Point n q L) (g : RingX n q) (i₀ : Fin n)
    (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g)) :
    Function.Injective ((colMat g i₀).map p).mulVec := by
  change Function.Injective ((colMat g i₀).map p).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  let Lf (k : Fin n) : MvPolynomial (Fin n) L := frameLin p g i₀ k
  let P1 : MvPolynomial (Fin n) L := ∑ k : Fin n, v (.inl k) • Lf k
  let P2 : MvPolynomial (Fin n) L :=
    ∑ s : SymSlotP n 2, v (.inr (.inl s)) • (Lf (repT s 0) * Lf (repT s 1))
  let P3 : MvPolynomial (Fin n) L :=
    (∑ s : Sym (Tang n i₀) 3,
      v (.inr (.inr (.inl s))) • (Lf (repS s 0).1 * Lf (repS s 1).1 * Lf (repS s 2).1)) +
    (∑ s : Sym (Tang n i₀) 2,
      v (.inr (.inr (.inr (.inl s)))) • (Lf i₀ * Lf (repS s 0).1 * Lf (repS s 1).1))
  let P4 : MvPolynomial (Fin n) L :=
    ∑ s : Sym (Tang n i₀) 4,
      v (.inr (.inr (.inr (.inr s)))) •
        (Lf (repS s 0).1 * Lf (repS s 1).1 * Lf (repS s 2).1 * Lf (repS s 3).1)
  have h1 : P1.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ =>
      isHomogeneous_smul _ (frameLin_isHomog p g i₀ k)
  have h2 : P2.IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
      isHomogeneous_smul _
        ((frameLin_isHomog p g i₀ _).mul (frameLin_isHomog p g i₀ _))
  have h3 : P3.IsHomogeneous 3 :=
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
      isHomogeneous_smul _
        (((frameLin_isHomog p g i₀ _).mul (frameLin_isHomog p g i₀ _)).mul
          (frameLin_isHomog p g i₀ _))).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
      isHomogeneous_smul _
        (((frameLin_isHomog p g i₀ _).mul (frameLin_isHomog p g i₀ _)).mul
          (frameLin_isHomog p g i₀ _)))
  have h4 : P4.IsHomogeneous 4 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
      isHomogeneous_smul _
        ((((frameLin_isHomog p g i₀ _).mul (frameLin_isHomog p g i₀ _)).mul
          (frameLin_isHomog p g i₀ _)).mul (frameLin_isHomog p g i₀ _))
  let u : FourJet L n := (⟨P1, h1⟩, ⟨P2, h2⟩, ⟨P3, h3⟩, ⟨P4, h4⟩)
  have hu_zero : fourJetMap p u = 0 := by
    ext r
    have hvr : ((colMat g i₀).map p *ᵥ v) r = 0 := congrFun hv r
    rw [Matrix.mulVec, dotProduct] at hvr
    simp only [Fintype.sum_sum_type, Matrix.map_apply, colMat, Matrix.of_apply] at hvr
    change evalPoly p r (P1 + P2 + P3 + P4) = 0
    simp only [map_add, P1, P2, P3, P4, Lf, map_sum, map_smul, smul_eq_mul,
      evalPoly_frameLin, evalPoly_frameLin2, evalPoly_frameLin3, evalPoly_frameLin4]
    have hcomm :
        (∑ k : Fin n, v (.inl k) * p (Uf g i₀ r k)) +
        (∑ s : SymSlotP n 2, v (.inr (.inl s)) * p (Hf g i₀ r (repT s 0) (repT s 1))) +
        ((∑ s : Sym (Tang n i₀) 3,
          v (.inr (.inr (.inl s))) * p (X3f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1)) +
         (∑ s : Sym (Tang n i₀) 2,
          v (.inr (.inr (.inr (.inl s)))) * p (X3f g i₀ r i₀ (repS s 0).1 (repS s 1).1))) +
        (∑ s : Sym (Tang n i₀) 4,
          v (.inr (.inr (.inr (.inr s)))) *
            p (X4f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 (repS s 3).1)) =
        (∑ k : Fin n, p (Uf g i₀ r k) * v (.inl k)) +
        ((∑ s : SymSlotP n 2, p (Hf g i₀ r (repT s 0) (repT s 1)) * v (.inr (.inl s))) +
         ((∑ s : Sym (Tang n i₀) 3,
            p (X3f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1) * v (.inr (.inr (.inl s)))) +
          ((∑ s : Sym (Tang n i₀) 2,
            p (X3f g i₀ r i₀ (repS s 0).1 (repS s 1).1) * v (.inr (.inr (.inr (.inl s))))) +
           (∑ s : Sym (Tang n i₀) 4,
            p (X4f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 (repS s 3).1) *
              v (.inr (.inr (.inr (.inr s)))))))) := by
      simp_rw [mul_comm (v _)]
      ring
    rw [hcomm]
    exact hvr
  have hd4 : dirDeriv (gradient p g) P4 = 0 := by
    dsimp only [P4]
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [dirDeriv_smul_poly, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
    simp only [Lf, dirDeriv_frameLin_tang p g i₀ (repS s _).2, smul_zero, add_zero]
  have hd3 : dirDeriv (gradient p g) (dirDeriv (gradient p g) P3) = 0 := by
    dsimp only [P3]
    rw [map_add, map_add]
    have hA : dirDeriv (gradient p g)
        (∑ s : Sym (Tang n i₀) 3,
          v (.inr (.inr (.inl s))) • (Lf (repS s 0).1 * Lf (repS s 1).1 * Lf (repS s 2).1)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [dirDeriv_smul_poly, Derivation.leibniz, Derivation.leibniz]
      simp only [Lf, dirDeriv_frameLin_tang p g i₀ (repS s _).2, smul_zero, add_zero]
    rw [hA, map_zero, zero_add, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [dirDeriv_smul_poly, dirDeriv_smul_poly, Derivation.leibniz, Derivation.leibniz]
    simp only [Lf, dirDeriv_frameLin_tang p g i₀ (repS s _).2,
      dirDeriv_frameLin_normal p g i₀, smul_eq_mul, mul_zero, zero_add]
    rw [Derivation.leibniz, Derivation.leibniz]
    have hC : dirDeriv (gradient p g) (MvPolynomial.C (p (alphaG g i₀))) = 0 := by
      change dirDeriv (gradient p g) (algebraMap L _ _) = 0
      exact Derivation.map_algebraMap _ _
    simp only [hC, dirDeriv_frameLin_tang p g i₀ (repS s _).2, smul_zero, add_zero]
  have hu0 : u = 0 := hfull u hu_zero hd3 hd4
  have hP1 : P1 = 0 := congrArg (fun z : FourJet L n => z.1.1) hu0
  have hP2 : P2 = 0 := congrArg (fun z : FourJet L n => z.2.1.1) hu0
  have hP3 : P3 = 0 := congrArg (fun z : FourJet L n => z.2.2.1.1) hu0
  have hP4 : P4 = 0 := congrArg (fun z : FourJet L n => z.2.2.2.1) hu0
  -- Inverse algebra hom `ψ : X i ↦ (p α)⁻¹ • ∑ k, p(C i k) • X k` sends `Lf k ↦ X k`!
  let ψ : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L :=
    MvPolynomial.aeval fun i => (p (alphaG g i₀))⁻¹ • ∑ l : Fin n, p (frameC g i₀ i l) • MvPolynomial.X l
  have hψL (k : Fin n) : ψ (Lf k) = MvPolynomial.X k := by
    simp only [Lf, frameLin, ψ, map_sum, map_smul, MvPolynomial.aeval_X]
    have hinner (i : Fin n) :
        p (frameA g i₀ k i) •
          ((p (alphaG g i₀))⁻¹ • ∑ l : Fin n, p (frameC g i₀ i l) • (MvPolynomial.X l : MvPolynomial (Fin n) L)) =
        (p (alphaG g i₀))⁻¹ •
          ∑ l : Fin n, (p (frameA g i₀ k i) * p (frameC g i₀ i l)) • MvPolynomial.X l := by
      rw [smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    simp_rw [hinner, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hmul (l : Fin n) :
        (∑ i : Fin n, (p (frameA g i₀ k i) * p (frameC g i₀ i l)) • (MvPolynomial.X l : MvPolynomial (Fin n) L)) =
        p (if k = l then alphaG g i₀ else 0) • MvPolynomial.X l := by
      rw [← Finset.sum_smul]
      congr 1
      have hAC := congrArg p (frameA_mul_frameC g i₀ k l)
      simpa [map_sum, map_mul] using hAC
    simp_rw [hmul]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp only [↓reduceIte, smul_smul, inv_mul_cancel₀ hα, one_smul]
    · intro l _ hlk; simp [Ne.symm hlk]
  have hψP1 : (∑ k : Fin n, v (.inl k) • (MvPolynomial.X k : MvPolynomial (Fin n) L)) = 0 := by
    have h := congrArg ψ hP1
    simpa only [P1, map_sum, map_smul, hψL, map_zero] using h
  have hψP2 : (∑ s : SymSlotP n 2, v (.inr (.inl s)) •
      ((MvPolynomial.X (repT s 0) : MvPolynomial (Fin n) L) * MvPolynomial.X (repT s 1))) = 0 := by
    have h := congrArg ψ hP2
    simpa only [P2, map_sum, map_smul, map_mul, hψL, map_zero] using h
  have hψP3 :
      (∑ s : Sym (Tang n i₀) 3, v (.inr (.inr (.inl s))) •
        ((MvPolynomial.X (repS s 0).1 : MvPolynomial (Fin n) L) *
          MvPolynomial.X (repS s 1).1 * MvPolynomial.X (repS s 2).1)) +
      (∑ s : Sym (Tang n i₀) 2, v (.inr (.inr (.inr (.inl s)))) •
        ((MvPolynomial.X i₀ : MvPolynomial (Fin n) L) *
          MvPolynomial.X (repS s 0).1 * MvPolynomial.X (repS s 1).1)) = 0 := by
    have h := congrArg ψ hP3
    simpa only [P3, map_add, map_sum, map_smul, map_mul, hψL, map_zero] using h
  have hψP4 : (∑ s : Sym (Tang n i₀) 4, v (.inr (.inr (.inr (.inr s)))) •
      ((MvPolynomial.X (repS s 0).1 : MvPolynomial (Fin n) L) *
        MvPolynomial.X (repS s 1).1 * MvPolynomial.X (repS s 2).1 * MvPolynomial.X (repS s 3).1)) = 0 := by
    have h := congrArg ψ hP4
    simpa only [P4, map_sum, map_smul, map_mul, hψL, map_zero] using h
  ext c
  rcases c with k | (s | (s | (s | s)))
  · have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff (Finsupp.single k 1)) hψP1
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
      MvPolynomial.X, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply,
      smul_eq_mul] at hc
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at hc
    · simpa using hc
    · intro k' _ hk'
      have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single k' 1 := fun e => by
        have h1 := congrArg (fun f : Fin n →₀ ℕ => f k) e
        simp [Finsupp.single_apply] at h1
        exact hk' h1.symm
      simp [hne]
  · let α : Fin n →₀ ℕ := Finsupp.single (repT s 0) 1 + Finsupp.single (repT s 1) 1
    have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff α) hψP2
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, zero_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)] at hc
    · simpa [α] using hc
    · intro s' _ hs'
      have hne : α ≠ Finsupp.single (repT s' 0) 1 + Finsupp.single (repT s' 1) 1 := fun e => by
        apply hs'
        refine finsupp_symOfTuple_inj ?_
        simpa [Fin.sum_univ_two, α] using e.symm
      simp [hne]
  · let α : Fin n →₀ ℕ :=
      Finsupp.single (repS s 0).1 1 + Finsupp.single (repS s 1).1 1 + Finsupp.single (repS s 2).1 1
    have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff α) hψP3
    simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_sum,
      AddMonoidAlgebra.coeff_smul, smul_apply, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, zero_apply, smul_eq_mul] at hc
    have hα0 : α i₀ = 0 := by
      simp [α, (repS s 0).2, (repS s 1).2, (repS s 2).2]
    have hB : (∑ s' : Sym (Tang n i₀) 2,
        v (.inr (.inr (.inr (.inl s')))) *
          if α = Finsupp.single i₀ 1 + Finsupp.single (repS s' 0).1 1 + Finsupp.single (repS s' 1).1 1
          then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hne : α ≠ Finsupp.single i₀ 1 + Finsupp.single (repS s' 0).1 1 +
          Finsupp.single (repS s' 1).1 1 := fun e => by
        have h0 := congrArg (fun f : Fin n →₀ ℕ => f i₀) e.symm
        simp [hα0] at h0
      simp [hne]
    rw [hB, add_zero, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)] at hc
    · simpa [α] using hc
    · intro s' _ hs'
      have hne : α ≠ Finsupp.single (repS s' 0).1 1 + Finsupp.single (repS s' 1).1 1 +
          Finsupp.single (repS s' 2).1 1 := fun e => by
        apply hs'
        refine finsupp_symOfTang_inj ?_
        simpa [Fin.sum_univ_three, α] using e.symm
      simp [hne]
  · let α : Fin n →₀ ℕ :=
      Finsupp.single i₀ 1 + Finsupp.single (repS s 0).1 1 + Finsupp.single (repS s 1).1 1
    have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff α) hψP3
    simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_sum,
      AddMonoidAlgebra.coeff_smul, smul_apply, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, zero_apply, smul_eq_mul] at hc
    have hα0 : α i₀ = 1 := by
      simp [α, (repS s 0).2, (repS s 1).2]
    have hA : (∑ s' : Sym (Tang n i₀) 3,
        v (.inr (.inr (.inl s'))) *
          if α = Finsupp.single (repS s' 0).1 1 + Finsupp.single (repS s' 1).1 1 +
             Finsupp.single (repS s' 2).1 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hne : α ≠ Finsupp.single (repS s' 0).1 1 + Finsupp.single (repS s' 1).1 1 +
          Finsupp.single (repS s' 2).1 1 := fun e => by
        have h0 := congrArg (fun f : Fin n →₀ ℕ => f i₀) e.symm
        simp [(repS s' 0).2, (repS s' 1).2, (repS s' 2).2, hα0] at h0
      simp [hne]
    rw [hA, zero_add, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)] at hc
    · simpa [α] using hc
    · intro s' _ hs'
      have hne : α ≠ Finsupp.single i₀ 1 + Finsupp.single (repS s' 0).1 1 +
          Finsupp.single (repS s' 1).1 1 := fun e => by
        apply hs'
        refine finsupp_symOfTang_inj ?_
        have he' : Finsupp.single (repS s' 0).1 1 + Finsupp.single (repS s' 1).1 1 =
            Finsupp.single (repS s 0).1 1 + Finsupp.single (repS s 1).1 1 := by
          have := add_left_cancel (a := Finsupp.single i₀ (1 : ℕ)) (by simpa [α, add_assoc] using e.symm)
          exact this
        simpa [Fin.sum_univ_two] using he'
      simp [hne]
  · let α : Fin n →₀ ℕ :=
      Finsupp.single (repS s 0).1 1 + Finsupp.single (repS s 1).1 1 +
      Finsupp.single (repS s 2).1 1 + Finsupp.single (repS s 3).1 1
    have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff α) hψP4
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, zero_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)] at hc
    · simpa [α] using hc
    · intro s' _ hs'
      have hne : α ≠ Finsupp.single (repS s' 0).1 1 + Finsupp.single (repS s' 1).1 1 +
          Finsupp.single (repS s' 2).1 1 + Finsupp.single (repS s' 3).1 1 := fun e => by
        apply hs'
        refine finsupp_symOfTang_inj ?_
        simpa [Fin.sum_univ_four, α] using e.symm
      simp [hne]

end ColMatrix

/-! ### 3. Frame Extraction Helper & Four Decoupled `InLoc` Lemmas -/

section Extraction

variable {n q : ℕ} {L : Type*} [Field L] [Algebra ℝ L]

/-- Fiber-collapsed extraction from a 5-block frame combination in `InLoc`. -/
lemma inLoc_extract_frame (p : Point n q L) (g : RingX n q) (i₀ : Fin n)
    (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g))
    (wU : Fin n → RowT n q (Slot2 n))
    (wH : Fin n → Fin n → RowT n q (Slot2 n))
    (wT3 : Fin n → Fin n → Fin n → RowT n q (Slot2 n))
    (wN1T2 : Fin n → Fin n → RowT n q (Slot2 n))
    (wT4 : Fin n → Fin n → Fin n → Fin n → RowT n q (Slot2 n))
    (hsum : ∀ r : Fin q,
      (∑ k : Fin n, Uf g i₀ r k • wU k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wT3 a b c else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • wN1T2 a b else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • wT4 a b c d else 0)
        ∈ InLoc p (equationsT (F_Psi2 n q))) :
    (∀ k : Fin n, wU k ∈ InLoc p (equationsT (F_Psi2 n q))) ∧
    (∀ s : SymSlotP n 2,
      (∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = s), wH (J 0) (J 1))
        ∈ InLoc p (equationsT (F_Psi2 n q))) ∧
    (∀ s : Sym (Tang n i₀) 3,
      (∑ J ∈ Finset.univ.filter (fun J : Fin 3 → Tang n i₀ => symOfTang J = s),
        wT3 (J 0).1 (J 1).1 (J 2).1) ∈ InLoc p (equationsT (F_Psi2 n q))) ∧
    (∀ s : Sym (Tang n i₀) 2,
      (∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Tang n i₀ => symOfTang J = s),
        wN1T2 (J 0).1 (J 1).1) ∈ InLoc p (equationsT (F_Psi2 n q))) ∧
    (∀ s : Sym (Tang n i₀) 4,
      (∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Tang n i₀ => symOfTang J = s),
        wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1) ∈ InLoc p (equationsT (F_Psi2 n q))) := by
  classical
  let Wvec : ColIdx n i₀ → RowT n q (Slot2 n) := fun c =>
    match c with
    | .inl k => wU k
    | .inr (.inl s) =>
        ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = s), wH (J 0) (J 1)
    | .inr (.inr (.inl s)) =>
        ∑ J ∈ Finset.univ.filter (fun J : Fin 3 → Tang n i₀ => symOfTang J = s),
          wT3 (J 0).1 (J 1).1 (J 2).1
    | .inr (.inr (.inr (.inl s))) =>
        ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Tang n i₀ => symOfTang J = s),
          wN1T2 (J 0).1 (J 1).1
    | .inr (.inr (.inr (.inr s))) =>
        ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Tang n i₀ => symOfTang J = s),
          wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1
  have hcol (r : Fin q) :
      (∑ c : ColIdx n i₀, colMat g i₀ r c • Wvec c) ∈ InLoc p (equationsT (F_Psi2 n q)) := by
    have heq : (∑ c : ColIdx n i₀, colMat g i₀ r c • Wvec c) =
      (∑ k : Fin n, Uf g i₀ r k • wU k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wT3 a b c else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • wN1T2 a b else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • wT4 a b c d else 0) := by
      simp only [Fintype.sum_sum_type, colMat, Matrix.of_apply, Wvec]
      -- Block 2: `Hf`
      have hB2 : (∑ s : SymSlotP n 2, Hf g i₀ r (repT s 0) (repT s 1) •
          ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = s), wH (J 0) (J 1)) =
          ∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l := by
        have h1 : (∑ s : SymSlotP n 2, Hf g i₀ r (repT s 0) (repT s 1) •
            ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = s), wH (J 0) (J 1)) =
            ∑ s : SymSlotP n 2,
              ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = s),
                Hf g i₀ r (J 0) (J 1) • wH (J 0) (J 1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq
            ((symOfTuple_repT s).trans (Finset.mem_filter.mp hJ).2.symm)
          have h0 : J 0 = repT s (σ 0) := (congrFun hσ 0).symm
          have h1' : J 1 = repT s (σ 1) := (congrFun hσ 1).symm
          rw [h0, h1']
          have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
          rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h00 | h01 <;>
          rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
          · exact absurd (h00.trans h10.symm) hne
          · rw [h00, h11]
          · rw [h01, h10, Hf_symm]
          · exact absurd (h01.trans h11.symm) hne
        rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
          { toFun := fun J => (J 0, J 1), invFun := fun p => ![p.1, p.2]
            left_inv := fun J => by ext t; fin_cases t <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact (Fintype.sum_equiv e _ (fun p => Hf g i₀ r p.1 p.2 • wH p.1 p.2)
          (fun _ => rfl)).trans (Fintype.sum_prod_type _)
      have hsum_tang (f : Fin n → RowT n q (Slot2 n)) :
          (∑ a : Tang n i₀, f a.1) = ∑ a : Fin n, if a ≠ i₀ then f a else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun a _ => a.1) (fun a _ => by simp [a.2])
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      -- Block 3: `X3f_tang`
      have hB3 : (∑ s : Sym (Tang n i₀) 3, X3f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 •
          ∑ J ∈ Finset.univ.filter (fun J : Fin 3 → Tang n i₀ => symOfTang J = s),
            wT3 (J 0).1 (J 1).1 (J 2).1) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wT3 a b c else 0 := by
        have h1 : (∑ s : Sym (Tang n i₀) 3, X3f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 •
            ∑ J ∈ Finset.univ.filter (fun J : Fin 3 → Tang n i₀ => symOfTang J = s),
              wT3 (J 0).1 (J 1).1 (J 2).1) =
            ∑ s : Sym (Tang n i₀) 3,
              ∑ J ∈ Finset.univ.filter (fun J : Fin 3 → Tang n i₀ => symOfTang J = s),
                X3f g i₀ r (J 0).1 (J 1).1 (J 2).1 • wT3 (J 0).1 (J 1).1 (J 2).1 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTang_eq
            ((symOfTang_repS s).trans (Finset.mem_filter.mp hJ).2.symm)
          have h0 : J 0 = repS s (σ 0) := (congrFun hσ 0).symm
          have h1' : J 1 = repS s (σ 1) := (congrFun hσ 1).symm
          have h2 : J 2 = repS s (σ 2) := (congrFun hσ 2).symm
          rw [h0, h1', h2]
          congr 1
          have hx3 (u v w : Fin 3) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
              X3f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 =
              X3f g i₀ r (repS s u).1 (repS s v).1 (repS s w).1 := by
            fin_cases u <;> fin_cases v <;> fin_cases w <;>
              first
              | contradiction
              | rfl
              | exact X3f_symm_12 _ _ _ _ _ _
              | exact X3f_symm_23 _ _ _ _ _ _
              | exact (X3f_symm_12 _ _ _ _ _ _).trans (X3f_symm_23 _ _ _ _ _ _)
              | exact (X3f_symm_23 _ _ _ _ _ _).trans (X3f_symm_12 _ _ _ _ _ _)
              | exact ((X3f_symm_12 _ _ _ _ _ _).trans (X3f_symm_23 _ _ _ _ _ _)).trans
                  (X3f_symm_12 _ _ _ _ _ _)
          exact hx3 (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
            (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        let e : (Fin 3 → Tang n i₀) ≃ (Tang n i₀ × Tang n i₀ × Tang n i₀) :=
          { toFun := fun J => (J 0, J 1, J 2), invFun := fun p => ![p.1, p.2.1, p.2.2]
            left_inv := fun J => by ext t; fin_cases t <;> rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have hstep : (∑ J : Fin 3 → Tang n i₀, X3f g i₀ r (J 0).1 (J 1).1 (J 2).1 •
              wT3 (J 0).1 (J 1).1 (J 2).1) =
            ∑ p : Tang n i₀ × Tang n i₀ × Tang n i₀,
              X3f g i₀ r p.1.1 p.2.1.1 p.2.2.1 • wT3 p.1.1 p.2.1.1 p.2.2.1 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hstep]
        simp only [Fintype.sum_prod_type]
        rw [hsum_tang (fun a => ∑ b : Tang n i₀, ∑ c : Tang n i₀, X3f g i₀ r a b.1 c.1 • wT3 a b.1 c.1)]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ≠ i₀
        · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, true_and]
          rw [hsum_tang (fun b => ∑ c : Tang n i₀, X3f g i₀ r a b c.1 • wT3 a b c.1)]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b ≠ i₀
          · simp only [ne_eq, hb, not_false_eq_true, ↓reduceIte, true_and]
            exact hsum_tang (fun c => X3f g i₀ r a b c • wT3 a b c)
          · simp [hb]
        · simp [ha]
      -- Block 4: `X3f_N1T2`
      have hB4 : (∑ s : Sym (Tang n i₀) 2, X3f g i₀ r i₀ (repS s 0).1 (repS s 1).1 •
          ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Tang n i₀ => symOfTang J = s),
            wN1T2 (J 0).1 (J 1).1) =
          ∑ a : Fin n, ∑ b : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • wN1T2 a b else 0 := by
        have h1 : (∑ s : Sym (Tang n i₀) 2, X3f g i₀ r i₀ (repS s 0).1 (repS s 1).1 •
            ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Tang n i₀ => symOfTang J = s),
              wN1T2 (J 0).1 (J 1).1) =
            ∑ s : Sym (Tang n i₀) 2,
              ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Tang n i₀ => symOfTang J = s),
                X3f g i₀ r i₀ (J 0).1 (J 1).1 • wN1T2 (J 0).1 (J 1).1 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTang_eq
            ((symOfTang_repS s).trans (Finset.mem_filter.mp hJ).2.symm)
          have h0 : J 0 = repS s (σ 0) := (congrFun hσ 0).symm
          have h1' : J 1 = repS s (σ 1) := (congrFun hσ 1).symm
          rw [h0, h1']
          have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
          rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h00 | h01 <;>
          rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
          · exact absurd (h00.trans h10.symm) hne
          · rw [h00, h11]
          · rw [h01, h10, X3f_symm_23]
          · exact absurd (h01.trans h11.symm) hne
        rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        let e : (Fin 2 → Tang n i₀) ≃ (Tang n i₀ × Tang n i₀) :=
          { toFun := fun J => (J 0, J 1), invFun := fun p => ![p.1, p.2]
            left_inv := fun J => by ext t; fin_cases t <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hstep : (∑ J : Fin 2 → Tang n i₀, X3f g i₀ r i₀ (J 0).1 (J 1).1 •
              wN1T2 (J 0).1 (J 1).1) =
            ∑ p : Tang n i₀ × Tang n i₀, X3f g i₀ r i₀ p.1.1 p.2.1 • wN1T2 p.1.1 p.2.1 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hstep]
        simp only [Fintype.sum_prod_type]
        rw [hsum_tang (fun a => ∑ b : Tang n i₀, X3f g i₀ r i₀ a b.1 • wN1T2 a b.1)]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ≠ i₀
        · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, true_and]
          exact hsum_tang (fun b => X3f g i₀ r i₀ a b • wN1T2 a b)
        · simp [ha]
      -- Block 5: `X4f_tang`
      have hB5 : (∑ s : Sym (Tang n i₀) 4,
          X4f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 (repS s 3).1 •
          ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Tang n i₀ => symOfTang J = s),
            wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • wT4 a b c d else 0 := by
        have h1 : (∑ s : Sym (Tang n i₀) 4,
            X4f g i₀ r (repS s 0).1 (repS s 1).1 (repS s 2).1 (repS s 3).1 •
            ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Tang n i₀ => symOfTang J = s),
              wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1) =
            ∑ s : Sym (Tang n i₀) 4,
              ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Tang n i₀ => symOfTang J = s),
                X4f g i₀ r (J 0).1 (J 1).1 (J 2).1 (J 3).1 • wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTang_eq
            ((symOfTang_repS s).trans (Finset.mem_filter.mp hJ).2.symm)
          have h0 : J 0 = repS s (σ 0) := (congrFun hσ 0).symm
          have h1' : J 1 = repS s (σ 1) := (congrFun hσ 1).symm
          have h2 : J 2 = repS s (σ 2) := (congrFun hσ 2).symm
          have h3 : J 3 = repS s (σ 3) := (congrFun hσ 3).symm
          rw [h0, h1', h2, h3]
          congr 1
          exact (X4f_perm g i₀ r (fun t => (repS s t).1) σ).symm
        rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        let e : (Fin 4 → Tang n i₀) ≃ ((Tang n i₀ × Tang n i₀) × (Tang n i₀ × Tang n i₀)) :=
          { toFun := fun J => ((J 0, J 1), (J 2, J 3))
            invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
            left_inv := fun J => by ext t; fin_cases t <;> rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
        have hstep : (∑ J : Fin 4 → Tang n i₀,
              X4f g i₀ r (J 0).1 (J 1).1 (J 2).1 (J 3).1 • wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1) =
            ∑ p : (Tang n i₀ × Tang n i₀) × (Tang n i₀ × Tang n i₀),
              X4f g i₀ r p.1.1.1 p.1.2.1 p.2.1.1 p.2.2.1 •
                wT4 p.1.1.1 p.1.2.1 p.2.1.1 p.2.2.1 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hstep]
        simp only [Fintype.sum_prod_type]
        rw [hsum_tang (fun a => ∑ b : Tang n i₀, ∑ c : Tang n i₀, ∑ d : Tang n i₀,
          X4f g i₀ r a b.1 c.1 d.1 • wT4 a b.1 c.1 d.1)]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ≠ i₀
        · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, true_and]
          rw [hsum_tang (fun b => ∑ c : Tang n i₀, ∑ d : Tang n i₀,
            X4f g i₀ r a b c.1 d.1 • wT4 a b c.1 d.1)]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b ≠ i₀
          · simp only [ne_eq, hb, not_false_eq_true, ↓reduceIte, true_and]
            rw [hsum_tang (fun c => ∑ d : Tang n i₀, X4f g i₀ r a b c d.1 • wT4 a b c d.1)]
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : c ≠ i₀
            · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, true_and]
              exact hsum_tang (fun d => X4f g i₀ r a b c d • wT4 a b c d)
            · simp [hc]
          · simp [hb]
        · simp [ha]
      rw [hB2, hB3, hB4, hB5]
      abel
    rw [heq]
    exact hsum r
  have hall := inLoc_extract_cols p (equationsT (F_Psi2 n q)) (colMat g i₀)
    (colMat_inj_of_fullColRank p g i₀ hα hfull) Wvec hcol
  exact ⟨fun k => hall (.inl k),
    fun s => hall (.inr (.inl s)),
    fun s => hall (.inr (.inr (.inl s))),
    fun s => hall (.inr (.inr (.inr (.inl s)))),
    fun s => hall (.inr (.inr (.inr (.inr s))))⟩

/-! #### Auxiliary Frame-Expansion Identities for `termI..termVI` -/

/-- Convenience predicates in `ℐ := InLoc p (equationsT (F_Psi2 n q))`. -/
def E2Clear (p : Point n q L) (g : RingX n q) (s : ℕ) : Prop :=
  ∀ i j : Fin n, g ^ s • E2 n q i j ∈ InLoc p (equationsT (F_Psi2 n q))

def E2NormClear (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (s : ℕ) : Prop :=
  ∀ l : Fin n, g ^ s • E2f g i₀ i₀ l ∈ InLoc p (equationsT (F_Psi2 n q))

def E4Clear (p : Point n q L) (g : RingX n q) (s : ℕ) : Prop :=
  ∀ i j k l : Fin n, g ^ s • E4 n q i j k l ∈ InLoc p (equationsT (F_Psi2 n q))

def E4Norm1Clear (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (s : ℕ) : Prop :=
  ∀ l r' s' : Fin n, g ^ s • E4f g i₀ i₀ l r' s' ∈ InLoc p (equationsT (F_Psi2 n q))

def E4Norm2Clear (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (s : ℕ) : Prop :=
  ∀ r' s' : Fin n, g ^ s • E4f g i₀ i₀ i₀ r' s' ∈ InLoc p (equationsT (F_Psi2 n q))

def E4Norm3Clear (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (s : ℕ) : Prop :=
  ∀ l : Fin n, g ^ s • E4f g i₀ i₀ i₀ i₀ l ∈ InLoc p (equationsT (F_Psi2 n q))

lemma E4Clear_of_frame {p : Point n q L} {g : RingX n q} {i₀ : Fin n} {s : ℕ}
    (hα : p (alphaG g i₀) ≠ 0)
    (h : ∀ k l r' s' : Fin n, g ^ s • E4f g i₀ k l r' s' ∈ InLoc p (equationsT (F_Psi2 n q))) :
    E4Clear p g s := by
  intro i j p' q'
  refine inLoc_cancel (u := alphaG g i₀ ^ 4) (by rw [map_pow]; exact pow_ne_zero 4 hα) ?_
  rw [smul_comm, alpha4_smul_E4 g i₀ i j p' q', Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun k _ => ?_
  rw [Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun l _ => ?_
  rw [Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun r' _ => ?_
  rw [Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun s' _ => ?_
  rw [smul_comm]
  exact (InLoc p (equationsT (F_Psi2 n q))).smul_mem _ (h k l r' s')

lemma E2Clear_of_frame {p : Point n q L} {g : RingX n q} {i₀ : Fin n} {s : ℕ}
    (hα : p (alphaG g i₀) ≠ 0)
    (h : ∀ k l : Fin n, g ^ s • E2f g i₀ k l ∈ InLoc p (equationsT (F_Psi2 n q))) :
    E2Clear p g s := by
  intro i j
  refine inLoc_cancel (u := alphaG g i₀ ^ 2) (by rw [map_pow]; exact pow_ne_zero 2 hα) ?_
  rw [smul_comm, alpha2_smul_E2 g i₀ i j, Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun k _ => ?_
  rw [Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun l _ => ?_
  rw [smul_comm]
  exact (InLoc p (equationsT (F_Psi2 n q))).smul_mem _ (h k l)

lemma E4Norm1Clear_contract1 {p : Point n q L} {g : RingX n q} {i₀ : Fin n} {s : ℕ}
    (hα : p (alphaG g i₀) ≠ 0) (h : E4Norm1Clear p g i₀ s) (j p' q' : Fin n) :
    (∑ i : Fin n, (total q i g * g ^ s) • E4 n q i j p' q') ∈ InLoc p (equationsT (F_Psi2 n q)) := by
  refine inLoc_cancel (u := alphaG g i₀ ^ 3) (by rw [map_pow]; exact pow_ne_zero 3 hα) ?_
  have heq : alphaG g i₀ ^ 3 • (∑ i : Fin n, (total q i g * g ^ s) • E4 n q i j p' q') =
      g ^ s • (alphaG g i₀ ^ 3 • ∑ i : Fin n, total q i g • E4 n q i j p' q') := by
    simp_rw [Finset.smul_sum, ← mul_smul]
    refine Finset.sum_congr rfl fun i _ => by congr 1; ring
  rw [heq, alpha3_smul_contract1_E4 g i₀ j p' q']
  simp_rw [Finset.smul_sum]
  refine (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun l _ =>
    (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun r' _ =>
    (InLoc p (equationsT (F_Psi2 n q))).sum_mem fun s' _ => ?_
  rw [smul_comm]
  exact (InLoc p (equationsT (F_Psi2 n q))).smul_mem _ (h l r' s')

lemma E4Norm1Clear_any_i0 {p : Point n q L} {g : RingX n q} {i₀ : Fin n} {s : ℕ}
    (h : E4Norm1Clear p g i₀ s) {k l r' s' : Fin n}
    (hk : k = i₀ ∨ l = i₀ ∨ r' = i₀ ∨ s' = i₀) :
    g ^ s • E4f g i₀ k l r' s' ∈ InLoc p (equationsT (F_Psi2 n q)) := by
  rcases hk with hk | hl | hr' | hs'
  · rw [hk]; exact h l r' s'
  · rw [hl]
    have he := E4f_perm g i₀ ![k, i₀, r', s'] (Equiv.swap (0 : Fin 4) 1)
    have h0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have h1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    simp only [h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
    rw [← he]; exact h k r' s'
  · rw [hr']
    have he := E4f_perm g i₀ ![k, l, i₀, s'] (Equiv.swap (0 : Fin 4) 2)
    have h0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
    have h1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
    have h3 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
    simp only [h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
    rw [← he]; exact h l k s'
  · rw [hs']
    have he := E4f_perm g i₀ ![k, l, r', i₀] (Equiv.swap (0 : Fin 4) 3)
    have h0 : (Equiv.swap (0 : Fin 4) 3) 0 = 3 := by decide
    have h1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := by decide
    have h3 : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := by decide
    simp only [h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
    rw [← he]; exact h l r' k

lemma E4Norm3Clear_any_two_i0 {p : Point n q L} {g : RingX n q} {i₀ : Fin n} {s : ℕ}
    (h : E4Norm3Clear p g i₀ s) {l r' s' : Fin n}
    (htwo : (l = i₀ ∧ r' = i₀) ∨ (l = i₀ ∧ s' = i₀) ∨ (r' = i₀ ∧ s' = i₀)) :
    g ^ s • E4f g i₀ i₀ l r' s' ∈ InLoc p (equationsT (F_Psi2 n q)) := by
  rcases htwo with ⟨hl, hr'⟩ | ⟨hl, hs'⟩ | ⟨hr', hs'⟩
  · rw [hl, hr']; exact h s'
  · rw [hl, hs']
    have he := E4f_perm g i₀ ![i₀, i₀, r', i₀] (Equiv.swap (2 : Fin 4) 3)
    have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
    have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
    have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
    have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
    simp only [h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
    rw [← he]; exact h r'
  · rw [hr', hs']
    have he := E4f_perm g i₀ ![i₀, l, i₀, i₀] (Equiv.swap (1 : Fin 4) 3)
    have h0 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
    have h2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
    have h3 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
    simp only [h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
    rw [← he]; exact h l

/-- Exact frame decomposition of `α^4 • termI g s r`: purely `Uf` and `Hf`, with exact `Hf`
coefficient `α^2 • g^s • E2f k l`. -/
lemma alpha4_termI (g : RingX n q) (i₀ : Fin n) (s : ℕ) :
    ∃ wU : Fin n → RowT n q (Slot2 n), ∀ r : Fin q,
      alphaG g i₀ ^ 4 • termI g s r =
        (∑ k : Fin n, Uf g i₀ r k • wU k) +
        (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) := by
  let v (i j : Fin n) : RowT n q (Slot2 n) :=
    rationalTotal q i (g ^ s) • E2 n q i j + g ^ s • nextT q i (E2 n q i j)
  let wU (k : Fin n) : RowT n q (Slot2 n) :=
    alphaG g i₀ ^ 3 • ∑ i : Fin n, ∑ j : Fin n, frameC g i₀ j k • v i j
  refine ⟨wU, fun r => ?_⟩
  unfold termI
  have hpt (i j : Fin n) :
      nextT q i ((g ^ s * U r j) • E2 n q i j) =
        U r j • v i j + H r i j • (g ^ s • E2 n q i j) := by
    dsimp only [v]
    rw [nextT_product, Derivation.leibniz]
    simp only [smul_eq_mul, rationalTotal, Derivation.restrictScalars_apply, total_U,
      add_smul, smul_add, mul_smul]
    rw [smul_comm (g ^ s) (U r j), smul_comm (H r i j) (g ^ s),
      smul_comm (U r j) (total q i (g ^ s))]
    abel
  simp_rw [hpt, Finset.sum_add_distrib]
  rw [smul_add]
  congr 1
  · dsimp only [wU]
    simp_rw [Finset.smul_sum, ← mul_smul]
    have hmul (j : Fin n) :
        alphaG g i₀ ^ 4 * U r j = alphaG g i₀ ^ 3 * (alphaG g i₀ * U r j) := by ring
    simp_rw [hmul, alpha_mul_U g i₀ r, Finset.mul_sum, Finset.sum_smul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by congr 1; ring
  · have hmul (i j : Fin n) :
        alphaG g i₀ ^ 4 • (H r i j • (g ^ s • E2 n q i j)) =
        alphaG g i₀ ^ 2 • ((alphaG g i₀ ^ 2 * H r i j) • (g ^ s • E2 n q i j)) := by
      rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]; congr 1; ring
    simp_rw [Finset.smul_sum, hmul, alpha2_mul_H g i₀ r, Finset.sum_smul]
    unfold E2f
    simp_rw [Finset.smul_sum, ← mul_smul]
    let f : (Fin n × Fin n) → (Fin n × Fin n) → RowT n q (Slot2 n) := fun a b =>
      (alphaG g i₀ ^ 2 * (frameC g i₀ a.1 b.1 * frameC g i₀ a.2 b.2 * Hf g i₀ r b.1 b.2) * g ^ s) •
        E2 n q a.1 a.2
    have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (alphaG g i₀ ^ 2 * ((frameC g i₀ i k * frameC g i₀ j l * Hf g i₀ r k l) * g ^ s)) •
          E2 n q i j) = ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, f a b := by
      simp only [Fintype.sum_prod_type, f]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
    have hR : (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (Hf g i₀ r k l * (alphaG g i₀ ^ 2 * (g ^ s * (frameC g i₀ i k * frameC g i₀ j l)))) •
          E2 n q i j) = ∑ b : Fin n × Fin n, ∑ a : Fin n × Fin n, f a b := by
      simp only [Fintype.sum_prod_type, f]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hL, hR, Finset.sum_comm]

/-- Exact frame decomposition of `α^4 • termII g s r`: purely `Uf`. -/
lemma alpha4_termII (g : RingX n q) (i₀ : Fin n) (s : ℕ) (r : Fin q) :
    alphaG g i₀ ^ 4 • termII g s r =
      ∑ l : Fin n, Uf g i₀ r l •
        (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l) := by
  unfold termII E2f
  simp_rw [Finset.smul_sum, ← mul_smul]
  have hmul (i j : Fin n) :
      alphaG g i₀ ^ 4 * ((s : RingX n q) * total q i g * g ^ (s - 1) * U r j) =
      (s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1) * total q i g * (alphaG g i₀ * U r j) := by
    ring
  simp_rw [hmul, alpha_mul_U g i₀ r, Finset.mul_sum, Finset.sum_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [frameC, ↓reduceIte]
  congr 1; ring

/-- Exact frame decomposition of `α^4 • termV g s r`: purely `Hf`. -/
lemma alpha4_termV (g : RingX n q) (i₀ : Fin n) (s : ℕ) (r : Fin q) :
    alphaG g i₀ ^ 4 • termV g s r =
      ∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
        ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
          E4f g i₀ i₀ i₀ r' s') := by
  unfold termV E4f
  simp_rw [Finset.smul_sum, ← mul_smul]
  have hmul (i j p' q' : Fin n) :
      alphaG g i₀ ^ 4 * ((((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g *
        g ^ (s - 2) * H r p' q')) =
      (((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2) *
        total q i g * total q j g) * (alphaG g i₀ ^ 2 * H r p' q') := by ring
  simp_rw [hmul, alpha2_mul_H g i₀ r, Finset.mul_sum, Finset.sum_smul]
  let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n × Fin n) → RowT n q (Slot2 n) :=
    fun a b => ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2) *
      total q a.1.1 g * total q a.1.2 g) *
      (frameC g i₀ a.2.1 b.1 * frameC g i₀ a.2.2 b.2 * Hf g i₀ r b.1 b.2)) •
      E4 n q a.1.1 a.1.2 a.2.1 a.2.2
  have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
      ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2) *
        total q i g * total q j g) *
        (frameC g i₀ p' r' * frameC g i₀ q' s' * Hf g i₀ r r' s')) • E4 n q i j p' q') =
      ∑ a : (Fin n × Fin n) × (Fin n × Fin n), ∑ b : Fin n × Fin n, f a b := by
    simp only [Fintype.sum_prod_type, f]
  have hR : (∑ r' : Fin n, ∑ s' : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
      (Hf g i₀ r r' s' * ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) *
        (frameC g i₀ i i₀ * frameC g i₀ j i₀ * frameC g i₀ p' r' * frameC g i₀ q' s'))) •
        E4 n q i j p' q') =
      ∑ b : Fin n × Fin n, ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
    simp only [Fintype.sum_prod_type, f, frameC, ↓reduceIte]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by congr 1; ring
  rw [hL, hR, Finset.sum_comm]

/-- Exact frame decomposition of `α^4 • termVI g s r`: purely `Hf`. -/
lemma alpha4_termVI (g : RingX n q) (i₀ : Fin n) (s : ℕ) :
    ∃ wH : Fin n → Fin n → RowT n q (Slot2 n),
      (∀ r : Fin q, alphaG g i₀ ^ 4 • termVI g s r = ∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH r' s') ∧
      (∀ r' s' : Fin n, wH r' s' =
        ((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1)) •
          ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
            (total q i (total q j g) * frameC g i₀ p' r' * frameC g i₀ q' s') • E4 n q i j p' q') := by
  let wH (r' s' : Fin n) : RowT n q (Slot2 n) :=
    ((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1)) •
      ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (total q i (total q j g) * frameC g i₀ p' r' * frameC g i₀ q' s') • E4 n q i j p' q'
  refine ⟨wH, fun r => ?_, fun _ _ => rfl⟩
  unfold termVI
  dsimp only [wH]
  simp_rw [Finset.smul_sum, ← mul_smul]
  have hmul (i j p' q' : Fin n) :
      alphaG g i₀ ^ 4 * ((s : RingX n q) * total q i (total q j g) * g ^ (s - 1) * H r p' q') =
      ((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1) * total q i (total q j g)) *
        (alphaG g i₀ ^ 2 * H r p' q') := by ring
  simp_rw [hmul, alpha2_mul_H g i₀ r, Finset.mul_sum, Finset.sum_smul]
  let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n × Fin n) → RowT n q (Slot2 n) :=
    fun a b => (((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1) * total q a.1.1 (total q a.1.2 g)) *
      (frameC g i₀ a.2.1 b.1 * frameC g i₀ a.2.2 b.2 * Hf g i₀ r b.1 b.2)) •
      E4 n q a.1.1 a.1.2 a.2.1 a.2.2
  have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
      (((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1) * total q i (total q j g)) *
        (frameC g i₀ p' r' * frameC g i₀ q' s' * Hf g i₀ r r' s')) • E4 n q i j p' q') =
      ∑ a : (Fin n × Fin n) × (Fin n × Fin n), ∑ b : Fin n × Fin n, f a b := by
    simp only [Fintype.sum_prod_type, f]
  have hR : (∑ r' : Fin n, ∑ s' : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
      (Hf g i₀ r r' s' * (((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1)) *
        (total q i (total q j g) * frameC g i₀ p' r' * frameC g i₀ q' s'))) • E4 n q i j p' q') =
      ∑ b : Fin n × Fin n, ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
    simp only [Fintype.sum_prod_type, f]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by congr 1; ring
  rw [hL, hR, Finset.sum_comm]

/-- Exact frame decomposition of `α^4 • termIV g s r`: `X3f` with exact coefficient
`(2 * s) • α • g^(s - 1) • E4f i₀ l r' s'` PLUS `Hf` terms! -/
lemma alpha4_termIV (g : RingX n q) (i₀ : Fin n) (s : ℕ) :
    ∃ wH : Fin n → Fin n → RowT n q (Slot2 n), ∀ r : Fin q,
      alphaG g i₀ ^ 4 • termIV g s r =
        (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          X3f g i₀ r l r' s' •
            (((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1)) • E4f g i₀ i₀ l r' s') +
        (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH r' s') := by
  let v (i j p' q' : Fin n) : RowT n q (Slot2 n) :=
    rationalTotal q j (g ^ (s - 1)) • E4 n q i j p' q' +
      g ^ (s - 1) • nextT q j (E4 n q i j p' q')
  let wH (r' s' : Fin n) : RowT n q (Slot2 n) :=
    (((2 * s : ℕ) : RingX n q) * alphaG g i₀ ^ 2) •
      ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (total q i g * frameC g i₀ p' r' * frameC g i₀ q' s') • v i j p' q'
  refine ⟨wH, fun r => ?_⟩
  unfold termIV
  have hpt (i j p' q' : Fin n) :
      nextT q j ((g ^ (s - 1) * H r p' q') • E4 n q i j p' q') =
        X3 r j p' q' • (g ^ (s - 1) • E4 n q i j p' q') +
        H r p' q' • v i j p' q' := by
    dsimp only [v]
    rw [nextT_product, Derivation.leibniz]
    simp only [smul_eq_mul, rationalTotal, Derivation.restrictScalars_apply, total_H,
      add_smul, smul_add, mul_smul]
    rw [smul_comm (g ^ (s - 1)) (H r p' q'), smul_comm (X3 r j p' q') (g ^ (s - 1)),
      smul_comm (H r p' q') (total q j (g ^ (s - 1)))]
    abel
  simp_rw [hpt]
  have hdist :
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        ((2 * s : ℕ) : RingX n q) • total q i g •
          (X3 r j p' q' • (g ^ (s - 1) • E4 n q i j p' q') + H r p' q' • v i j p' q')) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        ((2 * s : ℕ) : RingX n q) • total q i g • (X3 r j p' q' • (g ^ (s - 1) • E4 n q i j p' q'))) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        ((2 * s : ℕ) : RingX n q) • total q i g • (H r p' q' • v i j p' q')) := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hdist, smul_add]
  congr 1
  · unfold E4f
    simp_rw [Finset.smul_sum, ← mul_smul]
    have hmul (i j p' q' : Fin n) :
        alphaG g i₀ ^ 4 * (((2 * s : ℕ) : RingX n q) * (total q i g * (X3 r j p' q' * g ^ (s - 1)))) =
        (((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1) * total q i g) *
          (alphaG g i₀ ^ 3 * X3 r j p' q') := by ring
    simp_rw [hmul, alpha3_mul_X3 g i₀ r, Finset.mul_sum, Finset.sum_smul]
    let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n × Fin n × Fin n) → RowT n q (Slot2 n) :=
      fun a b => ((((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1) * total q a.1.1 g) *
        (frameC g i₀ a.1.2 b.1 * frameC g i₀ a.2.1 b.2.1 * frameC g i₀ a.2.2 b.2.2 *
          X3f g i₀ r b.1 b.2.1 b.2.2)) • E4 n q a.1.1 a.1.2 a.2.1 a.2.2
    have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          ((((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1) * total q i g) *
            (frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s' * X3f g i₀ r l r' s')) •
            E4 n q i j p' q') =
        ∑ a : (Fin n × Fin n) × (Fin n × Fin n), ∑ b : Fin n × Fin n × Fin n, f a b := by
      simp only [Fintype.sum_prod_type, f]
    have hR : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          (X3f g i₀ r l r' s' * ((((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1)) *
            (frameC g i₀ i i₀ * frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s'))) •
            E4 n q i j p' q') =
        ∑ b : Fin n × Fin n × Fin n, ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
      simp only [Fintype.sum_prod_type, f, frameC, ↓reduceIte]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r' _ =>
        Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p' _ =>
            Finset.sum_congr rfl fun q' _ => by congr 1; ring
    rw [hL, hR, Finset.sum_comm]
  · dsimp only [wH]
    simp_rw [Finset.smul_sum, ← mul_smul]
    have hmul (i p' q' : Fin n) :
        alphaG g i₀ ^ 4 * (((2 * s : ℕ) : RingX n q) * (total q i g * H r p' q')) =
        (((2 * s : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * total q i g) *
          (alphaG g i₀ ^ 2 * H r p' q') := by ring
    simp_rw [hmul, alpha2_mul_H g i₀ r, Finset.mul_sum, Finset.sum_smul]
    let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n × Fin n) → RowT n q (Slot2 n) :=
      fun a b => ((((2 * s : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * total q a.1.1 g) *
        (frameC g i₀ a.2.1 b.1 * frameC g i₀ a.2.2 b.2 * Hf g i₀ r b.1 b.2)) •
        v a.1.1 a.1.2 a.2.1 a.2.2
    have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        ((((2 * s : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * total q i g) *
          (frameC g i₀ p' r' * frameC g i₀ q' s' * Hf g i₀ r r' s')) • v i j p' q') =
        ∑ a : (Fin n × Fin n) × (Fin n × Fin n), ∑ b : Fin n × Fin n, f a b := by
      simp only [Fintype.sum_prod_type, f]
    have hR : (∑ r' : Fin n, ∑ s' : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (Hf g i₀ r r' s' * ((((2 * s : ℕ) : RingX n q) * alphaG g i₀ ^ 2) *
          (total q i g * frameC g i₀ p' r' * frameC g i₀ q' s'))) • v i j p' q') =
        ∑ b : Fin n × Fin n, ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
      simp only [Fintype.sum_prod_type, f]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by congr 1; ring
    rw [hL, hR, Finset.sum_comm]

/-- Exact frame decomposition of `α^4 • termIII g s r`:
- `X4f r k l r' s'` has EXACT coefficient `g^s • E4f k l r' s'`;
- `X3f r l r' s'` has coefficient `2 α • ∑ i j p' q', (C_{j l} C_{p' r'} C_{q' s'}) • nextT q i (g^s • E4 i j p' q')`;
- `Hf` terms! -/
lemma alpha4_termIII (g : RingX n q) (i₀ : Fin n) (s : ℕ) :
    ∃ wH : Fin n → Fin n → RowT n q (Slot2 n), ∀ r : Fin q,
      alphaG g i₀ ^ 4 • termIII g s r =
        (∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          X4f g i₀ r k l r' s' • (g ^ s • E4f g i₀ k l r' s')) +
        (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          X3f g i₀ r l r' s' •
            ((2 : RingX n q) * alphaG g i₀) •
              ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
                (frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s') •
                  nextT q i (g ^ s • E4 n q i j p' q')) +
        (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH r' s') := by
  let wH (r' s' : Fin n) : RowT n q (Slot2 n) :=
    alphaG g i₀ ^ 2 • ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
      (frameC g i₀ p' r' * frameC g i₀ q' s') • nextT q i (nextT q j (g ^ s • E4 n q i j p' q'))
  refine ⟨wH, fun r => ?_⟩
  have hbase : termIII g s r =
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        X4 r i j p' q' • (g ^ s • E4 n q i j p' q')) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (2 : RingX n q) • (X3 r j p' q' • nextT q i (g ^ s • E4 n q i j p' q'))) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        H r p' q' • nextT q i (nextT q j (g ^ s • E4 n q i j p' q'))) := by
    unfold termIII
    have hpt (i j p' q' : Fin n) :
        nextT q i (nextT q j ((g ^ s * H r p' q') • E4 n q i j p' q')) =
          X4 r i j p' q' • (g ^ s • E4 n q i j p' q') +
          X3 r j p' q' • nextT q i (g ^ s • E4 n q i j p' q') +
          X3 r i p' q' • nextT q j (g ^ s • E4 n q i j p' q') +
          H r p' q' • nextT q i (nextT q j (g ^ s • E4 n q i j p' q')) := by
      have hmul : (g ^ s * H r p' q') • E4 n q i j p' q' = H r p' q' • (g ^ s • E4 n q i j p' q') := by
        rw [mul_comm, mul_smul]
      rw [hmul, nextT_product, map_add,
        nextT_product q i (rationalTotal q j (H r p' q')) (g ^ s • E4 n q i j p' q'),
        nextT_product q i (H r p' q') (nextT q j (g ^ s • E4 n q i j p' q'))]
      simp only [rationalTotal, Derivation.restrictScalars_apply, total_H, total_X3]
      abel
    simp_rw [hpt, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          X3 r i p' q' • nextT q j (g ^ s • E4 n q i j p' q')) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          X3 r j p' q' • nextT q i (g ^ s • E4 n q i j p' q')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by rw [E4_swap_01]
    rw [hswap]
    have htwo :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          X3 r j p' q' • nextT q i (g ^ s • E4 n q i j p' q')) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          X3 r j p' q' • nextT q i (g ^ s • E4 n q i j p' q')) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          (2 : RingX n q) • (X3 r j p' q' • nextT q i (g ^ s • E4 n q i j p' q')) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q' _ => by
        rw [show (2 : RingX n q) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [add_assoc (∑ i, ∑ j, ∑ p', ∑ q', X4 r i j p' q' • (g ^ s • E4 n q i j p' q')), htwo]
  rw [hbase, smul_add, smul_add]
  congr 1
  · congr 1
    · -- Order 4 term
      unfold E4f
      simp_rw [Finset.smul_sum, ← mul_smul]
      have hmul (i j p' q' : Fin n) :
          alphaG g i₀ ^ 4 * (X4 r i j p' q' * g ^ s) =
          g ^ s * (alphaG g i₀ ^ 4 * X4 r i j p' q') := by ring
      simp_rw [hmul, alpha4_mul_X4 g i₀ r, Finset.mul_sum, Finset.sum_smul]
      let f : ((Fin n × Fin n) × (Fin n × Fin n)) →
          ((Fin n × Fin n) × (Fin n × Fin n)) → RowT n q (Slot2 n) :=
        fun a b => (g ^ s * (frameC g i₀ a.1.1 b.1.1 * frameC g i₀ a.1.2 b.1.2 *
          frameC g i₀ a.2.1 b.2.1 * frameC g i₀ a.2.2 b.2.2 *
          X4f g i₀ r b.1.1 b.1.2 b.2.1 b.2.2)) • E4 n q a.1.1 a.1.2 a.2.1 a.2.2
      have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          ∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
            (g ^ s * (frameC g i₀ i k * frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s' *
              X4f g i₀ r k l r' s')) • E4 n q i j p' q') =
          ∑ a : (Fin n × Fin n) × (Fin n × Fin n),
            ∑ b : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
        simp only [Fintype.sum_prod_type, f]
      have hR : (∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
            (X4f g i₀ r k l r' s' * (g ^ s *
              (frameC g i₀ i k * frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s'))) •
              E4 n q i j p' q') =
          ∑ b : (Fin n × Fin n) × (Fin n × Fin n),
            ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
        simp only [Fintype.sum_prod_type, f]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by congr 1; ring
      rw [hL, hR, Finset.sum_comm]
    · -- Order 3 term
      simp_rw [Finset.smul_sum, ← mul_smul]
      have hmul (j p' q' : Fin n) :
          alphaG g i₀ ^ 4 * ((2 : RingX n q) * X3 r j p' q') =
          ((2 : RingX n q) * alphaG g i₀) * (alphaG g i₀ ^ 3 * X3 r j p' q') := by ring
      simp_rw [hmul, alpha3_mul_X3 g i₀ r, Finset.mul_sum, Finset.sum_smul]
      let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n × Fin n × Fin n) → RowT n q (Slot2 n) :=
        fun a b => (((2 : RingX n q) * alphaG g i₀) *
          (frameC g i₀ a.1.2 b.1 * frameC g i₀ a.2.1 b.2.1 * frameC g i₀ a.2.2 b.2.2 *
            X3f g i₀ r b.1 b.2.1 b.2.2)) • nextT q a.1.1 (g ^ s • E4 n q a.1.1 a.1.2 a.2.1 a.2.2)
      have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
            (((2 : RingX n q) * alphaG g i₀) *
              (frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s' * X3f g i₀ r l r' s')) •
              nextT q i (g ^ s • E4 n q i j p' q')) =
          ∑ a : (Fin n × Fin n) × (Fin n × Fin n), ∑ b : Fin n × Fin n × Fin n, f a b := by
        simp only [Fintype.sum_prod_type, f]
      have hR : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
            (X3f g i₀ r l r' s' * (((2 : RingX n q) * alphaG g i₀) *
              (frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s'))) •
              nextT q i (g ^ s • E4 n q i j p' q')) =
          ∑ b : Fin n × Fin n × Fin n, ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
        simp only [Fintype.sum_prod_type, f]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r' _ =>
          Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p' _ =>
              Finset.sum_congr rfl fun q' _ => by congr 1; ring
      rw [hL, hR, Finset.sum_comm]
  · -- Order 2 term
    dsimp only [wH]
    simp_rw [Finset.smul_sum, ← mul_smul]
    have hmul (p' q' : Fin n) :
        alphaG g i₀ ^ 4 * H r p' q' = alphaG g i₀ ^ 2 * (alphaG g i₀ ^ 2 * H r p' q') := by ring
    simp_rw [hmul, alpha2_mul_H g i₀ r, Finset.mul_sum, Finset.sum_smul]
    let f : ((Fin n × Fin n) × (Fin n × Fin n)) → (Fin n × Fin n) → RowT n q (Slot2 n) :=
      fun a b => (alphaG g i₀ ^ 2 * (frameC g i₀ a.2.1 b.1 * frameC g i₀ a.2.2 b.2 *
        Hf g i₀ r b.1 b.2)) • nextT q a.1.1 (nextT q a.1.2 (g ^ s • E4 n q a.1.1 a.1.2 a.2.1 a.2.2))
    have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        (alphaG g i₀ ^ 2 * (frameC g i₀ p' r' * frameC g i₀ q' s' * Hf g i₀ r r' s')) •
          nextT q i (nextT q j (g ^ s • E4 n q i j p' q'))) =
        ∑ a : (Fin n × Fin n) × (Fin n × Fin n), ∑ b : Fin n × Fin n, f a b := by
      simp only [Fintype.sum_prod_type, f]
    have hR : (∑ r' : Fin n, ∑ s' : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (Hf g i₀ r r' s' * (alphaG g i₀ ^ 2 * (frameC g i₀ p' r' * frameC g i₀ q' s'))) •
          nextT q i (nextT q j (g ^ s • E4 n q i j p' q'))) =
        ∑ b : Fin n × Fin n, ∑ a : (Fin n × Fin n) × (Fin n × Fin n), f a b := by
      simp only [Fintype.sum_prod_type, f]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by congr 1; ring
    rw [hL, hR, Finset.sum_comm]

/-- Crucial product-rule kill for order-3 terms of `termIII` having at least TWO `i₀` indices:
because differentiating `C_{j l} C_{p' r'} C_{q' s'}` always leaves at least one undifferentiated
`C_{·, i₀} = D g` contracted with `g^s • E4`, every such term lies in `InLoc` whenever
`E4Norm1Clear p g i₀ s` holds! -/
lemma termIII_X3_two_i0_mem {p : Point n q L} {g : RingX n q} {i₀ : Fin n} {s : ℕ}
    (hα : p (alphaG g i₀) ≠ 0) (hN1 : E4Norm1Clear p g i₀ s) {l r' s' : Fin n}
    (htwo : (l = i₀ ∧ r' = i₀) ∨ (l = i₀ ∧ s' = i₀) ∨ (r' = i₀ ∧ s' = i₀)) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
      (frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s') •
        nextT q i (g ^ s • E4 n q i j p' q')) ∈ InLoc p (equationsT (F_Psi2 n q)) := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  have hcase (i : Fin n) (c3 : Fin n → RingX n q) :
      (∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (total q j g * total q p' g * c3 q') • nextT q i (g ^ s • E4 n q i j p' q')) ∈ ℐ := by
    have hsplit (j p' q' : Fin n) :
        (total q j g * total q p' g * c3 q') • nextT q i (g ^ s • E4 n q i j p' q') =
        nextT q i ((total q j g * total q p' g * c3 q') • (g ^ s • E4 n q i j p' q')) -
        (total q i (total q j g) * c3 q') • ((total q p' g * g ^ s) • E4 n q i j p' q') -
        (total q i (total q p' g) * c3 q') • ((total q j g * g ^ s) • E4 n q i j p' q') -
        (total q p' g * total q i (c3 q')) • ((total q j g * g ^ s) • E4 n q i j p' q') := by
      have hnp := nextT_product q i (total q j g * total q p' g * c3 q') (g ^ s • E4 n q i j p' q')
      rw [hnp, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, rationalTotal, Derivation.restrictScalars_apply,
        add_smul]
      have h1 : (c3 q' * (total q j g * total q i (total q p' g))) • (g ^ s • E4 n q i j p' q') =
          (total q i (total q p' g) * c3 q') • ((total q j g * g ^ s) • E4 n q i j p' q') := by
        rw [← mul_smul, ← mul_smul]; congr 1; ring
      have h2 : (c3 q' * (total q p' g * total q i (total q j g))) • (g ^ s • E4 n q i j p' q') =
          (total q i (total q j g) * c3 q') • ((total q p' g * g ^ s) • E4 n q i j p' q') := by
        rw [← mul_smul, ← mul_smul]; congr 1; ring
      have h3 : ((total q j g * total q p' g) * total q i (c3 q')) • (g ^ s • E4 n q i j p' q') =
          (total q p' g * total q i (c3 q')) • ((total q j g * g ^ s) • E4 n q i j p' q') := by
        rw [← mul_smul, ← mul_smul]; congr 1; ring
      rw [mul_add, add_smul, h1, h2, h3]
      abel
    simp_rw [hsplit, Finset.sum_sub_distrib]
    refine ℐ.sub_mem (ℐ.sub_mem (ℐ.sub_mem ?_ ?_) ?_) ?_
    · refine ℐ.sum_mem fun j _ => ?_
      rw [Finset.sum_comm]
      refine ℐ.sum_mem fun q' _ => ?_
      have hpull_next :
          (∑ p' : Fin n, nextT q i ((total q j g * total q p' g * c3 q') • (g ^ s • E4 n q i j p' q'))) =
          nextT q i (∑ p' : Fin n, (total q j g * total q p' g * c3 q') • (g ^ s • E4 n q i j p' q')) :=
        (map_sum (nextT q i) _ _).symm
      rw [hpull_next]
      refine inLoc_nextT_closed p i ?_
      have hpull : (∑ p' : Fin n, (total q j g * total q p' g * c3 q') • (g ^ s • E4 n q i j p' q')) =
          (total q j g * c3 q') • ∑ p' : Fin n, (total q p' g * g ^ s) • E4 n q p' i j q' := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        have hperm : E4 n q p' i j q' = E4 n q i j p' q' := by
          let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
          have h := E4_perm (q := q) ![i, j, p', q'] σ
          have h0 : σ 0 = 2 := by decide
          have h1 : σ 1 = 0 := by decide
          have h2 : σ 2 = 1 := by decide
          have h3 : σ 3 = 3 := by decide
          simpa [h0, h1, h2, h3] using h
        rw [hperm, ← mul_smul, ← mul_smul]; congr 1; ring
      rw [hpull]
      exact ℐ.smul_mem _ (E4Norm1Clear_contract1 hα hN1 i j q')
    · refine ℐ.sum_mem fun j _ => ?_
      rw [Finset.sum_comm]
      refine ℐ.sum_mem fun q' _ => ?_
      rw [← Finset.smul_sum]
      refine ℐ.smul_mem _ ?_
      have hperm : (∑ p' : Fin n, (total q p' g * g ^ s) • E4 n q i j p' q') =
          ∑ p' : Fin n, (total q p' g * g ^ s) • E4 n q p' i j q' := by
        refine Finset.sum_congr rfl fun p' _ => ?_
        congr 1
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
        have h := E4_perm (q := q) ![i, j, p', q'] σ
        have h0 : σ 0 = 2 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 1 := by decide
        have h3 : σ 3 = 3 := by decide
        simpa [h0, h1, h2, h3] using h.symm
      rw [hperm]
      exact E4Norm1Clear_contract1 hα hN1 i j q'
    · rw [Finset.sum_comm]
      refine ℐ.sum_mem fun p' _ => ?_
      rw [Finset.sum_comm]
      refine ℐ.sum_mem fun q' _ => ?_
      rw [← Finset.smul_sum]
      refine ℐ.smul_mem _ ?_
      have hperm : (∑ j : Fin n, (total q j g * g ^ s) • E4 n q i j p' q') =
          ∑ j : Fin n, (total q j g * g ^ s) • E4 n q j i p' q' :=
        Finset.sum_congr rfl fun j _ => by rw [E4_swap_01]
      rw [hperm]
      exact E4Norm1Clear_contract1 hα hN1 i p' q'
    · rw [Finset.sum_comm]
      refine ℐ.sum_mem fun p' _ => ?_
      rw [Finset.sum_comm]
      refine ℐ.sum_mem fun q' _ => ?_
      rw [← Finset.smul_sum]
      refine ℐ.smul_mem _ ?_
      have hperm : (∑ j : Fin n, (total q j g * g ^ s) • E4 n q i j p' q') =
          ∑ j : Fin n, (total q j g * g ^ s) • E4 n q j i p' q' :=
        Finset.sum_congr rfl fun j _ => by rw [E4_swap_01]
      rw [hperm]
      exact E4Norm1Clear_contract1 hα hN1 i p' q'
  refine ℐ.sum_mem fun i _ => ?_
  rcases htwo with ⟨hl, hr'⟩ | ⟨hl, hs'⟩ | ⟨hr', hs'⟩
  · rw [hl, hr']
    simpa [frameC] using hcase i (fun q' => frameC g i₀ q' s')
  · rw [hl, hs']
    have heq : (∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (frameC g i₀ j i₀ * frameC g i₀ p' r' * frameC g i₀ q' i₀) • nextT q i (g ^ s • E4 n q i j p' q')) =
        ∑ j : Fin n, ∑ q' : Fin n, ∑ p' : Fin n,
          (total q j g * total q q' g * frameC g i₀ p' r') • nextT q i (g ^ s • E4 n q i j q' p') := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun p' _ => ?_
      have hperm : E4 n q i j p' q' = E4 n q i j q' p' := by
        have h := E4_perm (q := q) ![i, j, p', q'] (Equiv.swap (2 : Fin 4) 3)
        have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
        have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
        have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
        have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
        simpa [h0, h1, h2, h3] using h.symm
      rw [hperm]; simp only [frameC, ↓reduceIte]; congr 1; ring
    rw [heq]
    exact hcase i (fun p' => frameC g i₀ p' r')
  · rw [hr', hs']
    have heq : (∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (frameC g i₀ j l * frameC g i₀ p' i₀ * frameC g i₀ q' i₀) • nextT q i (g ^ s • E4 n q i j p' q')) =
        ∑ p' : Fin n, ∑ q' : Fin n, ∑ j : Fin n,
          (total q p' g * total q q' g * frameC g i₀ j l) • nextT q i (g ^ s • E4 n q i p' q' j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun j _ => ?_
      have hperm : E4 n q i j p' q' = E4 n q i p' q' j := by
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
        have h := E4_perm (q := q) ![i, j, p', q'] σ
        have h0 : σ 0 = 0 := by decide
        have h1 : σ 1 = 2 := by decide
        have h2 : σ 2 = 3 := by decide
        have h3 : σ 3 = 1 := by decide
        simpa [h0, h1, h2, h3] using h.symm
      rw [hperm]; simp only [frameC, ↓reduceIte]; congr 1; ring
    rw [heq]
    exact hcase i (fun j => frameC g i₀ j l)

/-- Helper: splitting a triple sum `∑ l r' s', X3f r l r' s' • w l r' s'` modulo triples with
at least two `i₀`'s into `X3f_tang` + `X3f_N1T2` (collecting the 3 placements of one `i₀`). -/
lemma split_X3f_sum {p : Point n q L} {g : RingX n q} {i₀ : Fin n}
    (w : Fin n → Fin n → Fin n → RowT n q (Slot2 n))
    (htwo : ∀ l r' s' : Fin n,
      ((l = i₀ ∧ r' = i₀) ∨ (l = i₀ ∧ s' = i₀) ∨ (r' = i₀ ∧ s' = i₀)) →
        w l r' s' ∈ InLoc p (equationsT (F_Psi2 n q)))
    (r : Fin q) :
    (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • w l r' s') -
      ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • w a b c else 0) +
       (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then
          X3f g i₀ r i₀ a b • (w i₀ a b + w a i₀ b + w a b i₀) else 0))
      ∈ InLoc p (equationsT (F_Psi2 n q)) := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  have h1 : (∑ a : Fin n, ∑ b : Fin n,
      if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (w i₀ a b + w a i₀ b + w a b i₀) else 0) =
      (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if l = i₀ ∧ r' ≠ i₀ ∧ s' ≠ i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) +
      (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if l ≠ i₀ ∧ r' = i₀ ∧ s' ≠ i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) +
      (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if l ≠ i₀ ∧ r' ≠ i₀ ∧ s' = i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) := by
    have hA : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if l = i₀ ∧ r' ≠ i₀ ∧ s' ≠ i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • w i₀ a b else 0 := by
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
      · intro l _ hl; refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun s' _ => by simp [hl]
    have hB : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if l ≠ i₀ ∧ r' = i₀ ∧ s' ≠ i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • w a i₀ b else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun b _ => by
          by_cases h : a ≠ i₀ ∧ b ≠ i₀
          · simp [h, X3f_symm_12]
          · simp [h]
      · intro r' _ hr'; refine Finset.sum_eq_zero fun s' _ => by simp [hr']
    have hC : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if l ≠ i₀ ∧ r' ≠ i₀ ∧ s' = i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • w a b i₀ else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · by_cases h : a ≠ i₀ ∧ b ≠ i₀
        · simp [h, X3f_symm_23 g i₀ r a b i₀, X3f_symm_12 g i₀ r a i₀ b]
        · simp [h]
      · intro s' _ hs'; simp [hs']
    rw [hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a ≠ i₀ ∧ b ≠ i₀
    · simp [h, smul_add]
    · simp [h]
  rw [h1]
  have hdiff :
      (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • w l r' s') -
      ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • w a b c else 0) +
       ((∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          if l = i₀ ∧ r' ≠ i₀ ∧ s' ≠ i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) +
        (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          if l ≠ i₀ ∧ r' = i₀ ∧ s' ≠ i₀ then X3f g i₀ r l r' s' • w l r' s' else 0) +
        (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          if l ≠ i₀ ∧ r' ≠ i₀ ∧ s' = i₀ then X3f g i₀ r l r' s' • w l r' s' else 0))) =
      ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        if (l = i₀ ∧ r' = i₀) ∨ (l = i₀ ∧ s' = i₀) ∨ (r' = i₀ ∧ s' = i₀)
        then X3f g i₀ r l r' s' • w l r' s' else 0 := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r' _ =>
      Finset.sum_congr rfl fun s' _ => ?_
    by_cases hl : l = i₀ <;> by_cases hr' : r' = i₀ <;> by_cases hs' : s' = i₀ <;>
      simp [hl, hr', hs']
  rw [hdiff]
  refine ℐ.sum_mem fun l _ => ℐ.sum_mem fun r' _ => ℐ.sum_mem fun s' _ => ?_
  split_ifs with h
  · exact ℐ.smul_mem _ (htwo l r' s' h)
  · exact ℐ.zero_mem

/-! #### The Four Decoupled Extraction Lemmas -/

/-- **Lemma 1 (`kill_C4`)**: if `E4Norm1Clear p g i₀ s` and (when `s ≥ 1`) `E4Norm3Clear p g i₀ (s - 1)`,
then `E4Clear p g s` holds. -/
lemma kill_C4 (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (s : ℕ)
    (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g))
    (hN1 : E4Norm1Clear p g i₀ s)
    (hN3 : 1 ≤ s → E4Norm3Clear p g i₀ (s - 1)) :
    E4Clear p g s := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  obtain ⟨wU_I, hwI⟩ := alpha4_termI g i₀ s
  obtain ⟨wH_III, hwIII⟩ := alpha4_termIII g i₀ s
  obtain ⟨wH_IV, hwIV⟩ := alpha4_termIV g i₀ s
  obtain ⟨wH_VI, hwVI, _⟩ := alpha4_termVI g i₀ s
  let wU (k : Fin n) : RowT n q (Slot2 n) :=
    wU_I k - (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ k)
  let wH (k l : Fin n) : RowT n q (Slot2 n) :=
    (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l)) - wH_III k l + wH_IV k l -
      ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ k l) +
      wH_VI k l
  let wX3_III (l r' s' : Fin n) : RowT n q (Slot2 n) :=
    ((2 : RingX n q) * alphaG g i₀) •
      ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s') •
          nextT q i (g ^ s • E4 n q i j p' q')
  let wX3_IV (l r' s' : Fin n) : RowT n q (Slot2 n) :=
    (((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1)) • E4f g i₀ i₀ l r' s'
  let wX3 (l r' s' : Fin n) : RowT n q (Slot2 n) := wX3_IV l r' s' - wX3_III l r' s'
  let wT4 (a b c d : Fin n) : RowT n q (Slot2 n) := -(g ^ s • E4f g i₀ a b c d)
  have hX3_two (l r' s' : Fin n)
      (htwo : (l = i₀ ∧ r' = i₀) ∨ (l = i₀ ∧ s' = i₀) ∨ (r' = i₀ ∧ s' = i₀)) :
      wX3 l r' s' ∈ ℐ := by
    refine ℐ.sub_mem ?_ ?_
    · dsimp only [wX3_IV]
      cases s with
      | zero => simp [ℐ.zero_mem]
      | succ m =>
        rw [mul_smul]
        exact ℐ.smul_mem _ (E4Norm3Clear_any_two_i0 (hN3 (Nat.succ_pos m)) htwo)
    · dsimp only [wX3_III]
      exact ℐ.smul_mem _ (termIII_X3_two_i0_mem hα hN1 htwo)
  have hcomb (r : Fin q) :
      (∑ k : Fin n, Uf g i₀ r k • wU k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wX3 a b c else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • wT4 a b c d else 0) ∈ ℐ := by
    have hF : alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) ∈ ℐ :=
      ℐ.smul_mem _ (ℐ.smul_mem _ (subset_inLoc (wordT_mem (F_Psi2 n q) r [])))
    rw [pow_smul_F_Psi2, smul_add, smul_sub, smul_add, smul_sub, smul_sub,
      hwI r, alpha4_termII, hwIII r, hwIV r, alpha4_termV, hwVI r] at hF
    have hX4_drop :
        (∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          X4f g i₀ r k l r' s' • (g ^ s • E4f g i₀ k l r' s')) -
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then
            X4f g i₀ r a b c d • (g ^ s • E4f g i₀ a b c d) else 0) ∈ ℐ := by
      simp only [← Finset.sum_sub_distrib]
      refine ℐ.sum_mem fun a _ => ℐ.sum_mem fun b _ => ℐ.sum_mem fun c _ => ℐ.sum_mem fun d _ => ?_
      by_cases h : a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀
      · simp [h, ℐ.zero_mem]
      · simp only [h, ↓reduceIte, sub_zero]
        have hor : a = i₀ ∨ b = i₀ ∨ c = i₀ ∨ d = i₀ := by tauto
        exact ℐ.smul_mem _ (E4Norm1Clear_any_i0 hN1 hor)
    have hX3_drop := split_X3f_sum (g := g) wX3 hX3_two r
    have hdiff := ℐ.sub_mem (ℐ.add_mem hF hX4_drop) hX3_drop
    have hident :
        ((∑ k : Fin n, Uf g i₀ r k • wU_I k) +
          (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) -
          (∑ l : Fin n, Uf g i₀ r l •
            (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) -
          ((∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
              X4f g i₀ r k l r' s' • (g ^ s • E4f g i₀ k l r' s')) +
            (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3_III l r' s') +
            (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_III r' s')) +
          ((∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3_IV l r' s') +
            (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_IV r' s')) -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
            ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
              E4f g i₀ i₀ i₀ r' s')) +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s')) +
        ((∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
            X4f g i₀ r k l r' s' • (g ^ s • E4f g i₀ k l r' s')) -
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then
              X4f g i₀ r a b c d • (g ^ s • E4f g i₀ a b c d) else 0)) -
        ((∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3 l r' s') -
          ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wX3 a b c else 0) +
           (∑ a : Fin n, ∑ b : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ then
              X3f g i₀ r i₀ a b • (wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) else 0))) =
        (∑ k : Fin n, Uf g i₀ r k • wU k) +
        (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wX3 a b c else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ then
            X3f g i₀ r i₀ a b • (wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) else 0) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • wT4 a b c d else 0) := by
      have hU_eq : (∑ k : Fin n, Uf g i₀ r k • wU k) =
          (∑ k : Fin n, Uf g i₀ r k • wU_I k) -
          (∑ l : Fin n, Uf g i₀ r l •
            (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) := by
        simp only [wU, smul_sub, Finset.sum_sub_distrib]
      have hH_eq : (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) =
          (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_III r' s') +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_IV r' s') -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
            ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
              E4f g i₀ i₀ i₀ r' s')) +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') := by
        simp only [wH, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hX3_eq : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3 l r' s') =
          (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3_IV l r' s') -
          (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3_III l r' s') := by
        simp only [wX3, smul_sub, Finset.sum_sub_distrib]
      have hX4_eq :
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • wT4 a b c d else 0) =
          -(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then
              X4f g i₀ r a b c d • (g ^ s • E4f g i₀ a b c d) else 0) := by
        simp only [wT4, smul_neg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
            split_ifs <;> simp
      rw [hU_eq, hH_eq, hX3_eq, hX4_eq]
      abel
    rwa [← hident]
  have hT4 := (inLoc_extract_frame p g i₀ hα hfull wU wH wX3
    (fun a b => wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) wT4 hcomb).2.2.2.2
  refine E4Clear_of_frame hα fun a b c d => ?_
  by_cases h : a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀
  · rcases h with ⟨ha, hb, hc, hd⟩
    let I0 : Fin 4 → Tang n i₀ := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
    let t : Sym (Tang n i₀) 4 := symOfTang I0
    have hmem := hT4 t
    let fib := Finset.univ.filter (fun J : Fin 4 → Tang n i₀ => symOfTang J = t)
    have hconst : (∑ J ∈ fib, wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1) =
        (fib.card : RingX n q) • wT4 a b c d := by
      have hcongr : (∑ J ∈ fib, wT4 (J 0).1 (J 1).1 (J 2).1 (J 3).1) =
          ∑ _J ∈ fib, wT4 a b c d := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTang_eq (Finset.mem_filter.mp hJ).2.symm
        have h0 : J 0 = I0 (σ 0) := (congrFun hσ 0).symm
        have h1 : J 1 = I0 (σ 1) := (congrFun hσ 1).symm
        have h2 : J 2 = I0 (σ 2) := (congrFun hσ 2).symm
        have h3 : J 3 = I0 (σ 3) := (congrFun hσ 3).symm
        simp only [wT4, h0, h1, h2, h3]
        congr 2
        exact E4f_perm g i₀ (fun k => (I0 k).1) σ
      rw [hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hconst] at hmem
    have hpos : 0 < fib.card := Finset.card_pos.mpr ⟨I0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hneg : wT4 a b c d ∈ ℐ := inLoc_cancel_nat hpos.ne' hmem
    simpa [wT4] using ℐ.neg_mem hneg
  · have hor : a = i₀ ∨ b = i₀ ∨ c = i₀ ∨ d = i₀ := by tauto
    exact E4Norm1Clear_any_i0 hN1 hor

/-- **Lemma 2 (`kill_B4_and_A4ab`)**: if `1 ≤ s`, `E4Clear p g s`, and `E4Norm3Clear p g i₀ (s - 1)`,
then `E4Norm1Clear p g i₀ (s - 1)` AND `E4Norm2Clear p g i₀ (s - 1)` hold! -/
lemma kill_B4_and_A4ab (p : Point n q L) (g : RingX n q) (i₀ : Fin n) {s : ℕ}
    (hs : 1 ≤ s) (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g))
    (hE4 : E4Clear p g s) (hN3 : E4Norm3Clear p g i₀ (s - 1)) :
    E4Norm1Clear p g i₀ (s - 1) ∧ E4Norm2Clear p g i₀ (s - 1) := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  obtain ⟨wU_I, hwI⟩ := alpha4_termI g i₀ s
  obtain ⟨wH_IV, hwIV⟩ := alpha4_termIV g i₀ s
  obtain ⟨wH_VI, hwVI, _⟩ := alpha4_termVI g i₀ s
  let wU (k : Fin n) : RowT n q (Slot2 n) :=
    wU_I k - (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ k)
  let wH (k l : Fin n) : RowT n q (Slot2 n) :=
    (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l)) + wH_IV k l -
      ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ k l) +
      wH_VI k l
  let wX3 (l r' s' : Fin n) : RowT n q (Slot2 n) :=
    (((2 * s : ℕ) : RingX n q) * alphaG g i₀ * g ^ (s - 1)) • E4f g i₀ i₀ l r' s'
  have hX3_two (l r' s' : Fin n)
      (htwo : (l = i₀ ∧ r' = i₀) ∨ (l = i₀ ∧ s' = i₀) ∨ (r' = i₀ ∧ s' = i₀)) :
      wX3 l r' s' ∈ ℐ := by
    dsimp only [wX3]
    rw [mul_smul]
    exact ℐ.smul_mem _ (E4Norm3Clear_any_two_i0 hN3 htwo)
  have hIII_mem (r : Fin q) : alphaG g i₀ ^ 4 • termIII g s r ∈ ℐ := by
    refine ℐ.smul_mem _ (ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ =>
      ℐ.sum_mem fun k _ => ℐ.sum_mem fun l _ => ?_)
    have hmul : (g ^ s * H r k l) • E4 n q i j k l = H r k l • (g ^ s • E4 n q i j k l) := by
      rw [mul_comm, mul_smul]
    rw [hmul]
    exact inLoc_nextT_closed p i (inLoc_nextT_closed p j (ℐ.smul_mem _ (hE4 i j k l)))
  have hcomb (r : Fin q) :
      (∑ k : Fin n, Uf g i₀ r k • wU k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wX3 a b c else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) ∈ ℐ := by
    have hF : alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) ∈ ℐ :=
      ℐ.smul_mem _ (ℐ.smul_mem _ (subset_inLoc (wordT_mem (F_Psi2 n q) r [])))
    rw [pow_smul_F_Psi2, smul_add, smul_sub, smul_add, smul_sub, smul_sub,
      hwI r, alpha4_termII, hwIV r, alpha4_termV, hwVI r] at hF
    have hF' := ℐ.add_mem hF (hIII_mem r)
    have hX3_drop := split_X3f_sum (g := g) wX3 hX3_two r
    have hdiff := ℐ.sub_mem hF' hX3_drop
    have hident :
        ((∑ k : Fin n, Uf g i₀ r k • wU_I k) +
          (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) -
          (∑ l : Fin n, Uf g i₀ r l •
            (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) -
          alphaG g i₀ ^ 4 • termIII g s r +
          ((∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3 l r' s') +
            (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_IV r' s')) -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
            ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
              E4f g i₀ i₀ i₀ r' s')) +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') +
          alphaG g i₀ ^ 4 • termIII g s r) -
        ((∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n, X3f g i₀ r l r' s' • wX3 l r' s') -
          ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wX3 a b c else 0) +
           (∑ a : Fin n, ∑ b : Fin n,
            if a ≠ i₀ ∧ b ≠ i₀ then
              X3f g i₀ r i₀ a b • (wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) else 0))) =
        (∑ k : Fin n, Uf g i₀ r k • wU k) +
        (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • wX3 a b c else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ then
            X3f g i₀ r i₀ a b • (wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) else 0) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) := by
      have hU_eq : (∑ k : Fin n, Uf g i₀ r k • wU k) =
          (∑ k : Fin n, Uf g i₀ r k • wU_I k) -
          (∑ l : Fin n, Uf g i₀ r l •
            (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) := by
        simp only [wU, smul_sub, Finset.sum_sub_distrib]
      have hH_eq : (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) =
          (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_IV r' s') -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
            ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
              E4f g i₀ i₀ i₀ r' s')) +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') := by
        simp only [wH, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h0 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then
            X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) = 0 := by simp
      rw [hU_eq, hH_eq, h0, add_zero]
      abel
    rwa [← hident]
  have hext := inLoc_extract_frame p g i₀ hα hfull wU wH wX3
    (fun a b => wX3 i₀ a b + wX3 a i₀ b + wX3 a b i₀) (fun _ _ _ _ => 0) hcomb
  have hT3 := hext.2.2.1
  have hN1T2 := hext.2.2.2.1
  have hA4_tang (a b : Fin n) (ha : a ≠ i₀) (hb : b ≠ i₀) :
      g ^ (s - 1) • E4f g i₀ i₀ i₀ a b ∈ ℐ := by
    let I0 : Fin 2 → Tang n i₀ := ![⟨a, ha⟩, ⟨b, hb⟩]
    let t : Sym (Tang n i₀) 2 := symOfTang I0
    have hmem := hN1T2 t
    let fib := Finset.univ.filter (fun J : Fin 2 → Tang n i₀ => symOfTang J = t)
    have h3eq (u v : Fin n) : wX3 i₀ u v + wX3 u i₀ v + wX3 u v i₀ =
        (((6 * s : ℕ) : RingX n q) * alphaG g i₀) • (g ^ (s - 1) • E4f g i₀ i₀ i₀ u v) := by
      have he1 : E4f g i₀ i₀ u i₀ v = E4f g i₀ i₀ i₀ u v := by
        have h := E4f_perm g i₀ ![i₀, i₀, u, v] (Equiv.swap (1 : Fin 4) 2)
        have h0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
        have h1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
        have h2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
        have h3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
        simpa [h0, h1, h2, h3] using h
      have he2 : E4f g i₀ i₀ u v i₀ = E4f g i₀ i₀ i₀ u v := by
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2
        have h := E4f_perm g i₀ ![i₀, i₀, u, v] σ
        have h0 : σ 0 = 0 := by decide
        have h1 : σ 1 = 2 := by decide
        have h2 : σ 2 = 3 := by decide
        have h3 : σ 3 = 1 := by decide
        simpa [h0, h1, h2, h3] using h
      dsimp only [wX3]
      rw [he1, he2, ← add_smul, ← add_smul, ← mul_smul]
      congr 1
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hconst : (∑ J ∈ fib, (wX3 i₀ (J 0).1 (J 1).1 + wX3 (J 0).1 i₀ (J 1).1 +
        wX3 (J 0).1 (J 1).1 i₀)) =
        (fib.card : RingX n q) • ((((6 * s : ℕ) : RingX n q) * alphaG g i₀) •
          (g ^ (s - 1) • E4f g i₀ i₀ i₀ a b)) := by
      have hcongr : (∑ J ∈ fib, (wX3 i₀ (J 0).1 (J 1).1 + wX3 (J 0).1 i₀ (J 1).1 +
          wX3 (J 0).1 (J 1).1 i₀)) =
          ∑ _J ∈ fib, (((6 * s : ℕ) : RingX n q) * alphaG g i₀) •
            (g ^ (s - 1) • E4f g i₀ i₀ i₀ a b) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [h3eq]
        obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTang_eq (Finset.mem_filter.mp hJ).2.symm
        have h0 : J 0 = I0 (σ 0) := (congrFun hσ 0).symm
        have h1 : J 1 = I0 (σ 1) := (congrFun hσ 1).symm
        rw [h0, h1]
        have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
        rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h00 | h01 <;>
        rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
        · exact absurd (h00.trans h10.symm) hne
        · simp [I0, h00, h11]
        · simp only [I0, h01, h10, Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 2
          have h := E4f_perm g i₀ ![i₀, i₀, a, b] (Equiv.swap (2 : Fin 4) 3)
          have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
          have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
          have e2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
          have e3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
          simpa [e0, e1, e2, e3] using h
        · exact absurd (h01.trans h11.symm) hne
      rw [hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hconst] at hmem
    have hpos : 0 < fib.card := Finset.card_pos.mpr ⟨I0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h1 := inLoc_cancel_nat hpos.ne' hmem
    rw [mul_smul] at h1
    exact inLoc_cancel hα (inLoc_cancel_nat (by omega : 6 * s ≠ 0) h1)
  have hN2 : E4Norm2Clear p g i₀ (s - 1) := by
    intro a b
    by_cases ha : a = i₀
    · rw [ha]; exact hN3 b
    · by_cases hb : b = i₀
      · rw [hb]
        have h := E4f_perm g i₀ ![i₀, i₀, i₀, a] (Equiv.swap (2 : Fin 4) 3)
        have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
        have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
        have e2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
        have e3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
        simp only [e0, e1, e2, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        rw [h]; exact hN3 a
      · exact hA4_tang a b ha hb
  refine ⟨?_, hN2⟩
  intro a b c
  by_cases h : a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀
  · rcases h with ⟨ha, hb, hc⟩
    let I0 : Fin 3 → Tang n i₀ := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
    let t : Sym (Tang n i₀) 3 := symOfTang I0
    have hmem := hT3 t
    let fib := Finset.univ.filter (fun J : Fin 3 → Tang n i₀ => symOfTang J = t)
    have hconst : (∑ J ∈ fib, wX3 (J 0).1 (J 1).1 (J 2).1) =
        (fib.card : RingX n q) • ((((2 * s : ℕ) : RingX n q) * alphaG g i₀) •
          (g ^ (s - 1) • E4f g i₀ i₀ a b c)) := by
      have hcongr : (∑ J ∈ fib, wX3 (J 0).1 (J 1).1 (J 2).1) =
          ∑ _J ∈ fib, (((2 * s : ℕ) : RingX n q) * alphaG g i₀) •
            (g ^ (s - 1) • E4f g i₀ i₀ a b c) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        dsimp only [wX3]
        rw [mul_smul]
        congr 2
        obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTang_eq (Finset.mem_filter.mp hJ).2.symm
        have h0 : J 0 = I0 (σ 0) := (congrFun hσ 0).symm
        have h1 : J 1 = I0 (σ 1) := (congrFun hσ 1).symm
        have h2 : J 2 = I0 (σ 2) := (congrFun hσ 2).symm
        rw [h0, h1, h2]
        let τ : Equiv.Perm (Fin 4) :=
          { toFun := fun k => Fin.cases 0 (fun j => (σ j).succ) k
            invFun := fun k => Fin.cases 0 (fun j => (σ.symm j).succ) k
            left_inv := fun k => by refine Fin.cases (by simp) (fun j => by simp) k
            right_inv := fun k => by refine Fin.cases (by simp) (fun j => by simp) k }
        have hτ0 : (![i₀, a, b, c] : Fin 4 → Fin n) (τ 0) = i₀ := rfl
        have hτk (j : Fin 3) : (![i₀, a, b, c] : Fin 4 → Fin n) (τ j.succ) = (I0 (σ j)).1 := by
          have hs : τ j.succ = (σ j).succ := by simp [τ]
          rw [hs]
          match hσj : σ j with
          | 0 => simp [I0]
          | 1 => simp [I0]
          | 2 => simp [I0]
        have hpe := E4f_perm g i₀ ![i₀, a, b, c] τ
        have hτ1 : (![i₀, a, b, c] : Fin 4 → Fin n) (τ 1) = (I0 (σ 0)).1 := hτk 0
        have hτ2 : (![i₀, a, b, c] : Fin 4 → Fin n) (τ 2) = (I0 (σ 1)).1 := hτk 1
        have hτ3 : (![i₀, a, b, c] : Fin 4 → Fin n) (τ 3) = (I0 (σ 2)).1 := hτk 2
        rw [hτ0, hτ1, hτ2, hτ3] at hpe
        exact hpe
      rw [hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hconst] at hmem
    have hpos : 0 < fib.card := Finset.card_pos.mpr ⟨I0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h1 := inLoc_cancel_nat hpos.ne' hmem
    rw [mul_smul] at h1
    exact inLoc_cancel hα (inLoc_cancel_nat (by omega : 2 * s ≠ 0) h1)
  · have hor : a = i₀ ∨ b = i₀ ∨ c = i₀ := by tauto
    rcases hor with ha | hb | hc
    · rw [ha]; exact hN2 b c
    · rw [hb]
      have h := E4f_perm g i₀ ![i₀, i₀, a, c] (Equiv.swap (1 : Fin 4) 2)
      have e0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
      have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
      have e3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
      simp only [e0, e1, e2, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      rw [h]; exact hN2 a c
    · rw [hc]
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2
      have h := E4f_perm g i₀ ![i₀, i₀, a, b] σ
      have e0 : σ 0 = 0 := by decide
      have e1 : σ 1 = 2 := by decide
      have e2 : σ 2 = 3 := by decide
      have e3 : σ 3 = 1 := by decide
      simp only [e0, e1, e2, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      rw [h]; exact hN2 a b

/-- **Lemma 3 (`kill_A4_norm`)**: if `2 ≤ s`, `E4Clear p g s`, `E4Norm1Clear p g i₀ (s - 1)`,
and `E2NormClear p g i₀ s`, then `E4Norm3Clear p g i₀ (s - 2)` holds! -/
lemma kill_A4_norm (p : Point n q L) (g : RingX n q) (i₀ : Fin n) {s : ℕ}
    (hs : 2 ≤ s) (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g))
    (hE4 : E4Clear p g s) (hN1 : E4Norm1Clear p g i₀ (s - 1))
    (hE2N : E2NormClear p g i₀ s) :
    E4Norm3Clear p g i₀ (s - 2) := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  obtain ⟨wU_I, hwI⟩ := alpha4_termI g i₀ s
  obtain ⟨wH_VI, hwVI, hwVI_eq⟩ := alpha4_termVI g i₀ s
  -- Rewrite `termIV` by moving `total q i g` inside `nextT q j` so the derivative part vanishes mod `ℐ`!
  have hIV_mod (r : Fin q) :
      alphaG g i₀ ^ 4 • termIV g s r +
        (2 : RingX n q) • (alphaG g i₀ ^ 4 • termVI g s r) ∈ ℐ := by
    have heq : termIV g s r + (2 : RingX n q) • termVI g s r =
        ((2 * s : ℕ) : RingX n q) • ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          nextT q j (H r p' q' • (∑ i : Fin n, (total q i g * g ^ (s - 1)) • E4 n q i j p' q')) := by
      unfold termIV termVI
      simp only [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
      conv_rhs =>
        arg 2; ext j; arg 2; ext p'; rw [Finset.sum_comm]
      conv_rhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      conv_rhs =>
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
      have hprod : nextT q j (H r p' q' • ((total q i g * g ^ (s - 1)) • E4 n q i j p' q')) =
          total q i g • nextT q j ((g ^ (s - 1) * H r p' q') • E4 n q i j p' q') +
          (total q j (total q i g) * g ^ (s - 1) * H r p' q') • E4 n q i j p' q' := by
        have hm : H r p' q' • ((total q i g * g ^ (s - 1)) • E4 n q i j p' q') =
            total q i g • ((g ^ (s - 1) * H r p' q') • E4 n q i j p' q') := by
          rw [← mul_smul, ← mul_smul]; congr 1; ring
        rw [hm, nextT_product]
        simp only [rationalTotal, Derivation.restrictScalars_apply, ← mul_smul]
        have hcomm : total q j (total q i g) * (g ^ (s - 1) * H r p' q') =
            total q j (total q i g) * g ^ (s - 1) * H r p' q' := by ring
        rw [hcomm, add_comm]
      rw [hprod, smul_add, total_comm_ringX j i g]
      congr 1
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [smul_comm (2 : RingX n q), ← smul_add, heq]
    refine ℐ.smul_mem _ (ℐ.smul_mem _ (ℐ.sum_mem fun j _ => ℐ.sum_mem fun p' _ =>
      ℐ.sum_mem fun q' _ => ?_))
    exact inLoc_nextT_closed p j (ℐ.smul_mem _ (E4Norm1Clear_contract1 hα hN1 j p' q'))
  have hIII_mem (r : Fin q) : alphaG g i₀ ^ 4 • termIII g s r ∈ ℐ := by
    refine ℐ.smul_mem _ (ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ =>
      ℐ.sum_mem fun k _ => ℐ.sum_mem fun l _ => ?_)
    have hmul : (g ^ s * H r k l) • E4 n q i j k l = H r k l • (g ^ s • E4 n q i j k l) := by
      rw [mul_comm, mul_smul]
    rw [hmul]
    exact inLoc_nextT_closed p i (inLoc_nextT_closed p j (ℐ.smul_mem _ (hE4 i j k l)))
  let wU (k : Fin n) : RowT n q (Slot2 n) :=
    wU_I k - (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ k)
  let wH (k l : Fin n) : RowT n q (Slot2 n) :=
    (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l)) -
      ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ k l) -
      wH_VI k l
  have hcomb (r : Fin q) :
      (∑ k : Fin n, Uf g i₀ r k • wU k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • (0 : RowT n q (Slot2 n)) else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (0 : RowT n q (Slot2 n)) else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) ∈ ℐ := by
    have hF : alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) ∈ ℐ :=
      ℐ.smul_mem _ (ℐ.smul_mem _ (subset_inLoc (wordT_mem (F_Psi2 n q) r [])))
    rw [pow_smul_F_Psi2, smul_add, smul_sub, smul_add, smul_sub, smul_sub] at hF
    have hstep := ℐ.sub_mem (ℐ.add_mem hF (hIII_mem r)) (hIV_mod r)
    rw [hwI r, alpha4_termII, alpha4_termV, hwVI r] at hstep
    have hident :
        ((∑ k : Fin n, Uf g i₀ r k • wU_I k) +
          (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) -
          (∑ l : Fin n, Uf g i₀ r l •
            (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) -
          alphaG g i₀ ^ 4 • termIII g s r + alphaG g i₀ ^ 4 • termIV g s r -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
            ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
              E4f g i₀ i₀ i₀ r' s')) +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') +
          alphaG g i₀ ^ 4 • termIII g s r) -
        (alphaG g i₀ ^ 4 • termIV g s r +
          (2 : RingX n q) • (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s')) =
        (∑ k : Fin n, Uf g i₀ r k • wU k) +
        (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • (0 : RowT n q (Slot2 n)) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (0 : RowT n q (Slot2 n)) else 0) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) := by
      have hU_eq : (∑ k : Fin n, Uf g i₀ r k • wU k) =
          (∑ k : Fin n, Uf g i₀ r k • wU_I k) -
          (∑ l : Fin n, Uf g i₀ r l •
            (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) := by
        simp only [wU, smul_sub, Finset.sum_sub_distrib]
      have hH_eq : (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) =
          (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l))) -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' •
            ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
              E4f g i₀ i₀ i₀ r' s')) -
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') := by
        simp only [wH, smul_sub, Finset.sum_sub_distrib]
      have h2 : (2 : RingX n q) • (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') =
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') +
          (∑ r' : Fin n, ∑ s' : Fin n, Hf g i₀ r r' s' • wH_VI r' s') := by
        rw [show (2 : RingX n q) = 1 + 1 by norm_num, add_smul, one_smul]
      simp only [smul_zero, ite_self, Finset.sum_const_zero, add_zero]
      rw [hU_eq, hH_eq, h2]
      abel
    rwa [← hident]
  have hH := (inLoc_extract_frame p g i₀ hα hfull wU wH (fun _ _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ => 0) hcomb).2.1
  -- Show `wH_VI k l ∈ ℐ` whenever `k = i₀ ∨ l = i₀`!
  have hVI_norm (k l : Fin n) (hkl : k = i₀ ∨ l = i₀) : wH_VI k l ∈ ℐ := by
    rw [hwVI_eq k l]
    rcases hkl with hk | hl
    · rw [hk]
      have heq : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          (total q i (total q j g) * frameC g i₀ p' i₀ * frameC g i₀ q' l) • E4 n q i j p' q') =
          ∑ i : Fin n, ∑ j : Fin n, ∑ q' : Fin n,
            (total q i (total q j g) * frameC g i₀ q' l) •
              ∑ p' : Fin n, total q p' g • E4 n q p' i j q' := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        have hperm : E4 n q p' i j q' = E4 n q i j p' q' := by
          let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
          have h := E4_perm (q := q) ![i, j, p', q'] σ
          have e0 : σ 0 = 2 := by decide
          have e1 : σ 1 = 0 := by decide
          have e2 : σ 2 = 1 := by decide
          have e3 : σ 3 = 3 := by decide
          simpa [e0, e1, e2, e3] using h
        rw [hperm, ← mul_smul]; simp only [frameC, ↓reduceIte]; congr 1; ring
      rw [heq, Finset.smul_sum]
      refine ℐ.sum_mem fun i _ => ?_
      rw [Finset.smul_sum]
      refine ℐ.sum_mem fun j _ => ?_
      rw [Finset.smul_sum]
      refine ℐ.sum_mem fun q' _ => ?_
      have hm : ((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1)) •
          ((total q i (total q j g) * frameC g i₀ q' l) •
            ∑ p' : Fin n, total q p' g • E4 n q p' i j q') =
          ((s : RingX n q) * alphaG g i₀ ^ 2 * total q i (total q j g) * frameC g i₀ q' l) •
            ∑ p' : Fin n, (total q p' g * g ^ (s - 1)) • E4 n q p' i j q' := by
        simp_rw [Finset.smul_sum, ← mul_smul]
        refine Finset.sum_congr rfl fun p' _ => by congr 1; ring
      rw [hm]
      exact ℐ.smul_mem _ (E4Norm1Clear_contract1 hα hN1 i j q')
    · rw [hl]
      have heq : (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          (total q i (total q j g) * frameC g i₀ p' k * frameC g i₀ q' i₀) • E4 n q i j p' q') =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n,
            (total q i (total q j g) * frameC g i₀ p' k) •
              ∑ q' : Fin n, total q q' g • E4 n q q' i j p' := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have hperm : E4 n q q' i j p' = E4 n q i j p' q' := by
          let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3
          have h := E4_perm (q := q) ![i, j, p', q'] σ
          have e0 : σ 0 = 3 := by decide
          have e1 : σ 1 = 0 := by decide
          have e2 : σ 2 = 1 := by decide
          have e3 : σ 3 = 2 := by decide
          simpa [e0, e1, e2, e3] using h
        rw [hperm, ← mul_smul]; simp only [frameC, ↓reduceIte]
      rw [heq, Finset.smul_sum]
      refine ℐ.sum_mem fun i _ => ?_
      rw [Finset.smul_sum]
      refine ℐ.sum_mem fun j _ => ?_
      rw [Finset.smul_sum]
      refine ℐ.sum_mem fun p' _ => ?_
      have hm : ((s : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 1)) •
          ((total q i (total q j g) * frameC g i₀ p' k) •
            ∑ q' : Fin n, total q q' g • E4 n q q' i j p') =
          ((s : RingX n q) * alphaG g i₀ ^ 2 * total q i (total q j g) * frameC g i₀ p' k) •
            ∑ q' : Fin n, (total q q' g * g ^ (s - 1)) • E4 n q q' i j p' := by
        simp_rw [Finset.smul_sum, ← mul_smul]
        refine Finset.sum_congr rfl fun q' _ => by congr 1; ring
      rw [hm]
      exact ℐ.smul_mem _ (E4Norm1Clear_contract1 hα hN1 i j p')
  intro l
  let t : SymSlotP n 2 := symOfTuple ![i₀, l]
  have hmem := hH t
  let fib := Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = t)
  have hterm_mod (J : Fin 2 → Fin n) (hJ : J ∈ fib) :
      wH (J 0) (J 1) + ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
        E4f g i₀ i₀ i₀ i₀ l) ∈ ℐ := by
    obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq (Finset.mem_filter.mp hJ).2.symm
    have h0 : J 0 = (![i₀, l] : Fin 2 → Fin n) (σ 0) := (congrFun hσ 0).symm
    have h1 : J 1 = (![i₀, l] : Fin 2 → Fin n) (σ 1) := (congrFun hσ 1).symm
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hJcases : (J 0 = i₀ ∧ J 1 = l) ∨ (J 0 = l ∧ J 1 = i₀) := by
      rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h00 | h01 <;>
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
      · exact absurd (h00.trans h10.symm) hne
      · left; simp [h0, h1, h00, h11]
      · right; simp [h0, h1, h01, h10]
      · exact absurd (h01.trans h11.symm) hne
    rcases hJcases with ⟨hJ0, hJ1⟩ | ⟨hJ0, hJ1⟩
    · rw [hJ0, hJ1]
      dsimp only [wH]
      have hclean :
          (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ i₀ l) -
            (((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ i₀ l -
            wH_VI i₀ l) +
          (((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ i₀ l =
          alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ i₀ l) - wH_VI i₀ l := by abel
      rw [hclean]
      exact ℐ.sub_mem (ℐ.smul_mem _ (hE2N l)) (hVI_norm i₀ l (.inl rfl))
    · rw [hJ0, hJ1]
      dsimp only [wH]
      have hsym4 : E4f g i₀ i₀ i₀ l i₀ = E4f g i₀ i₀ i₀ i₀ l := by
        have h := E4f_perm g i₀ ![i₀, i₀, i₀, l] (Equiv.swap (2 : Fin 4) 3)
        have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
        have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
        have e2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
        have e3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
        simpa [e0, e1, e2, e3] using h
      rw [hsym4, E2f_symm g i₀ l i₀]
      have hclean :
          (alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ i₀ l) -
            (((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ i₀ l -
            wH_VI l i₀) +
          (((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) • E4f g i₀ i₀ i₀ i₀ l =
          alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ i₀ l) - wH_VI l i₀ := by abel
      rw [hclean]
      exact ℐ.sub_mem (ℐ.smul_mem _ (hE2N l)) (hVI_norm l i₀ (.inr rfl))
  have hsum_mod : (∑ J ∈ fib,
      (wH (J 0) (J 1) + ((((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
        E4f g i₀ i₀ i₀ i₀ l))) ∈ ℐ := ℐ.sum_mem fun J hJ => hterm_mod J hJ
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (RingX n q)] at hsum_mod
  have hcard_mem := (ℐ.add_mem_iff_right hmem).mp hsum_mod
  have hpos : 0 < fib.card := Finset.card_pos.mpr
    ⟨![i₀, l], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have h1 := inLoc_cancel_nat hpos.ne' hcard_mem
  have hfac : (((s * (s - 1) : ℕ) : RingX n q) * alphaG g i₀ ^ 2 * g ^ (s - 2)) •
      E4f g i₀ i₀ i₀ i₀ l =
      ((s * (s - 1) : ℕ) : RingX n q) • (alphaG g i₀ ^ 2 • (g ^ (s - 2) • E4f g i₀ i₀ i₀ i₀ l)) := by
    rw [← mul_smul, ← mul_smul]
  rw [hfac] at h1
  have hsne : s * (s - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  exact inLoc_cancel (u := alphaG g i₀ ^ 2) (by rw [map_pow]; exact pow_ne_zero 2 hα)
    (inLoc_cancel_nat hsne h1)

/-- **Lemma 4 (`kill_E2`)**: if `E4Clear p g s`, (if `1 ≤ s`, `E4Clear p g (s - 1)`),
(if `2 ≤ s`, `E4Norm2Clear p g i₀ (s - 2)`), and `E2NormClear p g i₀ s`,
then `E2Clear p g s` AND (if `1 ≤ s`, `E2NormClear p g i₀ (s - 1)`). -/
lemma kill_E2 (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (s : ℕ)
    (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g))
    (hE4 : E4Clear p g s)
    (hE4_1 : 1 ≤ s → E4Clear p g (s - 1))
    (hE4_2 : 2 ≤ s → E4Norm2Clear p g i₀ (s - 2))
    (hE2N : E2NormClear p g i₀ s) :
    E2Clear p g s ∧ (1 ≤ s → E2NormClear p g i₀ (s - 1)) := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  have hQ_mem (r : Fin q) :
      alphaG g i₀ ^ 4 • (termIII g s r - termIV g s r + termV g s r - termVI g s r) ∈ ℐ := by
    rw [smul_sub, smul_add, smul_sub]
    refine ℐ.sub_mem (ℐ.add_mem (ℐ.sub_mem ?_ ?_) ?_) ?_
    · refine ℐ.smul_mem _ (ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ =>
        ℐ.sum_mem fun k _ => ℐ.sum_mem fun l _ => ?_)
      have hm : (g ^ s * H r k l) • E4 n q i j k l = H r k l • (g ^ s • E4 n q i j k l) := by
        rw [mul_comm, mul_smul]
      rw [hm]
      exact inLoc_nextT_closed p i (inLoc_nextT_closed p j (ℐ.smul_mem _ (hE4 i j k l)))
    · cases s with
      | zero => simp [termIV, ℐ.zero_mem]
      | succ m =>
        refine ℐ.smul_mem _ (ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ =>
          ℐ.sum_mem fun k _ => ℐ.sum_mem fun l _ => ?_)
        have hm : (g ^ (m + 1 - 1) * H r k l) • E4 n q i j k l =
            H r k l • (g ^ (m + 1 - 1) • E4 n q i j k l) := by rw [mul_comm, mul_smul]
        rw [hm]
        exact ℐ.smul_mem _ (ℐ.smul_mem _ (inLoc_nextT_closed p j (ℐ.smul_mem _ (hE4_1 (Nat.succ_pos m) i j k l))))
    · rw [alpha4_termV]
      cases s with
      | zero => simp [ℐ.zero_mem]
      | succ m =>
        cases m with
        | zero => simp [ℐ.zero_mem]
        | succ k =>
          refine ℐ.sum_mem fun r' _ => ℐ.sum_mem fun s' _ => ?_
          rw [mul_smul]
          exact ℐ.smul_mem _ (ℐ.smul_mem _ (hE4_2 (by omega) r' s'))
    · cases s with
      | zero => simp [termVI, ℐ.zero_mem]
      | succ m =>
        refine ℐ.smul_mem _ (ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ =>
          ℐ.sum_mem fun k _ => ℐ.sum_mem fun l _ => ?_)
        have hm : ((↑(m + 1) : RingX n q) * total q i (total q j g) * g ^ (m + 1 - 1) * H r k l) •
            E4 n q i j k l =
            ((↑(m + 1) : RingX n q) * total q i (total q j g) * H r k l) •
              (g ^ (m + 1 - 1) • E4 n q i j k l) := by rw [← mul_smul]; congr 1; ring
        rw [hm]
        exact ℐ.smul_mem _ (hE4_1 (Nat.succ_pos m) i j k l)
  -- Step 1: Extract `Hf` from `termI - termII ∈ ℐ` to get `E2Clear p g s`!
  obtain ⟨wU_I, hwI⟩ := alpha4_termI g i₀ s
  let wU (k : Fin n) : RowT n q (Slot2 n) :=
    wU_I k - (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ k)
  let wH (k l : Fin n) : RowT n q (Slot2 n) := alphaG g i₀ ^ 2 • (g ^ s • E2f g i₀ k l)
  have hcomb1 (r : Fin q) :
      (∑ k : Fin n, Uf g i₀ r k • wU k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • wH k l) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • (0 : RowT n q (Slot2 n)) else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (0 : RowT n q (Slot2 n)) else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) ∈ ℐ := by
    have hF : alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) ∈ ℐ :=
      ℐ.smul_mem _ (ℐ.smul_mem _ (subset_inLoc (wordT_mem (F_Psi2 n q) r [])))
    have hadd := ℐ.add_mem hF (hQ_mem r)
    have hclean : alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) +
        alphaG g i₀ ^ 4 • (termIII g s r - termIV g s r + termV g s r - termVI g s r) =
        alphaG g i₀ ^ 4 • termI g s r - alphaG g i₀ ^ 4 • termII g s r := by
      rw [pow_smul_F_Psi2, ← smul_add, ← smul_sub]
      congr 1; abel
    rw [hclean, hwI r, alpha4_termII] at hadd
    simp only [smul_zero, ite_self, Finset.sum_const_zero, add_zero]
    have hU_eq : (∑ k : Fin n, Uf g i₀ r k • wU k) =
        (∑ k : Fin n, Uf g i₀ r k • wU_I k) -
        (∑ l : Fin n, Uf g i₀ r l •
          (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)) := by
      simp only [wU, smul_sub, Finset.sum_sub_distrib]
    rw [hU_eq]
    convert hadd using 1
    abel
  have hH := (inLoc_extract_frame p g i₀ hα hfull wU wH (fun _ _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ => 0) hcomb1).2.1
  have hE2 : E2Clear p g s := by
    refine E2Clear_of_frame hα fun k l => ?_
    let t : SymSlotP n 2 := symOfTuple ![k, l]
    have hmem := hH t
    let fib := Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = t)
    have hconst : (∑ J ∈ fib, wH (J 0) (J 1)) = (fib.card : RingX n q) • wH k l := by
      have hcongr : (∑ J ∈ fib, wH (J 0) (J 1)) = ∑ _J ∈ fib, wH k l := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq (Finset.mem_filter.mp hJ).2.symm
        have h0 : J 0 = (![k, l] : Fin 2 → Fin n) (σ 0) := (congrFun hσ 0).symm
        have h1 : J 1 = (![k, l] : Fin 2 → Fin n) (σ 1) := (congrFun hσ 1).symm
        have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
        rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h00 | h01 <;>
        rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
        · exact absurd (h00.trans h10.symm) hne
        · simp [wH, h0, h1, h00, h11]
        · simp [wH, h0, h1, h01, h10, E2f_symm]
        · exact absurd (h01.trans h11.symm) hne
      rw [hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hconst] at hmem
    have hpos : 0 < fib.card := Finset.card_pos.mpr
      ⟨![k, l], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact inLoc_cancel (u := alphaG g i₀ ^ 2) (by rw [map_pow]; exact pow_ne_zero 2 hα)
      (inLoc_cancel_nat hpos.ne' hmem)
  refine ⟨hE2, fun hs => ?_⟩
  -- Step 2: Now `termI ∈ ℐ` too! Extract `Uf` from `-termII ∈ ℐ` to get `E2NormClear p g i₀ (s - 1)`!
  have hI_mem (r : Fin q) : alphaG g i₀ ^ 4 • termI g s r ∈ ℐ := by
    refine ℐ.smul_mem _ (ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ => ?_)
    have hm : (g ^ s * U r j) • E2 n q i j = U r j • (g ^ s • E2 n q i j) := by rw [mul_comm, mul_smul]
    rw [hm]
    exact inLoc_nextT_closed p i (ℐ.smul_mem _ (hE2 i j))
  let wU2 (l : Fin n) : RowT n q (Slot2 n) :=
    (((s : RingX n q) * alphaG g i₀ ^ 3 * g ^ (s - 1)) • E2f g i₀ i₀ l)
  have hcomb2 (r : Fin q) :
      (∑ k : Fin n, Uf g i₀ r k • wU2 k) +
      (∑ k : Fin n, ∑ l : Fin n, Hf g i₀ r k l • (0 : RowT n q (Slot2 n))) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ then X3f g i₀ r a b c • (0 : RowT n q (Slot2 n)) else 0) +
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ then X3f g i₀ r i₀ a b • (0 : RowT n q (Slot2 n)) else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ i₀ ∧ b ≠ i₀ ∧ c ≠ i₀ ∧ d ≠ i₀ then X4f g i₀ r a b c d • (0 : RowT n q (Slot2 n)) else 0) ∈ ℐ := by
    have hF : alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) ∈ ℐ :=
      ℐ.smul_mem _ (ℐ.smul_mem _ (subset_inLoc (wordT_mem (F_Psi2 n q) r [])))
    have hstep := ℐ.sub_mem (hI_mem r) (ℐ.add_mem hF (hQ_mem r))
    have hclean : alphaG g i₀ ^ 4 • termI g s r -
        (alphaG g i₀ ^ 4 • (g ^ s • F_Psi2 n q r) +
         alphaG g i₀ ^ 4 • (termIII g s r - termIV g s r + termV g s r - termVI g s r)) =
        alphaG g i₀ ^ 4 • termII g s r := by
      rw [pow_smul_F_Psi2, ← smul_add, ← smul_sub]
      congr 1; abel
    rw [hclean, alpha4_termII] at hstep
    simpa only [smul_zero, ite_self, Finset.sum_const_zero, add_zero] using hstep
  have hU2 := (inLoc_extract_frame p g i₀ hα hfull wU2 (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ => 0) (fun _ _ _ _ => 0) hcomb2).1
  intro l
  have hl := hU2 l
  dsimp only [wU2] at hl
  rw [mul_smul, mul_smul] at hl
  exact inLoc_cancel (u := alphaG g i₀ ^ 3) (by rw [map_pow]; exact pow_ne_zero 3 hα)
    (inLoc_cancel_nat (by omega : s ≠ 0) hl)

end Extraction

/-! ### 4. Weighted Induction `HypStar` and Main Descent Theorem -/

section MainDescent

variable {n q : ℕ} {L : Type*} [Field L] [Algebra ℝ L]

/-- Shifted weighted induction hypothesis `HypStar p g i₀ k`. -/
def HypStar (p : Point n q L) (g : RingX n q) (i₀ : Fin n) (k : ℕ) : Prop :=
  E2Clear p g k ∧
  (1 ≤ k → E2NormClear p g i₀ (k - 1)) ∧
  (1 ≤ k → E4Clear p g (k - 1)) ∧
  (2 ≤ k → E4Norm1Clear p g i₀ (k - 2)) ∧
  (3 ≤ k → E4Norm2Clear p g i₀ (k - 3))

lemma hypStar_base (p : Point n q L) (g : RingX n q) (i₀ : Fin n) {m : ℕ}
    (hm : g ^ m ∈ idealPsi2 n q) :
    HypStar p g i₀ (m + 3) := by
  let ℐ := InLoc p (equationsT (F_Psi2 n q))
  have hE2_ge (d : ℕ) (hd : m ≤ d) : E2Clear p g d := by
    intro i j
    have hpow : g ^ d = g ^ (d - m) * g ^ m := by rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hpow, mul_smul]
    refine ℐ.smul_mem _ ?_
    unfold E2
    rw [smul_comm]
    exact ℐ.smul_mem _ (subset_inLoc (hm (.inl (symOfTuple ![i, j]))))
  have hE4_ge (d : ℕ) (hd : m ≤ d) : E4Clear p g d := by
    intro i j k l
    have hpow : g ^ d = g ^ (d - m) * g ^ m := by rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hpow, mul_smul]
    refine ℐ.smul_mem _ ?_
    unfold E4
    rw [smul_comm]
    exact ℐ.smul_mem _ (subset_inLoc (hm (.inr (symOfTuple ![i, j, k, l]))))
  have hE2N_ge (d : ℕ) (hd : m ≤ d) : E2NormClear p g i₀ d := fun l => by
    unfold E2f
    simp_rw [Finset.smul_sum]
    exact ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ => by
      rw [smul_comm]; exact ℐ.smul_mem _ (hE2_ge d hd i j)
  have hE4N1_ge (d : ℕ) (hd : m ≤ d) : E4Norm1Clear p g i₀ d := fun l r' s' => by
    unfold E4f
    simp_rw [Finset.smul_sum]
    exact ℐ.sum_mem fun i _ => ℐ.sum_mem fun j _ =>
      ℐ.sum_mem fun p' _ => ℐ.sum_mem fun q' _ => by
        rw [smul_comm]; exact ℐ.smul_mem _ (hE4_ge d hd i j p' q')
  have hE4N2_ge (d : ℕ) (hd : m ≤ d) : E4Norm2Clear p g i₀ d := fun r' s' =>
    hE4N1_ge d hd i₀ r' s'
  refine ⟨hE2_ge _ (by omega), fun _ => hE2N_ge _ (by omega),
    fun _ => hE4_ge _ (by omega), fun _ => hE4N1_ge _ (by omega),
    fun _ => hE4N2_ge _ (by omega)⟩

/-- Core descent step: `HypStar p g i₀ (k + 1) → HypStar p g i₀ k` for ALL `k : ℕ`. -/
lemma hypStar_step (p : Point n q L) (g : RingX n q) (i₀ : Fin n)
    (hα : p (alphaG g i₀) ≠ 0) (hfull : FullColRank p (gradient p g))
    (k : ℕ) (hk : HypStar p g i₀ (k + 1)) :
    HypStar p g i₀ k := by
  rcases hk with ⟨hE2_k1, hE2N_k, hE4_k, hE4N1_k1, hE4N2_k2⟩
  cases k with
  | zero =>
    have hE2_0 := (kill_E2 p g i₀ 0 hα hfull (hE4_k (by omega))
      (fun h => by omega) (fun h => by omega) (hE2N_k (by omega))).1
    exact ⟨hE2_0, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`, `k + 1 = 2`
      have hE4_0 : E4Clear p g 0 :=
        kill_C4 p g i₀ 0 hα hfull (hE4N1_k1 (by omega)) (fun h => by omega)
      have ⟨hE2_1, hE2N_0⟩ := kill_E2 p g i₀ 1 hα hfull (hE4_k (by omega))
        (fun _ => hE4_0) (fun h => by omega) (hE2N_k (by omega))
      exact ⟨hE2_1, fun _ => hE2N_0 (by omega), fun _ => hE4_0,
        fun h => by omega, fun h => by omega⟩
    | succ s' =>
      -- `k = s' + 2 ≥ 2`, let `s = s' + 1 ≥ 1`, so `k = s + 1`, `k + 1 = s + 2`!
      let s := s' + 1
      have hN1_s : E4Norm1Clear p g i₀ s := hE4N1_k1 (by omega)
      have hN2_s1 : E4Norm2Clear p g i₀ (s - 1) := hE4N2_k2 (by omega)
      have hN3_s1 : E4Norm3Clear p g i₀ (s - 1) := fun l => hN2_s1 i₀ l
      -- Step 1: `kill_C4` at `s` → `E4Clear p g s`
      have hE4_s : E4Clear p g s := kill_C4 p g i₀ s hα hfull hN1_s (fun _ => hN3_s1)
      -- Step 2: `kill_E2` at `s + 1` → `E2Clear p g (s + 1)` and `E2NormClear p g i₀ s`
      have ⟨hE2_s1, hE2N_s_fn⟩ := kill_E2 p g i₀ (s + 1) hα hfull (hE4_k (by omega))
        (fun _ => hE4_s) (fun _ => hN2_s1) (hE2N_k (by omega))
      have hE2N_s : E2NormClear p g i₀ s := hE2N_s_fn (by omega)
      -- Step 3: `kill_B4_and_A4ab` at `s` → `E4Norm1Clear p g i₀ (s - 1)`
      have hN1_s1 : E4Norm1Clear p g i₀ (s - 1) :=
        (kill_B4_and_A4ab p g i₀ (by omega : 1 ≤ s) hα hfull hE4_s hN3_s1).1
      refine ⟨hE2_s1, fun _ => hE2N_s, fun _ => hE4_s, fun _ => hN1_s1, fun h3 => ?_⟩
      -- Step 4 (`s ≥ 2`): `kill_A4_norm` at `s`, `kill_C4` at `s - 1`, `kill_B4_and_A4ab` at `s - 1`!
      have hs2 : 2 ≤ s := by omega
      have hN3_s2 : E4Norm3Clear p g i₀ (s - 2) :=
        kill_A4_norm p g i₀ hs2 hα hfull hE4_s hN1_s1 hE2N_s
      have hE4_s1 : E4Clear p g (s - 1) :=
        kill_C4 p g i₀ (s - 1) hα hfull hN1_s1 (fun _ => hN3_s2)
      have hN2_s2 : E4Norm2Clear p g i₀ (s - 2) :=
        (kill_B4_and_A4ab p g i₀ (by omega : 1 ≤ s - 1) hα hfull hE4_s1 hN3_s2).2
      simpa [show s' + 2 - 3 = s - 2 by omega] using hN2_s2

/-- **Main Algebraic Tangential `m`-Descent Theorem** for Gromov 73–74 (`l = 2`):
at any minimal prime `P = ker p ∈ (idealPsi2 n q).minimalPrimes`, no vanishing polynomial
`f` (`p f = 0`) can have nonzero gradient `ξ = gradient p f` with `FullColRank p ξ`. -/
theorem psi2_descent_impossible
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {f : RingX n q} (hf : p f = 0)
    (hg : gradient p f ≠ 0)
    (hfull : FullColRank p (gradient p f)) : False := by
  obtain ⟨h, hh, m, hm⟩ := separate_component hp (show f ∈ RingHom.ker p.toRingHom from hf)
  let g : RingX n q := f * h
  have hhne : p h ≠ 0 := hh
  have hgrad_g : gradient p g = p h • gradient p f := by
    ext i
    simp only [gradient, g, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, map_add, map_mul,
      hf, zero_mul, zero_add]
  have hg_ne : gradient p g ≠ 0 := by
    rw [hgrad_g]; exact smul_ne_zero hhne hg
  have hfull_g : FullColRank p (gradient p g) := by
    rw [hgrad_g]; exact fullColRank_smul hhne hfull
  have hex : ∃ i₀ : Fin n, gradient p g i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hα : p (alphaG g i₀) ≠ 0 := hi₀
  have hdesc : ∀ k : ℕ, HypStar p g i₀ k → HypStar p g i₀ 0 ∧ (1 ≤ k → E4Clear p g 0) := by
    intro k
    induction k with
    | zero => intro h0; exact ⟨h0, fun h => by omega⟩
    | succ k ih =>
      intro hk1
      have hk := hypStar_step p g i₀ hα hfull_g k hk1
      refine ⟨(ih hk).1, fun _ => ?_⟩
      cases k with
      | zero => exact hk1.2.2.1 (by omega)
      | succ k' => exact (ih hk).2 (by omega)
  have ⟨h0, h4_0⟩ := hdesc (m + 3) (hypStar_base p g i₀ hm)
  have hE2_0 : E2Clear p g 0 := h0.1
  have hE4_0 : E4Clear p g 0 := h4_0 (by omega)
  refine inLoc_contradict p hp.1.2 fun s => ?_
  cases s with
  | inl t2 =>
    have hmem := hE2_0 (repT t2 0) (repT t2 1)
    have hvec : ![repT t2 0, repT t2 1] = repT t2 := by ext k; fin_cases k <;> rfl
    simp only [pow_zero, one_smul, E2, hvec, symOfTuple_repT] at hmem
    exact inLoc_cancel_const (div_ne_zero two_ne_zero (orbitCard_ne_zero t2)) hmem
  | inr t4 =>
    have hmem := hE4_0 (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3)
    have hvec : ![repT t4 0, repT t4 1, repT t4 2, repT t4 3] = repT t4 := by
      ext k; fin_cases k <;> rfl
    simp only [pow_zero, one_smul, E4, hvec, symOfTuple_repT] at hmem
    exact inLoc_cancel_const (div_ne_zero two_ne_zero (orbitCard_ne_zero t4)) hmem

end MainDescent

end HigherOrderPDE.HigherIsometric.AllDimensions
end
