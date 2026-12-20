module

public import gromov.curved.uniform_geometry

@[expose] public section

/-! Finite function algebras closed under partial derivatives. Closure needs to be checked only on a set of generators. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open scoped ContDiff Manifold
open Gromov.Jets Ambient Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {q : ℕ} {m : R q → Mat q} {A : Subalgebra ℝ (R q → ℝ)}

def partialF (i : Fin q) (f : R q → ℝ) (x : R q) := fderiv ℝ f x (basisVector i)

structure Closed (A : Subalgebra ℝ (R q → ℝ)) : Prop where
  smooth : ∀ f ∈ A, ContDiff ℝ ∞ f
  rate : ∀ i f, f ∈ A → partialF i f ∈ A

lemma partialF_line {f : R q → ℝ} (hf : ContDiff ℝ ∞ f) (x : R q) (i : Fin q) :
    HasDerivAt (fun t : ℝ => f (x + t • basisVector i)) (partialF i f x) 0 :=
  (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (Curved.line _ _) (by simp)

lemma deriv_add {f g : R q → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin q) :
    partialF i (f + g) = partialF i f + partialF i g := by
  funext x
  exact (partialF_line (hf.add hg) x i).unique ((partialF_line hf x i).add (partialF_line hg x i))

lemma deriv_mul {f g : R q → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin q) :
    partialF i (f * g) = partialF i f * g + f * partialF i g := by
  funext x
  have he := (partialF_line hf x i).mul (partialF_line hg x i)
  simp only [zero_smul,add_zero] at he
  exact (partialF_line (hf.mul hg) x i).unique he

theorem closed_adjoin {S : Set (R q → ℝ)} (hs : ∀ f ∈ S, ContDiff ℝ ∞ f)
    (hd : ∀ i f, f ∈ S → partialF i f ∈ Algebra.adjoin ℝ S) :
    Closed (Algebra.adjoin ℝ S) := by
  have hh (f) (hf : f ∈ Algebra.adjoin ℝ S) :
      ContDiff ℝ ∞ f ∧ ∀ i, partialF i f ∈ Algebra.adjoin ℝ S := by
    induction hf using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hs _ ha,fun i => hd i _ ha⟩
    | algebraMap r =>
      change ContDiff ℝ ∞ (fun _ : R q => r) ∧ _
      refine ⟨contDiff_const,fun i => ?_⟩
      change partialF i (fun _ : R q => r) ∈ _
      rw [show partialF i (fun _ : R q => r) = 0 by ext x; simp [partialF]]
      exact zero_mem _
    | add f g _ _ hf hg =>
      exact ⟨hf.1.add hg.1,fun i => by rw [deriv_add hf.1 hg.1]; exact add_mem (hf.2 i) (hg.2 i)⟩
    | mul f g h1 h2 hf hg =>
      exact ⟨hf.1.mul hg.1,fun i => by rw [deriv_mul hf.1 hg.1]
                                       exact add_mem (mul_mem (hf.2 i) h2) (mul_mem h1 (hg.2 i))⟩
  exact ⟨fun f hf => (hh f hf).1,fun i f hf => (hh f hf).2 i⟩

def entry (m : R q → Mat q) (i j : Fin q) (x : R q) := m x i j
def inverseEntry (m : R q → Mat q) (j : Fin q × Fin q) (x : R q) :=
  sharp m x (basisVector j.2) j.1

def enlargement (m : R q → Mat q) (A : Subalgebra ℝ (R q → ℝ)) :=
  A ⊔ Algebra.adjoin ℝ (Set.range (inverseEntry m))

lemma larger (m : R q → Mat q) : A ≤ enlargement m A := le_sup_left
lemma has_inverse (m : R q → Mat q) (j : Fin q × Fin q) :
    inverseEntry m j ∈ enlargement m A :=
  (show Algebra.adjoin ℝ (Set.range (inverseEntry m)) ≤ enlargement m A from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_range_self _))

theorem fg_larger (m : R q → Mat q) (h : A.FG) : (enlargement m A).FG :=
  h.sup (Subalgebra.fg_def.mpr ⟨_,Set.finite_range (inverseEntry m),rfl⟩)

lemma entry_smooth (hm : Metric m) (a b : Fin q) : ContDiff ℝ ∞ (entry m a b) :=
  contDiff_pi.mp (contDiff_pi.mp hm.smooth a) b

lemma entry_eq (hm : Metric m) (i a b : Fin q) (y : R q) :
    partialF i (entry m a b) y = fderiv ℝ m y (basisVector i) a b := by
  have hh := (hm.smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Curved.line y (basisVector i)) (by simp)
  exact (partialF_line (entry_smooth hm a b) y i).unique (apply_component (apply_component hh a) b)

lemma inverse_smooth (hm : Metric m) (a : Fin q × Fin q) : ContDiff ℝ ∞ (inverseEntry m a) :=
  contDiff_pi.mp (hm.raise.clm_apply (contDiff_const (c := basisVector a.2))) a.1

lemma sharp_left (hm : Metric m) (y v : R q) : sharp m y (lower (m y) v) = v := by
  obtain ⟨e,he⟩ := hm.equiv y
  change (flatL q (m y)).inverse (flatL q (m y) v) = _
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply _

lemma expand_sharp (m : R q → Mat q) (y v : R q) (a : Fin q) :
    sharp m y v a = ∑ j, v j * inverseEntry m (a,j) y := by
  conv_lhs => rw [← basis_sum v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,inverseEntry]

lemma derived_dual (hm : Metric m) (i a b : Fin q) (y : R q) :
    ∑ j, (partialF i (entry m a j) y * inverseEntry m (j,b) y +
      m y a j * partialF i (inverseEntry m (j,b)) y) = 0 := by
  have he : (∑ j, entry m a j * inverseEntry m (j,b)) = fun _ : R q => basisVector b a := by
    funext x
    rw [Finset.sum_apply]
    exact congrFun (hm.dual x (basisVector b)) a
  have hh (j : Fin q) : HasDerivAt (fun t : ℝ =>
      (entry m a j * inverseEntry m (j,b)) (y + t • basisVector i))
      (partialF i (entry m a j) y * inverseEntry m (j,b) y +
        m y a j * partialF i (inverseEntry m (j,b)) y) 0 := by
    have h := partialF_line (f := entry m a j * inverseEntry m (j,b)) ((entry_smooth hm a j).mul (inverse_smooth hm (j,b))) y i
    rw [deriv_mul (entry_smooth hm a j) (inverse_smooth hm (j,b))] at h
    exact h
  have hx := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hh j)
  simp_rw [← Finset.sum_apply,he] at hx
  exact hx.unique (hasDerivAt_const _ _)

end Gromov.Curved.Conormal.Background
end
