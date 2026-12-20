module

public import gromov.glue
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

@[expose] public section

/-! The derivative of a jet up to order k is read from the jet up to
order k+1 by currying the first argument of each next layer. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology

namespace Gromov.Targets

variable {n k m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Layer (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (i : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin i => R n) F

def truncateTower (h : m ≤ k) : Tower n k F →L[ℝ] Tower n m F :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (⟨i.val,by omega⟩ : Fin (k+1))

lemma truncate_jet (h : m ≤ k) (f : R n → F) (x : R n) :
    truncateTower h (jet k f x) = jet m f x := rfl

def layerRate (k : ℕ) (i : Fin (k+1)) :
    Tower n (k+1) F →L[ℝ] R n →L[ℝ] Layer n F i.val :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.val+1) => R n) F).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i.succ)

def rate (n k : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    R n →L[ℝ] Tower n (k+1) F →L[ℝ] Tower n k F :=
  (ContinuousLinearMap.piEquivL ℝ (Tower n (k+1) F)
      (fun i : Fin (k+1) => Layer n F i.val)).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (layerRate (n := n) (F := F) k i).flip)

lemma rate_jet {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) (v : R n) :
    fderiv ℝ (jet k f) x v = rate n k F v (jet (k+1) f x) := by
  unfold jet
  rw [fderiv_pi (φ := fun i : Fin (k+1) => iteratedFDeriv ℝ i.val f)
    (fun i => (hf.iteratedFDeriv_right (m := ∞) (i := i.val)
      (by simp)).differentiableAt (by simp))]
  rfl

abbrev Reader (n k : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  R n → Tower n k F →L[ℝ] ℝ

def advance (g : R n → R n) (a : Reader n k F) (i : Fin n) : Reader n (k+1) F :=
  fun x => (a x).comp (rate n k F (fderiv ℝ g x (basisVector i))) +
    (fderiv ℝ a x (basisVector i)).comp (truncateTower (Nat.le_succ k))

variable {g : R n → R n} {a : Reader n k F} {x : R n}

lemma advance_smooth (hg : ContDiffAt ℝ ∞ g x) (ha : ContDiffAt ℝ ∞ a x) (i : Fin n) :
    ContDiffAt ℝ ∞ (advance g a i) x := by
  have hd : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x (basisVector i)) x :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have he : ContDiffAt ℝ ∞ (fun x => fderiv ℝ a x (basisVector i)) x :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hr : ContDiffAt ℝ ∞ (fun y => rate n k F (fderiv ℝ g y (basisVector i))) x :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := R n) (F := Tower n (k+1) F →L[ℝ] Tower n k F) (rate n k F)).contDiffAt.comp (f := fun y => fderiv ℝ g y (basisVector i)) x hd
  exact (ha.clm_comp hr).add (he.clm_comp (contDiffAt_const (c := truncateTower (n := n)
    (F := F) (Nat.le_succ k))))

lemma advance_eval (hg : ContDiffAt ℝ ∞ g x) (ha : ContDiffAt ℝ ∞ a x)
    {f : R n → F} (hf : ContDiffAt ℝ ∞ f (g x)) (i : Fin n) :
    advance g a i x (jet (k+1) f (g x)) =
      fderiv ℝ (fun y => a y (jet k f (g y))) x (basisVector i) := by
  have hd := (jet_smooth hf k).differentiableAt (by simp)
  have he := hg.differentiableAt (by simp)
  change _ = fderiv ℝ (fun y => a y ((jet k f ∘ g) y)) x (basisVector i)
  rw [fderiv_clm_apply (u := jet k f ∘ g) (ha.differentiableAt (by simp))
    (hd.comp x he),fderiv_comp _ hd he]
  change _ = a x (fderiv ℝ (jet k f) (g x) (fderiv ℝ g x (basisVector i))) +
    fderiv ℝ a x (basisVector i) (jet k f (g x))
  rw [rate_jet hf]
  rfl

end Gromov.Targets
end
