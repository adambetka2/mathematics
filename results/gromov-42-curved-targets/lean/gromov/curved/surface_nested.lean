module

public import gromov.curved.minor_improved

@[expose] public section

/-! Prolong a derivative tower to another finite order on all arrays, including nonholonomic ones. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R n → E} {x : R n}

def stage (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : Tower n k E →L[ℝ] G) :
    (i : ℕ) → Tower n (k+i) E → Layer n G i
  | 0 => fun z => (continuousMultilinearCurryFin0 ℝ (R n) G).symm (A z)
  | i+1 => fun z => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => R n)
      G).symm ((fderiv ℝ (stage n k E A i)
        (truncateTower (Nat.le_succ (k+i)) z)).comp ((Targets.rate n (k+i) E).flip z))

lemma stage_smooth (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : Tower n k E →L[ℝ] G) (i : ℕ) :
    ContDiff ℝ ∞ (stage n k E A i) := by
  induction i with
  | zero =>
    rw [stage]
    exact (ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := G) (F := Layer n G 0)
      (continuousMultilinearCurryFin0 ℝ (R n) G).symm.toContinuousLinearEquiv).comp A.contDiff
  | succ i ih =>
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => R n)
      G).symm.toContinuousLinearEquiv
    have hc : ContDiff ℝ ∞ (fun w => C w) :=
      ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := R n →L[ℝ] Layer n G i)
        (F := Layer n G (i+1)) C
    let T : Tower n (k+(i+1)) E →L[ℝ] Tower n (k+i) E := truncateTower (Nat.le_succ _)
    have hd : ContDiff ℝ ∞ (fun z => (Targets.rate n (k+i) E).flip z) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Tower n (k+(i+1)) E)
        (F := R n →L[ℝ] Tower n (k+i) E) (Targets.rate n (k+i) E).flip
    rw [stage]
    exact hc.comp (((ih.fderiv_right (m := ∞) (by simp)).comp T.contDiff).clm_comp hd)

lemma stage_eq (hf : Nash.Reg f x) (k : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : Tower n k E →L[ℝ] G) (i : ℕ) :
    stage n k E A i (jet (k+i) f x) = iteratedFDeriv ℝ i (A ∘ jet k f) x := by
  induction i generalizing x with
  | zero =>
    rw [stage,iteratedFDeriv_zero_eq_comp]
    rfl
  | succ i ih =>
    have he : stage n k E A i ∘ jet (k+i) f =ᶠ[𝓝 x] iteratedFDeriv ℝ i (A ∘ jet k f) :=
      (eventually_eventually_nhds.mpr hf).mono fun _ hy => ih hy
    have hd : fderiv ℝ (jet (k+i) f) x = (Targets.rate n (k+i) E).flip (jet (k+(i+1)) f x) :=
      ContinuousLinearMap.ext (rate_jet hf.atPt (k+i))
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,← he.fderiv_eq,
      fderiv_comp _ ((stage_smooth n k E A i).differentiable (by simp) _)
        ((jet_smooth hf.atPt _).differentiableAt (by simp)),hd,stage]
    rfl

def nest (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Tower n (k+k) E) : Tower n k (Tower n k E) :=
  fun i => stage n k E (ContinuousLinearMap.id ℝ _) i.val (truncateTower (m := k+i.val) (by omega) z)

lemma nest_smooth (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ ∞ (nest n k E) := by
  refine contDiff_pi.mpr fun i => (stage_smooth n k E (ContinuousLinearMap.id ℝ _) i.val).comp ?_
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Tower n (k+k) E)
    (F := Tower n (k+i.val) E) (truncateTower (by omega))

lemma nest_eq (hf : Nash.Reg f x) (k : ℕ) :
    nest n k E (jet (k+k) f x) = jet k (jet k f) x :=
  funext fun i => stage_eq hf k (ContinuousLinearMap.id ℝ _) i.val

lemma nest_base (z : Tower n (k+k) E) :
    value n k _ (nest n k E z) = truncateTower (m := k) (by omega) z := by
  rw [value,probe,dite_eq_left (show ([] : List (Fin n)).length ≤ k from Nat.zero_le _)]
  rfl

lemma translate (hf : Nash.Reg f x) : Nash.Reg (fun y => f (x+y)) (0:R n) := by
  have hh : ContinuousAt (fun y => x+y) (0:R n) := by fun_prop
  filter_upwards [hh.eventually (show Nash.Reg f (x+0) by simpa using hf)] with y hy
  exact hy.comp (f := fun z => x+z) y (by fun_prop)

lemma jet_translate (k : ℕ) (f : R n → E) (x : R n) :
    jet k (fun y => f (x+y)) 0 = jet k f x := by
  funext i
  simp only [jet,iteratedFDeriv_comp_add_left,add_zero]

end Gromov.Curved.Surface.ChartRing
end
