module

public import gromov.curved.uniform_dense

@[expose] public section

/-! Evaluate the compiled expression as a smooth field of linear maps on finite Fréchet derivative towers. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


namespace Recipe

def formula (m : R q → Mat q) (b : Pol n q) (z : Tower n k (R q)) :
    Recipe n q → Tower n k (Mat n) →L[ℝ] ℝ
  | zero => 0
  | plus x y => formula m b z x + formula m b z y
  | scale f x => point m (Targets.gather k z) f • formula m b z x
  | divide x => (point m (Targets.gather k z) b)⁻¹ • formula m b z x
  | datum s l => tensorData k s l

private lemma smul_rule {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {a : E → ℝ} {d : E → T →L[ℝ] ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (hd : ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun w => a w • d w) x := ha.smul hd

lemma smooth (hm : Metric m) {b : Pol n q} {z : Tower n k (R q)}
    (hb : point m (Targets.gather k z) b ≠ 0) (a : Recipe n q) :
    ContDiffAt ℝ ∞ (fun w => formula m b w a) z := by
  have hh (f : Pol n q) := point_smooth (x := z) (z := Targets.gather k) hm
    (fun t => (gather_smooth k t).contDiffAt) f
  induction a with
  | zero => exact contDiffAt_const
  | plus _ _ hx hy => exact hx.add hy
  | scale f _ hx => exact smul_rule (hh f) hx
  | divide _ hx => exact smul_rule ((hh b).inv hb) hx
  | datum => exact contDiffAt_const

lemma sequence_val (hm : Metric m) (hO : IsOpen O) (o : O) (hf : OnPatch O F)
    (l : List (Fin n)) (v : Fn o) :
    (Recipe.seq (instanceModel hm hO o hf) l v).val = iterD o l v.val := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (partialD o i) ih

lemma interpret (hm : Metric m) (hO : IsOpen O) (o x : O) (hf : OnPatch O F) (hg : OnPatch O g)
    {b : Pol n q} (c : Fn o) (hc : c.val x = (point m (Targets.gather k (jet k F x.val)) b)⁻¹)
    (a : Recipe n q) (ha : a.cost ≤ k) :
    formula m b (jet k F x.val) a (jet k g x.val) =
      (run (instanceModel hm hO o hf) (inputs hO o hg) c a).val x := by
  induction a with
  | zero => rfl
  | plus a d ia id =>
    rw [cost,max_le_iff] at ha
    exact congrArg₂ (· + ·) (ia ha.1) (id ha.2)
  | scale f a ia =>
    rw [cost,max_le_iff] at ha
    have e := ((same_jet hO o x hf k).agree m f ha.1).trans (point_read hm hO o x hf f).symm
    exact congrArg₂ (· * ·) e (ia ha.2)
  | divide a ia => exact congrArg₂ (· * ·) hc.symm (ia ha)
  | datum s l =>
    rw [formula,run,sequence_val]
    exact tensor_reads hO o x hg k s l ha

end Recipe

namespace Plan
variable (A : Plan n q)

def lower (m : R q → Mat q) (z : Tower n A.bound (R q)) :
    Tower n A.bound (Mat n) →L[ℝ] R q :=
  ContinuousLinearMap.pi fun i => Recipe.formula m A.den z (A.Y i)

lemma smooth_lower (hm : Metric m) {z : Tower n A.bound (R q)} (hz : z ∈ A.valid m) :
    ContDiffAt ℝ ∞ (A.lower m) z := by
  let T := Tower n A.bound (Mat n)
  let L : (Fin q → T →L[ℝ] ℝ) ≃L[ℝ] (T →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ T (fun _ : Fin q => ℝ)
  let c := fun w i => Recipe.formula (k := A.bound) m A.den w (A.Y i)
  have hc : ContDiffAt ℝ ∞ c z := contDiffAt_pi.mpr fun i => Recipe.smooth hm hz (A.Y i)
  have hl : ContDiff ℝ ∞ (fun w : Fin q → T →L[ℝ] ℝ => L w) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → T →L[ℝ] ℝ) (F := T →L[ℝ] R q) L
  exact hl.contDiffAt.comp (f := c) z hc

def solution (m : R q → Mat q) (F : R n → R q) (g : R n → Mat n) (x : R n) :=
  A.lower m (jet A.bound F x) (jet A.bound g x)

lemma smooth_solution (hm : Metric m) (hf : OnPatch O F) (ht : Whitney.Meets (A.valid m) F O)
    (hg : OnPatch O g) : OnPatch O (A.solution m F g) :=
  fun x => ((A.smooth_lower hm (ht _ x.property)).comp (f := jet A.bound F) x.val
    (jet_smooth (hf x) A.bound)).clm_apply (jet_smooth (hg x) A.bound)

end Plan

end Gromov.Curved.Conormal.Ambient
end
