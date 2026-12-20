module

public import gromov.curved.analytic.dense
public import gromov.curved.uniform_formula

@[expose] public section

/-! Interpret the compiled expression as a smooth field of linear
maps on the open domain in a single finite derivative tower. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {a : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}
    {o : O} {g : R n → Mat n}

open Ambient (Stream Same stream same_jet)

open Expr
open Ambient (instanceModel)

def valueExpr (b : Poly n a) (z : Tower n k (R q)) :
    Expr n a → Tower n k (Mat n) →L[ℝ] ℝ
  | zero => 0
  | plus x y => valueExpr b z x + valueExpr b z y
  | scale f x => point a (Targets.gather k z) f • valueExpr b z x
  | divide x => (point a (Targets.gather k z) b)⁻¹ • valueExpr b z x
  | datum s l => tensorData k s l

private lemma smul_rule {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {a : E → ℝ} {d : E → T →L[ℝ] ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (hd : ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun w => a w • d w) x := ha.smul hd

lemma smooth_value {b : Poly n a} {z : Tower n k (R q)}
    (hb : point a (Targets.gather k z) b ≠ 0) (d : Expr n a) :
    ContDiffAt ℝ ∞ (fun w => valueExpr b w d) z := by
  have hh (f : Poly n a) := point_smooth (y := z) (z := Targets.gather k)
    (fun t => (gather_smooth k t).contDiffAt) f
  induction d with
  | zero => exact contDiffAt_const
  | plus _ _ hx hy => exact hx.add hy
  | scale f _ hx => exact smul_rule (hh f) hx
  | divide _ hx => exact smul_rule ((hh b).inv hb) hx
  | datum => exact contDiffAt_const

lemma reads (hm : Metric m) (hO : IsOpen O) (o x : O) (hf : OnPatch O F) (hg : OnPatch O g)
    {b : Poly n a} (c : Fn o) (hc : c.val x = (point a (Targets.gather k (jet k F x.val)) b)⁻¹)
    (d : Expr n a) (ha : d.cost ≤ k) :
    valueExpr b (jet k F x.val) d (jet k g x.val) =
      (applyExpr (instanceModel hm hO o hf) (interpret a hm hO o hf) (inputs hO o hg) c d).val x := by
  induction d with
  | zero => rfl
  | plus a d ia id =>
    rw [Expr.cost,max_le_iff] at ha
    exact congrArg₂ (· + ·) (ia ha.1) (id ha.2)
  | scale f a ia =>
    rw [Expr.cost,max_le_iff] at ha
    have e := (agree (same_jet hO o x hf k) f ha.1).trans (point_read hm hO o hf x f).symm
    exact congrArg₂ (· * ·) e (ia ha.2)
  | divide a ia => exact congrArg₂ (· * ·) hc.symm (ia ha)
  | datum s l =>
    rw [valueExpr,applyExpr,Ambient.Recipe.sequence_val]
    exact tensor_reads hO o x hg k s l ha

variable (A : Plan n a)

def Plan.lower (z : Tower n A.bound (R q)) :
    Tower n A.bound (Mat n) →L[ℝ] R q :=
  ContinuousLinearMap.pi fun i => valueExpr A.den z (A.Y i)

lemma Plan.smooth_lower {z : Tower n A.bound (R q)} (hz : z ∈ A.valid) :
    ContDiffAt ℝ ∞ (A.lower) z := by
  let T := Tower n A.bound (Mat n)
  let L : (Fin q → T →L[ℝ] ℝ) ≃L[ℝ] (T →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ T (fun _ : Fin q => ℝ)
  let c := fun w i => valueExpr (k := A.bound) A.den w (A.Y i)
  have hc : ContDiffAt ℝ ∞ c z := contDiffAt_pi.mpr fun i => smooth_value hz (A.Y i)
  have hl : ContDiff ℝ ∞ (fun w : Fin q → T →L[ℝ] ℝ => L w) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → T →L[ℝ] ℝ) (F := T →L[ℝ] R q) L
  exact hl.contDiffAt.comp (f := c) z hc

def Plan.solution (F : R n → R q) (g : R n → Mat n) (x : R n) :=
  A.lower (jet A.bound F x) (jet A.bound g x)

lemma Plan.smooth_solution (hf : OnPatch O F) (ht : Whitney.Meets (A.valid) F O)
    (hg : OnPatch O g) : OnPatch O (A.solution F g) :=
  fun x => ((A.smooth_lower (ht _ x.property)).comp (f := jet A.bound F) x.val
    (jet_smooth (hf x) A.bound)).clm_apply (jet_smooth (hg x) A.bound)

end Gromov.Curved.Conormal.Analytic
