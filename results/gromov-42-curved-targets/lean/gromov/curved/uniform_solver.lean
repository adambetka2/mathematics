module

public import gromov.curved.uniform_identity

@[expose] public section

/-! A finite algebraic certificate supplies a common coordinate solver for every smooth background metric, of any signature. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


namespace Plan
variable (A : Plan n q)

def WorksOn (hm : Metric m) (W : Set (R q)) : Prop :=
  ∀ {U : Set (R n)} {X : R n → R q} (ho : IsOpen U) (x : U) (hx : OnPatch U X) (_ : MapsTo X U W)
      (g : SymSlot n → Fn x) (c : Fn x),
    let P := instanceModel hm ho x hx
    P.read A.den * c = 1 → ∀ i j, P.op i j (execute P g c A.Y) = g (Sym2.mk i j)

theorem realize (hm : Metric m) {L : Set (R q)} (hw : A.WorksOn hm L) (hl : MapsTo F O L) (hO : IsOpen O) (o : O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.valid m) F O) (hg : OnPatch O g) :
    ∃ V : Fields o q, (∀ i j, (instanceModel hm hO o hf).op i j V =
      inputs hO o hg (Sym2.mk i j)) ∧ ∀ x : O, ∀ r, A.solution m F g x.val r = (V r).val x := by
  let P := instanceModel hm hO o hf
  let v := P.read A.den
  have he (x : O) : point m (Targets.gather A.bound (jet A.bound F x.val)) A.den = v.val x :=
    ((same_jet hO o x hf A.bound).agree m A.den A.den_le).trans (point_read hm hO o x hf _).symm
  have hn (x : O) : v.val x ≠ 0 := (he x).symm.trans_ne (ht _ x.property)
  have hv : RealChart.Smooth o v.val := v.property
  have hs : RealChart.Smooth o (fun x => (v.val x)⁻¹) :=
    fun x => (hv x).inv (by simpa using hn x)
  let c : Fn o := ⟨fun x => (v.val x)⁻¹,hs⟩
  have hc : P.read A.den * c = 1 :=
    Subtype.ext (funext fun x => mul_inv_cancel₀ (hn x))
  refine ⟨execute P (inputs hO o hg) c A.Y,hw hO o hf hl _ c hc,fun x r => ?_⟩
  exact Recipe.interpret hm hO o x hf hg (b := A.den) (k := A.bound) c
    (by rw [he]) _ (A.cost_le r)

def formula (m : R q → Mat q) (y : Tower n A.bound (R q)) :
    Tower n A.bound (Mat n) →L[ℝ] R q :=
  (sharp m (value n A.bound (R q) y)).comp (A.lower m y)

lemma smooth_formula (hm : Metric m) (y : Tower n A.bound (R q)) (hy : y ∈ A.valid m) :
    ContDiffAt ℝ ∞ (A.formula m) y :=
  (hm.raise.comp (value n A.bound (R q)).contDiff).contDiffAt.clm_comp (A.smooth_lower hm hy)

theorem correct (hm : Metric m) {L : Set (R q)} (hw : A.WorksOn hm L) (hl : MapsTo F O L) (hO : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.valid m) F O) (hg : OnPatch O g) (hs : SymmetricOn O g) (x : O) :
    change m F (fun y => A.formula m (jet A.bound F y) (jet A.bound g y)) x.val = g x.val := by
  obtain ⟨V,hv,he⟩ := A.realize hm hw hl hO x hf ht hg
  have hl (y) : A.formula m (jet A.bound F y) (jet A.bound g y) = raised m F (A.solution m F g) y := by
    simp only [formula,ContinuousLinearMap.comp_apply,value_jet]
    rfl
  simp only [hl]
  funext i j
  rw [← op_eq hm hO hf he (A.smooth_solution hm hf ht hg) x i j,hv]
  exact correct_output hO x hg hs i j

end Plan

namespace Blueprint
variable (A : Blueprint n q)

def Works (hm : Metric m) : Prop :=
  ∀ {U : Set (R n)} {X : R n → R q} (ho : IsOpen U) (x : U) (hx : OnPatch U X)
      (g : SymSlot n → Fn x) (c : Fn x),
    let P := instanceModel hm ho x hx
    P.read A.den * c = 1 → ∀ i j, P.op i j (execute P g c A.Y) = g (Sym2.mk i j)

theorem realize (hm : Metric m) (hw : A.Works hm) (hO : IsOpen O) (o : O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.valid m) F O) (hg : OnPatch O g) :
    ∃ V : Fields o q, (∀ i j, (instanceModel hm hO o hf).op i j V =
      inputs hO o hg (Sym2.mk i j)) ∧ ∀ x : O, ∀ r, A.solution m F g x.val r = (V r).val x :=
  A.toPlan.realize hm (L := univ) (fun ho x hx _ => hw ho x hx) (mapsTo_univ _ _) hO o hf ht hg

theorem correct (hm : Metric m) (hw : A.Works hm) (hO : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.valid m) F O) (hg : OnPatch O g) (hs : SymmetricOn O g) (x : O) :
    change m F (fun y => A.formula m (jet A.bound F y) (jet A.bound g y)) x.val = g x.val :=
  A.toPlan.correct hm (L := univ) (fun ho x hx _ => hw ho x hx) (mapsTo_univ _ _) hO hf ht hg hs x

def solver (hq : 0 < q) (hm : Metric m) (hw : A.Works hm) : Atlas.Solver n A.bound m :=
  ⟨A.valid m,A.formula m,A.opened hm,A.dense_patch hq hm,A.smooth_formula hm,
    fun ho hx ht hg hs x hy => A.correct hm hw ho hx ht hg hs ⟨x,hy⟩⟩

end Blueprint

namespace Certificate
variable (A : Certificate n q)

lemma works (hm : Metric m) : A.blueprint.Works (n := n) hm :=
  fun ho x hx g c => A.inverse (instanceModel hm ho x hx) g c

theorem dense_patch (hq : 0 < q) (hm : Metric m) :
    Atlas.DenseOnPatches (A.blueprint.valid m) :=
  A.blueprint.dense_patch hq hm

theorem realize (hm : Metric m) (hO : IsOpen O) (o : O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.blueprint.valid m) F O) (hg : OnPatch O g) :
    ∃ V : Fields o q, (∀ i j, (instanceModel hm hO o hf).op i j V =
      inputs hO o hg (Sym2.mk i j)) ∧ ∀ x : O, ∀ r, A.blueprint.solution m F g x.val r = (V r).val x :=
  A.blueprint.realize hm (A.works hm) hO o hf ht hg

theorem correct (hm : Metric m) (hO : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.blueprint.valid m) F O) (hg : OnPatch O g) (hs : SymmetricOn O g) (x : O) :
    change m F (fun y => A.blueprint.formula m (jet A.blueprint.bound F y) (jet A.blueprint.bound g y)) x.val = g x.val :=
  A.blueprint.correct hm (A.works hm) hO hf ht hg hs x

theorem solver (hq : 0 < q) : Atlas.Coordinate n q A.blueprint.bound :=
  fun _ hm => ⟨A.blueprint.solver hq hm (A.works hm)⟩

end Certificate

end Gromov.Curved.Conormal.Ambient
end
