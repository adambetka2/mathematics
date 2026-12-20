module

public import gromov.curved.analytic.formula
public import gromov.curved.uniform_solver

@[expose] public section

/-! The finite-order chart solver for all smooth maps whose values
lie in a sufficiently small neighborhood of a real analytic point. The
auxiliary density test imposes no conditions outside the compact piece. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {a : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}
    {o : O} {g : R n → Mat n}

open Ambient (Stream Same stream same_jet)

open Ambient (instanceModel op_eq correct_output)
variable (A : Plan n a)

theorem Plan.realize (hm : Metric m) {L : Set (R q)} (hw : A.WorksOn hm L) (hl : MapsTo F O L) (hO : IsOpen O) (o : O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.valid) F O) (hg : OnPatch O g) :
    ∃ V : Fields o q, (∀ i j, (instanceModel hm hO o hf).op i j V =
      inputs hO o hg (Sym2.mk i j)) ∧ ∀ x : O, ∀ r, A.solution F g x.val r = (V r).val x := by
  let P := instanceModel hm hO o hf
  let B := interpret a hm hO o hf
  let v := B A.den
  have he (x : O) : point a (Targets.gather A.bound (jet A.bound F x.val)) A.den = v.val x :=
    (agree (same_jet hO o x hf A.bound) A.den A.den_le).trans (point_read hm hO o hf x _).symm
  have hn (x : O) : v.val x ≠ 0 := (he x).symm.trans_ne (ht _ x.property)
  have hv : RealChart.Smooth o v.val := v.property
  have hs : RealChart.Smooth o (fun x => (v.val x)⁻¹) :=
    fun x => (hv x).inv (by simpa using hn x)
  let c : Fn o := ⟨fun x => (v.val x)⁻¹,hs⟩
  have hc : B A.den * c = 1 :=
    Subtype.ext (funext fun x => mul_inv_cancel₀ (hn x))
  refine ⟨execute P B (inputs hO o hg) c A.Y,hw hO o hf hl _ c hc,fun x r => ?_⟩
  exact reads hm hO o x hf hg (b := A.den) (k := A.bound) c
    (by rw [he]) _ (A.cost_le r)

def Plan.formula (m : R q → Mat q) (y : Tower n A.bound (R q)) :
    Tower n A.bound (Mat n) →L[ℝ] R q :=
  (sharp m (value n A.bound (R q) y)).comp (A.lower y)

lemma Plan.smooth_formula (hm : Metric m) (y : Tower n A.bound (R q)) (hy : y ∈ A.valid) :
    ContDiffAt ℝ ∞ (A.formula m) y :=
  (hm.raise.comp (value n A.bound (R q)).contDiff).contDiffAt.clm_comp (A.smooth_lower hy)

theorem Plan.correct (hm : Metric m) {L : Set (R q)} (hw : A.WorksOn hm L) (hl : MapsTo F O L) (hO : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (A.valid) F O) (hg : OnPatch O g) (hs : SymmetricOn O g) (x : O) :
    change m F (fun y => A.formula m (jet A.bound F y) (jet A.bound g y)) x.val = g x.val := by
  obtain ⟨V,hv,he⟩ := A.realize hm hw hl hO x hf ht hg
  have hl (y) : A.formula m (jet A.bound F y) (jet A.bound g y) = raised m F (A.solution F g) y := by
    simp only [Plan.formula,ContinuousLinearMap.comp_apply,value_jet]
    rfl
  simp only [hl]
  funext i j
  rw [← op_eq hm hO hf he (A.smooth_solution hf ht hg) x i j,hv]
  exact correct_output hO x hg hs i j

lemma Plan.open_over {L : Set (R q)} (hl : IsClosed L) : IsOpen (A.validOver L) := by
  have he : A.validOver L = (value n A.bound (R q) ⁻¹' L)ᶜ ∪ A.valid := by
    ext z
    simp [Plan.validOver]
    tauto
  rw [he]
  exact ((hl.preimage (value n A.bound (R q)).continuous).isOpen_compl).union A.opened

def Plan.solver (hq : 0 < q) (hm : Metric m) {W L : Set (R q)}
    (hw : A.WorksOn hm W) (ho : IsOpen W) (hl : IsClosed L) (hle : L ⊆ W)
    (hc : ∀ y ∈ W, Covered A.den A.G y) : Atlas.ChartSolver n A.bound m L where
  test := A.valid ∩ (value n A.bound (R q) ⁻¹' W)
  op := A.formula m
  opened := A.opened.inter (ho.preimage (value n A.bound (R q)).continuous)
  dense := ⟨A.validOver L,A.open_over hl,A.dense_over hq L (fun _ hy => hc _ (hle hy)),
    fun _ hz h => ⟨hz h,hle h⟩⟩
  smooth _ h := A.smooth_formula hm _ h.1
  solves := by
    intro U X g hu hx ht hg hs x hy
    refine A.correct hm hw ?_ hu hx (fun y h => (ht y h).1) hg hs ⟨x,hy⟩
    intro z hz
    have hh := (ht z hz).2
    rwa [mem_preimage,value_jet] at hh

theorem chart (hn : 0 < n) (hq : slots n < q) (hm : Metric m) (ha : AnalyticAt ℝ m a) :
    ∃ (W : Set (R q)) (k : ℕ), IsOpen W ∧ a ∈ W ∧
      ∀ L ⊆ W, IsClosed L → Nonempty (Atlas.ChartSolver n k m L) := by
  obtain ⟨W,A,ho,ha,hc,hw⟩ := plan_near hn hq hm ha
  exact ⟨W,A.bound,ho,ha,fun L hle hl => ⟨A.solver (by omega) hm hw ho hl hle hc⟩⟩

end Gromov.Curved.Conormal.Analytic
