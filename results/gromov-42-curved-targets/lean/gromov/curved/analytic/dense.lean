module

public import gromov.curved.analytic.scan

@[expose] public section

/-! Each exceptional portion is contained in the regular locus of
a system of n+1 equations. Project away the source coordinates to obtain
density for the whole patch. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {a : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}
    {o : O} {g : R n → Mat n}

open Ambient (Stream Same stream same_jet)

variable {ι : Type} [Fintype ι] {hO : IsOpen O} {X : Fields o q}
    {Y : ι → Fields o q} {u v : Params ι} {x : O}

open Ambient (Free)
open MvPolynomial

def jac (t : Check n a) (p : Poly n a →+* ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => p (pderiv (t.t j) (t.f i))

lemma regular_matrix (t : Check n a) (p : Poly n a →+* ℝ)
    (ht : t.holds (RingHom.ker p)) : (jac t p).det ≠ 0 := by
  have hh : (jac t p).IsLowerTriangular := fun i j h => ht.2 i j h
  exact hh.det_ne_zero_iff.mpr fun i => (ht.1 i).2

variable (A : Plan n a)

def Plan.test (hO : IsOpen O) (X : Fields o q) (Y : ι → Fields o q)
    (t : ↥A.G) (w : Params ι × R n) (i : Fin (n+1)) :=
  runTest hO X Y (t.val.f i) w

lemma Plan.regular (hy : Free A.bound hO Y) (t : ↥A.G)
    (ht : t.val.holds (RingHom.ker (point a (stream hO (X+vary Y u) x)))) :
    (u,x.val) ∈ Avoid.regular (A.test hO X Y t) := by
  let L := fun i => fderiv ℝ (runTest hO X Y (t.val.f i)) (u,x.val)
  refine ⟨funext (fun i => ?_),ContinuousLinearMap.pi L,?_,?_⟩
  · simp only [Plan.test,runTest,retract_val]
    exact (ht.1 i).1
  · apply hasStrictFDerivAt_pi.mpr
    intro i
    have hh := run_smooth hO X Y (t.val.f i) u x
    exact hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
  · choose v hv using fun j => hy x (Pi.single (t.val.t j) 1)
    let B := jac t.val (point a (stream hO (X+vary Y u) x))
    have hs : Function.Surjective B.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr
        (isUnit_iff_ne_zero.mpr (regular_matrix t.val _ ht)))
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨c,rfl⟩ := hs y
    refine ⟨∑ j, c j • (v j,(0:R n)),funext fun i => ?_⟩
    change L i (∑ j, c j • (v j,(0:R n))) = ∑ j, B i j * c j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * c j) (run_d X u _ (A.test_le t i) _ (t.val.pos j) (hv j))

lemma Plan.dense_if (hy : Free A.bound hO Y) (hp : 0 < Module.finrank ℝ (Params ι))
    (X : Fields o q) (H : Stream n q → Prop)
    (hc : ∀ z, H z → point a z A.den = 0 →
      ∃ t ∈ A.G, t.holds (RingHom.ker (point a z))) :
    Dense {u | ∀ x : O, H (stream hO (X+vary Y u) x) → point a (stream hO (X+vary Y u) x) A.den ≠ 0} := by
  let S : Set (Params ι × R n) :=
    {w | ∃ x : O, w.2 = x.val ∧ H (stream hO (X+vary Y w.1) x) ∧ point a (stream hO (X+vary Y w.1) x) A.den = 0}
  have he : ∀ w ∈ S, ∃ t, w ∈ Avoid.regular (A.test hO X Y t) := by
    rintro ⟨u,y⟩ ⟨x,hy',hh',hx⟩
    change y = x.val at hy'
    subst y
    obtain ⟨t,ht,hh⟩ := hc _ hh' hx
    exact ⟨⟨t,ht⟩,A.regular hy ⟨t,ht⟩ hh⟩
  apply (Avoid.simultaneous hp S _ he).mono
  intro u hu x hh hx
  exact hu x.val ⟨x,rfl,hh,hx⟩

def Plan.validOver (L : Set (R q)) : Set (Tower n A.bound (R q)) :=
  {z | value n A.bound (R q) z ∈ L → z ∈ A.valid}

theorem Plan.dense_over (hq : 0 < q) (L : Set (R q))
    (hc : ∀ y ∈ L, Covered A.den A.G y) :
    Atlas.DenseOnPatches (A.validOver L) := by
  intro O ho o F hF
  let I := Curved.Poly.indices n q A.bound
  obtain ⟨B,hB⟩ := Curved.Poly.prescribe_family ho o I
  have hr : Free A.bound ho B := by
    intro x w
    obtain ⟨v,hv⟩ := hB x w
    exact ⟨v,fun t ht => hv t (Curved.Poly.included.mpr ht)⟩
  have hp : 0 < Module.finrank ℝ (Params ↥I) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0,hq⟩,0),Curved.Poly.included.mpr (by simp [deg])⟩⟩
  let V := fun i y r => (B i r).val (retract o y)
  have hv : ∀ i, OnPatch O (V i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth o _ from (B i r).property) x
  let X := fields ho o hF
  refine ⟨↥I,inferInstance,V,hv,?_⟩
  apply (A.dense_if hr hp X (fun z => Ambient.Plan.origin z ∈ L)
    (fun z h => hc _ h z rfl)).mono
  intro u hu y hy
  have ha := addFamily_onPatch hF hv u
  have eq : fields ho o ha = X + vary B u := by
    funext r
    apply Subtype.ext
    funext x
    change (F x.val + ∑ i, u i • V i x.val) r =
      F x.val r + (smoothRing o).val (vary B u r) x
    simp [V,vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum]
  have hs := same_jet ho o ⟨y,hy⟩ ha A.bound
  intro hy'
  rw [value_jet] at hy'
  have hy'' := Ambient.Plan.starts ho o ⟨y,hy⟩ ha
  rw [eq] at hs hy''
  exact (agree hs A.den A.den_le).trans_ne (hu ⟨y,hy⟩ (hy''.symm ▸ hy'))

end Gromov.Curved.Conormal.Analytic
