module

public import gromov.curved.uniform_bounds

@[expose] public section

/-! Each exceptional jet lies on a regular zero set of codimension n+1 in parameter and position. Project the finite union to avoid all failures at once. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


variable {ι : Type} [Fintype ι] {hO : IsOpen O} {X : Fields o q}
    {Y : ι → Fields o q} {u v : Params ι} {x : O}

def Free (k : ℕ) (hO : IsOpen O) (Y : ι → Fields o q) :=
  ∀ (x : O) (w : Stream n q), ∃ v, Same k (stream hO (vary Y v) x) w

def Piece.jac (t : Piece n q) (p : Pol n q →+* ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => p (diff (t.t j) (t.f i))

lemma Piece.regular_matrix (t : Piece n q) (p : Pol n q →+* ℝ)
    (ht : t.holds (RingHom.ker p)) : (t.jac p).det ≠ 0 := by
  have hh : (t.jac p).IsLowerTriangular := fun i j h => ht.2 i j h
  exact hh.det_ne_zero_iff.mpr fun i => (ht.1 i).2

namespace Plan
variable (A : Plan n q)

def test (hO : IsOpen O) (X : Fields o q) (Y : ι → Fields o q) (m : R q → Mat q)
    (t : ↥A.G) (w : Params ι × R n) (i : Fin (n+1)) :=
  runTest hO X Y m (t.val.f i) w

lemma regular (hm : Metric m) (hy : Free A.bound hO Y) (t : ↥A.G)
    (ht : t.val.holds (RingHom.ker (point m (stream hO (X+vary Y u) x)))) :
    (u,x.val) ∈ Avoid.regular (A.test hO X Y m t) := by
  let L := fun i => fderiv ℝ (runTest hO X Y m (t.val.f i)) (u,x.val)
  refine ⟨funext (fun i => ?_),ContinuousLinearMap.pi L,?_,?_⟩
  · simp only [test,runTest,retract_val]
    exact (ht.1 i).1
  · apply hasStrictFDerivAt_pi.mpr
    intro i
    have hh := run_smooth hm hO X Y (t.val.f i) u x
    exact hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
  · choose v hv using fun j => hy x (Pi.single (t.val.t j) 1)
    let B := t.val.jac (point m (stream hO (X+vary Y u) x))
    have hs : Function.Surjective B.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr
        (isUnit_iff_ne_zero.mpr (t.val.regular_matrix _ ht)))
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨c,rfl⟩ := hs y
    refine ⟨∑ j, c j • (v j,(0:R n)),funext fun i => ?_⟩
    change L i (∑ j, c j • (v j,(0:R n))) = ∑ j, B i j * c j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * c j) (run_d hm X u _ (A.test_le t i) _ (t.val.pos j) (hv j))

lemma dense_if (hm : Metric m) (hy : Free A.bound hO Y) (hp : 0 < Module.finrank ℝ (Params ι))
    (X : Fields o q) (H : Stream n q → Prop)
    (hc : ∀ z, H z → point m z A.den = 0 →
      ∃ t ∈ A.G, t.holds (RingHom.ker (point m z))) :
    Dense {u | ∀ x : O, H (stream hO (X+vary Y u) x) → point m (stream hO (X+vary Y u) x) A.den ≠ 0} := by
  let S : Set (Params ι × R n) :=
    {w | ∃ x : O, w.2 = x.val ∧ H (stream hO (X+vary Y w.1) x) ∧ point m (stream hO (X+vary Y w.1) x) A.den = 0}
  have he : ∀ w ∈ S, ∃ t, w ∈ Avoid.regular (A.test hO X Y m t) := by
    rintro ⟨u,y⟩ ⟨x,hy',hh',hx⟩
    change y = x.val at hy'
    subst y
    obtain ⟨t,ht,hh⟩ := hc _ hh' hx
    exact ⟨⟨t,ht⟩,A.regular hm hy ⟨t,ht⟩ hh⟩
  apply (Avoid.simultaneous hp S _ he).mono
  intro u hu x hh hx
  exact hu x.val ⟨x,rfl,hh,hx⟩

def validOver (m : R q → Mat q) (L : Set (R q)) : Set (Tower n A.bound (R q)) :=
  {z | value n A.bound (R q) z ∈ L → z ∈ A.valid m}

def origin (z : Stream n q) : R q := fun i => z (i,0)

lemma starts (ho : IsOpen O) (o x : O) (hf : OnPatch O F) :
    origin (stream ho (fields ho o hf) x) = F x.val := by
  funext r
  rw [origin,stream,sample_apply,lift_zero (fields ho o hf r).property ho]
  rfl

theorem dense_over (hq : 0 < q) (hm : Metric m) (L : Set (R q))
    (hc : ∀ z, origin z ∈ L → point m z A.den = 0 →
      ∃ t ∈ A.G, t.holds (RingHom.ker (point m z))) :
    Atlas.DenseOnPatches (A.validOver m L) := by
  intro O ho o F hF
  let I := Poly.indices n q A.bound
  obtain ⟨B,hB⟩ := Poly.prescribe_family ho o I
  have hr : Free A.bound ho B := by
    intro x w
    obtain ⟨v,hv⟩ := hB x w
    exact ⟨v,fun t ht => hv t (Poly.included.mpr ht)⟩
  have hp : 0 < Module.finrank ℝ (Params ↥I) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0,hq⟩,0),Poly.included.mpr (by simp [deg])⟩⟩
  let V := fun i y r => (B i r).val (retract o y)
  have hv : ∀ i, OnPatch O (V i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth o _ from (B i r).property) x
  let X := fields ho o hF
  refine ⟨↥I,inferInstance,V,hv,?_⟩
  apply (dense_if A hm hr hp X (fun z => origin z ∈ L) hc).mono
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
  have hy'' := starts ho o ⟨y,hy⟩ ha
  rw [eq] at hs hy''
  exact (hs.agree m A.den A.den_le).trans_ne (hu ⟨y,hy⟩ (hy''.symm ▸ hy'))

end Plan

namespace Blueprint

theorem dense_patch (A : Blueprint n q) (hq : 0 < q) (hm : Metric m) :
    Atlas.DenseOnPatches (A.valid m) := by
  have he : A.validOver m univ = A.valid m := by ext; simp [Plan.validOver]
  rw [← he]
  exact A.dense_over hq hm univ fun _ _ => A.cover _

end Blueprint

end Gromov.Curved.Conormal.Ambient
end
