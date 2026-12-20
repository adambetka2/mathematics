module

public import gromov.rigidity.smooth

@[expose] public section

/-! On a convex patch the matrix and translation are constant, so a single Euclidean motion suffices. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open MvPolynomial Gromov.Theory Gromov.Curved.Conormal
namespace Paired
variable {n q : ℕ}

open Matrix Gromov.Targets Gromov.Jets.RealChart
open scoped ContDiff
variable {O : Set (R n)} (hO : IsOpen O) (p : O)
    {X Y : R n → R q} (hX : OnPatch O X) (hY : OnPatch O Y)

lemma frozen (hc : Convex ℝ O) (f : Fn p)
    (hd : ∀ i, differentiate hO p i f = 0) (z : O) : atPt p z f = atPt p p f := by
  let v : R n → ℝ := fun x => f.val (retract p x)
  have he : DifferentiableOn ℝ v O :=
    fun x hx => (((show Smooth p f.val from f.property) ⟨x,hx⟩).differentiableAt
      (by simp)).differentiableWithinAt
  have hh (x : R n) (hx : x ∈ O) : fderivWithin ℝ v O x = 0 := by
    rw [fderivWithin_of_isOpen hO hx]
    have hz (i) : fderiv ℝ v x (basisVector i) = 0 :=
      congrArg (fun y : Fn p => y.val ⟨x,hx⟩) (hd i)
    ext w
    rw [← basis_sum w]
    simp [map_sum,hz]
  change f.val z = f.val p
  simpa only [v,retract_val] using
    hc.is_const_of_fderivWithin_eq_zero he hh z.property p.property

lemma original (z : O) (f : Universal.RingX n q) :
    atPt p z (both hO p hX hY (side false f)) = raw (fields hO p hX) z f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [side,both,raw,evaluate]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X f t hf =>
    rcases t with ⟨r,a⟩
    simp only [map_mul,hf]
    rw [side,rename_X]
    rw [show MvPolynomial.X (false,r,a) = stream false r a from rfl, left]
    exact congrArg (raw (fields hO p hX) z f * ·) (model_eval hO (fun r y => X y.val r)
      (fun r => (fields hO p hX r).property) (MvPolynomial.X (r,a)) z)

lemma invertible (a : Orders n q)
    (h : ∀ z, raw (fields hO p hX) z a.det ≠ 0) :
    IsUnit (a.matrix (jets hO p hX)).det := by
  obtain ⟨c,hc⟩ := reciprocal hO (fun r y => X y.val r)
    (fun r => (fields hO p hX r).property) a.det h
  let m := model hO (fun r y => X y.val r) (fun r => (fields hO p hX r).property)
  change m.ev.toRingHom (Matrix.det _) * c = 1 at hc
  rw [RingHom.map_det] at hc
  exact ⟨⟨_, c, hc, (mul_comm _ _).trans hc⟩, rfl⟩

include hX hY hO p in
theorem patch (hc : Convex ℝ O) (h : IsometricOn O X Y)
    {f : Universal.RingX n q} (hf : Qualified f) (hn : Fits O X f (Universal.Expr.weight f)) :
    ∃ (B : Matrix (Fin q) (Fin q) ℝ) (c : R q), Bᵀ * B = 1 ∧
      ∀ z ∈ O, Y z = B *ᵥ X z + c := by
  obtain ⟨a,ha⟩ := hf
  have hw (z : O) : raw (fields hO p hX) z a.det ≠ 0 ∧
      ∀ r j, atPt p z (both hO p hX hY (change q (a.a r) (a.tag j))) = 0 := by
    let e := (atPt p z).comp (both hO p hX hY)
    have he : relations n q ≤ RingHom.ker e.toRingHom := by
      intro g hg
      change atPt p z (both hO p hX hY g) = 0
      rw [show both hO p hX hY g = 0 from respects hO p hX hY h hg,map_zero]
    rw [← original hO p hX hY]
    exact ha e he ((original hO p hX hY z f).trans_ne ((fits_iff hO p hX f le_rfl).mp hn z))
  have hg (r j) : gram (jets hO p hY) (a.a r) (a.tag j) =
      gram (jets hO p hX) (a.a r) (a.tag j) := by
    apply sub_eq_zero.mp
    rw [← difference]
    exact Subtype.ext (funext fun z => (hw z).2 _ _)
  obtain ⟨B,c,hB,hb,hd,he⟩ := motion a _ _ (differentiate hO p)
    (invertible hO p hX a (fun z => (hw z).1)) hg (follows hO p hX) (follows hO p hY)
  refine ⟨B.map (atPt p p), fun r => atPt p p (c r), ?_, fun z hz => ?_⟩
  · have hm := congrArg (fun A : Matrix (Fin q) (Fin q) (Fn p) => A.map (atPt p p)) hB
    rw [Matrix.map_mul] at hm
    refine hm.trans ?_
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  · let w : O := ⟨z,hz⟩
    funext r
    have hm := congrArg (atPt p w) (congrFun he r)
    simp only [col,Pi.add_apply,mulVec,dotProduct,map_add,map_sum,map_mul,value,
      frozen hO p hc (c r) (fun i => hd i r)] at hm
    simp only [Pi.add_apply,mulVec,dotProduct,Matrix.map_apply]
    rw [show Y z r = _ from hm]
    congr 1
    exact Finset.sum_congr rfl fun s _ =>
      congrArg (· * X z s) (frozen hO p hc (B r s) (fun i => hb i r s) w)

end Paired
end Gromov.Rigidity
end
