module

public import gromov.rigidity.matrix
public import gromov.rigidity.certificate
public import gromov.curved.source

@[expose] public section

/-! Evaluate the differential ideal on two actual smooth maps with equal first fundamental forms. -/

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

def jets (hX : OnPatch O X) : Theory.Stream n q (Fn p) :=
  fun r a => (model hO (fun r y => X y.val r) (fun r => (fields hO p hX r).property)).ev
    (MvPolynomial.X (r,a))

lemma follows : Follows (jets hO p hX) (differentiate hO p) := by
  intro i r a
  let m := model hO (fun r y => X y.val r) (fun r => (fields hO p hX r).property)
  change m.D i (m.ev (MvPolynomial.X (r,a))) = _
  rw [m.chain, Universal.total_X]
  rfl

def atPt (z : O) : Fn p →ₐ[ℝ] ℝ where
  toFun := fun f => f.val z
  map_zero' := rfl
  map_one' := rfl
  map_mul' := by intros; rfl
  map_add' := by intros; rfl
  commutes' := by intros; rfl

lemma first (z : O) (r : Fin q) (i : Fin n) :
    atPt p z (jets hO p hX r (unitMI i)) = fderiv ℝ X z.val (basisVector i) r :=
  (model_U hO (fun r y => X y.val r) (fun r => (fields hO p hX r).property) r i z).trans
    (partial_eq hO p z hX i r)

lemma value (z : O) (r : Fin q) : atPt p z (jets hO p hX r 0) = X z.val r := by
  simp only [jets,model,aeval_X]
  exact lift_zero (fields hO p hX r).property hO z

def both (hX : OnPatch O X) (hY : OnPatch O Y) : Pol n q →ₐ[ℝ] Fn p :=
  aeval fun t => if t.1 then jets hO p hY t.2.1 t.2.2 else jets hO p hX t.2.1 t.2.2

lemma left (r : Fin q) (a : MI n) :
    both hO p hX hY (stream false r a) = jets hO p hX r a := by
  simp [both,stream]

lemma right (r : Fin q) (a : MI n) :
    both hO p hX hY (stream true r a) = jets hO p hY r a := by
  simp [both,stream]

lemma horizontal (i : Fin n) (f : Pol n q) :
    both hO p hX hY (D q i f) = differentiate hO p i (both hO p hX hY f) := by
  have hw (t : Addr n q) :
      both hO p hX hY (D q i (MvPolynomial.X t)) =
      differentiate hO p i (both hO p hX hY (MvPolynomial.X t)) := by
    obtain ⟨j,r,a⟩ := t
    change both hO p hX hY (rise q i (stream j r a)) =
      differentiate hO p i (both hO p hX hY (stream j r a))
    rw [shift]
    cases j
    · rw [left,left,follows hO p hX i r a]
    · rw [right,right,follows hO p hY i r a]
  induction f using MvPolynomial.induction_on with
  | C a => simp [D,rise,both]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f t hf => simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hf,hw t]

def IsometricOn (O : Set (R n)) (X Y : R n → R q) :=
  ∀ x ∈ O, ∀ i j, (∑ r, fderiv ℝ Y x (basisVector i) r * fderiv ℝ Y x (basisVector j) r) =
    ∑ r, fderiv ℝ X x (basisVector i) r * fderiv ℝ X x (basisVector j) r

lemma difference (a b : MI n) :
    both hO p hX hY (change q a b) =
    gram (jets hO p hY) a b - gram (jets hO p hX) a b := by
  simp only [change,gram,map_sub,map_sum,map_mul,left,right]

lemma respects (h : IsometricOn O X Y) :
    relations n q ≤ RingHom.ker (both hO p hX hY).toRingHom := by
  intro f hf
  change Consequence f at hf
  change both hO p hX hY f = 0
  induction hf with
  | metric i j =>
    rw [difference,sub_eq_zero]
    apply Subtype.ext
    funext z
    change atPt p z _ = atPt p z _
    simp only [gram,map_sum,map_mul,first,h z z.property]
  | zero => exact map_zero _
  | add _ _ h g => rw [map_add,h,g,add_zero]
  | mul _ _ h => rw [map_mul,h,mul_zero]
  | deriv i _ h => rw [horizontal,h,map_zero]

end Paired
end Gromov.Rigidity
end
