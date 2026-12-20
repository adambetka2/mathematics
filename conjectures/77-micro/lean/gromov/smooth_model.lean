module

public import gromov.plan
public import gromov.lower

@[expose] public section

/-! Interpretation of the universal inverse by ordinary smooth functions
on a nonempty Euclidean open set, using actual Fréchet derivatives. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Universal MvPolynomial

namespace Gromov.Jets.RealChart

variable {n q : ℕ} {O : Set (Space n)}

def smoothRing (p : O) : Subalgebra ℝ (O → ℝ) where
  carrier := {f | Smooth p f}
  algebraMap_mem' := fun _ _ => contDiffAt_const
  add_mem' := fun {_ _} hf hg x => (hf x).add (hg x)
  mul_mem' := fun {_ _} hf hg x => (hf x).mul (hg x)

abbrev Fn (p : O) := ↥(smoothRing p)

variable (hO : IsOpen O) (p : O)

def differentiate (hO : IsOpen O) (p : O) (i : Fin n) : Derivation ℝ (Fn p) (Fn p) where
  toFun := fun f => ⟨partialD p i f.val, Smooth.partial f.property hO i⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    exact funext ((frame hO p).sum i _ _ f.property g.property)
  map_smul' := by
    intro a f
    apply Subtype.ext
    funext x
    have e := (frame hO p).product i (fun _ => a) f.val
      ((calculus p).const_good a) f.property x
    rw [(calculus p).d_const,Pi.zero_apply,zero_mul,zero_add] at e
    exact e
  map_one_eq_zero' := by
    apply Subtype.ext
    exact (calculus p).d_const i 1
  leibniz' := by
    intro f g
    apply Subtype.ext
    funext x
    have e := (frame hO p).product i _ _ f.property g.property x
    change partialD p i (fun y => f.val y * g.val y) x =
      f.val x * partialD p i g.val x + g.val x * partialD p i f.val x
    rw [add_comm,mul_comm (g.val x)]
    exact e

def functions (hO : IsOpen O) (p : O) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r)) :
    Index n q → Fn p := fun t =>
  ⟨fun x => lift p (X t.1) x t.2, (hX t.1).iter hO (word_exists t.2).choose⟩

def evaluate (p : O) (X : Fin q → O → ℝ) (x : O) : Point n q ℝ :=
  MvPolynomial.aeval (fun t => lift p (X t.1) x t.2)

variable {p} (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))

def model (hO : IsOpen O) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r)) :
    Realization n q (Fn p) where
  ev := MvPolynomial.aeval (functions hO p X hX)
  D := differentiate hO p
  commute := by
    intro i j f
    exact Subtype.ext (Smooth.commute f.property hO i j)
  chain := by
    intro i f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f t hf =>
      obtain ⟨r,a⟩ := t
      have ex : differentiate hO p i (functions hO p X hX (r,a)) =
          functions hO p X hX (r,a+unitMI i) :=
        Subtype.ext (funext ((lift_regular (hX r) hO).deriv i a))
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,hf,aeval_X,ex,map_add,total_X]

lemma model_eval (f : RingX n q) (x : O) :
    ((model hO X hX).ev f).val x = evaluate p X x f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [model,evaluate]
  | add f g hf hg => rw [map_add,map_add]; exact congrArg₂ (· + ·) hf hg
  | mul_X f t hf =>
    rw [map_mul,map_mul]
    have he : ((model hO X hX).ev (MvPolynomial.X t)).val x =
        evaluate p X x (MvPolynomial.X t) := by
      simp only [model,evaluate,aeval_X]
      rfl
    exact congrArg₂ (· * ·) hf he

lemma model_U (r : Fin q) (i : Fin n) (x : O) :
    ((model hO X hX).ev (U r i)).val x = partialD p i (X r) x := by
  rw [model_eval]
  unfold evaluate U
  rw [aeval_X]
  exact lift_first hO (hX r) i x

lemma reciprocal (b : RingX n q) (hb : ∀ x : O, evaluate p X x b ≠ 0) :
    ∃ c : Fn p, (model hO X hX).ev b * c = 1 := by
  let v := (model hO X hX).ev b
  have hn (x : O) : v.val x ≠ 0 := (model_eval hO X hX b x).symm ▸ hb x
  have hv : Smooth p v.val := v.property
  have hc : Smooth p (fun x => (v.val x)⁻¹) := by
    intro x
    exact (hv x).inv (by simpa using hn x)
  refine ⟨⟨fun x => (v.val x)⁻¹,hc⟩,Subtype.ext (funext fun x => ?_)⟩
  exact mul_inv_cancel₀ (hn x)

lemma as_metric (Y : Fin q → Fn p) (s : SymSlot n) (x : O) :
    ((model hO X hX).metric s Y).val x =
      linearMetric p X (fun r => (Y r).val) x s.out.1 s.out.2 := by
  let P := model hO X hX
  let summand (r : Fin q) := P.ev (U r s.out.1) * P.D s.out.2 (Y r) +
    P.ev (U r s.out.2) * P.D s.out.1 (Y r)
  change (smoothRing p).val (∑ r, summand r) x = _
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  change (P.ev (U r s.out.1)).val x * partialD p s.out.2 (Y r).val x +
    (P.ev (U r s.out.2)).val x * partialD p s.out.1 (Y r).val x = _
  simp only [P,model_U]

theorem interpreted (A : Plan.System n q) (b : RingX n q) (hA : Plan.Inverts A b)
    (c : Fn p) (hc : (model hO X hX).ev b * c = 1) (h : SymSlot n → Fn p)
    (x : O) (i j : Fin n) :
    linearMetric p X (fun r => (Plan.solve (model hO X hX) A c h r).val) x i j =
      (h (Sym2.mk i j)).val x := by
  have e := congrArg (fun z : Fn p => z.val x)
    (Plan.right_inverse (model hO X hX) A b hA c hc h (Sym2.mk i j))
  rw [as_metric] at e
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,d⟩ | ⟨a,d⟩
  · rwa [a,d] at e
  · rw [a,d] at e
    rw [← e]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _

end Gromov.Jets.RealChart
end
