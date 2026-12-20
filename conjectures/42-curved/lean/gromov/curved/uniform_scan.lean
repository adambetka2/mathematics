module

public import gromov.curved.uniform_point

@[expose] public section

/-! A positive order map variation keeps the target point and its connection jet fixed. -/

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

def runTest (hO : IsOpen O) (X : Fields o q) (Y : ι → Fields o q) (m : R q → Mat q)
    (f : Pol n q) (w : Params ι × R n) :=
  point m (stream hO (X+vary Y w.1) (retract o w.2)) f

lemma run_smooth (hm : Metric m) (hO : IsOpen O) (X : Fields o q) (Y : ι → Fields o q)
    (f : Pol n q) (u : Params ι) (x : O) :
    ContDiffAt ℝ ∞ (runTest hO X Y m f) (u,x.val) := by
  apply point_smooth (z := fun w : Params ι × R n => stream hO (X+vary Y w.1) (retract o w.2)) hm
  intro t
  have he : (fun w : Params ι × R n => stream hO (X+vary Y w.1) (retract o w.2) t) =
      scan X Y (MvPolynomial.X t) := by
    funext w
    rw [scan,raw_X hO]
    rfl
  rw [he]
  exact scan_smooth hO X Y _ u x

open MvPolynomial in
lemma move_letter (m : R q → Mat q) (z : Stream n q) (t : Universal.Index n q)
    (ht : t.2 ≠ 0) (a : Address n q) :
    HasDerivAt (fun s : ℝ => point m (z + s • Pi.single t 1) (MvPolynomial.X a))
      (point m z (pderiv (.inl t) (MvPolynomial.X a))) 0 := by
  classical
  rcases a with w|⟨g,b⟩
  · simp only [point,eval_X,letter,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pderiv_X]
    simpa [Pi.single_apply,apply_ite] using
      (((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single t 1 : Stream n q) w)).const_add (z w))
  · have he (s : ℝ) (r : Fin q) : (z + s • Pi.single t 1 : Stream n q) (r,0) = z (r,0) := by
      have hh : (r,(0:MI n)) ≠ t := fun h => ht (congrArg Prod.snd h.symm)
      simp [hh]
    simp only [point,eval_X,letter,pderiv_X,he]
    simpa [Pi.single_apply] using
      hasDerivAt_const (0:ℝ) (atTarget m g b (fun r => z (r,0)))

lemma move (m : R q → Mat q) (z : Stream n q) (t : Universal.Index n q)
    (ht : t.2 ≠ 0) (f : Pol n q) :
    HasDerivAt (fun s : ℝ => point m (z + s • Pi.single t 1) f)
      (point m z (diff t f)) 0 := by
  unfold diff
  induction f using MvPolynomial.induction_on with
  | C a => simpa [point] using hasDerivAt_const (0:ℝ) a
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f a hf =>
    have hh := hf.mul (move_letter m z t ht a)
    simp only [zero_smul,add_zero] at hh
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add]
    rw [add_comm,mul_comm (point m z (MvPolynomial.X a))]
    exact hh

lemma run_d (hm : Metric m) (X : Fields o q) (u : Params ι) (f : Pol n q)
    (hf : depth f ≤ k) (t : Universal.Index n q) (ht : t.2 ≠ 0)
    (hv : Same k (stream hO (vary Y v) x) (Pi.single t 1)) :
    fderiv ℝ (runTest hO X Y m f) (u,x.val) (v,0) =
      point m (stream hO (X+vary Y u) x) (diff t f) := by
  let z := stream hO (X+vary Y u) x
  have hh := ((run_smooth hm hO X Y f u x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Gromov.Curved.line (u,x.val) (v,(0:R n))) (by simp)
  have he (s : ℝ) : runTest hO X Y m f ((u,x.val) + s • (v,0)) =
      point m (z + s • Pi.single t 1) f := by
    simp only [runTest,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,
      add_zero,retract_val]
    refine Same.agree (k := k) ?_ _ _ hf
    intro w hw
    simp only [z,stream,map_add,map_smul,Pi.add_apply,Pi.smul_apply,add_assoc]
    rw [← hv w hw]
    rfl
  simp only [Function.comp_def,he] at hh
  exact hh.unique (move m z t ht f)

end Gromov.Curved.Conormal.Ambient
end
