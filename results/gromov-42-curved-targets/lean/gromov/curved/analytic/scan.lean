module

public import gromov.curved.analytic.bounds

@[expose] public section

/-! Moving one derivative of positive order keeps the base point
fixed. Thus the usual polynomial partials give the actual variations. -/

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

def runTest (hO : IsOpen O) (X : Fields o q) (Y : ι → Fields o q)
    (f : Poly n a) (w : Params ι × R n) :=
  point a (stream hO (X+vary Y w.1) (retract o w.2)) f

lemma run_smooth (hO : IsOpen O) (X : Fields o q) (Y : ι → Fields o q)
    (f : Poly n a) (u : Params ι) (x : O) :
    ContDiffAt ℝ ∞ (runTest hO X Y f) (u,x.val) := by
  apply point_smooth (z := fun w : Params ι × R n => stream hO (X+vary Y w.1) (retract o w.2))
  intro t
  have he : (fun w : Params ι × R n => stream hO (X+vary Y w.1) (retract o w.2) t) =
      scan X Y (MvPolynomial.X t) := by
    funext w
    rw [scan,raw_X hO]
    rfl
  rw [he]
  exact scan_smooth hO X Y _ u x

open MvPolynomial

lemma move_X (a : R q) (z : Stream n q) (t w : Universal.Index n q) :
    HasDerivAt (fun s : ℝ => point a (z + s • Pi.single t 1) (MvPolynomial.X w))
      (point a z (pderiv t (MvPolynomial.X w))) 0 := by
  classical
  simp only [point_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pderiv_X]
  simpa [Pi.single_apply,apply_ite] using
    (((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single t 1 : Stream n q) w)).const_add (z w))

lemma move (z : Stream n q) (t : Universal.Index n q)
    (ht : t.2 ≠ 0) (f : Poly n a) :
    HasDerivAt (fun s : ℝ => point a (z + s • Pi.single t 1) f)
      (point a z (pderiv t f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C u =>
    have he (s : ℝ) (r : Fin q) : (z + s • Pi.single t 1 : Stream n q) (r,0) = z (r,0) := by
      have hh : (r,(0:MI n)) ≠ t := fun h => ht (congrArg Prod.snd h.symm)
      simp [hh]
    simpa [point_C,he] using hasDerivAt_const (0:ℝ) (u.val (fun r => z (r,0)))
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f w hf =>
    have hh := hf.mul (move_X a z t w)
    simp only [zero_smul,add_zero] at hh
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add]
    rw [add_comm,mul_comm (point a z (MvPolynomial.X w))]
    exact hh

lemma run_d (X : Fields o q) (u : Params ι) (f : Poly n a)
    (hf : depth f ≤ k) (t : Universal.Index n q) (ht : t.2 ≠ 0)
    (hv : Same k (stream hO (vary Y v) x) (Pi.single t 1)) :
    fderiv ℝ (runTest hO X Y f) (u,x.val) (v,0) =
      point a (stream hO (X+vary Y u) x) (pderiv t f) := by
  let z := stream hO (X+vary Y u) x
  have hh := ((run_smooth hO X Y f u x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Gromov.Curved.line (u,x.val) (v,(0:R n))) (by simp)
  have he (s : ℝ) : runTest hO X Y f ((u,x.val) + s • (v,0)) =
      point a (z + s • Pi.single t 1) f := by
    simp only [runTest,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,
      add_zero,retract_val]
    refine agree (k := k) ?_ _ hf
    intro w hw
    simp only [z,stream,map_add,map_smul,Pi.add_apply,Pi.smul_apply,add_assoc]
    rw [← hv w hw]
    rfl
  simp only [Function.comp_def,he] at hh
  exact hh.unique (move z t ht f)

end Gromov.Curved.Conormal.Analytic
