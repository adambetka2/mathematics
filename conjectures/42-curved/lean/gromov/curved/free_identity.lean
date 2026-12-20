module

public import gromov.curved.christoffel
public import gromov.curved.frame_density

@[expose] public section

/-! The covariant normal equations on a chart imply the linearized metric equation. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

variable {O : Set (R n)} {X W : R n → R q} {h : R q → Mat q}

def D (i : Fin n) (X : R n → R q) (x : R n) := fderiv ℝ X x (basisVector i)

lemma D_smooth (hx : OnPatch O X) (i : Fin n) : OnPatch O (D i X) :=
  fun x => ((hx x).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma first_read (hO : IsOpen O) (hx : OnPatch O X) (x : O) (i : Fin n) :
    read n q (jet 2 X x.val) (some (.inl i)) = D i X x.val := by
  rw [present hO x x hx]
  funext r
  rw [pack,sample_apply,code,lift_first hO (fields hO x hx r).property]
  exact partial_eq hO x x hx i r

lemma second_read (hO : IsOpen O) (hx : OnPatch O X) (x : O) (i j : Fin n) :
    read n q (jet 2 X x.val) (some (.inr (Sym2.mk i j))) = D i (D j X) x.val := by
  rw [present hO x x hx]
  funext r
  let z := fields hO x hx r
  have he : (fun y : O => lift x z.val y (unitMI j)) = fun y : O => D j X y.val r :=
    funext fun y => (lift_first hO z.property j y).trans (partial_eq hO x y hx j r)
  rw [pack,sample_apply,code,← (double_slot i j _).mpr rfl]
  refine Eq.trans ((lift_regular z.property hO).deriv i (unitMI j) x).symm ?_
  change partialD x i (fun y : O => lift x z.val y (unitMI j)) x = _
  rw [he]
  exact partial_eq hO x x (D_smooth hx j) i r

lemma first_row (hO : IsOpen O) (hx : OnPatch O X) (x : O) (h : R q → Mat q) (i : Fin n) :
    frame (kappa h) (read n q (jet 2 X x.val)) (.inl i) = D i X x.val :=
  first_read hO hx x i

lemma second_row (m : Metric h) (hO : IsOpen O) (hx : OnPatch O X) (x : O) (i j : Fin n) :
    frame (kappa h) (read n q (jet 2 X x.val)) (.inr (Sym2.mk i j)) =
      D i (D j X) x.val + kappa h (X x.val) (D i X x.val) (D j X x.val) := by
  have he : read n q (jet 2 X x.val) none = X x.val := value_jet X x.val 2
  rw [frame,second_read hO hx x,he,first_read hO hx x,first_read hO hx x]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,kappa_symm m]

lemma normal_derivative (hO : IsOpen O) (hx : OnPatch O X) (hw : OnPatch O W)
    (hz : ∀ x ∈ O, dot (X x) (W x) = 0) (x : O) (i : Fin n) :
    dot (D i X x.val) (W x.val) + dot (X x.val) (D i W x.val) = 0 := by
  have hd {Y : R n → R q} (hy : OnPatch O Y) :
      HasDerivAt (fun t : ℝ => Y (x.val+t • basisVector i)) (D i Y x.val) 0 :=
    ((hy x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line _ _) (by simp)
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (apply_component (hd hx) a).mul (apply_component (hd hw) a)
  have hm : ∀ᶠ t : ℝ in 𝓝 0, x.val + t • basisVector i ∈ O :=
    (line x.val (basisVector i)).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simp))
  have hc : HasDerivAt (fun t : ℝ => dot (X (x.val+t • basisVector i))
      (W (x.val+t • basisVector i))) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hm.mono fun _ ht => hz _ ht)
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at he
  exact he.unique hc

def raised (h : R q → Mat q) (X W : R n → R q) (x : R n) := sharp h (X x) (W x)

lemma identity (m : Metric h) (hO : IsOpen O) (hx : OnPatch O X) (hw : OnPatch O W)
    (hz : ∀ x ∈ O, ∀ i, dot (D i X x) (W x) = 0) (x : O) (i j : Fin n) :
    change h X (raised h X W) x.val i j = -2 *
      dot (frame (kappa h) (read n q (jet 2 X x.val)) (.inr (Sym2.mk i j))) (W x.val) := by
  have hv : OnPatch O (raised h X W) :=
    fun p => (m.raise.contDiffAt.comp _ (hx p)).clm_apply (hw p)
  have hl : lowered h X (raised h X W) = W := funext fun _ => m.dual _ _
  rw [normal_form (m.smooth.differentiable (by simp) _)
    ((hx x).differentiableAt (by simp)) ((hv x).differentiableAt (by simp))
    (m.sym _),hl,raised,kappa_eq,second_row m hO hx x,Curve.add_dot]
  have hi := normal_derivative hO (D_smooth hx i) hw (fun y hy => hz y hy i) x j
  have hj := normal_derivative hO (D_smooth hx j) hw (fun y hy => hz y hy j) x i
  have he : D j (D i X) x.val = D i (D j X) x.val := by
    rw [← second_read hO hx x j i,← second_read hO hx x i j,Sym2.eq_swap]
  rw [he] at hi
  rw [Targets.variation,Finset.sum_add_distrib]
  change dot (D i X x.val) (D j W x.val) + dot (D j X x.val) (D i W x.val) -
    2 * dot (kappa h (X x.val) (D i X x.val) (D j X x.val)) (W x.val) = _
  linear_combination hi + hj

end Gromov.Curved.FreeMap
end
