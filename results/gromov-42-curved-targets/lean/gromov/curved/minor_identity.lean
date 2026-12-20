module

public import gromov.curved.minor_test

@[expose] public section

/-! Index lowering expresses the operator using derivatives of tangent moments and covariant Hessian moments. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {O : Set (R n)} {X W : R n → R q} {m : R q → Mat q} {x : R n}

def moment (X W : R n → R q) (i : Fin n) (x : R n) := dot (D i X x) (W x)

lemma dot_diff (hx : ContDiffAt ℝ ∞ X x) (hw : ContDiffAt ℝ ∞ W x) (i : Fin n) :
    fderiv ℝ (fun y => dot (X y) (W y)) x (basisVector i) =
      dot (D i X x) (W x) + dot (X x) (D i W x) := by
  have hd {Y : R n → R q} (hy : ContDiffAt ℝ ∞ Y x) :
      HasDerivAt (fun t : ℝ => Y (x+t • basisVector i)) (D i Y x) 0 :=
    (hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line _ _) (by simp)
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (apply_component (hd hx) a).mul (apply_component (hd hw) a)
  have hp : ContDiffAt ℝ ∞ (fun y => dot (X y) (W y)) x :=
    ContDiffAt.sum (s := Finset.univ) fun a _ =>
      (contDiffAt_pi.mp hx a).mul (contDiffAt_pi.mp hw a)
  have hm := (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line x (basisVector i)) (by simp)
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at he
  exact hm.unique he

lemma via_moments (hm : Metric m) (hO : IsOpen O) (hx : OnPatch O X) (hw : OnPatch O W)
    (x : O) (i j : Fin n) :
    change m X (raised m X W) x.val i j =
      fderiv ℝ (moment X W i) x.val (basisVector j) +
      fderiv ℝ (moment X W j) x.val (basisVector i) -
      2 * dot (along (kappa m) X x.val (.inr (Sym2.mk i j))) (W x.val) := by
  have hv : OnPatch O (raised m X W) :=
    fun p => (hm.raise.contDiffAt.comp _ (hx p)).clm_apply (hw p)
  have hl : lowered m X (raised m X W) = W := funext fun _ => hm.dual _ _
  rw [normal_form (hm.smooth.differentiable (by simp) _)
    ((hx x).differentiableAt (by simp)) ((hv x).differentiableAt (by simp))
    (hm.sym _),hl,raised,kappa_eq]
  have hi := dot_diff (D_smooth hx i x) (hw x) j
  have hj := dot_diff (D_smooth hx j x) (hw x) i
  have he : D j (D i X) x.val = D i (D j X) x.val := by
    rw [← second_read hO hx x j i,← second_read hO hx x i j,Sym2.eq_swap]
  rw [he] at hi
  have hz : along (kappa m) X x.val (.inr (Sym2.mk i j)) = _ := second_row hm hO hx x i j
  unfold moment
  rw [hi,hj,hz,Curve.add_dot,Targets.variation,Finset.sum_add_distrib]
  change dot (D i X x.val) (D j W x.val) + dot (D j X x.val) (D i W x.val) -
    2 * dot (kappa m (X x.val) (D i X x.val) (D j X x.val)) (W x.val) = _
  ring

lemma dot_finite {ι : Type} [Fintype ι] (u : R q) (w : ι → R q) :
    dot u (∑ i, w i) = ∑ i, dot u (w i) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

def correction (Z : Frame n q) (c : Coords (Aux n q)) (L : R n →L[ℝ] Coords (Aux n q)) :=
  ∑ p : Aux n q, ((2 * c p) • cr Z p.1 p.2.1 (.inl p.2.2) +
    ∑ s : SymSlot n, L (symAxis p.2.2 (.inr s)) p • cr Z p.1 p.2.1 (.inr s))

lemma correction_first (Z : Frame n q) (c : Coords (Aux n q))
    (L : R n →L[ℝ] Coords (Aux n q)) (i : Fin n) :
    dot (Z (.inl i)) (correction Z c L) =
    ∑ p : Aux n q, if i = p.2.2 then 2 * c p * residue Z p.1 p.2.1 else 0 := by
  simp only [correction,dot_finite,Curve.dot_add,Curve.dot_smul,cr_eq]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : i = p.2.2 <;> simp [h]

lemma correction_second (Z : Frame n q) (c : Coords (Aux n q))
    (L : R n →L[ℝ] Coords (Aux n q)) (s : SymSlot n) :
    dot (Z (.inr s)) (correction Z c L) =
    ∑ p : Aux n q, L (symAxis p.2.2 (.inr s)) p * residue Z p.1 p.2.1 := by
  simp [correction,dot_finite,Curve.dot_add,Curve.dot_smul,cr_eq,mul_ite]

end Gromov.Curved.Minor
end
