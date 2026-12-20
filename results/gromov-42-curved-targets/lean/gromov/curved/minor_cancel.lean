module

public import gromov.curved.minor_identity

@[expose] public section

/-! The derivative of the coefficient cancels, leaving the derivative of the determinant in the equation. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {m : R q → Mat q} {O : Set (R n)} {X w : R n → R q} {x : R n}
    {Z : R n → Frame n q} {c : R n → Coords (Aux n q)} {g : R n → Mat n}

def product (Z : R n → Frame n q) (c : R n → Coords (Aux n q)) (p : Aux n q) (y : R n) :=
  2 * c y p * residue (Z y) p.1 p.2.1

def traceTerm (Z : R n → Frame n q) (c : R n → Coords (Aux n q)) (i : Fin n) (y : R n) :=
  ∑ p : Aux n q, if i = p.2.2 then product Z c p y else 0

lemma product_diff (hz : ContDiffAt ℝ ∞ Z x) (hc : ContDiffAt ℝ ∞ c x) (p : Aux n q) :
    DifferentiableAt ℝ (product Z c p) x := by
  have hh : ContDiffAt ℝ ∞ (product Z c p) x :=
    (contDiffAt_const.mul (contDiffAt_pi.mp hc p)).mul
      (contDiffAt_pi.mp ((smooth_residue p.1).contDiffAt.comp (f := Z) x hz) p.2.1)
  exact hh.differentiableAt (by simp)

lemma product_deriv (hz : ContDiffAt ℝ ∞ Z x) (hc : ContDiffAt ℝ ∞ c x)
    (p : Aux n q) (d : R n) :
    fderiv ℝ (product Z c p) x d =
      2 * fderiv ℝ c x d p * residue (Z x) p.1 p.2.1 +
      2 * c x p * diffRes p.1 (Z x) (fderiv ℝ Z x d) p.2.1 := by
  have h1 := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x d)
    (by simp)
  have h2 := (hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x d)
    (by simp)
  have h3 := ((smooth_residue p.1).differentiable (by simp) (Z x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h2 (by simp)
  have he := ((apply_component h1 p).const_mul 2).mul (apply_component h3 p.2.1)
  simp only [Function.comp_apply,zero_smul,add_zero] at he
  exact ((product_diff hz hc p).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x d)
    (by simp)).unique he

lemma trace_deriv (hz : ContDiffAt ℝ ∞ Z x) (hc : ContDiffAt ℝ ∞ c x) (i j : Fin n) :
    fderiv ℝ (traceTerm Z c i) x (basisVector j) =
      ∑ p : Aux n q, if i = p.2.2 then fderiv ℝ (product Z c p) x (basisVector j) else 0 := by
  let L := fun p : Aux n q => if i = p.2.2 then fderiv ℝ (product Z c p) x else 0
  have hd (p : Aux n q) : HasFDerivAt (fun y => if i = p.2.2 then product Z c p y else 0)
      (L p) x := by
    by_cases h : i = p.2.2
    · simp only [L,h,ite_true]
      exact (product_diff hz hc p).hasFDerivAt
    · simp only [L,h,ite_false]
      exact hasFDerivAt_const _ _
  have he : fderiv ℝ (traceTerm Z c i) x = ∑ p, L p :=
    (HasFDerivAt.fun_sum fun p _ => hd p).fderiv
  rw [he,show (∑ p, L p) (basisVector j) = ∑ p, L p (basisVector j) from
    map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector j)) _ _]
  exact Finset.sum_congr rfl fun p _ => by by_cases h : i = p.2.2 <;> simp [h,L]

lemma cancellation (hz : ContDiffAt ℝ ∞ Z x) (hc : ContDiffAt ℝ ∞ c x) (i j : Fin n) :
    let s := Sym2.mk i j
    let r : Tag n := .inr s
    fderiv ℝ (traceTerm Z c i) x (basisVector j) +
      fderiv ℝ (traceTerm Z c j) x (basisVector i) -
      2 * dot (Z x r) (correction (Z x) (c x) (fderiv ℝ c x)) =
      2 * ∑ p, entries (Z x) (fderiv ℝ Z x) r p * c x p := by
  dsimp only
  rw [trace_deriv hz hc,trace_deriv hz hc,correction_second,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  let d := symAxis p.2.2 (.inr (Sym2.mk i j))
  have he : (if i = p.2.2 then fderiv ℝ (product Z c p) x (basisVector j) else 0) +
      (if j = p.2.2 then fderiv ℝ (product Z c p) x (basisVector i) else 0) =
      fderiv ℝ (product Z c p) x d := by
    dsimp only [d]
    rw [symAxis_eq,map_add]
    by_cases h : i = p.2.2 <;> by_cases k : j = p.2.2 <;> simp [h,k]
  rw [he,product_deriv hz hc]
  unfold entries
  dsimp only [d]
  ring

def lowerField (Z : R n → Frame n q) (w : R n → R q) (c : R n → Coords (Aux n q))
    (y : R n) := w y - correction (Z y) (c y) (fderiv ℝ c y)

theorem identity (hm : Metric m) (hO : IsOpen O) (hx : OnPatch O X) (hc : OnPatch O c)
    (hw : OnPatch O (lowerField (along (kappa m) X) w c))
    (ht : ∀ y ∈ O, ∀ i, dot (D i X y) (w y) = 0)
    (x : O) (i j : Fin n) :
    let Z := along (kappa m) X
    let s : Tag n := .inr (Sym2.mk i j)
    change m X (raised m X (lowerField Z w c)) x.val i j = -2 *
      (dot (Z x.val s) (w x.val) + ∑ p, entries (Z x.val) (fderiv ℝ Z x.val) s p * c x.val p) := by
  let Z := along (kappa m) X
  have hz : ContDiffAt ℝ ∞ Z x.val := (frame_smooth (kappa_smooth hm)).contDiffAt.comp
    (f := jet 2 X) _ (jet_smooth (hx x) 2)
  have he (r : Fin n) : moment X (lowerField Z w c) r =ᶠ[𝓝 x.val] -traceTerm Z c r := by
    filter_upwards [hO.eventually_mem x.property] with y hy
    rw [moment,lowerField,Curve.dot_sub,ht y hy,zero_sub,Pi.neg_apply]
    have he' : D r X y = Z y (.inl r) := (first_row hO hx ⟨y,hy⟩ m r).symm
    rw [he',correction_first]
    rfl
  dsimp only
  rw [via_moments hm hO hx hw x,(he i).fderiv_eq,(he j).fderiv_eq,
    fderiv_neg,fderiv_neg,lowerField,Curve.dot_sub]
  have H := cancellation hz (hc x) i j
  dsimp only at H
  change -fderiv ℝ (traceTerm Z c i) x.val (basisVector j) +
    -fderiv ℝ (traceTerm Z c j) x.val (basisVector i) -
    2 * (dot (Z x.val (.inr (Sym2.mk i j))) (w x.val) -
      dot (Z x.val (.inr (Sym2.mk i j))) (correction (Z x.val) (c x.val) (fderiv ℝ c x.val))) =
    -2 * (dot (Z x.val (.inr (Sym2.mk i j))) (w x.val) +
      ∑ p, entries (Z x.val) (fderiv ℝ Z x.val) (.inr (Sym2.mk i j)) p * c x.val p)
  linear_combination -H

end Gromov.Curved.Minor
end
