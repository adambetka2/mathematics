module

public import higher_order_pde.waring.cone.realize

@[expose] public section

/-! The exact minimum number of coordinates for smooth pointwise realization
on a strip around the zero data, including the zero section itself. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

def shift (z : Plane) : Plane := (z.1,1+z.2)

variable (K : Knots p)

def Knots.stripMap (z : Plane) : R (p+2) :=
  Fin.cons (-z.1) (K.realize (shift z))

lemma shift_smooth : ContDiff ℝ ∞ shift := by unfold shift; fun_prop

lemma shift_deriv (z : Plane) : HasFDerivAt shift (ContinuousLinearMap.id ℝ Plane) z := by
  exact (hasFDerivAt_id (𝕜 := ℝ) z).const_add ((0,1) : Plane) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun x => by ext <;> simp [shift])

lemma Knots.strip_smooth (hp : 2 ≤ p) {z : Plane} (hz : (shift z).2 ≠ 0) :
    ContDiffAt ℝ ∞ K.stripMap z := by
  rw [contDiffAt_pi]
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [stripMap,Fin.cons_zero]
    fun_prop
  | succ i =>
    simp only [stripMap,Fin.cons_succ]
    exact contDiffAt_pi.mp ((K.realize_smooth hp hz).comp z shift_smooth.contDiffAt) i

theorem Knots.strip (hp : 2 ≤ p) (ho : Odd p) : Strip p K.stripMap := by
  intro x c hc
  let z : Plane := (x,c)
  have hz : (shift z).2 ≠ 0 := by
    change 1 + c ≠ 0
    linarith [(abs_lt.mp hc).1]
  refine ⟨K.strip_smooth hp hz,?_⟩
  intro b
  have ha := ((K.realize_smooth hp hz).differentiableAt (by simp)).hasFDerivAt.comp z
    (shift_deriv z)
  have hb : HasFDerivAt (fun w : Plane => -w.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
  have hm := hb.finCons (F' := fun _ : Fin (p+2) => ℝ) ha
  have ht := K.identity hp ho hz (fun _ => (1,b))
  simp only [prod_const,card_univ,Fintype.card_fin,one_pow,mul_one] at ht
  change powerSum p (fderiv ℝ (fun w => Fin.cons (α := fun _ : Fin (p+2) => ℝ) (-w.1)
    ((K.realize ∘ shift) w)) z (1,b)) = c
  rw [hm.fderiv,powerSum,Fin.sum_univ_succ]
  simp [ho.neg_pow,ht]
  change -1 + (1 + c) = c
  ring

theorem minimum (hp : 2 ≤ p) (ho : Odd p) :
    IsLeast {q : ℕ | ∃ H : Plane → R q, Strip p H} (p+2) := by
  obtain ⟨K⟩ := knots ho
  exact ⟨⟨K.stripMap,K.strip hp ho⟩,fun _ ⟨_,h⟩ => lower h ho.pos⟩

open HigherOrderPDE.Waring.Exact

theorem section_lower {H : Input n p → R q} (hn : 0 < n) (hp : 0 < p)
    (hH : ContDiff ℝ ∞ H) (h : SectionAt p H) : p + 2 ≤ q := by
  let i : Fin n := ⟨0,hn⟩
  let u := basisVector i
  let a := veronese p u
  let G : Plane →L[ℝ] Bundle n p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a)
  have hs := restrict_reg hH
  apply lower (H := restrict H ∘ G) (p := p) _ hp
  intro x c _
  refine ⟨(hs.comp G.contDiff).contDiffAt,fun b => ?_⟩
  rw [fderiv_comp _ (hs.differentiable (by simp) _) G.differentiableAt,
      G.fderiv,ContinuousLinearMap.comp_apply,induces_of_section hn hH h]
  change taut (c • a) ((1:ℝ) • u) = c
  rw [one_smul,← test_apply u ((0,c • a) : Bundle n p)]
  have hv : ((0,c • a) : Bundle n p) = c • ((0,a) : Bundle n p) := by simp
  rw [hv,map_smul,smul_eq_mul,test_apply]
  change c * taut (veronese p u) u = c
  rw [taut_pure,covector_apply]
  simp [u,basisVector,Pi.single_apply]

end HigherOrderPDE.Waring.Cone
