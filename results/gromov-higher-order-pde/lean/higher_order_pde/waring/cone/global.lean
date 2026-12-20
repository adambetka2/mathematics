module

public import higher_order_pde.waring.cone.shift

@[expose] public section

/-! The global formula on Euclidean space and its full ordered pullback identity. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact

variable {B : Frame n p} (E : Extra B) (K : Knots p)

def size (n p : ℕ) := (symDim n p + 1) * (p+1)

abbrev Keys (n p : ℕ) := Row n p × Fin (p+1)

def key (n p : ℕ) : Fin (size n p) ≃ Keys n p :=
  (Fintype.equivFinOfCardEq (by simp [Keys,Row,Index,size])).symm

def Extra.point (i : Row n p) (z : Input n p) : Plane :=
  (covector (E.direction i) z.1, E.weight i z.2)

lemma Extra.point_smooth (i : Row n p) : ContDiff ℝ ∞ (E.point i) :=
  ((covector (E.direction i)).contDiff.comp contDiff_fst).prodMk
    ((E.weight_smooth i).comp contDiff_snd)

def Extra.block (K : Knots p) (i : Row n p) := K.realize ∘ E.point i

theorem Extra.block_smooth (hp : 2 ≤ p) (i : Row n p) : ContDiff ℝ ∞ (E.block K i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (K.realize_smooth hp (z := E.point i z) (E.weight_ne i z.2)).comp z
    (E.point_smooth i).contDiffAt

def Extra.formula (z : Input n p) (i : Fin (size n p)) :=
  E.block K (key n p i).1 z (key n p i).2

theorem Extra.smooth (hp : 2 ≤ p) : ContDiff ℝ ∞ (E.formula K) :=
  contDiff_pi.mpr fun i => contDiff_pi.mp (E.block_smooth K hp (key n p i).1) (key n p i).2

variable {c : R n → TenP n p} {x : R n}

lemma Extra.point_fst (hc : DifferentiableAt ℝ c x) (i : Row n p) (j : Fin n) :
    (d1 j (E.point i ∘ along c) x).1 = E.direction i j := by
  have hh := (((E.point_smooth i).differentiable (by simp) _).comp x (along_deriv hc)).hasFDerivAt
  have he := hh.fst.unique (covector (E.direction i)).hasFDerivAt
  exact (DFunLike.congr_fun he (basisVector j)).trans
    (by simpa only [d1,ContinuousLinearMap.fderiv] using d_covector (E.direction i) x j)

theorem Extra.block_pullback (hp : 2 ≤ p) (ho : Odd p) (hc : DifferentiableAt ℝ c x)
    (i : Row n p) (I : Fin p → Fin n) :
    (∑ a, ∏ k, d1 (I k) (E.block K i ∘ along c) x a) =
      E.weight i (c x) * ∏ k, E.direction i (I k) := by
  let G := E.point i ∘ along c
  have hh := ((E.point_smooth i).differentiable (by simp) _).comp x (along_deriv hc)
  have hz : (G x).2 ≠ 0 := E.weight_ne i (c x)
  have hd := (K.realize_smooth hp hz).differentiableAt (by simp)
  have he := K.identity hp ho hz (fun k => d1 (I k) G x)
  have hv (k : Fin p) : (d1 (I k) G x).1 = E.direction i (I k) := E.point_fst hc i _
  simp_rw [hv] at he
  change (∑ a, ∏ k, fderiv ℝ (K.realize ∘ G) x (basisVector (I k)) a) = _
  rw [fderiv_comp _ hd hh]
  exact he

lemma Extra.component (hp : 2 ≤ p) (hc : DifferentiableAt ℝ c x)
    (a : Fin (size n p)) (j : Fin n) :
    d1 j (E.formula K ∘ along c) x a =
      d1 j (E.block K (key n p a).1 ∘ along c) x (key n p a).2 := by
  let i := key n p a
  have hh := (((E.smooth K hp).differentiable (by simp) _).comp x (along_deriv hc)).hasFDerivAt
  have hg := (((E.block_smooth K hp i.1).differentiable (by simp) _).comp x
    (along_deriv hc)).hasFDerivAt
  have he := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).hasFDerivAt.comp x hh).unique
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i.2).hasFDerivAt.comp x hg)
  exact DFunLike.congr_fun he (basisVector j)

theorem Extra.sectionAt (hp : 2 ≤ p) (ho : Odd p) : SectionAt p (E.formula K) := by
  intro c x hc hs
  funext I
  change (∑ a, ∏ k, d1 (I k) (E.formula K ∘ along c) x a) = c x I
  simp_rw [E.component K hp hc]
  rw [Equiv.sum_comp (key n p) (fun a =>
    ∏ k, d1 (I k) (E.block K a.1 ∘ along c) x a.2),Fintype.sum_prod_type]
  simp_rw [E.block_pullback K hp ho hc]
  exact E.decompose _ hs I

theorem global_odd (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ H : Input n p → R (size n p), ContDiff ℝ ∞ H ∧ SectionAt p H := by
  obtain ⟨B⟩ := frame_exists hn p
  obtain ⟨E⟩ := extra_exists B
  obtain ⟨K⟩ := knots ho
  exact ⟨E.formula K,E.smooth K hp,E.sectionAt K hp ho⟩

end HigherOrderPDE.Waring.Cone
