module

public import higher_order_pde.waring.cone.global
public import higher_order_pde.waring.cone.moments

@[expose] public section

/-! The nonlinear inverse reads both the input point and the symmetric
tensor from the output, without differentiating any coordinates. -/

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

def Knots.data (y : R (p+1)) :=
  moment 1 y / (-1:ℝ)^(p-1) * K.scale (K.decode y)

lemma Knots.data_apply (hp : 2 ≤ p) (ho : Odd p) {z : Plane} (hz : z.2 ≠ 0) :
    K.data (K.realize z) = z.2 := by
  rw [data,K.decoded hp ho hz,realize,Function.comp_apply,K.first ho.pos,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)),normalize,
    root_pow ho,div_mul_cancel₀ _ (K.scale_ne hp z.1)]

lemma Knots.data_smooth (hp : 2 ≤ p) (ho : Odd p) {z : Plane} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ K.data (K.realize z) :=
  ((moment_smooth p 1).contDiffAt.div_const _).mul
    (K.scale_smooth.contDiffAt.comp _ (K.decode_smooth hp ho hz))

def extract (i : Row n p) (y : R (size n p)) : R (p+1) :=
  fun k => y ((key n p).symm (i,k))

lemma extract_smooth (i : Row n p) : ContDiff ℝ ∞ (extract i) := by
  unfold extract
  fun_prop

lemma Extra.extract_formula (i : Row n p) (z : Input n p) :
    extract i (E.formula K z) = K.realize (E.point i z) := by
  funext k
  simp [extract,formula,block]

theorem Extra.readPoint (hp : 2 ≤ p) (ho : Odd p) :
    ∃ G : R (size n p) → R n, ∀ z, G (E.formula K z) = z.1 ∧
      ContDiffAt ℝ ∞ G (E.formula K z) := by
  obtain ⟨b,hb⟩ := B.left ho.pos
  refine ⟨fun y i => ∑ j, b i j * K.decode (extract (some j) y),fun z => ⟨?_,?_⟩⟩
  · funext i
    refine Eq.trans ?_ (hb z.1 i)
    apply sum_congr rfl
    intro j _
    rw [E.extract_formula,K.decoded hp ho (E.weight_ne (some j) z.2)]
    rfl
  · apply contDiffAt_pi.mpr
    intro i
    apply ContDiffAt.sum
    intro j _
    have hh := K.decode_smooth hp ho (z := E.point (some j) z) (E.weight_ne (some j) z.2)
    rw [← E.extract_formula] at hh
    exact contDiffAt_const.mul (hh.comp _ (extract_smooth (some j)).contDiffAt)

def Extra.readTensor (y : R (size n p)) : TenP n p :=
  fun I => ∑ i, K.data (extract i y) * ∏ j, E.direction i (I j)

theorem Extra.readTensor_apply (hp : 2 ≤ p) (ho : Odd p) {z : Input n p} (hz : IsSymTen z.2) :
    E.readTensor K (E.formula K z) = z.2 := by
  funext I
  refine Eq.trans ?_ (E.decompose _ hz I)
  apply sum_congr rfl
  intro i _
  rw [E.extract_formula,K.data_apply hp ho (z := E.point i z) (E.weight_ne i z.2)]
  rfl

theorem Extra.readTensor_smooth (hp : 2 ≤ p) (ho : Odd p) (z : Input n p) :
    ContDiffAt ℝ ∞ (E.readTensor K) (E.formula K z) := by
  apply contDiffAt_pi.mpr
  intro I
  apply ContDiffAt.sum
  intro i _
  have hh := K.data_smooth hp ho (z := E.point i z) (E.weight_ne i z.2)
  rw [← E.extract_formula] at hh
  exact (hh.comp _ (extract_smooth i).contDiffAt).mul contDiffAt_const

theorem decode_odd (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (H : Input n p → R (size n p)) (G : R (size n p) → R n)
      (A : R (size n p) → TenP n p), ContDiff ℝ ∞ H ∧ SectionAt p H ∧
      ∀ z, G (H z) = z.1 ∧ (IsSymTen z.2 → A (H z) = z.2) ∧
        ContDiffAt ℝ ∞ G (H z) ∧ ContDiffAt ℝ ∞ A (H z) := by
  obtain ⟨B⟩ := frame_exists hn p
  obtain ⟨E⟩ := extra_exists B
  obtain ⟨K⟩ := knots ho
  obtain ⟨G,hG⟩ := E.readPoint K hp ho
  exact ⟨E.formula K,G,E.readTensor K,E.smooth K hp,E.sectionAt K hp ho,
    fun z => ⟨(hG z).1,E.readTensor_apply K hp ho,(hG z).2,E.readTensor_smooth K hp ho z⟩⟩

end HigherOrderPDE.Waring.Cone
