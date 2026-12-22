module

public import Gromov.Physics.WeakConstraint
public import Gromov.Physics.CostLaw

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking WeakConstraint

structure Equivalent (t r s : ℝ) (f : Y) : Prop where
  up : ∀ x, L t r x = f → ∃ y, Solves t r s y f ∧ ‖y‖ ≤ 2*‖x‖
  down : ∀ y, Solves t r s y f → ∃ x, L t r x = f ∧ ‖x‖ ≤ 2*‖y‖

variable {t r s δ A B K c η : ℝ} {f g : Y}

theorem near (H : Family δ A B K c η g) (ht : |t| ≤ 1) (hr : 0 < r)
    (hr' : r ≤ η) (hs : 0 < s) {u : X} (hu : L t r u = f) (hn : 2*‖u‖ ≤ region t r s B) :
    Equivalent t r s f := by
  refine ⟨fun x hx => ?_,fun y hy => H.compare ht hr hr' hs u hu hn hy⟩
  rcases le_total ‖x‖ ‖u‖ with hl|hl
  · exact H.lift ht hr hr' hs x hx ((by gcongr : 2 * ‖x‖ ≤ 2 * ‖u‖).trans hn)
  · obtain ⟨y,hy,hb⟩ := H.lift ht hr hr' hs u hu hn
    exact ⟨y,hy,hb.trans (by gcongr)⟩

theorem small (H : Family δ A B K c η g) (ht : |t| ≤ 1) (hr : 0 < r)
    (hr' : r ≤ η) (hs : 0 < s) (hf : 2*B*K*s*‖f‖ ≤ (d t r)^2) :
    Equivalent t r s f := by
  obtain ⟨R,hR,hu,_⟩ := H.coordinates t r ht hr hr'
  refine near H ht hr hr' hs (hR f) ((mem_region t r H.Bpos hs).mpr ?_)
  apply le_of_mul_le_mul_left _ (d_pos t hr)
  have hB := H.Bpos
  linarith only [mul_le_mul_of_nonneg_left (hu f) (by positivity : 0 ≤ 2*B*s), hf]

theorem uniform :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ η ≤ 1/2 ∧
    ∀ r s : ℝ, 0 < r → r ≤ η → 0 < s → ∀ f : Y, B*s*‖f‖ ≤ r^8 →
    ∀ t : ℝ, |t| ≤ 1 → Equivalent t r s f ∧ ∃ x, Solves t r s x f := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  have hB := H.Bpos
  have hK := H.Kpos
  refine ⟨2*B*K,η,by positivity,H.cut,H.small,fun r s hr hr' hs f hf t ht => ?_⟩
  have hh : 2*B*K*s*‖f‖ ≤ (d t r)^2 :=
    hf.trans (by rw [show r^8 = (r^4)^2 by ring]; exact pow_le_pow_left₀ (by positivity) (d_lower t hr) _)
  obtain ⟨x,hx,_⟩ := H.repair ht hr hr' hs hh
  exact ⟨small H ht hr hr' hs hh,x,hx⟩

def Probes (f : Y) (r : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → Equivalent t r (Real.sqrt r) (r^8 • f) ∧
    ∃ x, Solves t r (Real.sqrt r) x (r^8 • f)

theorem probes (f : Y) : ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ r, 0 < r → r ≤ η → Probes f r := by
  obtain ⟨B,η,hB,hη,hη',h⟩ := uniform
  let a := B * ‖f‖ + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min η (a⁻¹^2),by positivity,(min_le_left _ _).trans hη',fun r hr hr' =>
    h r _ hr (hr'.trans (min_le_left _ _)) (Real.sqrt_pos.mpr hr) _ ?_⟩
  have hs : Real.sqrt r ≤ a⁻¹ := Real.sqrt_le_iff.mpr ⟨by positivity,hr'.trans (min_le_right _ _)⟩
  have hh : B*‖f‖*Real.sqrt r ≤ 1 :=
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hs (by positivity) ha.le).trans_eq
      (mul_inv_cancel₀ ha.ne')
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr 8)]
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le 8)]

end Gromov.Physics.NonlinearCost
