module

public import Gromov.Physics.WeakConstraint.Radius
public import Gromov.Physics.Transition

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

def d (t r : ℝ) := r^3*(|t|+r)
def region (t r s B : ℝ) := reach (d t r) B s

theorem d_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < d t r := by unfold d; positivity

theorem d_le {t r : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/2) : d t r ≤ 1 := by
  calc
    _ ≤ (1/2:ℝ)^3 * (1+1/2) := by unfold d; gcongr
    _ ≤ _ := by norm_num

theorem d_lower (t : ℝ) {r : ℝ} (hr : 0 < r) : r^4 ≤ d t r := by
  rw [d,pow_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)

structure Family (δ A B K c η : ℝ) (g : Y) : Prop where
  Bpos : 0 < B
  Kpos : 0 < K
  cpos : 0 < c
  cut : 0 < η
  small : η ≤ 1/2
  unit : ‖g‖ = 1
  smooth : ∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)
  regular : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → Regular t r δ A
  lower : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → ∀ v, L t r v = g → c ≤ d t r * ‖v‖
  coordinates : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧ (∀ f, d t r * ‖R f‖ ≤ K * ‖f‖) ∧
      ∀ s : ℝ, 0 < s → Chart R (nonlinear t r s) (region t r s B) ∧
        ∀ x : X, ‖x‖ ≤ region t r s B → ‖s • x‖ < δ

theorem family : ∃ δ A B K c η : ℝ, ∃ g : Y, Family δ A B K c η g := by
  obtain ⟨δ,A,hδ,hA,h⟩ := uniform
  obtain ⟨η,c,K,g,hη,hη',hc,hK,hu,hg,h'⟩ := Transition.sharp
  have he (t r) (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ η) :=
    h t r ht (by rw [abs_of_pos hr]; exact hr'.trans hη')
  refine ⟨δ,A,constant δ A K,K,c,η,g,constant_pos hδ hA hK,hK,hc,hη,hη',hu,hg,he,
    fun t r ht hr hr' => (h' t r ht hr hr').2,fun t r ht hr hr' => ?_⟩
  obtain ⟨R,hR,hn,_⟩ := (h' t r ht hr hr').1
  exact ⟨R,hR,hn,fun s hs => (he t r ht hr hr').coordinates
    (d_pos t hr) (d_le ht hr (hr'.trans hη')) hs hK hn⟩

theorem normal_form :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧ ∀ s : ℝ, 0 < s →
      ∃ Ψ : X → X, Ψ 0 = 0 ∧
      (∀ x, L t r (Ψ x) = scaled t r s x ∧ hidden (L t r) R (Ψ x) = hidden (L t r) R x) ∧
      (∀ x y, ‖x‖ ≤ region t r s B → ‖y‖ ≤ region t r s B →
        ‖x-y‖/2 ≤ ‖Ψ x-Ψ y‖ ∧ ‖Ψ x-Ψ y‖ ≤ 3*‖x-y‖/2) ∧
      ∀ f k, L t r k = 0 → 2*‖k+R f‖ ≤ region t r s B →
        ∃! x, ‖x‖ ≤ region t r s B ∧ scaled t r s x = f ∧ hidden (L t r) R x = k := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  refine ⟨B,η,H.Bpos,H.cut,fun t r ht hr hr' => ?_⟩
  obtain ⟨R,hR,_,h⟩ := H.coordinates t r ht hr hr'
  refine ⟨R,hR,fun s hs => ?_⟩
  have hh := (h s hs).1
  refine ⟨change R (nonlinear t r s),hh.origin,fun x =>
    ⟨(maps hR _ x).trans (split t r hs x).symm, hidden_fixed hR _ _⟩,
    fun _ _ => hh.comparison,fun f k hk hx => ?_⟩
  simp_rw [split t r hs]
  exact hh.fibre hR f k hk hx

end Gromov.Physics.WeakConstraint
