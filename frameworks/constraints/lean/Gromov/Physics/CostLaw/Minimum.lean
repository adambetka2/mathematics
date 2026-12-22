module

public import Gromov.Physics.CostLaw.Separate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

def Miss (K r u v : ℝ) (f : Y) : Prop :=
  ∃ M t : ℝ, 0 < M ∧ |t| ≤ 1 ∧ Feasible f M r u ∧ Feasible f M r v ∧
    ¬Feasible f (K*M) r t

variable {s C K e u v t : ℝ} {f : Y} {d : ℕ}

theorem miss_of_small (hs : 0 < s) (hc : 0 < C) (he : 0 < e)
    (hk : 56*C^4*K*e < 1/2)
    (H : ∀ a : ℝ, |a| ≤ 1 → ∃ R : Y →L[ℝ] X, Solves (L a (s^2)) (Q a (s^2)) R C)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ht : |t| ≤ 1)
    (h₁ : s^d * profile u (s^2) f ≤ 2*e) (h₂ : s^d * profile v (s^2) f ≤ 2*e)
    (h₃ : 1/2 ≤ s^d * profile t (s^2) f) : Miss K (s^2) u v f := by
  let M := 14*C^3*(2*e)/s^d
  have hh (a : ℝ) (ha : |a| ≤ 1) (h : s^d * profile a (s^2) f ≤ 2*e) :
      Feasible f M (s^2) a := by
    obtain ⟨R,hR⟩ := H a ha
    refine ⟨R f,hR.right f,(hR.upper f).trans ?_⟩
    change 14*C^3*profile a (s^2) f ≤ M
    apply (le_div_iff₀ (pow_pos hs d)).mpr
    rw [mul_assoc,mul_comm (profile a _ _)]
    gcongr
  refine ⟨M,t,by unfold M; positivity,ht,hh u hu h₁,hh v hv h₂,?_⟩
  rintro ⟨x,hx,hb⟩
  obtain ⟨R,hR⟩ := H t ht
  have hl : profile t (s^2) f ≤ 2*C*‖x‖ := by rw [← hx]; exact hR.lower x
  apply not_le_of_gt hk
  calc
    _ ≤ _ := h₃
    _ ≤ s^d * (2*C*(K*M)) := by gcongr; exact hl.trans (by gcongr)
    _ = _ := by unfold M; field_simp; ring

lemma budget_small (hs : 0 < s) (hs' : s ≤ 1) (hd : 1 ≤ d) {B : ℝ}
    (hb : 0 < B) (hf : ‖f‖ ≤ B) (he : s ≤ e/B) : s^d * ‖f‖ ≤ e := by
  have h : s^d ≤ s := by simpa using pow_le_pow_of_le_one hs.le hs' hd
  exact (mul_le_mul h hf (norm_nonneg _) hs.le).trans ((le_div_iff₀ hb).mp he)

theorem scales {f g h : Y} (hf : data f = innerRows) (hg : data g = middleRows)
    (hh : data h = outerRows) (hk : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η → ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      Miss K (s^2) u v f ∨ Miss K (s^2) u v g ∨ Miss K (s^2) u v h := by
  obtain ⟨C,δ,hc,hδ,_,H⟩ := right_inverse
  have hc' : 0 < C := by linarith
  let e := 1/(224*C^4*K)
  have he : 0 < e := by unfold e; positivity
  have hke : 56*C^4*K*e < 1/2 := by unfold e; field_simp; norm_num
  let B := 1+‖f‖+‖g‖+‖h‖
  have hb : 0 < B := by unfold B; positivity
  refine ⟨min (min (min 1 (Real.sqrt δ)) (min (e^2) (e/2))) (e/B), by positivity,
    fun s hs hs' u v hu hv => ?_⟩
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅⟩ := (show ((s ≤ 1 ∧ s ≤ Real.sqrt δ) ∧ s ≤ e^2 ∧ s ≤ e/2) ∧
      s ≤ e/B by simpa only [le_min_iff] using hs')
  have Hs (a : ℝ) (ha : |a| ≤ 1) := H a (s^2) ha (pow_pos hs 2) ((Real.le_sqrt hs.le hδ.le).mp h₂)
  rcases two_miss hs h₁ he h₃ u v with h₆|h₆|h₆
  · have hf' : s^8*‖f‖ ≤ e := budget_small hs h₁ (by decide) hb
      (by unfold B; linarith [norm_nonneg g,norm_nonneg h]) h₅
    exact .inl (miss_of_small hs hc' he hke Hs hu hv (by norm_num)
      (inner_small hf hs hu he hf' h₆.1) (inner_small hf hs hv he hf' h₆.2) (inner_peak hf hs))
  · have hg' : s^5*‖g‖ ≤ e := budget_small hs h₁ (by decide) hb
      (by unfold B; linarith [norm_nonneg f,norm_nonneg h]) h₅
    have hd : 2*s ≤ e := by linarith
    exact .inr (.inl (miss_of_small hs hc' he hke Hs hu hv (by rw [abs_of_pos hs]; exact h₁)
      (middle_small hg hs hu he hg' h₆.1 hd) (middle_small hg hs hv he hg' h₆.2 hd)
      (middle_peak hg hs h₁)))
  · have hh' : s^2*‖h‖ ≤ e := budget_small hs h₁ (by decide) hb
      (by unfold B; linarith [norm_nonneg f,norm_nonneg g]) h₅
    exact .inr (.inr (miss_of_small hs hc' he hke Hs hu hv (by norm_num)
      (outer_small hh hs hu he hh' h₆.1) (outer_small hh hs hv he hh' h₆.2) (outer_peak hh hs h₁)))

theorem no_two :
    ∃ f g h : Y, SmoothSource f ∧ SmoothSource g ∧ SmoothSource h ∧
      ∀ K : ℝ, 0 < K → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
        Miss K r u v f ∨ Miss K r u v g ∨ Miss K r u v h := by
  obtain ⟨⟨f,hf,h₁⟩,⟨g,hg,h₂⟩,⟨h,hh,h₃⟩⟩ := examples
  refine ⟨f,g,h,hf,hg,hh,fun K hk => ?_⟩
  obtain ⟨η,hη,H⟩ := scales h₁ h₂ h₃ hk
  refine ⟨η^2,by positivity,fun r hr hr' => ?_⟩
  simpa only [Real.sq_sqrt hr.le] using H _ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_iff.mpr ⟨hη.le,hr'⟩)

end Gromov.Physics.CostLaw
