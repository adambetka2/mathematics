module

public import Gromov.Physics.Scaling.MatchResult

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

open Gromov.Physics.Shrinking

def WindowOK (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1/2 ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
    SmoothFormula t r ∧ ∃ (G : Y →L[ℝ] X) (D : Y →L[ℝ] Z), Reduction (L t r) G D

theorem window : ∃ δ, Healthy δ ∧ WindowOK δ := by
  obtain ⟨a,ha⟩ := healthy
  obtain ⟨b,hb,-,h1⟩ := smooth_formula
  obtain ⟨c,hc,-,h2⟩ := vacuum_reduction
  let δ := min a (min b c)
  have he : δ ≤ a := min_le_left _ _
  have hd : 0 < δ := lt_min ha.pos (lt_min hb hc)
  have hs : δ ≤ 1/2 := he.trans ha.small
  refine ⟨δ, ⟨hd,hs,?_⟩,hd,hs,?_⟩
  · intro w hw
    exact ha.aug w ⟨⟨hw.1.1,hw.1.2.1,hw.1.2.2.trans he⟩,hw.2⟩
  · intro t r ht hr hrd
    have hh := le_min_iff.mp (le_min_iff.mp hrd).2
    exact ⟨h1 t r ht hr hh.1,h2 t r ht ((abs_of_pos hr).le.trans hh.2)⟩

theorem fixed_profile {δ : ℝ} (hd : Healthy δ) (hw : WindowOK δ)
    (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ u v : Test, L t r (test u v) = source ρ j ∧
        tsupport u.1 ⊆ support ρ j ∧ tsupport v.1 ⊆ support ρ j ∧
        r^4 * ‖test u v‖ ≤ C := by
  obtain ⟨A,ha,hA⟩ := sobolev (secH_smooth hd (profile_smooth ρ j))
  obtain ⟨B,hb,hB⟩ := sobolev (secK_smooth hd (profile_smooth ρ j))
  refine ⟨max A B,ha.trans (le_max_left _ _),fun t r ht hr hrd => ?_⟩
  obtain ⟨u,v,hu,hv,he,h1,h2,-⟩ := (hw.2.2 t r ht hr hrd).1 ρ j
  obtain ⟨h3,h4⟩ := match_tests hd (p := (t,r)) ht hr hrd ρ j u v hu hv
  have hh := (hA (t,r) ht hr.le hrd _ h3).1
  have hk := (hB (t,r) ht hr.le hrd _ h4).2
  change ‖embedH02 (r^4 • u)‖ ≤ A at hh
  change ‖embedH01 (r^4 • v)‖ ≤ B at hk
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at hh hk
  refine ⟨u,v,he,h1,h2,?_⟩
  change r^4 * max ‖embedH02 u‖ ‖embedH01 v‖ ≤ _
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le_max hh hk

end Gromov.Physics.Scaling
