module

public import MassGap.Identifiability.Jets

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real YMMassGap.Bending
namespace YMMassGap.Identifiability

inductive Plan (A : Type*) where
  | answer (value : A)
  | ask (time : ℝ) (positive : 0 < time) (order : ℕ) (next : ℝ → Plan A)

namespace Plan
variable {A : Type*}

def run : Plan A → Spectrum → A
  | .answer x, _ => x
  | .ask t _ n next, S => run (next (iteratedDeriv n S.D t)) S

theorem finite_path (P : Plan A) (S : Spectrum) :
    ∃ (T : Finset ℝ) (k : ℕ), ∀ U : Spectrum,
      (∀ t ∈ T, 0 < t → ∀ i ≤ k, iteratedDeriv i U.D t = iteratedDeriv i S.D t) →
      P.run U = P.run S := by
  classical
  induction P with
  | answer x => exact ⟨∅,0,fun _ _ => rfl⟩
  | ask t hp n next ih =>
    obtain ⟨T,k,h⟩ := ih (iteratedDeriv n S.D t)
    refine ⟨insert t T,max n k,fun U he => ?_⟩
    rw [run,run,he _ (Finset.mem_insert_self _ _) hp n (le_max_left _ _)]
    exact h U fun u hu hpos i hi => he u (Finset.mem_insert_of_mem hu) hpos i
      (hi.trans (le_max_right _ _))

theorem blind {g : ℝ} (hg : 0 < g) :
    ∃ S : Spectrum, S.cut = 0 ∧ S.edge = g ∧ S.Excited ∧
      (∀ t, 0 < t → S.D t = exp (-t*g)/t) ∧
      ∀ (P : Plan A) (δ : ℝ), 0 < δ → ∃ U : Spectrum,
        U.cut = 0 ∧ U.edge = 0 ∧ U.Excited ∧
        (∀ t, 0 < t → S.D t ≤ U.D t ∧ U.D t ≤ S.D t + δ) ∧ P.run U = P.run S := by
  obtain ⟨S,hc,he,hx,hs,h⟩ := jets hg
  refine ⟨S,hc,he,hx,hs,fun P δ hd => ?_⟩
  obtain ⟨T,k,hP⟩ := finite_path P S
  obtain ⟨U,hu,hv,hy,hw,hj⟩ := h T k δ hd
  exact ⟨U,hu,hv,hy,hw,hP U hj⟩

theorem undecidable_by_samples (P : Plan Bool) :
    ¬ ∀ S : Spectrum, S.cut = 0 → S.Excited → (P.run S = true ↔ 0 < S.edge) := by
  intro h
  obtain ⟨S,hc,he,hx,_,hb⟩ := blind (A:=Bool) (show (0:ℝ) < 1 by norm_num)
  obtain ⟨U,hu,hv,hy,_,hr⟩ := hb P 1 (by norm_num)
  have hc' := (h U hu hy).mp (hr.trans ((h S hc hx).mpr (by rw [he];norm_num)))
  exact hv.not_gt hc'

end Plan
end YMMassGap.Identifiability
