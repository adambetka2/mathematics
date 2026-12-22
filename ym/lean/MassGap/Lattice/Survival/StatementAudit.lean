import MassGap.Lattice.Survival

set_option autoImplicit false
open Filter Topology YMMassGap
open scoped RealInnerProductSpace
noncomputable section

example (S : ContinuousOSSystem) (a β : ℕ → ℝ)
    (hb : ∀ k, 0 < β k ∧ β k < 1 / 72)
    (ha : ∀ k, 0 < a k) (hz : Tendsto a atTop (𝓝 0))
    (ι : ∀ k, S.Obs → (wilson4DInfiniteOS (β k) (hb k)).Obs)
    (hι : ∀ k, ι k S.vac = (wilson4DInfiniteOS (β k) (hb k)).vac)
    (corr : ∀ F G : S.Obs, ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun k => let D := wilson4DInfiniteOS (β k) (hb k);
                         D.osForm (ι k F) (D.shift^[Nat.floor (t/a k)] (ι k G)))
        atTop (𝓝 (S.osForm F (S.shift t G))))
    (v : OSContHilbert S) (hv : ⟪v, osContVac S⟫ = 0) (hn : v ≠ 0)
    (hc : ContinuousWithinAt (fun t => osContSemigroup S t v) (Set.Ici 0) 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, 1 - 72 * β k < C * a k) ∧
      Tendsto β atTop (𝓝 (1/72 : ℝ)) :=
  Survival.wilson_edge hb ⟨ι, hι, ha, hz, fun F G t => corr F G t⟩
    (Survival.of_continuity hv hn hc)

example (S : ContinuousOSSystem) (a : ℕ → ℝ) (β : ℝ) (hb : 0 < β ∧ β < 1 / 72)
    (h : Survival.Scaling S (fun _ => wilson4DInfiniteOS β hb) a) :
    ¬ ∃ (v : OSContHilbert S) (t : ℝ), ⟪v, osContVac S⟫ = 0 ∧ 0 < t ∧
      0 < ⟪v, osContSemigroup S t v⟫ :=
  Survival.no_survival_below (β := fun _ => β) (fun _ => hb) h hb.2 (.of_forall fun _ => le_rfl)

end
